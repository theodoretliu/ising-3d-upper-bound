//! Check 6: P(X) = sum P^(y) T_{|y1|}(X1) T_{|y2|}(X2) T_{|y3|}(X3) >= 0 on [-1,1]^3.
//!
//! On a dyadic box P is written in the Chebyshev polynomials of the box coordinates; the lower
//! bound is the constant coefficient minus the absolute values of the others. Boxes are cut into
//! eight until the bound is positive. By symmetry only boxes that meet X1 >= X2 >= X3 are visited.
//! Integers: coefficients i64 in units 2^-F, transition matrices i64 in units 2^-60, sums in i128.
//! All rounding is collected in one constant `err` (proof in numerics/verify3.md).
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive};
use rayon::prelude::*;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

use crate::fx::{Iv, PREC};
use crate::geom::Site;

const MB: usize = 60;
const LMAX: usize = 18;

pub struct Outcome {
    pub ok: bool,
    pub boxes: u64,
    /// lower bound over the accepted boxes
    pub lower: f64,
    /// least value of P seen at a box centre (display), and where
    pub seen: (f64, [f64; 3]),
    pub depth: u64,
    pub err: f64,
    pub note: String,
}

/// matrix[n][m]: coefficient of T_m(x) in T_n(c + h x), box number i of level l: h = 2^-l, c = -1 + (2i+1) h
fn trans(d: usize, l: usize, i: usize) -> Vec<i64> {
    // exact integers in units 2^{-l n - ...}: T_n has denominator dividing 2^{(l+1) n}
    let s = (l + 1) * d + 4;
    let c = (BigInt::from(2 * i as i64 + 1) - (BigInt::one() << l)) << (s - l);
    let h = BigInt::one() << (s - l);
    let n1 = d + 1;
    let mut t: Vec<Vec<BigInt>> = vec![];
    // values kept in units 2^-(2s) would grow; instead keep exact rationals by scaling: unit 2^-U
    let u = 2 * s + 80;
    let mut t0 = vec![BigInt::from(0); n1];
    t0[0] = BigInt::one() << u;
    t.push(t0);
    if d >= 1 {
        let mut t1 = vec![BigInt::from(0); n1];
        t1[0] = &c << (u - s);
        t1[1] = &h << (u - s);
        t.push(t1);
    }
    let sh = |x: BigInt| -> BigInt {
        let y: BigInt = &x >> s;
        assert!(&y << s == x, "transition matrix not exact");
        y
    };
    for n in 1..d {
        let mut v: Vec<BigInt> = (0..n1).map(|m| sh(&t[n][m] * &c * 2) - &t[n - 1][m]).collect();
        // x T_0 = T_1, x T_m = (T_{m+1} + T_{m-1})/2
        for m in 0..=n {
            let a = &t[n][m];
            if m == 0 {
                v[1] += sh(a * &h * 2);
            } else {
                v[m + 1] += sh(a * &h);
                v[m - 1] += sh(a * &h);
            }
        }
        t.push(v);
    }
    t.iter()
        .flat_map(|r| {
            r.iter().map(move |x| {
                let y: BigInt = (x + (BigInt::one() << (u - MB - 1))) >> (u - MB);
                y.to_i64().unwrap()
            })
        })
        .collect()
}

pub fn check(orbits: &[(Site, Iv)]) -> Outcome {
    let d = orbits.iter().map(|o| o.0[0]).max().unwrap_or(0) as usize;
    let n1 = d + 1;
    // sum over the full orbit = coefficient 2^{#nonzero} on each permutation of the exponents
    let mut big = vec![Iv::zero(); n1 * n1 * n1];
    let mut total = BigInt::from(0);
    for (y, v) in orbits {
        let nz = y.iter().filter(|&&a| a != 0).count();
        let v = v.mul_i(1 << nz);
        for p in [[0usize, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
            let k = (y[p[0]] as usize * n1 + y[p[1]] as usize) * n1 + y[p[2]] as usize;
            big[k] = v.clone();
        }
    }
    for v in &big {
        total += v.mag();
    }
    // choose F with 2^F * sum |C| < 2^58
    let tb = (total.bits() as i64 - PREC as i64).max(0) as usize + 1;
    let f = 58usize.saturating_sub(tb).min(52);
    let cf: Vec<i64> = big.iter().map(|v| (v.mid() >> (PREC - f)).to_i64().unwrap()).collect();
    // units 2^-F. coefficient rounding: 1 + interval width each; three contractions: 1 each;
    // matrices: 2^-61 per entry, sums of |coefficients| at most (2 (d+1))^2 2^58 before the last one
    let n3 = (n1 * n1 * n1) as f64;
    let widths: f64 = big.iter().map(|v| (v.width() >> (PREC - f)).to_f64().unwrap() + 1.0).sum();
    let tm = 3.0 * (2.0 * n1 as f64).powi(3) * 2f64.powi(58 - 61);
    let err_units = (2.0 * (n3 * 4.0 + widths + tm)).ceil() + 1.0;
    let err = err_units as i128;
    let mats: Vec<Vec<OnceLock<Vec<i64>>>> = (0..=LMAX).map(|l| (0..1usize << l).map(|_| OnceLock::new()).collect()).collect();
    let mat = |l: usize, i: usize| mats[l][i].get_or_init(|| trans(d, l, i));
    let unit = 2f64.powi(-(f as i32));
    let boxes = AtomicU64::new(0);
    let depth = AtomicU64::new(0);
    let fail = AtomicBool::new(false);
    let note = Mutex::new(String::new());
    let best = Mutex::new((f64::INFINITY, [0.0; 3], i128::MAX));
    // contraction over the first index; the new index goes last
    let contract = |a: &[i64], m: &[i64], out: &mut Vec<i64>| {
        out.clear();
        out.resize(n1 * n1 * n1, 0);
        let mut acc = vec![0i128; n1];
        for r in 0..n1 * n1 {
            acc.iter_mut().for_each(|x| *x = 0);
            for i in 0..n1 {
                let v = a[i * n1 * n1 + r] as i128;
                if v != 0 {
                    for (x, &w) in acc.iter_mut().zip(&m[i * n1..(i + 1) * n1]) {
                        *x += v * w as i128;
                    }
                }
            }
            for (j, x) in acc.iter().enumerate() {
                out[r * n1 + j] = i64::try_from(x >> MB).unwrap();
            }
        }
    };
    let mut level: Vec<[usize; 3]> = vec![[0, 0, 0]];
    let mut l = 0;
    while !level.is_empty() && !fail.load(Ordering::Relaxed) {
        depth.store(l as u64, Ordering::Relaxed);
        let next: Vec<Vec<[usize; 3]>> = level
            .par_iter()
            .map_init(
                || (vec![], vec![], vec![]),
                |(a, b, c), &ix| {
                    if fail.load(Ordering::Relaxed) {
                        return vec![];
                    }
                    boxes.fetch_add(1, Ordering::Relaxed);
                    contract(&cf, mat(l, ix[0]), a);
                    contract(a, mat(l, ix[1]), b);
                    contract(b, mat(l, ix[2]), c);
                    let rest: i128 = c[1..].iter().map(|x| (*x as i128).abs()).sum();
                    let low = c[0] as i128 - rest - err;
                    // value at the centre: T_m(0) = 1, 0, -1, 0, ...
                    let mut cen = 0i128;
                    for i in (0..n1).step_by(2) {
                        for j in (0..n1).step_by(2) {
                            for k in (0..n1).step_by(2) {
                                let s = if (i + j + k) / 2 % 2 == 1 { -1 } else { 1 };
                                cen += s * c[(i * n1 + j) * n1 + k] as i128;
                            }
                        }
                    }
                    let h = 0.5f64.powi(l as i32);
                    let pt = ix.map(|i| -1.0 + (2 * i + 1) as f64 * h);
                    {
                        let mut g = best.lock().unwrap();
                        if (cen as f64 * unit) < g.0 {
                            g.0 = cen as f64 * unit;
                            g.1 = pt;
                        }
                        if low > 0 {
                            g.2 = g.2.min(low);
                        }
                    }
                    if low > 0 {
                        return vec![];
                    }
                    if cen + err < 0 {
                        fail.store(true, Ordering::Relaxed);
                        *note.lock().unwrap() = format!("P < 0 at X = {pt:?}: {:.3e}", cen as f64 * unit);
                        return vec![];
                    }
                    if l == LMAX {
                        fail.store(true, Ordering::Relaxed);
                        *note.lock().unwrap() = format!("no decision at depth {LMAX} near X = {pt:?}");
                        return vec![];
                    }
                    let mut o = vec![];
                    for w in 0..8 {
                        let n = [2 * ix[0] + (w & 1), 2 * ix[1] + (w >> 1 & 1), 2 * ix[2] + (w >> 2)];
                        if n[0] >= n[1] && n[1] >= n[2] {
                            o.push(n);
                        }
                    }
                    o
                },
            )
            .collect();
        level = next.concat();
        l += 1;
    }
    let b = best.lock().unwrap();
    let n = note.lock().unwrap().clone();
    Outcome {
        ok: !fail.load(Ordering::Relaxed),
        boxes: boxes.load(Ordering::Relaxed),
        lower: b.2 as f64 * unit,
        seen: (b.0, b.1),
        depth: depth.load(Ordering::Relaxed),
        err: err as f64 * unit,
        note: n,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geom::orbit;
    #[test]
    fn transition_matrices() {
        let d = 9;
        let t = |n: usize, x: f64| (n as f64 * x.acos()).cos();
        for (l, i) in [(0, 0), (1, 1), (3, 2), (6, 63)] {
            let m = trans(d, l, i);
            let h = 0.5f64.powi(l as i32);
            let c = -1.0 + (2 * i + 1) as f64 * h;
            for n in 0..=d {
                for x in [-1.0, -0.3, 0.2, 0.99] {
                    let s: f64 = (0..=d).map(|k| m[n * (d + 1) + k] as f64 / 2f64.powi(60) * t(k, x)).sum();
                    assert!((s - t(n, c + h * x)).abs() < 1e-7, "{l} {i} {n} {x} {s}");
                }
            }
        }
    }
    #[test]
    fn signs() {
        // P = (3 - X1 - X2 - X3) + e on the cube: P^(0) = 3 + e, P^(e1) = -1/2
        let mk = |e: Iv| vec![([0, 0, 0], Iv::int(3).add(&e)), ([1, 0, 0], Iv::frac(-1, 2))];
        assert!(check(&mk(Iv::frac(1, 1_000_000))).ok);
        assert!(!check(&mk(Iv::frac(-1, 1_000_000))).ok);
        // (X1+X2+X3 - 3/2)^2 + e has an interior zero surface when e = 0
        // = sum Xi^2 + 2 sum XiXj - 3 sum Xi + 9/4; X^2 = (1+T2)/2
        let mk = |e: Iv| {
            vec![
                ([0, 0, 0], Iv::frac(15, 4).add(&e)),
                ([2, 0, 0], Iv::frac(1, 4)),
                ([1, 1, 0], Iv::frac(1, 2)),
                ([1, 0, 0], Iv::frac(-3, 2)),
            ]
        };
        assert_eq!(orbit([1, 1, 0]).len(), 12);
        assert!(check(&mk(Iv::frac(1, 2000))).ok);
        assert!(!check(&mk(Iv::frac(-1, 2000))).ok);
    }
}
