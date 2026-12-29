//! Enclosures of Gamma(y) = (2pi)^-3 int cos(k.y)/(6 - 2 sum cos k_i) dk = int_0^oo f_y(t) dt,
//! f_y(t) = prod_i e^{-2t} I_{y_i}(2t), and of H (section 7).
//!
//! [0, T], T = 256: panels [0,1], [1,2], [2,4], ..., [128,256], one n-point rule on each.
//! The rule (dyadic nodes and weights near Gauss-Legendre) is certified afterwards by its exact
//! action on the Chebyshev polynomials T_0..T_{2n-1}. [T, oo): expansion in 1/t with a remainder
//! from Cauchy's estimate. Proofs: numerics/verify3.md.
use crate::fx::*;
use crate::geom::{orbit_key, Site};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rayon::prelude::*;

const N: usize = 80;
const T: i64 = 256;
const NT: usize = 96;

pub struct Rule {
    pub x: Vec<BigInt>,
    pub w: Vec<BigInt>,
    /// upper bound for |sum w T_k(x) - int T_k| over k < 2N, and for sum |w|
    pub delta: BigInt,
    pub sumw: BigInt,
}

pub fn rule() -> Rule {
    let one = BigInt::one() << PREC;
    let fmul = |a: &BigInt, b: &BigInt| (a * b) >> PREC;
    let mut x = vec![];
    let mut w = vec![];
    for j in 0..N {
        // candidates only: nothing about them is used without the check below
        let s = (std::f64::consts::PI * (4 * j + 3) as f64 / (4 * N + 2) as f64).cos();
        let mut z = BigInt::from((s * 2f64.powi(60)) as i64) << (PREC - 60);
        let mut dp = one.clone();
        for _ in 0..8 {
            let (mut a, mut b) = (one.clone(), z.clone());
            for k in 1..N as i64 {
                let c: BigInt = (fmul(&z, &b) * (2 * k + 1) - &a * k) / (k + 1);
                a = b;
                b = c;
            }
            let den: BigInt = &one - fmul(&z, &z);
            dp = (((&a - fmul(&z, &b)) * N as i64) << PREC) / &den;
            z -= (&b << PREC) / &dp;
        }
        let den = fmul(&(&one - fmul(&z, &z)), &fmul(&dp, &dp));
        w.push((BigInt::from(2) << (2 * PREC)) / den);
        assert!(z.abs() < one);
        x.push(z);
    }
    // certification: T_k(x_j) by the three-term recurrence in intervals
    let xi: Vec<Iv> = x.iter().map(|z| Iv { lo: z.clone(), hi: z.clone() }).collect();
    let wi: Vec<Iv> = w.iter().map(|z| Iv { lo: z.clone(), hi: z.clone() }).collect();
    let mut a = vec![Iv::int(1); N];
    let mut b = xi.clone();
    let mut delta = BigInt::zero();
    for k in 0..2 * N as i64 {
        let mut s = Iv::zero();
        for j in 0..N {
            s.add_assign(&wi[j].mul(&a[j]));
        }
        if k % 2 == 0 {
            s = s.sub(&Iv::frac(2, 1 - k * k));
        }
        delta = delta.max(s.mag());
        for j in 0..N {
            let c = xi[j].mul(&b[j]).mul_i(2).sub(&a[j]);
            a[j] = std::mem::replace(&mut b[j], c);
        }
    }
    let sumw = w.iter().map(|z| z.abs()).sum();
    Rule { x, w, delta, sumw }
}

/// e^{-2t} I_y(2t), y = 0..=ymax, for an exact dyadic t in (0, T]
pub fn bessel(t: &BigInt, ymax: usize) -> Vec<Iv> {
    assert!(t.is_positive() && *t <= BigInt::from(T) << PREC);
    let ti = Iv { lo: t.clone(), hi: t.clone() };
    let t2 = ti.mul(&ti);
    // sum_{m>=m0} of positive terms a_m = a_{m-1} * num / den(m), den increasing
    let series = |first: Iv, num: &Iv, den: &dyn Fn(i64) -> i64| -> Iv {
        let mut s = first.clone();
        let mut a = first;
        let mut m = 1;
        loop {
            a = a.mul(num).div_i(den(m));
            s.add_assign(&a);
            // from here on every ratio is <= 1/2: the rest is at most the last term
            if num.hi.clone() * 2 <= BigInt::from(den(m + 1)) << PREC && a.hi <= BigInt::from(4) {
                s.hi += &a.hi;
                return s;
            }
            m += 1;
        }
    };
    let e = series(Iv::int(1), &ti.mul_i(2), &|m| m);
    let mut lead = Iv::int(1);
    let mut out = vec![];
    for y in 0..=ymax as i64 {
        if y > 0 {
            lead = lead.mul(&ti).div_i(y);
        }
        out.push(series(lead.clone(), &t2, &|m| m * (m + y)).div(&e));
    }
    out
}

pub struct Green {
    pub ymax: i32,
    g: Vec<Iv>,
    h: Vec<Iv>,
}

fn idx(y: Site) -> usize {
    // y sorted, y0 >= y1 >= y2 >= 0
    let (a, b, c) = (y[0] as usize, y[1] as usize, y[2] as usize);
    a * (a + 1) * (a + 2) / 6 + b * (b + 1) / 2 + c
}

impl Green {
    pub fn new(ymax: usize) -> Green {
        assert!(ymax <= 80);
        let keys: Vec<Site> = (0..=ymax as i32)
            .flat_map(|a| (0..=a).flat_map(move |b| (0..=b).map(move |c| [a, b, c])))
            .collect();
        let r = rule();
        // 2 M rho^{-k} delta summed over k, and the part k >= 2N; rho = 5
        let two = Iv::int(2);
        let mut rho_n = Iv::int(1);
        for _ in 0..2 * N {
            rho_n = rho_n.div_i(5);
        }
        let sw = Iv { lo: BigInt::zero(), hi: r.sumw.clone() };
        let dl = Iv { lo: BigInt::zero(), hi: r.delta.clone() };
        // sum_k 2 rho^-k <= 5/2
        let base = dl.mul_i(5).div_i(2).add(&sw.add(&two).mul(&rho_n).mul_i(5).div_i(2)).hi;
        // nodes: (centre + half * x) in units, half-length as a rational num/2
        let mut nodes: Vec<(BigInt, Iv)> = vec![];
        let mut quad_err = BigInt::zero();
        let mut panels = vec![(0i64, 1i64)];
        let mut a = 1;
        while a < T {
            panels.push((a, 2 * a));
            a *= 2;
        }
        for &(a, b) in &panels {
            let m: BigInt = if a == 0 { BigInt::one() << 14 } else { BigInt::one() };
            // (b - a)/2 * M * base
            quad_err += div_ceil(&(&base * m * (b - a)), &BigInt::from(2));
            for j in 0..N {
                let t2: BigInt = (BigInt::from(a + b) << PREC) + &r.x[j] * (b - a);
                // the node is exact: t = t2/2, keep the last bit by working with an even number
                let t: BigInt = &t2 >> 1usize;
                let exact = &t << 1usize == t2;
                let wj = Iv { lo: r.w[j].clone(), hi: r.w[j].clone() }.mul_i(b - a).div_i(2);
                nodes.push((t, wj));
                if !exact {
                    // node moved by half a unit: |f'| <= 12
                    quad_err += BigInt::from(12) * (b - a) * 3;
                }
            }
        }
        let bes: Vec<Vec<Iv>> = nodes.par_iter().map(|(t, _)| bessel(t, ymax)).collect();
        // tail
        let (co, tail_err) = tail_series(ymax);
        let pi = pi();
        // (4 pi)^{-3/2} T^{-1/2}, T = 16^2
        let fp = pi.mul_i(4);
        let pre = Iv::int(1).div(&fp.mul(&fp.sqrt())).div_i(16);
        assert_eq!(T, 16 * 16);
        let g: Vec<Iv> = keys
            .par_iter()
            .map(|y| {
                let (a, b, c) = (y[0] as usize, y[1] as usize, y[2] as usize);
                let mut s = Iv::zero();
                for ((_, w), f) in nodes.iter().zip(&bes) {
                    s.add_assign(&f[a].mul(&f[b]).mul(&f[c]).mul(w));
                }
                s.lo -= &quad_err;
                s.hi += &quad_err;
                let p = pmul(&pmul(&co[a], &co[b]), &co[c]);
                let mut u = Iv::zero();
                for (k, v) in p.iter().enumerate() {
                    u.add_assign(&v.mul_i(2).div_i(2 * k as i64 + 1));
                }
                let u = u.mul(&pre);
                s.add_assign(&u);
                s.lo -= &tail_err;
                s.hi += &tail_err;
                s
            })
            .collect();
        let mut gr = Green { ymax: ymax as i32, g, h: vec![] };
        gr.fill_h(&keys);
        gr
    }

    /// (7.3), (7.4)
    fn fill_h(&mut self, keys: &[Site]) {
        let g0 = self.gamma([0, 0, 0]).unwrap().clone();
        let mut h = vec![];
        if self.ymax < 1 {
            return;
        }
        for &k in keys {
            let mut y = k;
            let mut s = Iv::zero();
            for a in 0..3 {
                while y[a] >= 2 {
                    let mut z = y;
                    z[a] -= 1;
                    s.add_assign(&self.gamma(z).unwrap().mul_i(4 * z[a] as i64));
                    y[a] -= 2;
                }
            }
            let b = match y.iter().sum::<i32>() {
                0 => Iv::zero(),
                1 => g0.mul_i(2).div_i(3),
                2 => g0.clone(),
                _ => g0.mul_i(5).div_i(3).sub(&self.gamma([1, 1, 0]).unwrap().mul_i(2)),
            };
            h.push(s.add(&b));
        }
        self.h = h;
    }
    /// None outside the computed range: an error for the caller, never 0
    pub fn gamma(&self, y: Site) -> Option<&Iv> {
        let k = orbit_key(y);
        if k[0] > self.ymax { None } else { Some(&self.g[idx(k)]) }
    }
    pub fn hval(&self, y: Site) -> Option<&Iv> {
        let k = orbit_key(y);
        if k[0] > self.ymax { None } else { self.h.get(idx(k)) }
    }
}

fn pmul(a: &[Iv], b: &[Iv]) -> Vec<Iv> {
    let mut r = vec![Iv::zero(); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            r[i + j].add_assign(&x.mul(y));
        }
    }
    r
}

/// For y = 0..=ymax the numbers s_m = g_m (1/2)_m z0^{-m}, m < NT, z0 = 2T, and a bound for the
/// error of the integral over [T, oo) of the product of three expansions.
fn tail_series(ymax: usize) -> (Vec<Vec<Iv>>, BigInt) {
    let z0 = 2 * T;
    let br = |n: i64, d: i64| BigRational::new(n.into(), d.into());
    // (1 - u/2)^{-1/2} = sum (1/2)_m / (m! 2^m) u^m
    let mut bin = vec![br(1, 1)];
    for m in 1..NT as i64 {
        let l = bin.last().unwrap() * br(2 * m - 1, 4 * m);
        bin.push(l);
    }
    // T_y(1 - u) as polynomials in u
    let mut tp: Vec<Vec<BigInt>> = vec![vec![1.into()], vec![1.into(), (-1).into()]];
    for y in 2..=ymax.max(1) {
        let mut v = vec![BigInt::zero(); y + 1];
        for (k, c) in tp[y - 1].iter().enumerate() {
            v[k] += c * 2;
            v[k + 1] -= c * 2;
        }
        for (k, c) in tp[y - 2].iter().enumerate() {
            v[k] -= c;
        }
        tp.push(v);
    }
    // (1/2)_m z0^-m
    let mut ph = vec![br(1, 1)];
    for m in 1..=NT as i64 {
        let l = ph.last().unwrap() * br(2 * m - 1, 2 * z0);
        ph.push(l);
    }
    let co = (0..=ymax)
        .map(|y| {
            (0..NT)
                .map(|m| {
                    let mut g = BigRational::zero();
                    for (k, c) in tp[y].iter().enumerate().take(m + 1) {
                        g += &bin[m - k] * BigRational::from_integer(c.clone());
                    }
                    Iv::rat(&(g * &ph[m]))
                })
                .collect()
        })
        .collect();
    // eps' = (1/sqrt(pi)) [3 G (2/3)^NT Gamma(NT+1/2) z0^-NT + sqrt(z0) e^{-z0} (sqrt2 pi + 3 G/(z0-NT))]
    //     <= 3 G (2/3)^NT (1/2)_NT z0^-NT + 2^{5 - z0} * (5 + 3 G)      (sqrt(z0) < 32, e > 2)
    let gg = {
        let mut x = br(2, 1);
        for _ in 0..ymax {
            x *= br(26, 5);
        }
        x
    };
    let mut e = &gg * br(3, 1) * &ph[NT];
    for _ in 0..NT {
        e *= br(2, 3);
    }
    let e2 = (gg * br(3, 1) + br(5, 1)) / BigRational::from_integer(BigInt::one() << (z0 as usize - 5));
    let eps = Iv::rat(&(e + e2)).hi;
    assert!(eps < BigInt::one() << (PREC - 10), "tail expansion useless at this range");
    // |product - product| <= 3 eps' (pi/2 + eps')^2 < 14 eps', times int_T^oo (4 pi t)^{-3/2} dt < 1/16
    (co, eps)
}

/// Watson's closed form for Gamma(0) as an independent test value: (2/pi^2)(18+12 sqrt2-10 sqrt3-7 sqrt6) K(k)^2,
/// k = (2-sqrt3)(sqrt3-sqrt2), K by the arithmetic-geometric mean. Used in tests and as a printed comparison only.
pub fn watson() -> Iv {
    let (s2, s3, s6) = (Iv::int(2).sqrt(), Iv::int(3).sqrt(), Iv::int(6).sqrt());
    let k = Iv::int(2).sub(&s3).mul(&s3.sub(&s2));
    let mut a = Iv::int(1);
    let mut b = Iv::int(1).sub(&k.mul(&k)).sqrt();
    for _ in 0..12 {
        let c = a.add(&b).div_i(2);
        b = a.mul(&b).sqrt();
        a = c;
    }
    let agm = Iv { lo: b.lo.clone().min(a.lo.clone()), hi: a.hi.max(b.hi) };
    let p = pi();
    let kk = p.div(&agm.mul_i(2));
    let c = Iv::int(18).add(&s2.mul_i(12)).sub(&s3.mul_i(10)).sub(&s6.mul_i(7));
    c.mul_i(2).mul(&kk).mul(&kk).div(&p.mul(&p))
}

pub fn digits(w: &BigInt) -> i64 {
    // -log10 of w / 2^PREC, for display
    if w.is_zero() { 999 } else { ((PREC as f64 - w.bits() as f64) * 0.30103).to_i64().unwrap() }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::geom::{add, NB};
    #[test]
    fn green_function() {
        let g = Green::new(12);
        let g0 = g.gamma([0, 0, 0]).unwrap();
        let w = watson();
        println!("G0 {}  digits {}", dec(&g0.lo, 60), digits(&g0.width()));
        println!("W  {}  digits {}", dec(&w.lo, 60), digits(&w.width()));
        assert!(g0.overlaps(&w));
        assert!(digits(&g0.width()) > 60);
        // 6 G(y) - sum G(y+e) = [y=0], and the mixed relation; relations for H
        for a in 0..11 {
            for b in 0..=a {
                for c in 0..=b {
                    let y = [a, b, c];
                    let mut s = g.gamma(y).unwrap().mul_i(6);
                    let mut hh = g.hval(y).unwrap().mul_i(6);
                    for e in NB {
                        s = s.sub(g.gamma(add(y, e)).unwrap());
                        hh = hh.sub(g.hval(add(y, e)).unwrap());
                    }
                    let d = if a == 0 { Iv::int(1) } else { Iv::zero() };
                    assert!(s.overlaps(&d), "{y:?}");
                    assert!(hh.overlaps(&g.gamma(y).unwrap().mul_i(-4)), "{y:?}");
                    for i in 0..3 {
                        for j in 0..3 {
                            let u = |k: usize| {
                                let mut p = y;
                                p[k] += 1;
                                let mut m = y;
                                m[k] -= 1;
                                g.gamma(p).unwrap().sub(g.gamma(m).unwrap())
                            };
                            assert!(u(j).mul_i(y[i] as i64).overlaps(&u(i).mul_i(y[j] as i64)));
                        }
                    }
                }
            }
        }
        assert!(g.gamma([13, 0, 0]).is_none());
        // a wrong value at every y would pass the relations: Watson above is the test for that
    }
    #[test]
    fn rule_quality() {
        let r = rule();
        println!("delta digits {} sumw {}", digits(&r.delta), big_f64(&r.sumw, PREC));
        assert!(digits(&r.delta) > 120);
    }
}
