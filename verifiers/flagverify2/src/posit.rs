//! Check 5 without Bernstein polynomials. Everything is expanded in powers of X1, X2, X3 with integer coefficients.
//! On a box the polynomial is rewritten exactly in local coordinates u in [-1,1]^3 (a Taylor expansion at the
//! centre), and bounded below by  g_0 + sum over even monomials of min(g,0) - sum over the others of |g|,
//! where a positive u_i^2 term first absorbs the linear term in u_i and its share of the u_i u_j terms.
//! Boxes that fail are halved. Only boxes that meet X1 >= X2 >= X3 are visited; the symmetry of the
//! expanded polynomial is checked on its coefficients.
use crate::geom::*;
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};

/// default degree bound; `Idx::with` takes another one
pub const D: usize = 15;

#[derive(Clone)]
pub struct Poly(pub Vec<BigInt>); // index (i,j,k), i+j+k <= D
pub struct Idx {
    pub d: usize,
    pub at: Vec<usize>,
    pub ex: Vec<[usize; 3]>,
}
impl Idx {
    pub fn new() -> Idx { Idx::with(D) }
    pub fn with(d: usize) -> Idx {
        let mut at = vec![usize::MAX; (d + 1).pow(3)];
        let mut ex = vec![];
        for i in 0..=d { for j in 0..=d - i { for k in 0..=d - i - j {
            at[(i * (d + 1) + j) * (d + 1) + k] = ex.len();
            ex.push([i, j, k]);
        } } }
        Idx { d, at, ex }
    }
    pub fn i(&self, e: [usize; 3]) -> usize {
        self.at[(e[0] * (self.d + 1) + e[1]) * (self.d + 1) + e[2]]
    }
}

/// power coefficients of T_n
pub fn cheb(n: usize) -> Vec<i64> {
    let (mut a, mut b) = (vec![1i64], vec![0i64, 1]);
    for _ in 0..n {
        let mut c = vec![0i64; b.len() + 1];
        for (i, x) in b.iter().enumerate() { c[i + 1] += 2 * x; }
        for (i, x) in a.iter().enumerate() { c[i] -= x; }
        a = b;
        b = c;
    }
    a
}

/// sum over points y of c(y) prod T_|y_i|(X_i); with `power` the first factor is X1^|y1| instead
pub fn expand_points(ix: &Idx, m: &BTreeMap<Site, BigInt>, power: bool) -> Poly {
    let t: Vec<Vec<i64>> = (0..=ix.d).map(cheb).collect();
    let mono: Vec<Vec<i64>> = (0..=ix.d).map(|n| (0..=n).map(|i| (i == n) as i64).collect()).collect();
    let mut p = vec![BigInt::zero(); ix.ex.len()];
    for (y, c) in m {
        let u = |a: i32| a.unsigned_abs() as usize;
        for (i, x) in (if power { &mono } else { &t })[u(y.0)].iter().enumerate() { for (j, v) in t[u(y.1)].iter().enumerate() { for (l, z) in t[u(y.2)].iter().enumerate() {
            let f = x * v * z;
            if f != 0 { p[ix.i([i, j, l])] += c * f; }
        } } }
    }
    Poly(p)
}

pub fn expand(ix: &Idx, m: &BTreeMap<[i32; 3], BigInt>) -> Poly {
    let t: Vec<Vec<i64>> = (0..=ix.d).map(cheb).collect();
    let mut p = vec![BigInt::zero(); ix.ex.len()];
    for (k, c) in m {
        for y in orbit(*k) {
            let (a, b, d) = (&t[y.0.unsigned_abs() as usize], &t[y.1.unsigned_abs() as usize], &t[y.2.unsigned_abs() as usize]);
            for (i, x) in a.iter().enumerate() { for (j, y) in b.iter().enumerate() { for (l, z) in d.iter().enumerate() {
                let f = x * y * z;
                if f != 0 { p[ix.i([i, j, l])] += c * f; }
            } } }
        }
    }
    Poly(p)
}

/// c + lambda Q - P
pub fn gap(ix: &Idx, c: &BigInt, q: &Poly, p: &Poly) -> Poly {
    let mut g: Vec<BigInt> = p.0.iter().map(|x| -x).collect();
    g[ix.i([0, 0, 0])] += c;
    for (n, e) in ix.ex.iter().enumerate() {
        if q.0[n].is_zero() { continue; }
        g[n] += &q.0[n] * 6;
        for a in 0..3 {
            let mut f = *e;
            f[a] += 1;
            g[ix.i(f)] -= &q.0[n] * 2;
        }
    }
    Poly(g)
}

/// `from` = 0: symmetric in all three variables; `from` = 1: in the last two only
pub fn symmetric(ix: &Idx, p: &Poly, from: usize) -> bool {
    ix.ex.iter().enumerate().all(|(n, e)| {
        let mut f = *e;
        f[from..].sort();
        p.0[n] == p.0[ix.i(f)]
    })
}

/// 2^D p with u_a replaced by (v + s)/2, s = +-1
pub fn halve(ix: &Idx, p: &Poly, a: usize, plus: bool) -> Poly {
    let mut r = p.0.clone();
    for (n, e) in ix.ex.iter().enumerate() { r[n] <<= ix.d - e[a]; }
    for e in &ix.ex {
        if e[a] != 0 { continue; }
        let len = ix.d - (e[0] + e[1] + e[2]);
        let line: Vec<usize> = (0..=len).map(|k| { let mut f = *e; f[a] = k; ix.i(f) }).collect();
        for i in 0..len {
            for j in (i..len).rev() {
                let t = std::mem::take(&mut r[line[j + 1]]);
                if plus { r[line[j]] += &t } else { r[line[j]] -= &t }
                r[line[j + 1]] = t;
            }
        }
    }
    Poly(r)
}

/// true if the local form is certainly >= 0 on [-1,1]^3; otherwise the variable to halve
fn bound(ix: &Idx, p: &Poly) -> Result<(), usize> {
    // everything is multiplied by 2 so that u_i u_j >= -(u_i^2 + u_j^2)/2 stays integral
    let two = |e: [usize; 3]| &p.0[ix.i(e)] * 2;
    let mut lb = two([0, 0, 0]);
    let mut infl = [0f64; 3];
    let top = p.0.iter().map(|x| x.bits()).max().unwrap_or(0).saturating_sub(900);
    for (n, e) in ix.ex.iter().enumerate() {
        let x = &p.0[n];
        let deg = e[0] + e[1] + e[2];
        if deg == 0 || x.is_zero() { continue; }
        let fx = (x.abs() >> top).to_f64().unwrap();
        for a in 0..3 { infl[a] += fx * e[a] as f64; }
        if deg <= 2 { continue; }
        if e.iter().all(|k| k % 2 == 0) {
            if x.is_negative() { lb += x * 2; }
        } else {
            lb -= x.abs() * 2;
        }
    }
    // the quadratic part: d_i u_i^2 + l_i u_i + c_ij u_i u_j
    let un = |a: usize, k: usize| { let mut e = [0; 3]; e[a] = k; e };
    let mut dg: Vec<BigInt> = (0..3).map(|a| two(un(a, 2))).collect();
    for (i, j) in [(0, 1), (0, 2), (1, 2)] {
        let mut e = [0; 3];
        e[i] = 1;
        e[j] = 1;
        let c = p.0[ix.i(e)].abs();
        dg[i] -= &c;
        dg[j] -= &c;
    }
    for a in 0..3 {
        let l = two(un(a, 1)).abs();
        // min over |u| <= 1 of d u^2 - |l| |u| : at the end point, or -l^2/(4d) if 2d > |l|
        if &dg[a] * 2 > l {
            let den: BigInt = &dg[a] * 4;
            let num = &l * &l;
            lb -= (num + &den - BigInt::one()) / den; // rounded away from zero
        } else {
            lb += &dg[a] - l;
        }
    }
    if !lb.is_negative() { return Ok(()); }
    Err((0..3).max_by(|&a, &b| infl[a].total_cmp(&infl[b])).unwrap())
}

#[derive(Clone)]
struct Bx { c: [i64; 3], h: [u32; 3], p: Poly } // centre c/2^h, half width 1/2^h
#[derive(Default, Debug)]
pub struct Stat { pub ok: bool, pub accepted: usize, pub dropped: usize, pub maxdepth: usize, pub cover: bool, pub why: String, pub exact: usize, pub mismatch: usize }

/// Proves p >= 0 on [-1,1]^3, or stops at a point with p < 0, or at the depth or box limit.
pub fn nonneg(ix: &Idx, p: &Poly, threads: usize, limit: usize) -> Stat {
    nonneg_sym(ix, p, threads, limit, 0)
}
/// The same tree of boxes as `nonneg_sym_exact`, but every step is first tried in 128-bit fixed point with a proved error
/// bound (struct `Fx`); only a decision that the bound leaves open is made in exact arithmetic. See numerics/genverify2.md section 9.
pub fn nonneg_sym(ix: &Idx, p: &Poly, threads: usize, limit: usize, from: usize) -> Stat { fast(ix, p, threads, limit, from, false) }
/// as `nonneg_sym`, and every decision is made in both ways and compared (slow, for tests)
pub fn nonneg_sym_both(ix: &Idx, p: &Poly, threads: usize, limit: usize, from: usize) -> Stat { fast(ix, p, threads, limit, from, true) }
/// all steps in exact arithmetic
pub fn nonneg_sym_exact(ix: &Idx, p: &Poly, threads: usize, limit: usize, from: usize) -> Stat {
    if !symmetric(ix, p, from) { return Stat { why: "not symmetric".into(), ..Default::default() }; }
    let q = Mutex::new((vec![Bx { c: [0; 3], h: [0; 3], p: p.clone() }], 0usize));
    let cv = Condvar::new();
    let (acc, drp, dep, stop) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0), AtomicBool::new(false));
    let why = Mutex::new(String::new());
    let vol = Mutex::new(0u128); // in units of 2^-60 of the cube
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let b = {
                    let mut g = q.lock().unwrap();
                    loop {
                        if stop.load(Ordering::SeqCst) { return; }
                        if let Some(b) = g.0.pop() { g.1 += 1; break b; }
                        if g.1 == 0 { cv.notify_all(); return; }
                        g = cv.wait(g).unwrap();
                    }
                };
                let mut new = vec![];
                let fail = |m: String| { *why.lock().unwrap() = m; stop.store(true, Ordering::SeqCst); };
                if b.p.0[0].is_negative() {
                    fail(format!("negative at X = {:?}", (0..3).map(|a| b.c[a] as f64 / (1u64 << b.h[a]) as f64).collect::<Vec<_>>()));
                } else {
                    match bound(ix, &b.p) {
                        Ok(()) => { acc.fetch_add(1, Ordering::SeqCst); *vol.lock().unwrap() += 1u128 << (60 - b.h.iter().sum::<u32>()); }
                        Err(a) => for s in [-1i64, 1] {
                            let mut n = Bx { c: b.c, h: b.h, p: Poly(vec![]) };
                            n.c[a] = 2 * b.c[a] + s;
                            n.h[a] += 1;
                            // upper end of X_i against lower end of X_(i+1)
                            let out = (from..2).any(|i| {
                                let hi = (n.c[i] + 1) as i128 * (1i128 << n.h[i + 1]);
                                let lo = (n.c[i + 1] - 1) as i128 * (1i128 << n.h[i]);
                                hi < lo
                            });
                            if out { drp.fetch_add(1, Ordering::SeqCst); *vol.lock().unwrap() += 1u128 << (60 - n.h.iter().sum::<u32>()); continue; }
                            n.p = halve(ix, &b.p, a, s == 1);
                            let d = n.h.iter().sum::<u32>() as usize;
                            dep.fetch_max(d, Ordering::SeqCst);
                            if d >= 60 { fail("depth limit".into()); let _g = q.lock().unwrap(); cv.notify_all(); return; }
                            new.push(n);
                        },
                    }
                    if acc.load(Ordering::SeqCst) > limit { fail("box limit".into()); }
                }
                let mut g = q.lock().unwrap();
                g.0.extend(new);
                g.1 -= 1;
                cv.notify_all();
            });
        }
    });
    let why = why.into_inner().unwrap();
    // accepted and dropped boxes together have the volume of the cube
    let cover = vol.into_inner().unwrap() == 1u128 << 60;
    Stat { ok: why.is_empty() && cover, cover, accepted: acc.into_inner(), dropped: drp.into_inner(), maxdepth: dep.into_inner(), why, ..Default::default() }
}

/// Coefficients g_e with |g_e - 2^k t_e| <= err, where t_e are the true coefficients of the box (true = divided by 2^(D * halvings)).
#[derive(Clone)]
struct Fx { g: Vec<i128>, err: i128, k: i64 }
/// index lists of the lines in each variable, and small facts about the monomials
struct Lines { l: [Vec<Vec<u32>>; 3], even: Vec<bool>, un: [[usize; 3]; 3], ij: [usize; 3], bin: i64 }
impl Lines {
    fn new(ix: &Idx) -> Lines {
        let line = |a: usize| ix.ex.iter().filter(|e| e[a] == 0).map(|e| (0..=ix.d - (e[0] + e[1] + e[2])).map(|k| { let mut f = *e; f[a] = k; ix.i(f) as u32 }).collect()).collect::<Vec<Vec<u32>>>();
        let un = |a: usize, k: usize| { let mut e = [0; 3]; e[a] = k; ix.i(e) };
        Lines { l: [line(0), line(1), line(2)], even: ix.ex.iter().map(|e| e.iter().all(|k| k % 2 == 0)).collect(), un: [0, 1, 2].map(|a| [un(a, 0), un(a, 1), un(a, 2)]),
            ij: [[1, 1, 0], [1, 0, 1], [0, 1, 1]].map(|e| ix.i(e)), bin: 126 - 1 - ix.d as i64 }
    }
}
impl Fx {
    fn root(p: &Poly, ln: &Lines) -> Fx {
        let b = p.0.iter().map(|x| x.bits()).max().unwrap_or(0) as i64;
        let k = ln.bin - 1 - b;
        let (g, err) = if k >= 0 { (p.0.iter().map(|x| (x << k).to_i128().unwrap()).collect(), 0) } else { (p.0.iter().map(|x| (x >> -k).to_i128().unwrap()).collect(), 1) };
        Fx { g, err, k }
    }
    /// Both halves in the variable a. With M = max |g| < 2^(125 - d) every intermediate number is below 2^(d+1) M <= 2^126:
    /// g'_i = sum_j binom(j,i) s^(j-i) 2^-j g_j, and sum_{j<=d} binom(j,i) 2^-j < 2. So err' = 2 err + 1 (the 1 is for the rounding).
    fn halves(&self, ix: &Idx, ln: &Lines, a: usize) -> [Fx; 2] {
        let (d, n) = (ix.d, self.g.len());
        let mut o = [vec![0i128; n], vec![0i128; n]];
        let mut mx = [0i128; 2];
        let (mut t, half) = ([0i128; 64], 1i128 << (d - 1));
        for l in &ln.l[a] {
            // scaled by 2^d; the shift with s = +1, then s = -1 as the shift of p(-u) with the odd coefficients negated
            for (w, sg) in [(0usize, -1i128), (1, 1)] {
                for (j, i) in l.iter().enumerate() { let x = self.g[*i as usize] << (d - j); t[j] = if j % 2 == 1 { x * sg } else { x }; }
                for i in 0..l.len() { for j in (i..l.len() - 1).rev() { t[j] += t[j + 1]; } }
                for (j, i) in l.iter().enumerate() { let x = (t[j] + half) >> d; let x = if j % 2 == 1 { x * sg } else { x }; o[w][*i as usize] = x; mx[w] = mx[w].max(x.abs()); }
            }
        }
        let mut w = 0;
        o.map(|mut g| {
            let (m, mut err, mut k) = (mx[w].max(1), self.err * 2 + 1, self.k); w += 1;
            // back to full width: |g| < 2^bin
            let z = (ln.bin - (128 - m.leading_zeros() as i64)).min(err.leading_zeros() as i64 - 20);
            if z < 0 { g.iter_mut().for_each(|x| *x >>= -z); err = (err >> -z) + 2; k += z; }
            if z > 0 { g.iter_mut().for_each(|x| *x <<= z); err <<= z; k += z; }
            Fx { g, err, k }
        })
    }
    /// Twice the lower bound of `bound` and its uncertainty. The exact bound is, as a function of the coefficients, Lipschitz with constant 2 per
    /// coefficient (each enters as |x|, or through min over |u| <= 1 of d u^2 - |l| |u|). The three roundings there are at most 3 exact units.
    fn lower(&self, ix: &Idx, ln: &Lines, halvings: u32) -> (f64, f64, [f64; 3]) {
        let mut lb: i128 = 0; // shifted by 12 bits so that the sum has room; the rounding is counted in `unc`
        let mut infl = [0f64; 3];
        for (n, e) in ix.ex.iter().enumerate() {
            let x = self.g[n];
            let deg = e[0] + e[1] + e[2];
            if deg == 0 || x == 0 { continue; }
            let fx = x.unsigned_abs() as f64;
            for a in 0..3 { infl[a] += fx * e[a] as f64; }
            if deg <= 2 { continue; }
            if ln.even[n] { if x < 0 { lb += x >> 12; } } else { lb -= x.abs() >> 12; }
        }
        let n = ix.ex.len() as i128;
        let mut dg = [0, 1, 2].map(|a| self.g[ln.un[a][2]] * 2);
        for (m, (i, j)) in [(0usize, 1usize), (0, 2), (1, 2)].into_iter().enumerate() { let c = self.g[ln.ij[m]].abs(); dg[i] -= c; dg[j] -= c; }
        let (mut rest, mut size) = (0f64, 0f64);
        for a in 0..3 {
            let l = self.g[ln.un[a][1]].abs() * 2;
            if dg[a] * 2 > l { let (l, d) = (l as f64, dg[a] as f64); let x = l * l / (4.0 * d); rest += x; size += x; } else { let x = (dg[a] - l) as f64; rest -= x; size += x.abs(); }
        }
        let main = (self.g[ln.un[0][0]] * 2 + (lb * 8192)) as f64; // 8192 = 2 * 2^12
        let unit = 3.0 * 2f64.powi((self.k - ix.d as i64 * halvings as i64).clamp(-1000, 1000) as i32);
        // 2 n err for the coefficients; 3 * 8192 n for the shifts by 12 bits; 2^-48 relative for the float operations
        let unc = 2.0 * (n * self.err) as f64 + 24576.0 * n as f64 + unit + (main.abs() + size) * 2f64.powi(-48);
        (main - rest, unc * 1.0001, infl)
    }
}
#[derive(Clone)]
struct Fb { c: [i64; 3], h: [u32; 3], p: Fx, path: Vec<(u8, bool)> }
fn fast(ix: &Idx, p: &Poly, threads: usize, limit: usize, from: usize, both: bool) -> Stat {
    if !symmetric(ix, p, from) { return Stat { why: "not symmetric".into(), ..Default::default() }; }
    assert!(ix.d >= 2 && ix.d <= 40);
    let ln = Lines::new(ix);
    let q = Mutex::new((vec![Fb { c: [0; 3], h: [0; 3], p: Fx::root(p, &ln), path: vec![] }], 0usize));
    let cv = Condvar::new();
    let stop = AtomicBool::new(false);
    let total = Mutex::new((Stat::default(), 0u128)); // volume in units of 2^-60 of the cube
    let naccept = AtomicUsize::new(0);
    // the exact polynomial of a box, from the root
    let exact = |b: &Fb| b.path.iter().fold(p.clone(), |r, (a, s)| halve(ix, &r, *a as usize, *s));
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| {
                let (mut st, mut vol) = (Stat::default(), 0u128);
                let fail = |m: String| { let mut g = total.lock().unwrap(); if g.0.why.is_empty() { g.0.why = m; } stop.store(true, Ordering::SeqCst); };
                'all: loop {
                    let mut b = {
                        let mut g = q.lock().unwrap();
                        loop {
                            if stop.load(Ordering::SeqCst) { break 'all; }
                            if let Some(b) = g.0.pop() { g.1 += 1; break b; }
                            if g.1 == 0 { cv.notify_all(); break 'all; }
                            g = cv.wait(g).unwrap();
                        }
                    };
                    // follow one child, hand the other to the common stack
                    loop {
                        let depth = b.h.iter().sum::<u32>();
                        let g0 = b.p.g[ln.un[0][0]];
                        let (lb, unc, infl) = b.p.lower(ix, &ln, depth);
                        let quick = if g0 < -b.p.err { Some(None) } else if g0 < b.p.err { None } else if lb > unc { Some(Some(true)) } else if lb < -unc { Some(Some(false)) } else { None };
                        // the variable to halve is no part of the proof
                        let var = (0..3).max_by(|&a, &c| infl[a].total_cmp(&infl[c])).unwrap();
                        let slow = |st: &mut Stat| { st.exact += 1; let e = exact(&b); if e.0[0].is_negative() { None } else { Some(bound(ix, &e).is_ok()) } };
                        let dec = match quick { None => slow(&mut st), Some(d) => { if both { let e = slow(&mut st); if e != d { st.mismatch += 1; } } d } };
                        let mut next = None;
                        match dec {
                            None => { fail(format!("negative at X = {:?}", (0..3).map(|a| b.c[a] as f64 / (1u64 << b.h[a]) as f64).collect::<Vec<_>>())); }
                            Some(true) => { st.accepted += 1; vol += 1u128 << (60 - depth); if naccept.fetch_add(1, Ordering::SeqCst) >= limit { fail("box limit".into()); } }
                            Some(false) => {
                                if depth + 1 >= 60 { fail("depth limit".into()); }
                                else {
                                    let mut kids = b.p.halves(ix, &ln, var).into_iter();
                                    for s in [-1i64, 1] {
                                        let f = kids.next().unwrap();
                                        let mut n = Fb { c: b.c, h: b.h, p: f, path: b.path.clone() };
                                        n.c[var] = 2 * b.c[var] + s;
                                        n.h[var] += 1;
                                        n.path.push((var as u8, s == 1));
                                        // upper end of X_i against lower end of X_(i+1)
                                        let out = (from..2).any(|i| (n.c[i] + 1) as i128 * (1i128 << n.h[i + 1]) < (n.c[i + 1] - 1) as i128 * (1i128 << n.h[i]));
                                        if out { st.dropped += 1; vol += 1u128 << (60 - depth - 1); continue; }
                                        st.maxdepth = st.maxdepth.max(depth as usize + 1);
                                        if next.is_none() { next = Some(n); } else { q.lock().unwrap().0.push(n); cv.notify_one(); }
                                    }
                                }
                            }
                        }
                        if stop.load(Ordering::SeqCst) { next = None; }
                        match next { Some(n) => b = n, None => break }
                    }
                    let mut g = q.lock().unwrap();
                    g.1 -= 1;
                    if g.1 == 0 || stop.load(Ordering::SeqCst) { cv.notify_all(); }
                }
                let _g = q.lock().unwrap(); cv.notify_all(); drop(_g);
                let mut g = total.lock().unwrap();
                g.0.accepted += st.accepted; g.0.dropped += st.dropped; g.0.exact += st.exact; g.0.mismatch += st.mismatch; g.0.maxdepth = g.0.maxdepth.max(st.maxdepth); g.1 += vol;
            });
        }
    });
    let (mut st, vol) = total.into_inner().unwrap();
    st.cover = vol == 1u128 << 60;
    st.ok = st.why.is_empty() && st.cover && st.mismatch == 0;
    st
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_rational::BigRational;
    type Q = BigRational;
    fn q(a: i64, b: i64) -> Q { Q::new(a.into(), b.into()) }
    fn eval(ix: &Idx, p: &Poly, x: &[Q; 3]) -> Q {
        ix.ex.iter().zip(&p.0).map(|(e, c)| (0..3).fold(Q::from(c.clone()), |a, i| a * num_traits::pow(x[i].clone(), e[i]))).fold(q(0, 1), |a, b| a + b)
    }
    fn t(n: usize, x: &Q) -> Q {
        let (mut a, mut b) = (q(1, 1), x.clone());
        for _ in 0..n { let c = q(2, 1) * x * &b - &a; a = b; b = c; }
        a
    }
    #[test]
    fn expansion_and_halving() {
        let ix = Idx::new();
        let m: BTreeMap<_, _> = keys(14).into_iter().enumerate().map(|(i, k)| (k, BigInt::from((i as i64 * 7919) % 2003 - 1000))).collect();
        let n: BTreeMap<_, _> = keys(4).into_iter().enumerate().map(|(i, k)| (k, BigInt::from((i as i64 * 104729) % 997 - 500))).collect();
        let (qq, pp) = (expand(&ix, &m), expand(&ix, &n));
        let g = gap(&ix, &BigInt::from(77), &qq, &pp);
        for x in [[q(1, 3), q(-2, 5), q(7, 9)], [q(1, 1), q(1, 1), q(1, 1)], [q(-1, 1), q(5, 7), q(0, 1)]] {
            let d = |m: &BTreeMap<[i32; 3], BigInt>| {
                let mut s = q(0, 1);
                for (k, c) in m { for y in orbit(*k) {
                    s += Q::from(c.clone()) * t(y.0.unsigned_abs() as usize, &x[0]) * t(y.1.unsigned_abs() as usize, &x[1]) * t(y.2.unsigned_abs() as usize, &x[2]);
                } }
                s
            };
            let lam = q(6, 1) - q(2, 1) * (&x[0] + &x[1] + &x[2]);
            assert_eq!(eval(&ix, &g, &x), q(77, 1) + lam * d(&m) - d(&n));
            for a in 0..3 { for s in [1i64, -1] {
                let mut y = x.clone();
                y[a] = (&x[a] + q(s, 1)) / q(2, 1);
                assert_eq!(eval(&ix, &halve(&ix, &g, a, s == 1), &x), eval(&ix, &g, &y) * q(1 << D, 1));
            } }
        }
    }
    /// |g - 2^k t| <= err for the fixed-point form along random paths, t the exact coefficients
    #[test]
    fn fixed_point_error() {
        for (d, seed) in [(15usize, 1u64), (20, 2), (20, 3), (26, 4)] {
            let ix = Idx::with(d);
            let ln = Lines::new(&ix);
            let mut r = seed;
            let mut rnd = || { r = r.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); r >> 33 };
            // coefficients of very different size, up to 2^120, which also needs the root to be rounded
            let mut e = Poly(ix.ex.iter().map(|_| { let x = BigInt::from(rnd() as i64 - (1 << 30)); let s = rnd() % 90; x << s }).collect());
            let mut f = Fx::root(&e, &ln);
            for step in 1..=40i64 {
                let (a, s) = ((rnd() % 3) as usize, rnd() % 2 == 1);
                let [m, p] = f.halves(&ix, &ln, a);
                f = if s { p } else { m };
                e = halve(&ix, &e, a, s);
                // t = e / 2^(d step): compare 2^(d step) g with 2^k e
                let sh = d as i64 * step - f.k;
                for (g, t) in f.g.iter().zip(&e.0) {
                    let (l, r, u) = if sh >= 0 { (BigInt::from(*g) << sh, t.clone(), BigInt::from(f.err) << sh) } else { (BigInt::from(*g), t << -sh, BigInt::from(f.err)) };
                    assert!((l - r).abs() <= u, "d {d}, step {step}");
                }
                assert!(f.g.iter().all(|g| g.unsigned_abs() <= 1u128 << ln.bin));
            }
        }
    }
    /// bounds that are exactly 0: the fixed-point form cannot decide them, the exact fallback has to
    #[test]
    fn exact_fallback() {
        let ix = Idx::new();
        for e in [[2, 0, 0], [2, 2, 0], [0, 0, 0]] {
            let mut p = vec![BigInt::zero(); ix.ex.len()];
            for q in [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 2, 1], [2, 1, 0], [1, 0, 2]] { p[ix.i(q.map(|i| e[i]))] = if e == [0; 3] { 0.into() } else { 1000.into() }; }
            let (a, b) = (nonneg_sym(&ix, &Poly(p.clone()), 2, 100_000, 0), nonneg_sym_exact(&ix, &Poly(p), 2, 100_000, 0));
            assert!(a.ok && b.ok && a.exact > 0);
            assert_eq!((a.accepted, a.dropped, a.maxdepth), (b.accepted, b.dropped, b.maxdepth));
        }
    }
    #[test]
    fn touching_minimum() {
        // (X1 + X2 + X3)^2 + c: zero set is a surface; c = 1 is fine, c = -1 must fail (units 1/1000)
        let ix = Idx::new();
        for (c, ok) in [(1i64, true), (-1, false)] {
            let mut p = vec![BigInt::zero(); ix.ex.len()];
            p[ix.i([0, 0, 0])] = c.into();
            for a in 0..3 { for b in 0..3 { let mut e = [0; 3]; e[a] += 1; e[b] += 1; p[ix.i(e)] += 1000; } }
            assert_eq!(nonneg(&ix, &Poly(p.clone()), 2, 200_000).ok, ok);
            assert_eq!(nonneg_sym_both(&ix, &Poly(p), 2, 200_000, 0).ok, ok);
        }
    }
}
