//! Proved enclosures of the lattice Green function Gamma(y) = mean over the zone of cos(k.y)/lambda, lambda = 6 - 2 cos k1 - 2 cos k2 - 2 cos k3.
//!
//! 1. Local relations (exact): 6 Gamma(y) - sum_{|e|=1} Gamma(y+e) = [y = 0], and for i != j  y_i (Gamma(y+e_j) - Gamma(y-e_j)) = y_j (Gamma(y+e_i) - Gamma(y-e_i)).
//!    The second one is sin k_j d_i(1/lambda) = sin k_i d_j(1/lambda) in Fourier space (both sides are integrable).  With the cubic symmetry they give, shell by shell in |y|_1,
//!    D(y) = Gamma(y) - Gamma(0) = a + b u + c v with rational a, b, c and u = D(1,1,0), v = D(1,1,1).
//! 2. 0 <= Gamma(y) <= Gamma(0) <= 1/2, so -1/2 <= D(y) <= 0 at far points y: b and c grow exponentially there, and two far points enclose u and v very sharply.
//!    (Gamma(0) <= (pi^2/4) mean 1/|k|^2 <= (pi^2/4) R/(2 pi^2) = R/8, R = (6 pi^2)^(1/3) < 4: the ball with the volume of the zone.)
//! 3. Gamma(0) = int_0^oo (e^-2t I_0(2t))^3 dt.  On [0, T] by the power series (positive terms), on [T, oo) by
//!    e^-x I_0(x) = (1/pi) int_0^2 e^(-xv) (2v)^(-1/2) (1 - v/2)^(-1/2) dv  and  sum_{n<N} c_n (v/2)^n <= (1 - v/2)^(-1/2), c_n = C(2n,n)/4^n.
//! All enclosures are rounded outwards to multiples of 2^-PR.
use flagcert::{key_of, P3, Q};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, HashMap};

const PR: usize = 320;
#[derive(Clone, Debug)]
pub struct Iv { pub lo: Q, pub hi: Q }
fn qi(a: i64, b: i64) -> Q { Q::new(a.into(), b.into()) }
fn dn(x: &Q) -> Q { Q::new((x.numer() << PR).div_floor(x.denom()), BigInt::one() << PR) }
fn up(x: &Q) -> Q { -dn(&-x) }
impl Iv {
    fn r(lo: Q, hi: Q) -> Iv { assert!(lo <= hi); Iv { lo: dn(&lo), hi: up(&hi) } }
    fn pt(x: Q) -> Iv { Iv::r(x.clone(), x) }
    fn add(&self, o: &Iv) -> Iv { Iv::r(&self.lo + &o.lo, &self.hi + &o.hi) }
    fn neg(&self) -> Iv { Iv { lo: -&self.hi, hi: -&self.lo } }
    fn mul(&self, o: &Iv) -> Iv { let v = [&self.lo * &o.lo, &self.lo * &o.hi, &self.hi * &o.lo, &self.hi * &o.hi]; Iv::r(v.iter().min().unwrap().clone(), v.iter().max().unwrap().clone()) }
    fn inv(&self) -> Iv { assert!(self.lo.is_positive()); Iv::r(self.hi.recip(), self.lo.recip()) }
    fn sqrt(&self) -> Iv { let f = |x: &Q| (x.numer() << (2 * PR)).div_floor(x.denom()).sqrt(); let d = BigInt::one() << PR; Iv { lo: Q::new(f(&self.lo), d.clone()), hi: Q::new(f(&self.hi) + 1, d) } }
    pub fn width(&self) -> Q { &self.hi - &self.lo }
}
/// arctan(1/n) by the alternating series
fn atan_inv(n: i64) -> Iv { let tiny = Q::new(BigInt::one(), BigInt::one() << (PR - 20)); let (mut s, mut p, mut k) = (Q::zero(), qi(1, n), 0i64); loop { let t = &p / Q::from_integer((2 * k + 1).into()); if k % 2 == 0 { s += &t; } else { s -= &t; } p = dn(&(&p / Q::from_integer((n * n).into()))); k += 1; if t < tiny { let e = &tiny * Q::from_integer((k + 2).into()); return Iv::r(&s - &e, &s + &e); } } }
pub fn pi() -> Iv { Iv::pt(qi(16, 1)).mul(&atan_inv(5)).add(&Iv::pt(qi(4, 1)).mul(&atan_inv(239)).neg()) }
/// e^(-n), n >= 0, from e = sum 1/k!
fn exp_neg(n: u32) -> Iv { let (mut s, mut t, mut k) = (Q::zero(), Q::one(), 0i64); while t > Q::new(BigInt::one(), BigInt::one() << (PR + 8)) { s += &t; k += 1; t = &t / Q::from_integer(k.into()); } let e = Iv::r(s.clone(), s + t * qi(2, 1)); let mut p = Iv::pt(Q::one()); for _ in 0..n { p = p.mul(&e); } p.inv() }
/// Gamma(0); tt = T (integer), nn = number of terms of the expansion at infinity
pub fn gamma0(tt: u32, nn: usize) -> Iv {
    let mmax = 14 * tt as usize; let int = |a: usize| Q::from_integer(a.into()); let mut f = vec![BigInt::one()]; for i in 1..=2 * mmax { let x = &f[i - 1] * i; f.push(x); }
    // [0, T]: I_0(2t)^3 = sum_n w_n t^2n/(2n)!, w_n = C(2n,n) sum_i C(n,i)^2 C(2i,i) closed walks of 2n steps, and
    // int_0^T t^m e^-6t dt = m!/6^(m+1) P(m), P(m) = e^-6T sum_{j>m} (6T)^j/j!;  hence the sum of w_n/6^(2n+1) P(2n), all terms positive
    let bin = |n: usize, k: usize| &f[n] / (&f[k] * &f[n - k]); let ex = exp_neg(6 * tt); let x = int(6 * tt as usize); let mut pj = vec![Iv::pt(Q::one())]; for j in 1..=2 * mmax { let y = pj[j - 1].mul(&Iv::pt(&x / int(j))); pj.push(y); }
    let mut cum = Iv::pt(Q::zero()); let mut sum = cum.clone(); let one = Iv::pt(Q::one());
    for j in 0..=2 * mmax { cum = cum.add(&pj[j]); if j % 2 == 0 { let n = j / 2; let p = one.add(&ex.mul(&cum).neg()); let p = Iv::r(p.lo.max(Q::zero()), p.hi); let w: BigInt = bin(2 * n, n) * (0..=n).map(|i| { let b = bin(n, i); &b * &b * bin(2 * i, i) }).sum::<BigInt>(); sum = sum.add(&Iv::pt(Q::new(w, BigInt::from(6).pow(j as u32 + 1))).mul(&p)); } }
    // omitted n > mmax: w_n <= 6^2n, and P(2n) is below the first omitted term of the exponential series times a geometric factor (ratio <= 1/4): together below `last`/3
    let m = 2 * mmax + 1; assert!(&x * int(4) < int(m)); let last = ex.mul(&pj[2 * mmax]).hi * &x / int(m); sum = sum.add(&Iv::r(Q::zero(), last * qi(1, 3)));
    // [T, oo), x = 2t >= 2T: with a_n = c_n (2n)!/(n! 8^n) and S_N(x) = (2 pi x)^(-1/2) sum_{n<N} a_n x^-n (the integrals over v in (0, oo)):
    //   upper: (1-u)^(-1/2) - sum_{n<N} c_n u^n <= 2 c_N u^N on u = v/2 <= 1/2, and the range v in [1,2] of the full integral is at most e^-x;
    //   lower: the part v > 2 of the n-th integral is at most e^-2x/(2x - n) <= e^-x.   So S_N - N e^-x <= e^-x I_0(x) <= S_N + 2 a_N x^-N (2 pi x)^(-1/2) + e^-x.
    // All three are at most 1, so the cubes differ by at most 3 times as much; int_T^oo e^-2t dt = e^-2T/2.
    assert!(4 * tt as usize > nn + 1); let a = |n: usize| Q::new(bin(2 * n, n) * &f[2 * n], &f[n] << (5 * n)); let x0 = int(2 * tt as usize); let y = pi().mul(&Iv::pt(int(2))); let c = Iv::pt(x0.clone()).sqrt().mul(&y).mul(&y.sqrt()).inv();
    // int_T^oo (2t)^(-3/2-m) dt = (2T)^(-1/2-m)/(2m+1)
    let tail = |a: &[Q]| -> Iv { let mut s = Q::zero(); for (i, p) in a.iter().enumerate() { for (j, q) in a.iter().enumerate() { let pq = p * q; for (l, r) in a.iter().enumerate() { let m = i + j + l; s += &pq * r / x0.pow(m as i32) / int(2 * m + 1); } } } Iv::pt(s).mul(&c) };
    let mut av: Vec<Q> = (0..nn).map(a).collect(); let lo = tail(&av); av.push(a(nn) * int(2)); let hi = tail(&av); let cut = int(3 * nn) * exp_neg(2 * tt).hi; sum.add(&Iv::r(lo.lo - &cut, hi.hi + &cut))
}
/// Watson's closed form of Gamma(0), used only as a cross-check: (18 + 12 sqrt2 - 10 sqrt3 - 7 sqrt6) / (2 AGM(1, k')^2), k = (2 - sqrt3)(sqrt3 - sqrt2)
pub fn watson() -> Iv {
    let n = |a: i64| Iv::pt(qi(a, 1)); let (s2, s3, s6) = (n(2).sqrt(), n(3).sqrt(), n(6).sqrt()); let k = n(2).add(&s3.neg()).mul(&s3.add(&s2.neg())); let (mut a, mut b) = (n(1), n(1).add(&k.mul(&k).neg()).sqrt());
    for _ in 0..12 { let c = a.add(&b).mul(&Iv::pt(qi(1, 2))); b = a.mul(&b).sqrt(); a = c; } let g = Iv::r(b.lo.clone().min(a.lo.clone()), a.hi.clone().max(b.hi.clone()));
    n(18).add(&n(12).mul(&s2)).add(&n(10).mul(&s3).neg()).add(&n(7).mul(&s6).neg()).mul(&g.mul(&g).inv()).mul(&Iv::pt(qi(1, 2)))
}
type L3 = [Q; 3]; // a + b u + c v
fn shell(s: i32) -> Vec<P3> { let mut v = vec![]; for a in (0..=s).rev() { for b in (0..=a.min(s - a)).rev() { let c = s - a - b; if c <= b { v.push([a, b, c]); } } } v }
fn shift(y: P3, i: usize, d: i32) -> P3 { let mut z = y; z[i] += d; z }
fn relations(s: i32) -> Vec<(Vec<(P3, Q)>, Q)> { let mut r = vec![]; let q = |a: i32| Q::from_integer(a.into()); for y in shell(s) {
    let mut t = vec![(y, q(6))]; for i in 0..3 { for d in [1, -1] { t.push((shift(y, i, d), q(-1))); } } r.push((t, q((y == [0; 3]) as i32)));
    for (i, j) in [(0, 1), (0, 2), (1, 2)] { r.push((vec![(shift(y, j, 1), q(y[i])), (shift(y, j, -1), q(-y[i])), (shift(y, i, 1), q(-y[j])), (shift(y, i, -1), q(y[j]))], Q::zero())); } } r }
/// D(y) as combinations of 1, u, v for |y|_1 <= n; panics if a relation is violated
fn differences(n: i32) -> HashMap<P3, L3> {
    let z = Q::zero; let one = Q::one; let mut g: HashMap<P3, L3> = HashMap::new(); g.insert([0; 3], [z(), z(), z()]); g.insert([1, 0, 0], [qi(-1, 6), z(), z()]); g.insert([1, 1, 0], [z(), one(), z()]); g.insert([1, 1, 1], [z(), z(), one()]);
    for s in 2..=n { let un: Vec<P3> = shell(s).into_iter().filter(|k| !g.contains_key(k)).collect(); let ix: HashMap<P3, usize> = un.iter().enumerate().map(|(i, k)| (*k, i)).collect(); let mut piv: BTreeMap<usize, (Vec<Q>, L3)> = BTreeMap::new();
        for (t, c) in relations(s - 1) { let mut r = vec![z(); un.len()]; let mut v = [c, z(), z()]; for (y, a) in t { let k = key_of(y); match ix.get(&k) { Some(&i) => r[i] += a, None => { let w = &g[&k]; for j in 0..3 { v[j] -= &a * &w[j]; } } } }
            for (&c, (pr, pv)) in &piv { if !r[c].is_zero() { let a = r[c].clone(); for i in 0..r.len() { r[i] -= &a * &pr[i]; } for j in 0..3 { v[j] -= &a * &pv[j]; } } }
            let Some(c) = r.iter().position(|x| !x.is_zero()) else { assert!(v.iter().all(|x| x.is_zero()), "relations inconsistent"); continue; };
            let a = r[c].clone(); for x in r.iter_mut().chain(v.iter_mut()) { *x = &*x / &a; }
            for (pr, pv) in piv.values_mut() { if !pr[c].is_zero() { let b = pr[c].clone(); for i in 0..r.len() { pr[i] -= &b * &r[i]; } for j in 0..3 { pv[j] -= &b * &v[j]; } } }
            piv.insert(c, (r, v)); }
        assert_eq!(piv.len(), un.len(), "rank"); for (c, (_, v)) in piv { g.insert(un[c], v); } }
    g
}
pub struct Green { pub g0: Iv, d: HashMap<P3, L3>, u: Iv, v: Iv }
impl Green {
    pub fn new(far: i32) -> Green {
        let d = differences(far); let ks: Vec<&L3> = shell(far).iter().map(|k| &d[k]).collect(); let mut best: Option<(Q, Iv, Iv)> = None; let q4 = qi(1, 4);
        // two far points: -1/2 <= a + b u + c v <= 0
        let step = (ks.len() / 12).max(1); let ks: Vec<&L3> = ks.into_iter().step_by(step).collect();
        for i in 0..ks.len() { for j in 0..i { let (s, t) = (ks[i], ks[j]); let det = &s[1] * &t[2] - &s[2] * &t[1]; if det.is_zero() { continue; } let (x, y) = (-&q4 - &s[0], -&q4 - &t[0]);
            let (u, v) = ((&x * &t[2] - &y * &s[2]) / &det, (&s[1] * &y - &t[1] * &x) / &det); let (du, dv) = ((t[2].abs() + s[2].abs()) / det.abs() * &q4, (s[1].abs() + t[1].abs()) / det.abs() * &q4); let w = du.clone().max(dv.clone());
            if best.as_ref().map_or(true, |b| w < b.0) { best = Some((w, Iv::r(&u - &du, &u + &du), Iv::r(&v - &dv, &v + &dv))); } } }
        let (_, u, v) = best.unwrap(); let g0 = gamma0(24, 16); let w = watson(); assert!(w.lo <= g0.hi && g0.lo <= w.hi, "Gamma(0) disagrees with Watson's closed form"); Green { g0, d, u, v }
    }
    pub fn at(&self, y: P3) -> Iv { let k = self.d.get(&key_of(y)).expect("Gamma(y) outside the range of the enclosures"); self.g0.add(&Iv::pt(k[0].clone())).add(&Iv::pt(k[1].clone()).mul(&self.u)).add(&Iv::pt(k[2].clone()).mul(&self.v)) }
}
