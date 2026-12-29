//! Proved two-sided enclosures of the lattice Green values
//!     Gamma(y) = (2 pi)^-3 int cos(k.y)/lambda(k) dk = int_0^oo p_t(y1) p_t(y2) p_t(y3) dt,   p_t(a) = e^(-2t) I_a(2t).
//! Method and proofs: numerics/green.md. With t = e^s the integrand is analytic in |Im s| < pi/2; the trapezoidal rule with
//! step h = log rho has nodes t = rho^k. All numbers are integer intervals over 2^PR with outward rounding.
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

pub const PR: u32 = 384;
/// for controls only: the value at this key is removed (None), made wider by 2^-n on both sides (Some(n)), or given exchanged ends (Some(u32::MAX))
pub static CONTROL: std::sync::OnceLock<([i32; 3], Option<u32>)> = std::sync::OnceLock::new();
#[derive(Clone, Debug)]
pub struct Iv { pub lo: BigInt, pub hi: BigInt }
fn up(a: BigInt, d: &BigInt) -> BigInt { -((-a).div_floor(d)) }
impl Iv {
    pub fn int(n: i64) -> Iv { let x = BigInt::from(n) << PR; Iv { lo: x.clone(), hi: x } }
    pub fn rat(n: &BigInt, d: &BigInt) -> Iv { let x: BigInt = n << PR; Iv { lo: x.div_floor(d), hi: up(x, d) } }
    pub fn q(n: i64, d: i64) -> Iv { Iv::rat(&n.into(), &d.into()) }
    pub fn add(&self, o: &Iv) -> Iv { Iv { lo: &self.lo + &o.lo, hi: &self.hi + &o.hi } }
    pub fn sub(&self, o: &Iv) -> Iv { Iv { lo: &self.lo - &o.hi, hi: &self.hi - &o.lo } }
    pub fn mul(&self, o: &Iv) -> Iv {
        let c = [&self.lo * &o.lo, &self.lo * &o.hi, &self.hi * &o.lo, &self.hi * &o.hi];
        let (a, b) = (c.iter().min().unwrap().clone(), c.iter().max().unwrap().clone());
        Iv { lo: a >> PR, hi: -((-b) >> PR) } // >> rounds down
    }
    /// times n/d, d > 0
    pub fn frac(&self, n: &BigInt, d: &BigInt) -> Iv {
        let (a, b) = if n.is_negative() { (&self.hi * n, &self.lo * n) } else { (&self.lo * n, &self.hi * n) };
        Iv { lo: a.div_floor(d), hi: up(b, d) }
    }
    /// quotient of a non-negative by a positive interval; one rounding, so it stays exact to 2^-PR for large divisors
    pub fn div(&self, o: &Iv) -> Iv {
        assert!(o.lo.is_positive() && !self.lo.is_negative());
        Iv { lo: (&self.lo << PR).div_floor(&o.hi), hi: up(&self.hi << PR, &o.lo) }
    }
    pub fn sqrt(&self) -> Iv {
        assert!(!self.lo.is_negative());
        Iv { lo: (&self.lo << PR).sqrt(), hi: (&self.hi << PR).sqrt() + 1 }
    }
    /// widen by e >= 0 on both sides
    pub fn pm(&self, e: &Iv) -> Iv { Iv { lo: &self.lo - &e.hi, hi: &self.hi + &e.hi } }
    pub fn bounds(&self) -> (BigRational, BigRational) { let d = BigInt::one() << PR; (BigRational::new(self.lo.clone(), d.clone()), BigRational::new(self.hi.clone(), d)) }
}
/// sum_{n>=0} s^n x^(2n+1)/(2n+1) for x = 1/m, m >= 2, s = +-1: arctan (s = -1) or artanh (s = 1)
fn arc(m: i64, s: i64) -> Iv {
    let mut sum = Iv::int(0);
    let mut x = Iv::q(1, m);
    for n in 0..PR as i64 {
        sum = sum.add(&x.frac(&BigInt::from(if n % 2 == 1 { s } else { 1 }), &BigInt::from(2 * n + 1)));
        x = x.frac(&1.into(), &(m * m).into());
    }
    sum.pm(&x.frac(&2.into(), &1.into())) // remainder <= x/(1 - 1/m^2)
}
pub fn pi() -> Iv { arc(5, -1).frac(&16.into(), &1.into()).sub(&arc(239, -1).frac(&4.into(), &1.into())) }
/// 2^-floor(1.44 x) >= e^-x for x >= 0 (log2 e > 1.44)
fn exp_neg(x: &Iv) -> Iv {
    let n: BigInt = (&x.lo * 144 / 100) >> PR;
    let n: u32 = n.try_into().unwrap_or(u32::MAX);
    Iv { lo: BigInt::zero(), hi: if n >= PR { BigInt::one() } else { BigInt::one() << (PR - n) } }
}

/// p_t(a), a = 0..=n, from the power series; t <= 400
fn heat_series(t: &Iv, n: usize) -> Vec<Iv> {
    let t2 = t.mul(t);
    // e^(2t) = sum (2t)^j/j!
    let x = t.add(t);
    let series = |first: Iv, step: &dyn Fn(i64, &Iv) -> Iv, ratio: &dyn Fn(i64) -> BigInt| {
        let (mut sum, mut term, mut j) = (first.clone(), first, 0i64);
        loop {
            j += 1;
            term = step(j, &term);
            sum = sum.add(&term);
            // from here on each term is at most half of the one before: the rest is at most this term
            if ratio(j + 1) >= (BigInt::from(2) << PR) && term.hi <= BigInt::from(4) { return Iv { lo: sum.lo, hi: sum.hi + term.hi }; }
        }
    };
    let e = series(Iv::int(1), &|j, a| a.mul(&x).frac(&1.into(), &j.into()), &|j| (BigInt::from(j) << (2 * PR)) / (&x.hi + 1));
    let mut lead = Iv::int(1); // t^a/a!
    (0..=n as i64).map(|a| {
        if a > 0 { lead = lead.mul(t).frac(&1.into(), &a.into()); }
        series(lead.clone(), &|j, b| b.mul(&t2).frac(&1.into(), &(j * (j + a)).into()), &|j| (BigInt::from(j * (j + a)) << (2 * PR)) / (&t2.hi + 1)).div(&e)
    }).collect()
}

const JT: usize = 24; // terms kept of (1 - v)^(-1/2)
/// coefficients in v = u^2 of cos(2a asin u) * sum_{j<JT} binom(2j,j) 4^-j v^j, numerators over 4^JT
fn tail_polys(n: usize) -> Vec<Vec<BigInt>> {
    let mut c = vec![BigInt::one()];
    for j in 1..JT { let x = &c[j - 1] * BigInt::from(2 * (2 * j - 1)) / BigInt::from(j); c.push(x); } // binom(2j,j)
    let c: Vec<BigInt> = c.iter().enumerate().map(|(j, x)| x << (2 * (JT - j))).collect();
    // C_a(v) = cos(2a phi), v = sin^2 phi: C_0 = 1, C_1 = 1 - 2v, C_(a+1) = 2(1 - 2v) C_a - C_(a-1)
    let mut cs: Vec<Vec<BigInt>> = vec![vec![1.into()], vec![1.into(), (-2).into()]];
    for a in 1..n {
        let mut x = vec![BigInt::zero(); a + 2];
        for (i, y) in cs[a].iter().enumerate() { x[i] += y * 2; x[i + 1] -= y * 4; }
        for (i, y) in cs[a - 1].iter().enumerate() { x[i] -= y; }
        cs.push(x);
    }
    (0..=n).map(|a| { let mut x = vec![BigInt::zero(); cs[a].len() + JT - 1]; for (i, y) in cs[a].iter().enumerate() { for (j, z) in c.iter().enumerate() { x[i + j] += y * z; } } x }).collect()
}
/// p_t(a) for t >= 100 from the Gaussian moments, with the remainder of green.md
fn heat_tail(t: &Iv, polys: &[Vec<BigInt>], pi: &Iv) -> Vec<Iv> {
    let mx = polys.iter().map(|p| p.len()).max().unwrap().max(JT + 1);
    let one = Iv::int(1);
    let amp = one.div(&pi.mul(t).sqrt()).frac(&1.into(), &2.into()); // 1/(2 sqrt(pi t))
    let it = one.div(t);
    // m-th moments (2m-1)!!/(8t)^m and (2m-1)!!/(4t)^m
    let (mut mo, mut mw) = (vec![one.clone()], vec![one.clone()]);
    for m in 1..mx as i64 { let k = BigInt::from(2 * m - 1); mo.push(mo[m as usize - 1].mul(&it).frac(&k, &8.into())); mw.push(mw[m as usize - 1].mul(&it).frac(&k, &4.into())); }
    let den = BigInt::one() << (2 * JT);
    let (e1, e2) = (exp_neg(t), exp_neg(&t.frac(&1.into(), &2.into()))); // e^(-4t/4), e^(-2t/4)
    let rem = mo[JT].frac(&4.into(), &3.into());
    polys.iter().map(|p| {
        let (mut s, mut w) = (Iv::int(0), Iv::int(0));
        for (m, c) in p.iter().enumerate() { s = s.add(&mo[m].frac(c, &den)); w = w.add(&mw[m].frac(&c.abs(), &den)); }
        // (1/pi) sqrt(pi/(2t)) = sqrt 2 * amp <= 2 amp
        s.add(&Iv::int(0)).pm(&rem).mul(&amp).pm(&e1).pm(&w.mul(&amp).mul(&e2).frac(&2.into(), &1.into()))
    }).collect()
}

#[derive(Clone)]
pub struct Rule { pub num: i64, pub den: i64, pub switch: i64, pub damage: Option<(i64, i64, i64)>, pub last: Option<i64> }
impl Default for Rule { fn default() -> Rule { Rule { num: 6, den: 5, switch: 200, damage: None, last: None } } }
/// enclosures for all keys a >= b >= c >= 0 with a+b+c <= n. `damage` = (k, a, b): the weight of node k is multiplied by a/b; `last`: stop at this node
/// without accounting for the rest (both for negative controls only)
pub fn green(n: usize, r: &Rule) -> BTreeMap<[i32; 3], Iv> {
    let pi = pi();
    let (num, den) = (BigInt::from(r.num), BigInt::from(r.den));
    assert!(den.is_positive() && num > den);
    // h = log(num/den) = 2 artanh((num-den)/(num+den)); only for ratios with numerator 1
    assert!((r.num + r.den) % (r.num - r.den) == 0);
    let h = arc((r.num + r.den) / (r.num - r.den), 1).frac(&2.into(), &1.into());
    let keys: Vec<[i32; 3]> = (0..=n as i32).flat_map(|a| (0..=a).flat_map(move |b| (0..=b).map(move |c| [a, b, c]))).filter(|k| k.iter().sum::<i32>() <= n as i32).collect();
    let mut sum: Vec<Iv> = keys.iter().map(|_| Iv::int(0)).collect();
    let polys = tail_polys(n.max(1));
    let small = BigRational::new(1.into(), BigInt::from(10).pow(24));
    let large = BigRational::from(BigInt::from(10).pow(44));
    let rho = BigRational::new(num, den);
    let (mut k0, mut t0) = (0i64, BigRational::one());
    while t0 > small { t0 /= &rho; k0 -= 1; }
    let (first, tmin) = (k0, t0.clone());
    let (mut k, mut t) = (first, t0);
    let sw = BigRational::from(BigInt::from(r.switch));
    let tmax = loop {
        let ti = Iv::rat(t.numer(), t.denom());
        let p = if t <= sw { heat_series(&ti, n) } else { heat_tail(&ti, &polys, &pi) };
        let mut w = ti;
        if let Some((d, a, b)) = r.damage { if d == k { w = w.frac(&a.into(), &b.into()); } }
        let p: Vec<Vec<Iv>> = { let mut v = vec![p.clone()]; v[0] = p.iter().map(|x| x.mul(&w)).collect(); v.push(p); v };
        for (key, s) in keys.iter().zip(sum.iter_mut()) {
            *s = s.add(&p[0][key[0] as usize].mul(&p[1][key[1] as usize]).mul(&p[1][key[2] as usize]));
        }
        if t > large || r.last == Some(k) { break t; }
        t *= &rho;
        k += 1;
    };
    // nodes left out. Below: sum h t_k <= h tmin/(rho - 1). Above: p <= 1/(2 sqrt t), so sum h t_k^(-1/2)/8, ratio rho^(-1/2)
    let z = |x: &BigRational| Iv::rat(x.numer(), x.denom());
    let below = h.mul(&z(&(&tmin / (&rho - BigRational::one()))));
    let q = Iv::int(1).div(&z(&rho).sqrt());
    let above = if r.last.is_some() { Iv::int(0) } else { h.mul(&Iv::int(1).div(&z(&tmax).sqrt())).mul(&q).div(&Iv::int(1).sub(&q)).frac(&1.into(), &8.into()) };
    // trapezoidal error: 2 M/(e^(2 pi d/h) - 1), cos d = 1/10, M = 10 * int p_t(0)^3 dt <= 10
    // d = pi/2 - arcsin(1/10) >= pi/2 - 0.1002
    let d = pi.frac(&1.into(), &2.into()).sub(&Iv::q(1002, 10000));
    let e = exp_neg(&pi.mul(&d).div(&h).frac(&2.into(), &1.into()));
    let trap = e.frac(&21.into(), &1.into()); // 20 e/(1 - e) <= 21 e as e < 1/21
    assert!(&e.hi * 21 < (BigInt::one() << PR));
    keys.into_iter().zip(sum).filter(|(k, _)| !matches!(CONTROL.get(), Some((c, None)) if c == k)).map(|(k, s)| {
        let s = s.mul(&h).add(&Iv { lo: BigInt::zero(), hi: &below.hi + &above.hi });
        let v = Iv { lo: s.lo - &trap.hi, hi: s.hi + &trap.hi };
        match CONTROL.get() { Some((c, Some(n))) if *c == k => (k, if *n == u32::MAX { Iv { lo: v.hi, hi: v.lo } } else { let e = BigInt::one() << (PR - n); Iv { lo: v.lo - &e, hi: v.hi + e } }), _ => (k, v) }
    }).collect()
}
/// Watson's integral in closed form (Watson 1939): Gamma(0) = (2/pi^2)(18 + 12 sqrt2 - 10 sqrt3 - 7 sqrt6) K(k)^2, k = (2 - sqrt3)(sqrt3 - sqrt2)
pub fn watson() -> Iv {
    let s = |n: i64| Iv::int(n).sqrt();
    let m = |n: i64, x: &Iv| x.frac(&n.into(), &1.into());
    let k = Iv::int(2).sub(&s(3)).mul(&s(3).sub(&s(2)));
    let (mut a, mut b) = (Iv::int(1), Iv::int(1).sub(&k.mul(&k)).sqrt());
    for _ in 0..12 { let c = a.add(&b).frac(&1.into(), &2.into()); b = a.mul(&b).sqrt(); a = c; }
    let agm = Iv { lo: a.lo.min(b.lo), hi: a.hi.max(b.hi) }; // the limit lies between b_n and a_n
    // K = pi/(2 agm), so (2/pi^2) K^2 = 1/(2 agm^2)
    Iv::int(18).add(&m(12, &s(2))).sub(&m(10, &s(3))).sub(&m(7, &s(6))).div(&agm.mul(&agm)).frac(&1.into(), &2.into())
}
