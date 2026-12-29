//! The long-range part of `longcert 1`: checks 2, 4 and 5.
use crate::cert::*;
use crate::geom::*;
use crate::posit::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;

type Pts = BTreeMap<Site, BigInt>;

/// w_V at every point, numerators over 2^flin
pub fn v_points(c: &Cert) -> Pts {
    let l = c.long.as_ref().unwrap();
    let mut m = Pts::new();
    for x in -l.vdeg..=l.vdeg { for y in -l.vdeg..=l.vdeg { for z in -l.vdeg..=l.vdeg {
        let (a, b) = (y.abs().max(z.abs()), y.abs().min(z.abs()));
        if let Some(c) = l.v.get(&[x.abs(), a, b]) { m.insert((x, y, z), c.clone()); }
    } } }
    m
}
/// chi at every point z of Z^2, written as (0, z1, z2), numerators over 2^flin
pub fn x_points(c: &Cert) -> Pts {
    let l = c.long.as_ref().unwrap();
    let mut m = Pts::new();
    let Some(x) = &l.x else { return m };
    for y in -l.vdeg..=l.vdeg { for z in -l.vdeg..=l.vdeg {
        if let Some(c) = x.get(&[y.abs().max(z.abs()), y.abs().min(z.abs())]) { m.insert((0, y, z), c.clone()); }
    } }
    m
}
/// the F part, numerators over 2^(2 ff)
pub fn f_points(c: &Cert) -> Pts {
    let mut m = Pts::new();
    for (kind, f) in &c.long.as_ref().unwrap().f {
        let ns: &[(i32, i32)] = match kind { Kind::Site => &[(0, 1)], Kind::Bond => &[(1, 1)], Kind::Step => &[(0, 1), (1, -1)], Kind::Diag => &[] };
        if *kind == Kind::Diag {
            // y - theta y'
            for (y, a) in f { for (z, b) in f { *m.entry((y.0 - z.1, y.1 - z.0, y.2 - z.2)).or_default() += a * b; } }
        }
        for &(n, sg) in ns { for (y, a) in f { for (z, b) in f {
            *m.entry((y.0 + z.0 - n, y.1 - z.1, y.2 - z.2)).or_default() += a * b * sg;
        } } }
    }
    m
}
/// the unit 48 * 2^(2 ff) * 2^flin in which P1 is integral
pub fn unit(c: &Cert) -> BigInt { BigInt::from(48) << (2 * c.long.as_ref().unwrap().ff + c.flin) }

/// P1 at every point of its support, in units of 1/unit
pub fn p1_points(c: &Cert) -> Pts {
    let g = 2 * c.long.as_ref().unwrap().ff;
    let mut m = Pts::new();
    for (k, p) in &c.pk { for y in orbit(*k) { *m.entry(y).or_default() += (p * 48) << g; } }
    let perms = signed_perms();
    for (pts, sh) in [(v_points(c), g), (f_points(c), c.flin)] {
        for (y, x) in &pts { for h in &perms { *m.entry(h(*y)).or_default() += x << sh; } }
    }
    m.retain(|_, x| !x.is_zero());
    m
}
pub fn big_m(c: &Cert) -> BigRational {
    let d = c.long.as_ref().unwrap().vdeg;
    let chi: BigInt = x_points(c).values().map(|x| x.abs() * 2).sum();
    BigRational::new(v_points(c).iter().map(|(y, x)| x.abs() * (d - y.0.abs())).sum::<BigInt>() + chi, BigInt::one() << c.flin)
}

/// E of the theorem of `longcert 2`: c0 max(0, -Q'(0))
pub fn big_e(c: &Cert) -> BigRational {
    let (p2, q2) = (&c.p * &c.p, &c.q * &c.q);
    let q0 = at_zero(&c.qk);
    if !q0.is_negative() { return BigRational::zero(); }
    BigRational::new((&p2 + &q2) * 2 * -q0, (p2 - q2) << c.flin)
}
/// (C_lin, C_flag, R)
pub fn big_c(c: &Cert, w: &Window) -> (BigRational, BigRational, i32) {
    let l = c.long.as_ref().unwrap();
    let mut pair: BTreeMap<(Site, Site), BigInt> = BTreeMap::new();
    let mut r = 2;
    for (k, f) in &l.f {
        if *k != Kind::Diag { continue; }
        for (y, a) in f {
            r = r.max(y.0.abs()).max(y.1.abs()).max(y.2.abs());
            for (z, b) in f {
                let t = (z.1, z.0, z.2);
                if *y != t { *pair.entry(((*y).min(t), (*y).max(t))).or_default() += a * b; }
            }
        }
    }
    let lin = BigRational::new(pair.values().map(|x| x.abs() * 2).sum(), BigInt::one() << (2 * l.ff));
    // g(b) = r^(-e(+,b)) Z(b) times p^36 2^(2h); inner spins all plus: 6 inner bonds and those to plus shell sites
    let z = crate::margin::z_table(c, w);
    let mut g: Vec<BigInt> = z.into_iter().enumerate().map(|(b, z)| {
        let e = w.bonds.iter().filter(|&&(i, _)| i >= NS || b >> i & 1 == 0).count() as u32;
        z * pow(&c.q, e) * pow(&c.p, 36 - e)
    }).collect();
    let mut h = 1;
    while h < g.len() {
        for ch in g.chunks_mut(2 * h) {
            let (x, y) = ch.split_at_mut(h);
            for (x, y) in x.iter_mut().zip(y) { let s = &*x + &*y; *y = &*x - &*y; *x = s; }
        }
        h *= 2;
    }
    let s: BigInt = g.iter().enumerate().map(|(m, x)| x.abs() * (2 * m.count_ones() + 7)).sum();
    (lin, BigRational::new(s, pow(&c.p, 36) << (2 * c.fb + 18 + 1)), r)
}

pub struct Polys { pub p1: Poly, pub gap: Poly, pub w: Poly }
/// p1 and gap in units of 1/unit; w in units of 1/2^flin as a polynomial in (t, X2, X3)
pub fn polys(c: &Cert, ix: &Idx) -> Result<Polys, String> {
    let pts = p1_points(c);
    if let Some(y) = pts.keys().find(|y| l1(**y) > c.qdeg) { return Err(format!("check 2: P1 is not 0 at {y:?}, beyond qdeg")); }
    let s: BigInt = pts.values().sum();
    if !s.is_positive() { return Err("check 2: P1(0) <= 0".into()); }
    let p1 = expand_points(ix, &pts, false);
    let sc = unit(c) >> c.flin;
    let mut q = expand(ix, &c.qk);
    for x in &mut q.0 { *x *= &sc; }
    Ok(Polys { gap: gap(ix, &(&c.cp * &sc), &q, &p1), p1, w: {
        let w = expand_points(ix, &v_points(c), true);
        if c.long.as_ref().unwrap().x.is_none() { w } else {
            // A = t W + (1 - t^2) chi
            let chi = expand_points(ix, &x_points(c), true);
            let mut a = vec![BigInt::zero(); ix.ex.len()];
            for (n, e) in ix.ex.iter().enumerate() {
                if !w.0[n].is_zero() { a[ix.i([e[0] + 1, e[1], e[2]])] += &w.0[n]; }
                if !chi.0[n].is_zero() { a[n] += &chi.0[n]; a[ix.i([e[0] + 2, e[1], e[2]])] -= &chi.0[n]; }
            }
            Poly(a)
        }
    } })
}
/// W on [0,1] x [-1,1]^2 as a polynomial on the cube, t = (u+1)/2
pub fn w_cube(ix: &Idx, w: &Poly) -> Poly { halve(ix, w, 0, true) }

pub fn positivity(ix: &Idx, p: &Polys, threads: usize, limit: usize) -> [(&'static str, Stat); 3] {
    [
        ("check 4: P1 >= 0", nonneg_sym(ix, &p.p1, threads, limit, 0)),
        ("check 4: gap >= 0", nonneg_sym(ix, &p.gap, threads, limit, 0)),
        ("check 5: W >= 0 (longcert 3: A >= 0)", nonneg_sym(ix, &w_cube(ix, &p.w), threads, limit, 1)),
    ]
}

/// the three functions at one rational point from their definitions
pub fn literal(c: &Cert, x: &[BigRational; 3]) -> [BigRational; 3] {
    let q = |a: i32| BigRational::from(BigInt::from(a));
    let t = |n: i32, x: &BigRational| {
        let (mut a, mut b) = (q(1), x.clone());
        for _ in 0..n.abs() { let c = q(2) * x * &b - &a; a = b; b = c; }
        a
    };
    let f = BigInt::one() << c.flin;
    let co = |y: &Site| t(y.0, &x[0]) * t(y.1, &x[1]) * t(y.2, &x[2]);
    let mut p1 = q(0);
    let mut qq = q(0);
    let mut w = q(0);
    for (y, a) in p1_points(c) { p1 += co(&y) * BigRational::new(a, unit(c)); }
    for (k, a) in &c.qk { for y in orbit(*k) { qq += co(&y) * BigRational::new(a.clone(), f.clone()); } }
    for (y, a) in v_points(c) {
        w += num_traits::pow(x[0].clone(), y.0.unsigned_abs() as usize) * t(y.1, &x[1]) * t(y.2, &x[2]) * BigRational::new(a, f.clone());
    }
    if c.long.as_ref().unwrap().x.is_some() {
        w *= &x[0];
        for (z, a) in x_points(c) { w += (q(1) - &x[0] * &x[0]) * t(z.1, &x[1]) * t(z.2, &x[2]) * BigRational::new(a, f.clone()); }
    }
    let lam = q(6) - q(2) * (&x[0] + &x[1] + &x[2]);
    let gap = BigRational::new(c.cp.clone(), f) + lam * qq - &p1;
    [p1, gap, w]
}
pub fn eval(ix: &Idx, p: &Poly, x: &[BigRational; 3]) -> BigRational {
    let mut s = BigRational::zero();
    for (e, c) in ix.ex.iter().zip(&p.0) {
        if !c.is_zero() { s += (0..3).fold(BigRational::from(c.clone()), |a, i| a * num_traits::pow(x[i].clone(), e[i])); }
    }
    s
}
/// enough room for the gap (degree qdeg + 1), A (vdeg + 1) and (1 - t^2) chi (vdeg + 2)
pub fn index(c: &Cert) -> Idx { Idx::with(D.max(c.qdeg as usize + 1).max(c.long.as_ref().map_or(0, |l| l.vdeg as usize + if l.x.is_some() { 2 } else { 0 }))) }
pub fn f64r(x: &BigRational) -> f64 { x.to_f64().unwrap() }
