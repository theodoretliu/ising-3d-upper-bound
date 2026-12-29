//! The `H` lines of `longcert 6` (joint.md section 4) the `R` lines of `longcert 7` (longcert7.md) and the `E` lines of `longcert 8` (exponent-referee.md section 4), written from the specifications only: expansion, classes under all isometries, sorting, copies in the window.
//! All weights h are exact: integers over the common denominator den * 2^bits, den = the common denominator of c1, c3, c5 and of the powers of 2a that occur (1 without `R` and `E` lines).
//! With `dyad` = e (way (c) of longcert7.md section 3): c_k and (2a)^k rounded down to multiples of 2^-e, den = 1, and delta + delta_E is added to the charge.
use crate::gen::{neighbours, side, theta, Cert4, Win};
use crate::geom::{key, orbit, signed_perms, sub, Site};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet, HashMap};
pub type Set = Vec<Site>;
pub struct HRow { pub plane: String, pub f: Vec<(Set, BigInt)> }
/// a spin-flip line: site x, set B, integer l
pub struct RRow { pub x: Site, pub b: Set, pub l: BigInt }
/// check 16 (the parser refuses a repeated site, and coordinates above 1000)
pub fn check16(rows: &[RRow]) -> Result<(), String> {
    for (i, r) in rows.iter().enumerate() {
        let e = |m: &str| Err(format!("check 16: R line {}: {m}", i + 1));
        if r.b.iter().collect::<BTreeSet<_>>().len() != r.b.len() { return e("a site twice in B"); }
        if r.b.contains(&r.x) { return e("x lies in B"); }
        if r.b.len() % 2 == 0 { return e("|B| is even"); }
        if r.l.is_zero() { return e("l = 0"); }
    }
    Ok(())
}
/// c1, c3, c5 from r = p/q, exact: tanh(K S) = c1 e1 + c3 e3 + c5 e5 on six signs with sum S
pub fn flip(r: &BigRational) -> [BigRational; 3] {
    let n = |x: i64| BigRational::from(BigInt::from(x));
    let t = |j: usize| { let y = num_traits::pow(r.clone(), j); (&y - n(1)) / (&y + n(1)) };
    let (t2, t4, t6) = (t(2), t(4), t(6));
    [(&t6 + n(4) * &t4 + n(5) * &t2) / n(32), (&t6 - n(3) * &t2) / n(32), (&t6 - n(4) * &t4 + n(5) * &t2) / n(32)]
}
/// all sets of the expansion (F) of the `R` lines with their collected weights, numerators over den * 2^g'; `c` = den * (c1, c3, c5)
pub fn expand_r(rows: &[RRow], c: &[BigInt; 3], den: &BigInt, bad: Bad) -> HashMap<Set, BigInt> {
    let mut out: HashMap<Set, BigInt> = HashMap::new();
    for r in rows {
        let mut n = neighbours(r.x);
        if bad == Bad::FlipFar { n[0].0 += 1; }
        *out.entry(delta(&r.b, &[r.x])).or_default() += &r.l * den;
        let mut terms = 0;
        for m in 0..64u32 { let k = m.count_ones() as usize; if k % 2 == 0 { continue; }
            terms += 1;
            if bad == Bad::FlipDrop && m == 0b010101 { continue; }
            let t: Set = (0..6).filter(|i| m >> i & 1 == 1).map(|i| n[i]).collect();
            let e = if bad == Bad::FlipUnion { let mut v: Set = r.b.iter().chain(&t).copied().collect(); v.sort(); v.dedup(); if v.len() % 2 == 1 { continue; } v } else { delta(&r.b, &t) };
            let x = &r.l * &c[k / 2];
            *out.entry(e).or_insert_with(BigInt::zero) -= if bad == Bad::FlipSign && k == 3 || bad == Bad::FlipPlus { -x } else { x };
        }
        assert_eq!(terms, 32);
    }
    out
}
/// checks 13 (what the parser does not see) and 14
pub fn check(rows: &[HRow]) -> Result<(), String> {
    for (i, r) in rows.iter().enumerate() {
        let e = |m: &str| Err(format!("H line {}: {m}", i + 1));
        if r.f.is_empty() { return e("check 13: no entry"); }
        if r.f.iter().map(|x| &x.0).collect::<BTreeSet<_>>().len() != r.f.len() { return e("check 13: a set occurs twice"); }
        if r.f.iter().any(|x| x.0.iter().any(|s| side(&r.plane, *s) < 0)) { return e("check 14: condition 1, a site with s_N < 0"); }
        if r.f.iter().any(|x| x.0.len() % 2 != r.f[0].0.len() % 2) { return e("check 14: condition 2, sets of different parity"); }
    }
    Ok(())
}
/// a line for exponent -1: f = 2^(-g'') sum c sigma_A
pub struct ERow { pub f: Vec<(Set, BigInt)> }
/// check 17 (the parser refuses `-`, and coordinates above 1000)
pub fn check17(rows: &[ERow]) -> Result<(), String> {
    for (i, r) in rows.iter().enumerate() {
        let e = |m: &str| Err(format!("check 17: E line {}: {m}", i + 1));
        if r.f.is_empty() { return e("no entry"); }
        if r.f.iter().any(|x| x.0.is_empty()) { return e("empty set"); }
        if r.f.iter().any(|x| x.0.iter().collect::<BTreeSet<_>>().len() != x.0.len()) { return e("a site twice in a set"); }
        if r.f.iter().map(|x| x.0.iter().collect::<BTreeSet<_>>()).collect::<BTreeSet<_>>().len() != r.f.len() { return e("a set occurs twice"); }
        if r.f.iter().any(|x| x.0.iter().any(|s| s.0 < 0)) { return e("a site with x1 < 0"); }
        if r.f.iter().any(|x| x.0.len() % 2 != r.f[0].0.len() % 2) { return e("sets of different parity"); }
    }
    Ok(())
}
/// 2a = 2 coth 2K = 2 (r^2 + 1)/(r^2 - 1)
pub fn two_a(r: &BigRational, bad: Bad) -> BigRational {
    let one = BigRational::one(); let r2 = r * r; let a = (&r2 + &one) / (&r2 - &one);
    match bad { Bad::ExpCothK => (r + &one) / (r - &one) * BigInt::from(2), Bad::ExpCoth2K => a, _ => a * BigInt::from(2) }
}
/// the sets of all `E` lines, and over all ordered pairs of them that stand together in some line (`on`) the sums over the lines of c_A c_B and of |c_A c_B|
pub struct EGram<'a> { pub sets: Vec<&'a Set>, pub g: Vec<BigInt>, pub abs: Vec<BigInt>, pub on: Vec<bool> }
pub fn gram_e(rows: &[ERow]) -> EGram<'_> {
    let sets: Vec<&Set> = rows.iter().flat_map(|r| r.f.iter().map(|x| &x.0)).collect::<BTreeSet<_>>().into_iter().collect();
    let ix: HashMap<&Set, usize> = sets.iter().enumerate().map(|(i, s)| (*s, i)).collect(); let n = sets.len();
    let (mut g, mut abs) = (vec![BigInt::zero(); n * n], vec![BigInt::zero(); n * n]);
    let mut on = vec![false; n * n];
    for r in rows { let v: Vec<usize> = r.f.iter().map(|x| ix[&x.0]).collect(); for i in &v { for j in &v { on[i * n + j] = true; } } }
    // 128-bit sums if the products of one entry over all lines cannot reach 2^126
    let top = rows.iter().flat_map(|r| r.f.iter().map(|x| x.1.bits())).max().unwrap_or(0);
    if 2 * top + (rows.len() as u64 + 1).ilog2() as u64 + 1 < 126 {
        let (mut p, mut q) = (vec![0i128; n * n], vec![0i128; n * n]);
        for r in rows { let v: Vec<(usize, i128)> = r.f.iter().map(|x| (ix[&x.0], x.1.to_i128().unwrap())).collect(); for (i, a) in &v { for (j, b) in &v { let x = a * b; p[i * n + j] += x; q[i * n + j] += x.abs(); } } }
        for k in 0..n * n { g[k] = p[k].into(); abs[k] = q[k].into(); }
    } else {
        for r in rows { let v: Vec<(usize, &BigInt)> = r.f.iter().map(|x| (ix[&x.0], &x.1)).collect(); for (i, a) in &v { for (j, b) in &v { let x = *a * *b; abs[i * n + j] += x.abs(); g[i * n + j] += x; } } }
    }
    EGram { sets, g, abs, on }
}
fn up(x: Site) -> Site { (1 - x.0, x.1, x.2) }
/// S = the common sites with x1 = 0
fn common(a: &Set, b: &Set, bad: Bad) -> Set { a.iter().filter(|x| (x.0 == 0 || bad == Bad::ExpAll) && b.contains(x)).copied().collect() }
pub fn kmax(g: &EGram, bad: Bad) -> usize { g.sets.iter().map(|a| common(a, a, bad).len()).max().unwrap_or(0) }
/// 4.2: all sets with their collected weights, numerators over un * 2^(2g''); `u[k]` = un * (2a)^k or un * u_k
pub fn expand_e(gr: &EGram, u: &[BigInt], un: &BigInt, bad: Bad) -> HashMap<Set, BigInt> {
    let mut out: HashMap<Set, BigInt> = HashMap::new(); let n = gr.sets.len();
    let img = |f: &dyn Fn(Site) -> Site, s: &Set| { let mut v: Set = s.iter().map(|x| f(*x)).collect(); v.sort(); v };
    let th = |x: Site| theta("x", x);
    let first: &dyn Fn(Site) -> Site = if bad == Bad::ExpTheta { &th } else { &up };
    let (hi, lo): (Vec<Set>, Vec<Set>) = gr.sets.iter().map(|s| (img(first, s), img(&th, s))).unzip();
    for i in 0..n { for j in 0..n {
        if !gr.on[i * n + j] { continue; }
        let c = &gr.g[i * n + j]; let s = common(gr.sets[i], gr.sets[j], bad); let e0 = delta(gr.sets[i], &hi[j]);
        for m in 0..1usize << s.len() {
            let k = m.count_ones() as usize; let sub: Set = (0..s.len()).filter(|i| m >> i & 1 == 1).map(|i| s[i]).collect();
            let e = delta(&delta(&e0, &sub), &img(first, &sub));
            let x = c * &u[k]; *out.entry(e).or_default() += if (s.len() - k) % 2 == 1 && bad != Bad::ExpPlus { -x } else { x };
        }
        if bad != Bad::ExpFirst { *out.entry(delta(gr.sets[i], &lo[j])).or_default() -= c * un; }
    } }
    out
}
/// 4.4: delta_E * 2^(2g''), exact; `full[k]` = (2a)^k, `u[k]` its rounded value
pub fn delta_e(gr: &EGram, full: &[BigRational], u: &[BigRational]) -> BigRational {
    let n = gr.sets.len(); let mut by: Vec<BigInt> = vec![BigInt::zero(); full.len()];
    for i in 0..n { for j in 0..n { by[common(gr.sets[i], gr.sets[j], Bad::No).len()] += &gr.abs[i * n + j]; } }
    let mut t = BigRational::zero();
    for (s, w) in by.iter().enumerate() { let mut b = BigInt::one(); for k in 1..=s { b = b * (s + 1 - k) / k; t += (&full[k] - &u[k]).abs() * (w * &b); } }
    t
}
/// symmetric difference of two sorted sets, sorted
fn delta(a: &[Site], b: &[Site]) -> Set { let mut v: Set = a.iter().filter(|x| !b.contains(x)).chain(b.iter().filter(|x| !a.contains(x))).copied().collect(); v.sort(); v }
/// all E = A delta theta(B) with their collected weights, numerators over 2^(2g). The lines of one plane are first added up as a Gram matrix over the pairs of sets
pub fn expand(rows: &[HRow], no_theta: bool) -> HashMap<Set, BigInt> {
    let mut out: HashMap<Set, BigInt> = HashMap::new();
    for n in rows.iter().map(|r| r.plane.as_str()).collect::<BTreeSet<_>>() {
        let mine: Vec<&HRow> = rows.iter().filter(|r| r.plane == n).collect();
        let sets: Vec<&Set> = mine.iter().flat_map(|r| r.f.iter().map(|x| &x.0)).collect::<BTreeSet<_>>().into_iter().collect();
        let ix: HashMap<&Set, usize> = sets.iter().enumerate().map(|(i, s)| (*s, i)).collect();
        let mut gram: Vec<BTreeMap<usize, BigInt>> = vec![BTreeMap::new(); sets.len()];
        for r in &mine { let v: Vec<(usize, &BigInt)> = r.f.iter().map(|x| (ix[&x.0], &x.1)).collect(); for (i, a) in &v { for (j, b) in &v { *gram[*i].entry(*j).or_default() += *a * *b; } } }
        let refl: Vec<Set> = sets.iter().map(|s| { let mut t: Set = s.iter().map(|x| if no_theta { *x } else { theta(n, *x) }).collect(); t.sort(); t }).collect();
        for (i, g) in gram.iter().enumerate() { for (j, x) in g { *out.entry(delta(sets[i], &refl[*j])).or_default() += x; } }
    }
    out
}
/// the least image under signed permutations, translated so that its least site is the origin
pub fn canonical(e: &Set, gs: &[impl Fn(Site) -> Site]) -> Set {
    gs.iter().map(|g| { let mut v: Set = e.iter().map(|x| g(*x)).collect(); v.sort(); if let Some(o) = v.first().copied() { v.iter_mut().for_each(|x| *x = sub(*x, o)); } v }).min().unwrap()
}
/// the distinct subsets of the window that are isometric to the set, as masks in the bit order of the window, with the number of isometries that give each
pub fn copies(e: &Set, w: &Win) -> BTreeMap<u32, usize> {
    let mut o = BTreeMap::new();
    for g in signed_perms() { let v: Set = e.iter().map(|x| g(*x)).collect();
        for t in &w.sites { let d = sub(*t, v[0]); if let Some(m) = v.iter().map(|x| w.ix((x.0 + d.0, x.1 + d.1, x.2 + d.2)).map(|i| 1u32 << i)).sum::<Option<u32>>() { *o.entry(m).or_default() += 1; } } }
    o
}
/// wrong versions, for controls only
#[derive(Default, Clone, Copy, PartialEq)]
pub enum Bad { #[default] No, Theta, Free0, Early, PairsTwice, EmptyTwice, RepeatedMean, RepeatedDivisor, FlipSign, FlipDrop, FlipFar, FlipAfter, FlipUnion, FlipPairs, FlipPlus, FlipNoDelta, ExpCothK, ExpCoth2K, ExpPlus, ExpTheta, ExpFirst, ExpAll, ExpNoDelta, ExpAfter }
/// what the program prints about the `E` lines: 2a, the greatest number of sites with x1 = 0 in one set, the used powers, and with `dyad` delta_E exact and as charged (numerator)
pub struct EInfo { pub two_a: BigRational, pub k: usize, pub u: Vec<BigRational>, pub delta: Option<(BigRational, BigInt)>, pub sets: usize }
pub struct HPart {
    /// h = numerator / (den * 2^bits)
    pub bits: u32, pub den: BigInt,
    /// c1, c3, c5 if there are `R` lines
    pub flip: Option<[BigRational; 3]>,
    /// rounded values, delta exact, and delta rounded up to a multiple of 1/(den * 2^bits) as it stands in the charge (numerator)
    pub dyad: Option<([BigRational; 3], BigRational, BigInt)>,
    pub empty: BigInt, pub pairs: Vec<([i32; 3], BigInt)>, pub win: Vec<(Set, BigInt, Vec<u32>)>, pub free: Vec<(Set, BigInt)>,
    /// sum of |h| over the free classes, numerator
    pub r: BigInt,
    /// sum over the free sets E of |weight|, before the classes are collected
    pub early: BigInt,
    /// sum over the free classes of |part of the H lines| and of |part of the R lines|
    pub r_h: BigInt, pub r_r: BigInt,
    /// the same for the `E` lines
    pub r_e: BigInt, pub e: Option<EInfo>, after: BigInt,
    /// what the margin subtracts: polynomial with coefficients numerator/(den 2^bits divisor), and a constant numerator/(den 2^bits)
    pub poly: Vec<(BigInt, usize, Vec<u32>)>, pub charge: BigInt,
    pub sets: usize, pub empty_occurs: bool,
}
pub fn sort(c: &Cert4, w: &Win, bad: Bad, dyad: Option<u32>) -> HPart {
    let flip = (!c.rs.is_empty()).then(|| flip(&BigRational::new(c.p.clone(), c.q.clone())));
    let pow2 = |e: u32| BigRational::from(BigInt::one() << e);
    let used = flip.as_ref().map(|f| match dyad { Some(e) => [0, 1, 2].map(|i| (&f[i] * pow2(e)).floor() / pow2(e)), None => f.clone() });
    let gram = gram_e(&c.es); let (has_e, km) = (!c.es.is_empty(), kmax(&gram, bad));
    let ta = two_a(&BigRational::new(c.p.clone(), c.q.clone()), bad); let full: Vec<BigRational> = (0..=km).map(|k| num_traits::pow(ta.clone(), k)).collect();
    let fu: Vec<BigRational> = full.iter().map(|x| match dyad { Some(e) => (x * pow2(e)).floor() / pow2(e), None => x.clone() }).collect();
    // exact: den = common denominator. dyadic: den = 1 and e more bits
    let (den, eb) = match dyad { Some(e) => (BigInt::one(), if flip.is_some() || has_e { e } else { 0 }), None => (flip.iter().flatten().chain(if has_e { &full[..] } else { &[] }).fold(BigInt::one(), |a, x| a.lcm(x.denom())), 0) };
    let bits = (2 * c.gh).max(if flip.is_some() { c.gr + eb } else { 0 }).max(if has_e { 2 * c.ge + eb } else { 0 });
    let dy = match (&flip, &used, dyad) { (Some(f), Some(u), Some(_)) => {
        let l: BigInt = c.rs.iter().map(|r| r.l.abs()).sum();
        let s = [6, 20, 6].iter().enumerate().map(|(i, n)| BigRational::from(BigInt::from(*n)) * (&f[i] - &u[i]).abs()).fold(BigRational::zero(), |a, x| a + x);
        let d = s * BigRational::from(l) / pow2(c.gr); let up = (&d * pow2(bits)).ceil().to_integer(); Some((u.clone(), d, up)) } _ => None };
    let mut ex = expand(&c.hs, bad == Bad::Theta);
    if flip.is_some() || has_e { for x in ex.values_mut() { *x = (&*x * &den) << (bits - 2 * c.gh); } }
    let mut er: HashMap<Set, BigInt> = HashMap::new();
    let un: BigInt = &den << eb;
    if let Some(f) = &used { // weights over un * 2^g'
        let ci = [0, 1, 2].map(|i| { let x = &f[i] * BigRational::from(un.clone()); assert!(x.is_integer()); x.to_integer() }); er = expand_r(&c.rs, &ci, &un, bad); }
    for (e, x) in er.iter_mut() { *x <<= bits - c.gr - eb; if bad == Bad::FlipPairs && e.len() == 2 { *x = BigInt::zero(); } *ex.entry(e.clone()).or_default() += &*x; }
    // the `E` lines: weights over un * 2^(2g'')
    let mut ee: HashMap<Set, BigInt> = HashMap::new();
    let info = has_e.then(|| {
        let ui: Vec<BigInt> = fu.iter().map(|x| { let y = x * BigRational::from(un.clone()); assert!(y.is_integer()); y.to_integer() }).collect();
        ee = expand_e(&gram, &ui, &un, bad);
        let delta = dyad.map(|_| { let d = delta_e(&gram, &full, &fu) / pow2(2 * c.ge); let up = (&d * pow2(bits)).ceil().to_integer(); (d, up) });
        EInfo { two_a: ta.clone(), k: km, u: fu.clone(), delta, sets: gram.sets.len() }
    });
    for (e, x) in ee.iter_mut() { *x <<= bits - 2 * c.ge - eb; *ex.entry(e.clone()).or_default() += &*x; }
    let gs = signed_perms();
    let mut cl: BTreeMap<Set, (BigInt, BigInt, BigInt, BigInt)> = BTreeMap::new();
    for (e, x) in &ex { let k = cl.entry(canonical(e, &gs)).or_default(); k.0 += x; k.1 += x.abs(); if let Some(y) = er.get(e) { k.2 += y; } if let Some(y) = ee.get(e) { k.3 += y; } }
    let mut p = HPart { bits, den, flip, dyad: dy, r_h: BigInt::zero(), r_r: BigInt::zero(), r_e: BigInt::zero(), e: info, after: BigInt::zero(), empty: BigInt::zero(), pairs: vec![], win: vec![], free: vec![], r: BigInt::zero(), early: BigInt::zero(), poly: vec![], charge: BigInt::zero(), sets: ex.len(), empty_occurs: ex.contains_key(&vec![]) };
    for (e, (h, a, hr, he)) in cl {
        match e.len() {
            0 => { p.empty = h.clone(); if bad == Bad::EmptyTwice { p.charge += h; } }
            2 => { if bad == Bad::PairsTwice { let m = copies(&e, w); if !m.is_empty() { p.poly.push((h.clone(), m.len(), m.into_keys().collect())); } } p.pairs.push((key(sub(e[0], e[1])), h)); }
            _ => { assert!(e.len() % 2 == 0);
                let m = copies(&e, w);
                if m.is_empty() { p.r += h.abs(); p.early += a; p.r_h += (&h - &hr - &he).abs(); p.r_r += hr.abs(); p.r_e += he.abs(); p.after += match bad { Bad::FlipAfter => (&h - &hr).abs() + hr.abs(), _ => (&h - &he).abs() + he.abs() }; p.free.push((e, h)); }
                else {
                    let k = *m.values().next().unwrap(); assert!(m.values().all(|x| *x == k), "copies hit unequally often");
                    let (n, v): (usize, Vec<u32>) = (m.len(), m.into_keys().collect());
                    p.poly.push(match bad { Bad::RepeatedMean => (&h * k, n * k, v.clone()), Bad::RepeatedDivisor => (h.clone(), n * k, v.clone()), _ => (h.clone(), n, v.clone()) });
                    p.win.push((e, h, v));
                } }
        }
    }
    p.charge += match bad { Bad::Free0 => BigInt::zero(), Bad::Early => p.early.clone(), Bad::FlipAfter | Bad::ExpAfter => p.after.clone(), _ => p.r.clone() };
    if let (Some(d), true) = (&p.dyad, bad != Bad::FlipNoDelta) { p.charge += &d.2; }
    if let (Some(EInfo { delta: Some(d), .. }), true) = (&p.e, bad != Bad::ExpNoDelta) { p.charge += &d.1; }
    p
}
impl HPart {
    /// den * 2^bits
    pub fn unit(&self) -> BigInt { &self.den << self.bits }
    /// the part of P1-hat: value at every point, numerators over 48 * den * 2^bits
    pub fn points(&self) -> BTreeMap<Site, BigInt> {
        let mut m = BTreeMap::new(); m.insert((0, 0, 0), &self.empty * 48);
        for (k, h) in &self.pairs { let o = orbit(*k); assert!(48 % o.len() == 0); for y in &o { *m.entry(*y).or_default() += h * (48 / o.len()); } }
        m
    }
}
/// E_b[sum over the copies A in W of (h/n) sigma_A] by enumeration of the inner words, exact. `poly` = the window part of the data (or the wrong version that the margin used)
pub fn u_h(poly: &[(BigInt, usize, Vec<u32>)], unit: &BigInt, w: &Win, r: &num_rational::BigRational, b: u32) -> num_rational::BigRational {
    type Q = num_rational::BigRational;
    let l = poly.iter().fold(BigInt::one(), |a, p| a.lcm(&p.1.into()));
    let mut e = vec![0u8; 1 << (w.sites.len() - w.ns)]; w.energies(b, &mut e);
    let (mut v, mut t) = (Q::zero(), Q::zero());
    for (s, k) in e.iter().enumerate() { let cfg = b | (s as u32) << w.ns; let wt = num_traits::pow(r.clone(), *k as usize); let mut x = BigInt::zero();
        for (h, n, m) in poly { let c: i64 = m.iter().map(|m| 1 - 2 * ((cfg & m).count_ones() as i64 & 1)).sum(); x += h * (&l / n) * c; }
        t += &wt * Q::from(x); v += wt; }
    t / v / Q::from(l * unit)
}
