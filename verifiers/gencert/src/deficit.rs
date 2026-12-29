//! The deficit row of `longcert 5` (numerics/longdeg.md, 3B.5, 3B.6 and the checks 9 to 12), exact.
//! Word convention: bit i of an index is 1 iff the spin at site i of the list is -1.
use crate::green::Green;
use crate::{Gen, Win};
use flagcert::{act, group, key_of, orbit3, P3, Q};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};

pub const NM: [&str; 8] = ["n0", "n1", "e", "v0", "v1", "d", "b0", "b1"];
/// lines `def`, `ctab`: phi(0), phi(2), phi(4); alpha; gamma; kappa_t, kappa_1, kappa_2; the tables c^(1,1), c^(1,2), c^(2,2) as numerators over 2^h
#[derive(Clone)]
pub struct Def { pub phi: [Q; 3], pub al: [Q; 3], pub ga: [Q; 2], pub kap: [Q; 3], pub c: Vec<(usize, Vec<BigInt>)> }
pub const NB: [(usize, usize); 3] = [(1, 1), (1, 2), (2, 2)];
/// deliberate errors, for the command `mutants`
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Wd { No, N1Sign, PhSign, H100, HalfD, Twice, Exch12, EpsLam }

fn n(x: i64) -> Q { Q::from_integer(x.into()) }
fn half() -> Q { Q::new(1.into(), 2.into()) }
pub fn sp(q: usize, i: usize) -> i32 { 1 - 2 * ((q >> i) & 1) as i32 }
/// a decimal number, an integer or a fraction, exactly
pub fn rat(s: &str) -> Q {
    if let Some((a, b)) = s.split_once('/') { let d: BigInt = b.parse().unwrap(); assert!(d.is_positive(), "denominator {}", s); return Q::new(a.parse().unwrap(), d); }
    if let Some((a, b)) = s.split_once('.') { assert!(b.bytes().all(|c| c.is_ascii_digit()), "decimal {}", s); return Q::new(format!("{}{}", a, b).parse().unwrap(), BigInt::from(10).pow(b.len() as u32)); }
    Q::from_integer(s.parse().unwrap_or_else(|_| panic!("not a number: {}", s)))
}
/// functions of r and phi
pub struct Fun { pub r: Q, rp: Vec<Q>, pub cth: Q, pub csh: Q, r21: Q, phi: [Q; 3] }
impl Fun {
    pub fn new(r: &Q, phi: &[Q; 3]) -> Fun { let r21 = r * r - n(1); Fun { r: r.clone(), rp: (-30..=30).map(|e| r.pow(e)).collect(), cth: (r * r + n(1)) / &r21, csh: n(2) * r / &r21, r21, phi: phi.clone() } }
    pub fn pw(&self, e: i32) -> &Q { &self.rp[(e + 30) as usize] }
    fn pwh(&self, twice: i32) -> &Q { assert!(twice % 2 == 0); self.pw(twice / 2) }
    pub fn phi(&self, s: i32) -> Q { assert!(s % 2 == 0 && s.abs() <= 4); self.phi[(s.abs() / 2) as usize].clone() }
    pub fn phib(&self, s: i32) -> Q { assert!(s.abs() <= 4); &self.csh * (self.pwh(s) + self.pwh(-s)) * half() }
    fn sh(&self, s: i32) -> Q { assert!(s.abs() <= 4); (self.pwh(s) - self.pwh(-s)) * half() }
    pub fn u(&self, e: i32, s: i32) -> Q { self.phi(s) * self.pwh(e * s) * n(e as i64) }
    pub fn v(&self, c: i32, d: i32) -> Q { if c == d { self.r.clone() } else { n(1) } }
    pub fn vi(&self, c: i32, d: i32) -> Q { self.v(c, d) * n((c * d) as i64) / &self.r21 }
    pub fn th(&self, a: i32, b: i32, c: i32, d: i32) -> Q { self.v(a, c) * self.vi(c, d) * self.v(d, b) / self.v(a, b) }
    fn n0(&self, psi: &dyn Fn(i32) -> Q, a: i32, b: i32, s: i32) -> Q { (&self.cth - n(1)) * psi(s) * self.pwh(-a * s - 2 * a * b) + &self.csh * psi(s) * self.sh(s) * n(a as i64) }
    #[allow(clippy::too_many_arguments)]
    fn n1(&self, psi: &dyn Fn(i32) -> Q, a: i32, b: i32, c: i32, d: i32, s: i32, t: i32) -> Q { -(&self.csh * half()) * n(c as i64) * (self.sh(s) * psi(t - 2 * a) - psi(t) * self.sh(s - 2 * c)) * self.pwh(-(a * s + c * t - 2 * a * c) - 2 * a * b - 2 * c * d) }
}
const DL: [[i32; 2]; 4] = [[1, 0], [0, 1], [-1, 0], [0, -1]];
/// sites of the slots 0..9
pub fn slots() -> Vec<P3> { (0..2).flat_map(|l| DL.iter().map(move |d| [l, d[0], d[1]])).chain([[-1, 0, 0], [2, 0, 0]]).collect() }
/// the eight tables in the order NM: sites and values
pub fn tables(d: &Def, r: &Q, wrong: Wd) -> Vec<(Vec<P3>, Vec<Q>)> {
    let f = Fun::new(r, &d.phi); let phi = |s: i32| f.phi(s); let phib = |s: i32| f.phib(s); let mk = |s: Vec<P3>, g: &(dyn Fn(&dyn Fn(P3) -> i32) -> Q + Sync)| -> (Vec<P3>, Vec<Q>) { let v = (0..1usize << s.len()).into_par_iter().map(|q| g(&|x| sp(q, s.iter().position(|y| *y == x).expect("site of a table")))).collect(); (s, v) };
    let (a0, b0, c0, d0) = ([0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0]); let star = vec![a0, b0, [0, 1, 0], [0, 0, 1], [0, -1, 0], [0, 0, -1]]; let two = vec![a0, b0, c0, d0, [0, 0, 1], [0, -1, 0], [0, 0, -1], [0, 2, 0], [0, 1, 1], [0, 1, -1]];
    let s0 = |s: &dyn Fn(P3) -> i32| DL.iter().map(|x| s([0, x[0], x[1]])).sum::<i32>(); let s1 = |s: &dyn Fn(P3) -> i32| s(a0) + s([0, 2, 0]) + s([0, 1, 1]) + s([0, 1, -1]); let sg = if wrong == Wd::N1Sign { n(-1) } else { n(1) };
    let mut o = vec![mk(star.clone(), &|s| f.n0(&phi, s(a0), s(b0), s0(s))), mk(two.clone(), &|s| &sg * f.n1(&phi, s(a0), s(b0), s(c0), s(d0), s0(s), s1(s))), mk(star.clone(), &|s| f.phi(s0(s)) * f.pwh(-s(a0) * s0(s) - 2 * s(a0) * s(b0)))];
    // v0: the sum over c, d depends on the spins a_m, b_m only through the number of m of each kind; distribution of (sum c, sum d) by convolution
    let mut memo: HashMap<(i32, i32, [usize; 4]), Q> = HashMap::new();
    for k in 0..625usize { let c = [k % 5, k / 5 % 5, k / 25 % 5, k / 125]; if c.iter().sum::<usize>() != 4 { continue; } let kind = |i: usize| (sp(i, 0), sp(i, 1)); let mut dist: HashMap<(i32, i32), Q> = HashMap::from([((0, 0), n(1))]);
        for i in 0..4 { for _ in 0..c[i] { let (a, b) = kind(i); let mut m = HashMap::new(); for (z, w) in &dist { for x in [1, -1] { for y in [1, -1] { *m.entry((z.0 + x, z.1 + y)).or_insert_with(Q::zero) += w * f.th(a, b, x, y); } } } dist = m; } }
        let sm = |g: usize| (0..4).map(|i| c[i] as i32 * sp(i, g)).sum::<i32>(); for a in [1, -1] { for b in [1, -1] { let mut t = -(f.u(-a, sm(0)) * f.u(-b, sm(1))); for e in [1, -1] { for g in [1, -1] { let w = f.v(a, e) * f.vi(-e, g) * f.v(-g, b) / f.v(a, b); for (z, x) in &dist { t += &w * x * f.u(e, z.0) * f.u(-g, z.1); } } } memo.insert((a, b, c), t * half()); } } }
    let both: Vec<P3> = [a0, b0].into_iter().chain((0..2).flat_map(|l| DL.iter().map(move |x| [l, x[0], x[1]]))).collect();
    o.push(mk(both, &|s| { let mut c = [0; 4]; for x in DL { c[((1 - s([0, x[0], x[1]])) / 2 + (1 - s([1, x[0], x[1]]))) as usize] += 1; } memo[&(s(a0), s(b0), c)].clone() }));
    o.push(mk(vec![a0, b0, c0, d0, [1, 0, 1], [1, -1, 0], [1, 0, -1], [0, 2, 0], [0, 1, 1], [0, 1, -1]], &|s| { let (a, b, c, d) = (s(a0), s(b0), s(c0), s(d0)); let l = s([1, 0, 1]) + s([1, -1, 0]) + s([1, 0, -1]); let m = s([0, 2, 0]) + s([0, 1, 1]) + s([0, 1, -1]); let mut t = Q::zero();
        for i in 0..16 { let (e, k, g, h) = (sp(i, 0), sp(i, 1), sp(i, 2), sp(i, 3)); t += f.v(a, e) * f.v(c, k) * f.u(e, k + l) * f.vi(-e, g) * f.vi(k, -h) * f.u(h, g + m) * f.v(g, b) * f.v(h, d); } (t / (f.v(a, b) * f.v(c, d)) - f.u(-c, m + a) * f.u(-b, l + d) * f.pw(-a * b - c * d)) * half() }));
    let ct = |i: usize, q: usize| Q::new(d.c[i].1[q].clone(), BigInt::one() << d.c[i].0); let dh = if wrong == Wd::HalfD { half() } else { n(1) };
    let sw = |q: usize| if wrong == Wd::Exch12 { q & !0x33 | (q & 0x11) << 1 | (q & 0x22) >> 1 } else { q };
    o.push((slots(), (0..1024).into_par_iter().map(|q| { let om = |m: usize| n(2) * (&f.cth - n((sp(q, m) * sp(q, 4 + m)) as i64)); &dh * (n(2) * om(0) * (ct(0, q) + n(2) * ct(1, sw(q))) + n(2) * om(0) * om(1) * ct(2, q)) }).collect()));
    o.push(mk(star, &|s| f.n0(&phib, s(a0), s(b0), s0(s)))); o.push(mk(two, &|s| &sg * f.n1(&phib, s(a0), s(b0), s(c0), s(d0), s0(s), s1(s)))); o
}

// ---------------------------------------------------------------- the checks 10 to 12
/// l(A, B, q) of check 12; base = sum of the spins of layer 1 at the positions n..3
pub fn ell(f: &Fun, nn: usize, a: i32, b: i32, base: i32) -> Q { let mut l = Q::zero(); for t in 0..1usize << nn { let (g, s) = (0..nn).fold((1, 0), |z, i| (z.0 * sp(t, i), z.1 + sp(t, i))); l += f.u(-b, base + s) * n(g as i64); } l * f.pw(-a * b) / n(1 << nn) }
/// u and w of check 12
pub fn uw(f: &Fun, nn: usize, be: usize) -> (Vec<Q>, Vec<Q>) {
    (0..1024usize).into_par_iter().map(|q| { let ha: i32 = (0..4).map(|m| sp(q, m)).sum::<i32>() + sp(q, 8); let hb: i32 = (4..8).map(|m| sp(q, m)).sum::<i32>() + sp(q, 9); let j = (be..4).filter(|&m| sp(q, m) == sp(q, 4 + m)).count() as i32; let base: i32 = (nn..4).map(|m| sp(q, 4 + m)).sum(); let (mut u, mut w) = (Q::zero(), Q::zero());
        for a in [1, -1] { for b in [1, -1] { let e = 11 + a * b + a * ha + b * hb; assert!(e % 2 == 0); let x = f.pw(j + e / 2); u += x; w += x * ell(f, nn, a, b, base); } } (u, w) }).unzip()
}
pub fn kappas(d: &Def, be: usize) -> Vec<(usize, Q)> { (be..4).flat_map(|m| [(m, d.kap[be].clone()), (4 + m, d.kap[be].clone())]).chain([(8, d.kap[0].clone()), (9, d.kap[0].clone())]).collect() }
fn cone(k: &[(usize, Q)], x: &[Q]) -> Vec<Q> { let mut x = x.to_vec(); for (i, t) in k { x = (0..1024usize).into_par_iter().map(|q| t * &x[q] + &x[q ^ (1 << i)]).collect(); } x }
fn cone_inv(k: &[(usize, Q)], x: &[Q]) -> Vec<Q> { let mut x = x.to_vec(); for (i, t) in k { let z = t * t - n(1); x = (0..1024usize).into_par_iter().map(|q| (t * &x[q] - &x[q ^ (1 << i)]) / &z).collect(); } x }
/// the equality solution of check 12, rounded up to multiples of 2^-h
pub fn solve_c(d: &Def, r: &Q, h: usize) -> Vec<(usize, Vec<BigInt>)> {
    let f = Fun::new(r, &d.phi); NB.iter().map(|&(nn, be)| { let k = kappas(d, be); let (u, w) = uw(&f, nn, be); let (tu, tw) = (cone(&k, &u), cone(&k, &w)); let g: Vec<Q> = tw.iter().zip(&tu).map(|(a, b)| a * a / b).collect(); let c = cone_inv(&k, &g); (h, c.iter().zip(&u).map(|(a, b)| (a / b * Q::from_integer(BigInt::one() << h)).ceil().to_integer()).collect()) }).collect()
}
/// check 10: least kappa_t
pub fn least_kt(r: &Q) -> Q { r.pow(4) * (r.pow(6) + n(1)) / (r.pow(5) + r) }
/// check 11: number of violated inequalities, number of inequalities, least left side
pub fn check11(r: &Q, be: usize, kap: &Q) -> (usize, usize, Q) {
    let f = Fun::new(r, &[n(1), n(1), n(1)]); let s = |i: usize| [sp(i, 0), sp(i, 1)]; let eq = |a: usize, b: usize| (0..2).filter(|&l| s(a)[l] == s(b)[l]).count() as i32; let tot = 4usize.pow(be as u32 + 2);
    let v: Vec<Q> = (0..tot).map(|t| { let (c, x) = (t & 3, t >> 2 & 3); let ys: Vec<usize> = (0..be).map(|v| t >> (4 + 2 * v) & 3).collect(); let mut z = Q::zero();
        for g in 0..4 { let mut p = f.pw((4 - be as i32) * eq(c, g)).clone(); for y in &ys { p *= (0..4).map(|h| f.pw(4 * eq(*y, h) + eq(h, g) + (s(h)[0] == s(h)[1]) as i32).clone()).sum::<Q>(); } for l in 0..2 { p *= if s(x)[l] == s(g)[l] { kap.clone() } else { n(-1) }; } z += p; } z }).collect(); (v.iter().filter(|x| x.is_negative()).count(), tot, v.into_iter().min().unwrap())
}
/// check 12 for case i of NB: number of violated inequalities, least value of (left side - right side)/(T u)^2
pub fn check12(d: &Def, r: &Q, i: usize) -> (usize, Q) { let f = Fun::new(r, &d.phi); let (nn, be) = NB[i]; let k = kappas(d, be); let (u, x) = uw(&f, nn, be); let uc: Vec<Q> = u.iter().zip(&d.c[i].1).map(|(a, b)| a * Q::new(b.clone(), BigInt::one() << d.c[i].0)).collect(); let (tc, tu, tw) = (cone(&k, &uc), cone(&k, &u), cone(&k, &x)); let v: Vec<Q> = (0..1024).map(|q| (&tc[q] * &tu[q] - &tw[q] * &tw[q]) / (&tu[q] * &tu[q])).collect(); (v.iter().filter(|x| x.is_negative()).count(), v.into_iter().min().unwrap()) }
/// checks 9 to 12: the list of failures, and a line with the room in 10 to 12
pub fn checks(d: &Def, r: &Q, w: &Win) -> (Vec<String>, String) {
    let mut bad = vec![]; let f = |x: &Q| x.to_f64().unwrap(); let e: Vec<P3> = orbit3([1, 0, 0]); if w.idx.get(&[0; 3]).map_or(true, |i| *i >= w.ni) || e.iter().any(|x| w.idx.get(x).map_or(true, |i| *i >= w.ni)) { bad.push("check 9: the inner set lacks the origin or a neighbour of it".into()); }
    if d.c.len() != 3 || d.c.iter().any(|x| x.1.len() != 1024) { bad.push("check 9: ctab".into()); return (bad, String::new()); } if d.kap.iter().any(|k| *k <= n(1)) { bad.push("check 10: kappa <= 1".into()); }
    let x10 = &d.kap[0] * (r.pow(5) + r) - r.pow(4) * (r.pow(6) + n(1)); if x10.is_negative() { bad.push("check 10: kappa_t too small".into()); } let mut t = format!("check 10: left - right = {:.6e}", f(&x10));
    for be in [1, 2] { let (b, m, x) = check11(r, be, &d.kap[be]); t += &format!("; check 11, beta {}: least left side {:.6e}", be, f(&x)); if b > 0 { bad.push(format!("check 11, beta = {}: {} of {} inequalities violated", be, b, m)); } }
    for (i, z) in NB.iter().enumerate() { let (b, x) = check12(d, r, i); t += &format!("; check 12 {:?}: least (left - right)/(Tu)^2 {:.3e}", z, f(&x)); if b > 0 { bad.push(format!("check 12, (n, beta) = {:?}: {} of 1024 inequalities violated", z, b)); } }
    (bad, t)
}

// ---------------------------------------------------------------- the numbers S_i
type Po = BTreeMap<[usize; 3], Q>;
fn pmul(a: &Po, b: &Po) -> Po { let mut o = Po::new(); for (x, u) in a { for (y, v) in b { *o.entry([x[0] + y[0], x[1] + y[1], x[2] + y[2]]).or_insert_with(Q::zero) += u * v; } } o }
fn padd(a: &Po, b: &Po, f: &Q) -> Po { let mut o = a.clone(); for (x, u) in b { *o.entry(*x).or_insert_with(Q::zero) += u * f; } o }
fn pc(x: Q) -> Po { Po::from([([0; 3], x)]) }
/// R_i as polynomials in z_1, z_2, z_3
pub fn rpoly(d: &Def, wrong: Wd) -> Vec<Po> {
    let z = |i: usize| { let mut e = [0; 3]; e[i] = 1; Po::from([(e, n(1))]) }; let mut o = vec![Po::new(); 8];
    for i in 0..3 { let (j, l) = ((i + 1) % 3, (i + 2) % 3); for (et, w) in [(Po::new(), Q::new(1.into(), 3.into())), (z(j), Q::new(1.into(), 6.into())), (z(l), Q::new(1.into(), 6.into())), (padd(&z(j), &z(l), &n(1)), Q::new(1.into(), 3.into()))] {
        let et2 = pmul(&et, &et); let al = padd(&padd(&pc(d.al[0].clone()), &et, &d.al[1]), &et2, &d.al[2]); let ga = padd(&pc(d.ga[0].clone()), &et, &d.ga[1]); let ph = padd(&pc(n(4)), &et, &if wrong == Wd::PhSign { n(2) } else { n(-2) }); let al2 = pmul(&al, &al); let t2 = padd(&pc(n(2)), &z(i), &n(-1)); let zero = Po::new(); let neg = |x: &Po| padd(&zero, x, &n(-1));
        let x = padd(&padd(&zero, &al, &n(2)), &pmul(&t2, &pmul(&al2, &ga)), &n(2)); let y = pmul(&t2, &pmul(&al2, &pmul(&ga, &ga)));
        let h = [x.clone(), pmul(&ph, &x), padd(&zero, &pmul(&al, &et), &n(-2)), neg(&al2), neg(&pmul(&ph, &al2)), neg(&al2), neg(&y), neg(&pmul(&ph, &y))]; for (t, h) in o.iter_mut().zip(&h) { *t = padd(t, &pmul(&z(i), h), &w); } } } o
}
/// Fourier coefficients of a polynomial in z_a = 1 - cos k_a:  sum_v c(v) cos(k.v) over all points v
fn fourier(p: &Po) -> HashMap<P3, Q> {
    let m = p.keys().flat_map(|x| x.iter().cloned()).max().unwrap_or(0); let mut l: Vec<HashMap<i32, Q>> = vec![HashMap::from([(0, n(1))])]; for i in 0..m { let mut h = HashMap::new(); for (x, c) in &l[i] { *h.entry(*x).or_insert_with(Q::zero) += c; for s in [1, -1] { *h.entry(x + s).or_insert_with(Q::zero) -= c * half(); } } l.push(h); }
    let mut o: HashMap<P3, Q> = HashMap::new(); for (e, c) in p { if c.is_zero() { continue; } for (x, a) in &l[e[0]] { for (y, b) in &l[e[1]] { let ab = c * a * b; for (z, t) in &l[e[2]] { *o.entry([*x, *y, *z]).or_insert_with(Q::zero) += &ab * t; } } } } o.retain(|_, x| !x.is_zero()); o
}
/// H(y) as a combination of values Gamma(key), by lowering the largest coordinate
pub fn hcomb(y: P3, wrong: Wd) -> BTreeMap<P3, Q> { let mut k = key_of(y); let mut o: BTreeMap<P3, Q> = BTreeMap::new(); let mut add = |y: P3, c: Q| *o.entry(key_of(y)).or_insert_with(Q::zero) += c; while k[0] >= 2 { add([k[0] - 1, k[1], k[2]], n(4 * (k[0] as i64 - 1))); k = key_of([k[0] - 2, k[1], k[2]]); }
    match k { [0, 0, 0] => {} [1, 0, 0] => add([0; 3], if wrong == Wd::H100 { n(1) } else { Q::new(2.into(), 3.into()) }), [1, 1, 0] => add([0; 3], n(1)), _ => { add([0; 3], Q::new(5.into(), 3.into())); add([1, 1, 0], n(-2)); } } o }
/// S_i as exact combinations of values Gamma(key)
pub fn scomb(c: &Gen, wrong: Wd) -> Vec<BTreeMap<P3, Q>> {
    let d = c.def.as_ref().unwrap(); let den = c.p1_den(); let p1 = c.p1(); let rp = rpoly(d, wrong); let sc = if wrong == Wd::EpsLam { Q::new(1.into(), 4.into()) } else { n(1) };
    rp.par_iter().map(|p| { let f = fourier(p); assert!(f.values().sum::<Q>().is_zero(), "R(0) = 0"); let mut hk: BTreeMap<P3, Q> = BTreeMap::new(); for (k, x) in &p1 { let t = Q::new(x * orbit3(*k).len(), den.clone()); for (v, a) in &f { *hk.entry(key_of([k[0] + v[0], k[1] + v[1], k[2] + v[2]])).or_insert_with(Q::zero) -= &t * a; } }
        let mut o: BTreeMap<P3, Q> = BTreeMap::new(); for (y, a) in &hk { if a.is_zero() { continue; } for (g, b) in hcomb(*y, wrong) { *o.entry(g).or_insert_with(Q::zero) += a * b * &sc; } } o.retain(|_, x| !x.is_zero()); o }).collect()
}
/// enclosures S_i^- <= S_i <= S_i^+, and the largest |y|_1 of a value of Gamma that is used
pub fn senc(c: &Gen, g: &Green, wrong: Wd) -> (Vec<(Q, Q)>, i32) {
    let s = scomb(c, wrong); let far = s.iter().flat_map(|x| x.keys()).map(|k| k.iter().sum::<i32>()).max().unwrap_or(0); let den = Q::from_integer(BigInt::one() << 100);
    let v: Vec<(Q, Q)> = s.iter().map(|m| { let (mut lo, mut hi) = (Q::zero(), Q::zero()); for (k, x) in m { let e = g.at(*k); let (a, b) = (x * &e.lo, x * &e.hi); if a <= b { lo += a; hi += b; } else { lo += b; hi += a; } } ((lo * &den).floor() / &den, (hi * &den).ceil() / &den) }).collect();
    for (a, b) in &v { assert!(b - a <= Q::new(1.into(), 1_000_000_000.into()), "enclosure of S_i too wide"); } (v, far)
}

// ---------------------------------------------------------------- the term Delta(b)
/// Lower bound of Delta(b) in monomials of the window:  Delta(b) >= sum_(A in I) M_A/V sum_B x_AB (-1)^|B & b| / 2^SH - err.
/// One rational number in [S_i^-, S_i^+] is used for all words; the loss against the smaller end, at most (S_i^+ - S_i^-) |m_i(b)|, and all roundings are in err.
pub const SH: usize = 90;
pub struct Dtab { pub t: Vec<(u32, Vec<(u32, i128)>)>, pub err: Q, pub s: Vec<(Q, Q)>, pub far: i32, pub tb: Vec<(Vec<P3>, Vec<Q>)> }
/// coefficients of the monomials: f = sum_A c_A prod_(i in A) s_i
fn walsh(v: &[Q]) -> (Vec<BigInt>, BigInt) { let den = v.iter().fold(BigInt::one(), |a, x| a.lcm(x.denom())); let mut x: Vec<BigInt> = v.iter().map(|x| x.numer() * (&den / x.denom())).collect(); let mut h = 1; while h < x.len() { for i in 0..x.len() { if i & h == 0 { let (a, b) = (&x[i] + &x[i | h], &x[i] - &x[i | h]); x[i] = a; x[i | h] = b; } } h *= 2; } let l = v.len(); (x, den * l) }
/// the table means of 3B.5 as a combination of window monomials: sum_i weight_i mean over the 48 images and the flip (odd monomials drop out)
pub fn monos(tb: &[(Vec<P3>, Vec<Q>)], w: &Win, wt: &[Q]) -> BTreeMap<u32, Q> {
    let gs = group(); assert_eq!(gs.len(), 48); let mut o: BTreeMap<u32, Q> = BTreeMap::new();
    for ((sites, v), s) in tb.iter().zip(wt) { if s.is_zero() { continue; } let (x, den) = walsh(v); let mut m: HashMap<u32, BigInt> = HashMap::new(); let im: Vec<Vec<u32>> = gs.iter().map(|g| sites.iter().map(|y| 1u32 << *w.idx.get(&act(g, *y)).expect("a table does not fit into the window")).collect()).collect();
        for (a, c) in x.iter().enumerate() { if a.count_ones() % 2 == 1 || c.is_zero() { continue; } for i in &im { let k = i.iter().enumerate().filter(|z| a >> z.0 & 1 == 1).map(|z| z.1).sum(); *m.entry(k).or_insert_with(BigInt::zero) += c; } }
        let f = s / Q::from_integer(den * 48); for (k, c) in m { if !c.is_zero() { *o.entry(k).or_insert_with(Q::zero) += Q::from_integer(c) * &f; } } } o
}
pub fn dtab(c: &Gen, w: &Win, g: &Green, wrong: Wd) -> Dtab {
    let r = Q::new(c.p.clone(), c.q.clone()); let d = c.def.as_ref().unwrap(); let tb = tables(d, &r, wrong); let (s, far) = senc(c, g, wrong); let two = if wrong == Wd::Twice { n(2) } else { n(1) }; let mid: Vec<Q> = s.iter().map(|x| (&x.0 + &x.1) * half() * &two).collect();
    let mut err: Q = tb.iter().zip(&s).map(|(t, x)| (&x.1 - &x.0) * t.1.iter().map(|y| y.abs()).max().unwrap()).sum::<Q>() * &two; let mo = monos(&tb, w, &mid); let sc = Q::from_integer(BigInt::one() << SH); let im = (1u32 << w.ni) - 1; let mut t: BTreeMap<u32, Vec<(u32, i128)>> = BTreeMap::new(); let mut tot = BigInt::zero();
    let mut re = Q::zero(); for (k, x) in &mo { let i = (x * &sc).round().to_integer(); re += Q::new(1.into(), 2.into()) / &sc; tot += i.abs(); if !i.is_zero() { t.entry(k & im).or_default().push((k >> w.ni, i.to_i128().unwrap())); } } err += re; assert!(tot.bits() <= crate::hyb::IB, "the table of the deficit row does not fit into 128 bits: {} bits", tot.bits());
    let e = Q::from_integer(BigInt::one() << 70); Dtab { t: t.into_iter().collect(), err: (err * &e).ceil() / &e, s, far, tb }
}
/// m_i(b), i = 1, .., 8, straight from the definition: 48 signed permutations, the flip, sums over the inner spins, spins read at the image sites
pub fn means(tb: &[(Vec<P3>, Vec<Q>)], c: &Gen, w: &Win, b: u32) -> Vec<Q> {
    let nb = w.bonds.len() as u32; let wt: Vec<BigInt> = (0..1u32 << w.ni).map(|s| { let x = s | (b << w.ni); let e = w.bonds.iter().filter(|&&(i, j)| (x >> i) & 1 == (x >> j) & 1).count() as u32; c.p.pow(e) * c.q.pow(nb - e) }).collect(); let z: BigInt = wt.iter().sum();
    tb.iter().map(|(sites, v)| { let mut h = vec![BigInt::zero(); v.len()]; for g in group() { let pos: Vec<usize> = sites.iter().map(|y| w.idx[&act(&g, *y)]).collect(); for (s, x) in wt.iter().enumerate() { let y = s as u32 | (b << w.ni); let q: usize = pos.iter().enumerate().map(|(i, p)| (((y >> p) & 1) as usize) << i).sum(); h[q] += x; h[q ^ (v.len() - 1)] += x; } }
        h.iter().zip(v).map(|(a, x)| Q::from_integer(a.clone()) * x).sum::<Q>() / Q::from_integer(&z * 96) }).collect()
}
/// Delta(b) as in 3B.7: the smaller end for every table and every word
pub fn delta(d: &Dtab, m: &[Q]) -> Q { d.s.iter().zip(m).map(|(s, m)| (&s.0 * m).min(&s.1 * m)).sum() }
