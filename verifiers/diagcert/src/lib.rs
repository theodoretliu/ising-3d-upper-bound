//! Exact verification of a `longcert 2` file (format: numerics/diagcert.md) or a `longcert 3` file (numerics/longdeg.md: lines `X`, the sum rule): `longcert 1` plus the diagonal plane x1 = x2,
//! i.e. lines `F diag`, `halfd` and blocks `Z`.  Integers and rationals only.
use flagcert::{act, moments, perm_mask, show, Cert, Win, NI, NS, P3, Q};
use longcert::{FRow, Kind, Long, Pol};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};

pub const NH: usize = 7; // shell sites with x1 > x2
#[derive(Clone)]
pub struct ZBlock { pub plane: Vec<P3>, pub rows: Vec<Vec<BigInt>> }
#[derive(Clone)]
pub struct Diag { pub long: Long, pub half: Vec<P3>, pub z: Vec<ZBlock>, /// chi(a, b), a >= b >= 0: coefficient per point over 2^flin; empty for `longcert 2`
    pub chi: Vec<((i32, i32), BigInt)> }
pub fn theta(x: P3) -> P3 { [x[1], x[0], x[2]] }
fn site(s: &str) -> P3 { let c: Vec<i32> = s.split(',').map(|x| x.parse().unwrap()).collect(); assert_eq!(c.len(), 3); [c[0], c[1], c[2]] }
fn sites(s: &str) -> Vec<P3> { if s == "-" { vec![] } else { s.split('/').map(site).collect() } }
fn int(s: &str) -> BigInt { s.parse().unwrap_or_else(|_| panic!("not an integer: {}", s)) }
impl Diag {
    pub fn parse(txt: &str) -> Diag {
        let mut ls = txt.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')); let v3 = match ls.next().map(|l| l.trim()) { Some("longcert 2") => false, Some("longcert 3") => true, _ => panic!("header") }; let mut chi = vec![];
        let mut rest = vec!["longcert 1".to_string()]; let (mut half, mut z, mut rows) = (None, vec![], vec![]);
        while let Some(l) = ls.next() { let f: Vec<&str> = l.split_whitespace().collect();
            if f[0] == "halfd" { assert!(half.is_none(), "halfd occurs twice"); half = Some(f[1..].iter().map(|x| site(x)).collect::<Vec<P3>>()); }
            else if f[0] == "X" { assert!(v3, "X line in longcert 2"); assert_eq!(f.len(), 3); let k: Vec<i32> = f[1].split(',').map(|x| x.parse().unwrap()).collect(); assert_eq!(k.len(), 2); chi.push(((k[0], k[1]), int(f[2]))); }
            else if f[0] == "Z" { let k: usize = f[2].parse().unwrap(); assert!(k > 0); let r: Vec<Vec<BigInt>> = (0..1 << NH).map(|_| { let r: Vec<BigInt> = ls.next().expect("row of Z").split_whitespace().map(int).collect(); assert_eq!(r.len(), k, "row length of Z"); r }).collect(); z.push(ZBlock { plane: sites(f[1]), rows: r }); }
            else if f[0] == "F" && f[1] == "diag" { rows.push(FRow { kind: Kind::Diag, f: f[2..].iter().map(|t| { let (a, b) = t.split_once(':').unwrap(); (site(a), int(b)) }).collect() }); }
            else { rest.push(l.to_string()); if f[0] == "Y" { for _ in 0..32 { rest.push(ls.next().expect("row of B").to_string()); } } } }
        let mut long = Long::parse(&rest.join("\n")); long.rows.extend(rows); Diag { long, half: half.expect("halfd"), z, chi }
    }
    pub fn write(&self) -> String {
        let mut t = self.long.write().replacen("longcert 1\n", if self.chi.is_empty() { "longcert 2\n" } else { "longcert 3\n" }, 1); for (k, x) in &self.chi { t += &format!("X {},{} {}\n", k.0, k.1, x); } t += &format!("halfd {}\n", self.half.iter().map(|x| show(&[*x])).collect::<Vec<_>>().join(" "));
        for y in &self.z { t += &format!("Z {} {}\n", show(&y.plane), y.rows[0].len()); for r in &y.rows { t += &(r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ") + "\n"); } } t
    }
}
/// points of Z^2 with key (a, b)
pub fn square(k: (i32, i32)) -> Vec<(i32, i32)> { let mut v = vec![]; for (a, b) in [k, (k.1, k.0)] { for s in [1, -1] { for t in [1, -1] { v.push((s * a, t * b)); } } } v.sort(); v.dedup(); v }
/// the base certificate with J = c' Sbar + q'_000 + chi_00 (the only use of c', Q' in the window part is J)
pub fn with_chi(c: &Diag) -> Cert { let mut b = c.long.base.clone(); if let Some(x) = c.chi.iter().find(|x| x.0 == (0, 0)) { b.qc.iter_mut().find(|q| q.0 == [0, 0, 0]).unwrap().1 += &x.1; } b }
/// t W(t, X2, X3) + (1 - t^2) chi(X2, X3), times 2^flin; W itself without X lines
pub fn w_pol(c: &Diag) -> Pol {
    let w = longcert::w_pol(&c.long); if c.chi.is_empty() { return w; } let m = w.n[1].max(c.chi.iter().map(|x| x.0 .0 as usize).max().unwrap()); let mut p = Pol::zero([(w.n[0] + 1).max(2), m, m]);
    for i in 0..=w.n[0] { for j in 0..=w.n[1] { for l in 0..=w.n[2] { let t = p.ix(i + 1, j, l); p.c[t] += &w.c[w.ix(i, j, l)]; } } }
    let mut ch = vec![vec![BigInt::one()], vec![BigInt::zero(), BigInt::one()]]; for n in 2..=m { let mut v = vec![BigInt::zero(); n + 1]; for (i, x) in ch[n - 1].iter().enumerate() { v[i + 1] += x * 2; } for (i, x) in ch[n - 2].iter().enumerate() { v[i] -= x; } ch.push(v); }
    for (k, x) in &c.chi { for (a, b) in square(*k) { for (j, u) in ch[a.unsigned_abs() as usize].iter().enumerate() { for (l, v) in ch[b.unsigned_abs() as usize].iter().enumerate() { let y = x * u * v; let (s, t) = (p.ix(0, j, l), p.ix(2, j, l)); p.c[s] += &y; p.c[t] -= y; } } } }
    p
}
/// M: constant of the error M / (L - vdeg) of the axis row: sum (d - |y1|) |w_V(y)| + 2 sum |chi(z)|
pub fn mconst(c: &Diag) -> Q { c.long.mconst() + Q::new(c.chi.iter().map(|(k, x)| x.abs() * square(*k).len() * 2).sum(), BigInt::one() << c.long.base.flin) }
/// tables of Z_C(a, a') (numerators over 2^(2 fb)) with index a + 128 a', by the mask of C among the shell sites; masks of the sites
struct Tab { t: HashMap<u32, Vec<BigInt>>, pl: u32, h: Vec<usize>, m: Vec<usize> }
fn tab(c: &Diag, w: &Win) -> Tab {
    let n = 1usize << NH; let t: HashMap<u32, Vec<BigInt>> = c.z.par_iter().map(|y| (w.mask(&y.plane) >> NI, (0..n * n).map(|t| y.rows[t % n].iter().zip(&y.rows[t / n]).map(|(a, b)| a * b).sum()).collect())).collect(); assert_eq!(t.len(), c.z.len(), "repeated plane word");
    Tab { t, pl: (0..NS).filter(|&j| { let p = w.pos[NI + j]; p[0] == p[1] }).map(|j| 1 << j).sum(), h: c.half.iter().map(|p| w.idx[p] - NI).collect(), m: c.half.iter().map(|p| w.idx[&theta(*p)] - NI).collect() }
}
impl Tab { fn at(&self, x: u32) -> Option<&BigInt> { self.t.get(&(x & self.pl)).map(|t| { let f = |v: &Vec<usize>| v.iter().enumerate().map(|(i, j)| (((x >> j) & 1) as usize) << i).sum::<usize>(); &t[f(&self.h) + (f(&self.m) << NH)] }) } }
/// margin(b) for one representative of every orbit (margin of `flagcert` minus the diagonal blocks)
pub fn margins(c: &Diag) -> (Vec<(u32, Q)>, flagcert::Report) {
    let mut v = vec![]; let rep = flagcert::residual_with(&with_chi(c), &mut |b, m| v.push((b, m.clone()))); let w = Win::new(); let t = tab(c, &w); let b = &c.long.base; let full = (1u32 << NS) - 1;
    let pw: Vec<BigInt> = (0..=36u32).map(|e| b.p.pow(e) * b.q.pow(36 - e)).collect(); let q36 = b.q.pow(36);
    let v = v.into_par_iter().map(|(s, m)| { let mut y = BigInt::zero(); for p in &w.perms { let x = perm_mask(p, s << NI) >> NI; for x in [x, x ^ full] { if let Some(z) = t.at(x) { y += z; } } } if y.is_zero() { return (s, m); } let mo = moments(&w, &pw, s); (s, m - Q::new(y * &q36, (&mo[0] * 96) << (2 * b.fb))) }).collect();
    (v, rep)
}
/// margin(b) from the definition: flagcert::brute and the diagonal part over the 96 images, with spins stored by site
pub fn brute(c: &Diag, b: u32) -> Q {
    let w = Win::new(); let e = &c.long.base; let mut tot = flagcert::brute(&with_chi(c), b) * Q::from_integer(96.into()); let r = Q::new(e.p.clone(), e.q.clone()); let mut rp = vec![Q::one()]; for i in 0..36 { let x = &rp[i] * &r; rp.push(x); }
    for g in flagcert::group() { for flip in [1, -1] {
        let s: HashMap<P3, i32> = w.pos[NI..].iter().enumerate().map(|(j, p)| (act(&g, *p), if (b >> j) & 1 == 1 { -flip } else { flip })).collect();
        let mut v = Q::zero(); for i in 0..128u32 { let mut m = s.clone(); for k in 0..NI { m.insert(w.pos[k], if (i >> k) & 1 == 1 { -1 } else { 1 }); } v += &rp[w.bonds.iter().filter(|x| m[&w.pos[x.0]] == m[&w.pos[x.1]]).count()]; }
        for z in &c.z { if s.iter().any(|(p, x)| p[0] == p[1] && (*x == -1) != z.plane.contains(p)) { continue; } let (mut a, mut a2) = (0, 0); for (i, p) in c.half.iter().enumerate() { if s[p] == -1 { a += 1 << i; } if s[&[p[1], p[0], p[2]]] == -1 { a2 += 1 << i; } }
            let y: BigInt = z.rows[a].iter().zip(&z.rows[a2]).map(|(x, y)| x * y).sum(); tot -= Q::new(y, BigInt::one() << (2 * e.fb)) / &v; } } }
    tot / Q::from_integer(96.into())
}
/// (C_lin, C_flag): sum |h_E| |E| of the diagonal rows (numerics/diagcert.md, section 3)
pub fn constants(c: &Diag) -> (Q, Q) {
    let b = &c.long.base; let mut h: BTreeMap<(P3, P3), BigInt> = BTreeMap::new();
    for r in c.long.rows.iter().filter(|r| r.kind == Kind::Diag) { for (x, u) in &r.f { for (y, v) in &r.f { let z = theta(*y); if *x != z { *h.entry((*x.min(&z), *x.max(&z))).or_insert_with(BigInt::zero) += u * v; } } } }
    let lin = Q::new(h.values().map(|x| x.abs()).sum::<BigInt>() * 2, BigInt::one() << (2 * c.long.ff));
    // H_flag = prod_{inner} (1 + s_i)/2 * g(shell), g(b) = r^(-e(+, b)) Z(b); e(+, b) = 6 + sum of the degrees of the plus sites
    let w = Win::new(); let t = tab(c, &w); let deg: Vec<u32> = (0..NS).map(|j| w.bonds.iter().filter(|x| x.0 == NI + j || x.1 == NI + j).count() as u32).collect(); let pw: Vec<BigInt> = (0..=36u32).map(|e| b.q.pow(e) * b.p.pow(36 - e)).collect();
    let mut g: Vec<BigInt> = (0..1u32 << NS).into_par_iter().map(|x| match t.at(x) { None => BigInt::zero(), Some(y) => y * &pw[(6 + (0..NS).filter(|j| (x >> j) & 1 == 0).map(|j| deg[j]).sum::<u32>()) as usize] }).collect();
    for k in 0..NS { g.par_chunks_mut(2 << k).for_each(|v| { let (a, b) = v.split_at_mut(1 << k); for (x, y) in a.iter_mut().zip(b) { let d = &*x - &*y; *x += &*y; *y = d; } }); }
    let s: BigInt = g.par_iter().enumerate().map(|(m, x)| x.abs() * (2 * m.count_ones() + 7)).sum(); (lin, Q::new(s, b.p.pow(36) << (1 + NS + 2 * b.fb)))
}
/// c0 max(0, -Q'(0)): the constant of the error term c0 max(0, -Q'(0)) / L^3 of the spectral row
pub fn qzero(c: &Diag) -> Q {
    let b = &c.long.base; let s: BigInt = b.qc.iter().map(|x| &x.1 * flagcert::orbit3(x.0).len()).sum(); if !s.is_negative() { return Q::zero(); } let (p2, q2) = (&b.p * &b.p, &b.q * &b.q);
    Q::new((&p2 + &q2) * 2 * -s, (&p2 - &q2) << b.flin)
}
/// the largest |coordinate| of a site used by the diagonal rows (at least 2, the window)
pub fn radius(c: &Diag) -> i32 { c.long.rows.iter().filter(|r| r.kind == Kind::Diag).flat_map(|r| r.f.iter()).flat_map(|x| x.0).map(|x| x.abs()).max().unwrap_or(0).max(2) }
pub fn static_checks(c: &Diag) -> Vec<String> {
    let mut bad = longcert::static_checks(&c.long); bad.retain(|x| x != "Q'(0) >= 0"); /* not needed: see `qzero` */ let w = Win::new(); let mut ck = |x: bool, s: &str| if !x { bad.push(s.to_string()); }; let shell = &w.pos[NI..];
    let mut h = c.half.clone(); h.sort(); ck(h == shell.iter().cloned().filter(|x| x[0] > x[1]).collect::<Vec<_>>(), "halfd = the shell sites with x1 > x2");
    for y in &c.z { ck(y.plane.iter().all(|p| p[0] == p[1] && shell.contains(p)), "Z plane word outside the plane x1 = x2"); }
    let mut k: Vec<(i32, i32)> = c.chi.iter().map(|x| x.0).collect(); k.sort(); let n = k.len(); k.dedup(); ck(k.len() == n && k.iter().all(|x| x.0 >= x.1 && x.1 >= 0 && x.0 + x.1 <= c.long.vdeg), "X keys"); ck(c.chi.is_empty() || c.long.rows.iter().all(|r| r.kind == Kind::Diag), "longcert 3 has F diag lines only");
    bad
}
/// for every shell word b: Z(b)/V(b) at inverse temperature k, and the same with the mirror half complemented (control)  [float]
pub fn zfloat(c: &Diag, k: f64) -> Vec<(f64, f64)> {
    use num_traits::ToPrimitive; let w = Win::new(); let t = tab(c, &w); let den = (2.0 * c.long.base.fb as f64).exp2(); let mm: u32 = t.m.iter().map(|j| 1u32 << j).sum(); let r = (2.0 * k).exp();
    (0..1u32 << NS).into_par_iter().map(|b| { if t.at(b).is_none() { return (0.0, 0.0); } let v: f64 = (0..1u32 << NI).map(|s| { let x = s | (b << NI); r.powi(w.bonds.iter().filter(|&&(i, j)| (x >> i) & 1 == (x >> j) & 1).count() as i32) }).sum(); let f = |b: u32| t.at(b).map_or(0.0, |y| y.to_f64().unwrap()) / den / v; (f(b), f(b ^ mm)) }).collect()
}
pub fn cert(c: &Diag) -> &Cert { &c.long.base }
