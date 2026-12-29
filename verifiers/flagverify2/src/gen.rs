//! `longcert 4`, `longcert 5` (with the deficit row), `longcert 6` (with `H` lines) `longcert 7` (with `R` lines) and `longcert 8` (with `E` lines, all three in src/hline.rs), written from the specification only (any window, planes on sub-windows, exact Green constant).
//! Integer widths: numerics/genverify2.md.
use crate::geom::{key, l1, orbit, signed_perms, sub, Site};
use crate::green;
use crate::hline::{ERow, HPart, HRow, RRow};
use crate::posit::{expand_points, halve, nonneg_sym, Idx, Poly, Stat};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};

pub type Fv = Vec<(Site, BigInt)>;
pub struct Plane { pub name: String, pub inner: Vec<Site>, pub h: Vec<Site>, pub b: Vec<(Vec<Site>, Vec<Vec<i64>>)> }
#[derive(Default)]
pub struct Cert4 {
    pub p: BigInt, pub q: BigInt, pub f: u32, pub h: u32, pub g: u32, pub u: BigInt, pub v: BigInt,
    pub inner: Vec<Site>, pub pk: BTreeMap<[i32; 3], BigInt>, pub fs: Vec<(char, Fv)>, pub t: Vec<(BigInt, Vec<Site>, Vec<Site>)>, pub planes: Vec<Plane>,
    pub v5: bool, pub v6: bool, pub gh: u32, pub hs: Vec<HRow>, pub v7: bool, pub gr: u32, pub rs: Vec<RRow>, pub v8: bool, pub ge: u32, pub es: Vec<ERow>, pub def: Option<Vec<BigRational>>, pub ctab: BTreeMap<(i32, i32), Vec<BigRational>>,
    pub vdeg: i32, pub vk: BTreeMap<[i32; 3], BigInt>, pub xk: BTreeMap<[i32; 2], BigInt>,
}
type R<T> = Result<T, String>;
fn int(s: &str) -> R<BigInt> {
    let d = s.strip_prefix('-').unwrap_or(s);
    if d.is_empty() || !d.bytes().all(|c| c.is_ascii_digit()) { return Err(format!("not an integer: {s}")); }
    Ok(s.parse().unwrap())
}
fn small(s: &str) -> R<i32> { int(s)?.to_i32().filter(|x| x.abs() < 1000).ok_or(format!("out of range: {s}")) }
fn site(s: &str) -> R<Site> { let v: Vec<i32> = s.split(',').map(small).collect::<R<_>>()?; if v.len() == 3 { Ok((v[0], v[1], v[2])) } else { Err(format!("not a site: {s}")) } }
/// sites of the `R` lines: |coordinate| <= 1000 (check 16)
fn rsite(s: &str) -> R<Site> { let v: Vec<i32> = s.split(',').map(|x| int(x)?.to_i32().filter(|y| y.abs() <= 1000).ok_or(format!("check 16: coordinate above 1000 in absolute value: {x}"))).collect::<R<_>>()?; if v.len() == 3 { Ok((v[0], v[1], v[2])) } else { Err(format!("not a site: {s}")) } }
fn set(s: &str) -> R<Vec<Site>> {
    if s == "-" { return Ok(vec![]); }
    let v: Vec<Site> = s.split('/').map(site).collect::<R<_>>()?;
    if v.iter().collect::<BTreeSet<_>>().len() != v.len() { return Err(format!("repeated site in {s}")); }
    Ok(v)
}
pub fn parse(text: &str) -> R<Cert4> {
    let mut lines = text.lines().map(|l| l.split_whitespace().collect::<Vec<_>>()).filter(|l| !l.is_empty() && !l[0].starts_with('#'));
    let mut c = Cert4::default();
    match lines.next().as_deref() { Some(["longcert", "4"]) => {}, Some(["longcert", "5"]) => c.v5 = true, Some(["longcert", "6"]) => (c.v5, c.v6) = (true, true), Some(["longcert", "7"]) => (c.v5, c.v6, c.v7) = (true, true, true), Some(["longcert", "8"]) => (c.v5, c.v6, c.v7, c.v8) = (true, true, true, true), _ => return Err("not a longcert 4, 5, 6, 7 or 8 file".into()) }
    let mut once: BTreeMap<&str, u32> = BTreeMap::new();
    while let Some(l) = lines.next() {
        let need = |n: usize| if l.len() == n { Ok(()) } else { Err(format!("wrong number of fields: {}", l[0])) };
        let ex = |s: &str| -> R<u32> { int(s)?.to_u32().filter(|x| *x <= 200).ok_or("exponent".to_string()) };
        if ["r", "flin", "fb", "ff", "vdeg", "claim", "inner"].contains(&l[0]) || c.v6 && l[0] == "fh" || c.v7 && l[0] == "fg" || c.v8 && l[0] == "fe" { *once.entry(l[0]).or_default() += 1; }
        match l[0] {
            "r" => { need(3)?; c.p = int(l[1])?; c.q = int(l[2])?; }
            "claim" => { need(3)?; c.u = int(l[1])?; c.v = int(l[2])?; }
            "flin" => { need(2)?; c.f = ex(l[1])?; }
            "fb" => { need(2)?; c.h = ex(l[1])?; }
            "ff" => { need(2)?; c.g = ex(l[1])?; }
            "vdeg" => { need(2)?; c.vdeg = ex(l[1])? as i32; if c.vdeg > 24 { return Err("vdeg outside the supported range".into()); } }
            "inner" => { need(2)?; c.inner = set(l[1])?; }
            "P" => {
                need(3)?;
                let k = site(l[1])?; let k = [k.0, k.1, k.2];
                if !(k[0] >= k[1] && k[1] >= k[2] && k[2] >= 0) { return Err(format!("P key not sorted {k:?}")); }
                if c.pk.insert(k, int(l[2])?).is_some() { return Err(format!("P key twice {k:?}")); }
            }
            "F" => {
                let k = match l.get(1) { Some(&"diag") => 'D', Some(&"e") => 'e', Some(&"d") => 'd', _ => return Err("F kind".into()) };
                let v: Fv = l[2..].iter().map(|x| { let (a, b) = x.split_once(':').ok_or("F entry")?; Ok((site(a)?, int(b)?)) }).collect::<R<_>>()?;
                if v.iter().map(|x| x.0).collect::<BTreeSet<_>>().len() != v.len() { return Err("F site twice".into()); }
                c.fs.push((k, v));
            }
            "T" => { need(4)?; c.t.push((int(l[1])?, set(l[2])?, set(l[3])?)); }
            "plane" => {
                need(4)?;
                if !["x", "y", "z", "xy", "yz", "xz"].contains(&l[1]) || c.planes.iter().any(|p| p.name == l[1]) { return Err(format!("plane {}", l[1])); }
                c.planes.push(Plane { name: l[1].into(), inner: set(l[2])?, h: set(l[3])?, b: vec![] });
            }
            "B" => {
                need(3)?;
                let k = small(l[2])?; if k < 1 { return Err("B width".into()); }
                let pl = c.planes.last_mut().ok_or("B before plane")?;
                let mut s = set(l[1])?; s.sort();
                if pl.b.iter().any(|x| x.0 == s) { return Err("B set twice".into()); }
                if pl.h.len() > 14 { return Err("H too long".into()); }
                let mut rows = vec![];
                for _ in 0..1usize << pl.h.len() {
                    let r = lines.next().ok_or("B rows missing")?;
                    if r.len() != k as usize { return Err(format!("B row of length {} instead of {k}", r.len())); }
                    rows.push(r.iter().map(|x| int(x)?.to_i64().filter(|y| y.abs() < 1 << 40).ok_or("B entry too large".to_string())).collect::<R<Vec<i64>>>()?);
                }
                pl.b.push((s, rows));
            }
            "V" => { need(3)?; let k = site(l[1])?; if c.vk.insert([k.0, k.1, k.2], int(l[2])?).is_some() { return Err(format!("V key twice {k:?}")); } }
            "X" => {
                need(3)?;
                let (a, b) = l[1].split_once(',').ok_or("X key")?;
                let k = [small(a)?, small(b)?];
                if c.xk.insert(k, int(l[2])?).is_some() { return Err(format!("X key twice {k:?}")); }
            }
            "def" if c.v5 => {
                need(12)?;
                let fr = |s: &str| -> R<BigRational> { let (a, b) = s.split_once('/').unwrap_or((s, "1")); let (a, b) = (int(a)?, int(b)?); if b.is_positive() { Ok(BigRational::new(a, b)) } else { Err(format!("denominator in {s}")) } };
                if c.def.replace(l[1..].iter().map(|x| fr(x)).collect::<R<_>>()?).is_some() { return Err("def twice".into()); }
            }
            "ctab" if c.v5 => {
                need(4)?;
                let k = (small(l[1])?, small(l[2])?);
                if ![(1, 1), (1, 2), (2, 2)].contains(&k) { return Err(format!("ctab {k:?}")); }
                let d = BigInt::one() << ex(l[3])?;
                let r = lines.next().ok_or("ctab row missing")?;
                if r.len() != 1024 { return Err(format!("ctab row of length {}", r.len())); }
                if c.ctab.insert(k, r.iter().map(|x| Ok(BigRational::new(int(x)?, d.clone()))).collect::<R<_>>()?).is_some() { return Err(format!("ctab {k:?} twice")); }
            }
            "fh" if c.v6 => { need(2)?; c.gh = ex(l[1])?; }
            "H" if c.v6 => {
                let n = *l.get(1).ok_or("H plane")?;
                if !["x", "y", "z", "xy", "yz", "xz"].contains(&n) { return Err(format!("H plane {n}")); }
                let f = l[2..].iter().map(|x| { let (a, b) = x.split_once(':').ok_or("H entry")?;
                    if a == "-" { return Err("check 13: empty set in an H line".into()); }
                    let mut v = set(a).map_err(|e| format!("check 13: {e}"))?; v.sort(); Ok((v, int(b)?)) }).collect::<R<_>>()?;
                c.hs.push(HRow { plane: n.into(), f });
            }
            "fg" if c.v7 => { need(2)?; c.gr = ex(l[1])?; }
            "R" if c.v7 => { need(4)?; let mut b: Vec<Site> = if l[2] == "-" { vec![] } else { l[2].split('/').map(rsite).collect::<R<_>>()? }; b.sort(); c.rs.push(RRow { x: rsite(l[1])?, b, l: int(l[3])? }); }
            "fe" if c.v8 => { need(2)?; c.ge = ex(l[1])?; }
            "E" if c.v8 => {
                let f = l[1..].iter().map(|x| { let (a, b) = x.split_once(':').ok_or("check 17: E entry")?;
                    if a == "-" { return Err("check 17: empty set in an E line".into()); }
                    let mut v: Vec<Site> = a.split('/').map(|s| rsite(s).map_err(|e| e.replace("check 16", "check 17"))).collect::<R<_>>()?; v.sort(); Ok((v, int(b)?)) }).collect::<R<_>>()?;
                c.es.push(ERow { f });
            }
            w => return Err(format!("unknown keyword {w}")),
        }
    }
    for k in ["r", "flin", "fb", "ff", "vdeg", "claim", "inner"] { if once.get(k) != Some(&1) { return Err(format!("line {k} must occur once")); } }
    if once.get("fh").copied().unwrap_or(0) != !c.hs.is_empty() as u32 { return Err("check 13: fh must occur once if there is an H line, otherwise never".into()); }
    if once.get("fg").copied().unwrap_or(0) != !c.rs.is_empty() as u32 { return Err("check 16: fg must occur once if there is an R line, otherwise never".into()); }
    if once.get("fe").copied().unwrap_or(0) != !c.es.is_empty() as u32 { return Err("check 17: fe must occur once if there is an E line, otherwise never".into()); }
    if c.ctab.len() != if c.def.is_some() { 3 } else { 0 } { return Err("check 9: def and ctab lines do not match".into()); }
    if c.inner.is_empty() { return Err("inner empty".into()); }
    // vdeg may stand after the keys
    for k in c.vk.keys() { if k[0] < 0 || k[2] < 0 || k[1] < k[2] || k[0] + k[1] + k[2] > c.vdeg { return Err(format!("check 1: V key {k:?}")); } }
    for k in c.xk.keys() { if k[1] < 0 || k[0] < k[1] || k[0] + k[1] > c.vdeg { return Err(format!("check 1: X key {k:?}")); } }
    Ok(c)
}

pub fn neighbours(x: Site) -> [Site; 6] { [(x.0 + 1, x.1, x.2), (x.0 - 1, x.1, x.2), (x.0, x.1 + 1, x.2), (x.0, x.1 - 1, x.2), (x.0, x.1, x.2 + 1), (x.0, x.1, x.2 - 1)] }
/// bits 0..ns: shell sites, then inner sites, each in lexicographic order; bit 1 = spin -1
pub struct Win { pub sites: Vec<Site>, pub ns: usize, pub bonds: Vec<(usize, usize)>, ein: Vec<u32>, nb: Vec<u32> }
impl Win {
    pub fn new(inner: &[Site], shell_bonds: bool) -> Win {
        let i: BTreeSet<Site> = inner.iter().copied().collect();
        let s: BTreeSet<Site> = i.iter().flat_map(|x| neighbours(*x)).filter(|x| !i.contains(x)).collect();
        let (ns, ni) = (s.len(), i.len());
        let sites: Vec<Site> = s.into_iter().chain(i).collect();
        let mut bonds = vec![];
        for a in 0..sites.len() { for b in a + 1..sites.len() { if l1(sub(sites[a], sites[b])) == 1 && (b >= ns || shell_bonds) { bonds.push((a, b)); } } }
        let ein = (0..1u32 << ni).map(|c| bonds.iter().filter(|(a, b)| *a >= ns && (c >> (a - ns) ^ c >> (b - ns)) & 1 == 0).count() as u32).collect();
        let nb = (ns..sites.len()).map(|j| bonds.iter().filter(|(a, b)| *a < ns && *b == j).map(|(a, _)| 1u32 << a).sum()).collect();
        Win { sites, ns, bonds, ein, nb }
    }
    pub fn ix(&self, s: Site) -> Option<usize> { self.sites.iter().position(|x| *x == s) }
    /// satisfied bonds for all inner words
    pub fn energies(&self, b: u32, out: &mut [u8]) {
        let extra = self.bonds.iter().filter(|(x, y)| *y < self.ns && (b >> x ^ b >> y) & 1 == 0).count() as u32;
        let t: Vec<[u32; 2]> = self.nb.iter().map(|m| { let k = (b & m).count_ones(); [m.count_ones() - k, k] }).collect();
        for (c, o) in out.iter_mut().enumerate() { *o = (extra + self.ein[c] + t.iter().enumerate().map(|(i, t)| t[c >> i & 1]).sum::<u32>()) as u8; }
    }
    /// isometries of Z^3 that map the inner set onto itself, as permutations of the shell bits, and as maps
    pub fn group(&self) -> (Vec<Vec<usize>>, Vec<Box<dyn Fn(Site) -> Site + Send + Sync>>) {
        let inn: BTreeSet<Site> = self.sites[self.ns..].iter().copied().collect();
        let a0 = *inn.iter().next().unwrap();
        let (mut ps, mut ms): (Vec<Vec<usize>>, Vec<Box<dyn Fn(Site) -> Site + Send + Sync>>) = (vec![], vec![]);
        for g in signed_perms() { for t in &inn {
            let d = sub(*t, g(a0)); // the translation that takes g(a0) to t
            let (p, q, r) = (g((1, 0, 0)), g((0, 1, 0)), g((0, 0, 1)));
            let m = move |x: Site| (x.0 * p.0 + x.1 * q.0 + x.2 * r.0 + d.0, x.0 * p.1 + x.1 * q.1 + x.2 * r.1 + d.1, x.0 * p.2 + x.1 * q.2 + x.2 * r.2 + d.2);
            if inn.iter().map(|x| m(*x)).collect::<BTreeSet<_>>() == inn {
                ps.push(self.sites[..self.ns].iter().map(|x| self.ix(m(*x)).filter(|i| *i < self.ns).unwrap()).collect());
                ms.push(Box::new(m));
            }
        } }
        (ps, ms)
    }
}
/// tables that apply a permutation of bits to a word
struct Mv(Vec<[Vec<u32>; 2]>, u32);
impl Mv {
    fn new(ps: &[Vec<usize>], n: usize) -> Mv {
        let half = n.div_ceil(2);
        let t = |p: &Vec<usize>, lo: usize, k: usize| (0..1u32 << k).map(|x| (0..k).map(|i| (x >> i & 1) << p[lo + i]).sum()).collect::<Vec<u32>>();
        Mv(ps.iter().map(|p| [t(p, 0, half), t(p, half, n - half)]).collect(), half as u32)
    }
    fn images(&self, b: u32, full: u32) -> impl Iterator<Item = u32> + '_ {
        let (l, h) = ((b & ((1 << self.1) - 1)) as usize, (b >> self.1) as usize);
        self.0.iter().flat_map(move |t| { let x = t[0][l] | t[1][h]; [x, full ^ x] })
    }
}
pub fn theta(n: &str, y: Site) -> Site { match n { "x" => (-y.0, y.1, y.2), "y" => (y.0, -y.1, y.2), "z" => (y.0, y.1, -y.2), "xy" => (y.1, y.0, y.2), "yz" => (y.0, y.2, y.1), "xz" => (y.2, y.1, y.0), _ => unreachable!() } }
pub fn side(n: &str, y: Site) -> i32 { match n { "x" => y.0, "y" => y.1, "z" => y.2, "xy" => y.0 - y.1, "yz" => y.1 - y.2, "xz" => y.0 - y.2, _ => unreachable!() } }

/// checks 1, 3, 4, 5
pub fn structure(c: &Cert4) -> R<String> {
    if !(c.p > c.q && c.q.is_positive()) { return Err("check 1: p > q > 0".into()); }
    if !(c.u.is_positive() && c.v.is_positive()) { return Err("check 1/8: claim not positive".into()); }
    let w = Win::new(&c.inner, false);
    for k in c.pk.keys() { if k[0] > 0 && pairs(&w, *k).is_empty() { return Err(format!("check 1: P key {k:?} is no displacement in W")); } }
    let gs = signed_perms();
    for (n, a, b) in &c.t {
        if a.is_empty() || a.len() % 2 != 0 || a.len() != b.len() || a.iter().chain(b).any(|x| w.ix(*x).is_none()) { return Err(format!("check 3: T {n} sets")); }
        let bs: BTreeSet<Site> = b.iter().copied().collect();
        if !gs.iter().any(|g| b.iter().any(|t| { let d = sub(*t, g(a[0])); a.iter().map(|x| { let y = g(*x); (y.0 + d.0, y.1 + d.1, y.2 + d.2) }).collect::<BTreeSet<_>>() == bs })) { return Err(format!("check 3: T {n} not isometric {a:?} {b:?}")); }
    }
    for (k, f) in &c.fs { if f.iter().any(|(y, _)| if *k == 'D' { y.0 < y.1 } else { y.0 < 0 }) { return Err(format!("check 4: F {k} site on the wrong side")); } }
    crate::hline::check(&c.hs)?;
    crate::hline::check16(&c.rs)?;
    crate::hline::check17(&c.es)?;
    let (_, gi) = w.group();
    for p in &c.planes {
        let e = |m: &str| Err(format!("check 5: plane {}: {m}", p.name));
        let inn: BTreeSet<Site> = p.inner.iter().copied().collect();
        if inn.is_empty() || inn.iter().any(|x| !c.inner.contains(x)) { return e("I' not in I"); }
        let s = Win::new(&p.inner, false);
        if s.sites.iter().any(|x| w.ix(*x).is_none()) { return e("S' not in W"); }
        if inn.iter().map(|x| theta(&p.name, *x)).collect::<BTreeSet<_>>() != inn { return e("theta does not preserve I'"); }
        if gi.iter().any(|g| inn.iter().map(|x| g(*x)).collect::<BTreeSet<_>>() != inn) { return e("Gamma(I) does not preserve I'"); }
        if s.bonds.iter().any(|(a, b)| side(&p.name, s.sites[*a]) * side(&p.name, s.sites[*b]) < 0) { return e("bond across"); }
        let h: BTreeSet<Site> = p.h.iter().copied().collect();
        let half = |sg: i32| s.sites[..s.ns].iter().copied().filter(|x| side(&p.name, *x) * sg > 0).collect::<BTreeSet<_>>();
        if h != half(1) && h != half(-1) { return e("H is not a half of the shell"); }
        for (cs, _) in &p.b { if cs.iter().any(|x| side(&p.name, *x) != 0 || !s.sites[..s.ns].contains(x)) { return e("C not in the plane"); } }
    }
    Ok(format!("|I| = {}, |S| = {}, bonds {}, |Gamma(I)| = {}; T rows {}, F rows {}, blocks {:?}", c.inner.len(), w.ns, w.bonds.len(), 2 * gi.len(), c.t.len(), c.fs.len(), c.planes.iter().map(|p| (p.name.as_str(), 2 * Win::new(&p.inner, false).group().0.len(), p.b.len())).collect::<Vec<_>>()))
}
pub fn pairs(w: &Win, k: [i32; 3]) -> Vec<(usize, usize)> { let n = w.sites.len(); (0..n).flat_map(|i| (i + 1..n).map(move |j| (i, j))).filter(|(i, j)| key(sub(w.sites[*i], w.sites[*j])) == k).collect() }

type Pts = BTreeMap<Site, BigInt>;
/// the points of the plane whose sorted absolute values are (a, b)
fn plane_points(a: i32, b: i32) -> BTreeSet<(i32, i32)> { [(a, b), (b, a)].into_iter().flat_map(|(a, b)| [(a, b), (-a, b), (a, -b), (-a, -b)]).collect() }
/// w at every point, from the V lines, numerators over 2^f
pub fn v_points(c: &Cert4) -> Pts {
    let mut m = Pts::new();
    for (k, x) in &c.vk { for (a, b) in plane_points(k[1], k[2]) { for n in BTreeSet::from([k[0], -k[0]]) { assert!(m.insert((n, a, b), x.clone()).is_none()); } } }
    m
}
/// A = t W + (1 - t^2) chi_X as sum of c * t^e T_|z1|(X2) T_|z2|(X3) over keys (e, z1, z2), numerators over 2^f
pub fn a_terms(c: &Cert4) -> Pts {
    let mut m = Pts::new();
    for (y, x) in v_points(c) { *m.entry((y.0.abs() + 1, y.1, y.2)).or_default() += x; }
    for (k, x) in &c.xk { for (a, b) in plane_points(k[0], k[1]) { *m.entry((0, a, b)).or_default() += x; *m.entry((2, a, b)).or_default() -= x; } }
    m
}
pub fn a_poly(c: &Cert4) -> (Idx, Poly) { let ix = Idx::with(c.vdeg as usize + 2); let p = expand_points(&ix, &a_terms(c), true); (ix, p) }
/// check 7 on [0,1] x [-1,1]^2, t = (u + 1)/2
pub fn check7(c: &Cert4, threads: usize) -> Stat { let (ix, p) = a_poly(c); nonneg_sym(&ix, &halve(&ix, &p, 0, true), threads, 5_000_000, 1) }
/// (w_A + w_D, chi_F(0,0)), numerators over 2^(2g)
/// the F lines are shared out over `th` threads (line i to thread i mod th); exact integers, so the sum does not depend on th
pub fn w_points(c: &Cert4, th: usize) -> (Pts, BigInt) {
    let th = th.max(1);
    let mut parts = std::thread::scope(|s| { let h: Vec<_> = (0..th).map(|t| s.spawn(move || w_part(c.fs.iter().skip(t).step_by(th)))).collect(); h.into_iter().map(|h| h.join().unwrap()).collect::<Vec<_>>() }).into_iter();
    let (mut m, mut x0) = parts.next().unwrap();
    for (p, x) in parts { x0 += x; for (y, a) in p { *m.entry(y).or_default() += a; } }
    (m, x0)
}
fn w_part<'a>(lines: impl Iterator<Item = &'a (char, Fv)>) -> (Pts, BigInt) {
    let (mut m, mut x0) = (Pts::new(), BigInt::zero());
    for (k, f) in lines { for (y, a) in f { for (z, b) in f {
        let w = a * b;
        let d = (y.1 - z.1, y.2 - z.2);
        match k {
            'D' => *m.entry((y.0 - z.1, y.1 - z.0, y.2 - z.2)).or_default() += w,
            'e' => { let n = y.0 + z.0 - 1; if n < 0 { if d == (0, 0) { x0 += &w; } } *m.entry((n.abs(), d.0, d.1)).or_default() += w; }
            _ => { let n = y.0 + z.0; *m.entry((n, d.0, d.1)).or_default() += &w; *m.entry((n + 1, d.0, d.1)).or_default() -= w; }
        }
    } } }
    (m, x0)
}
pub struct Spectral { pub pts: Pts, pub unit: BigInt, pub at0: BigRational, pub chi0: BigRational, pub jlo: BigRational, pub jhi: BigRational, pub jstar: BigRational, pub range: i32, pub abs: BigRational }
pub fn spectral(c: &Cert4, table: i32) -> R<Spectral> { assert!(!c.extra()); spectral6(c, table, None, 1) }
/// P1-hat in units 1/(48 * 2^e * d), e = 2g + f, or more if the H, R and E lines need it, d = 1 without R and E lines; J enclosed; J* = the upper end rounded up to a multiple of 2^-60
pub fn spectral6(c: &Cert4, table: i32, hp: Option<&HPart>, th: usize) -> R<Spectral> {
    let e = (2 * c.g + c.f).max(hp.map_or(0, |h| h.bits));
    let d = hp.map_or(BigInt::one(), |h| h.den.clone());
    let unit: BigInt = (&d * 48) << e;
    let (w, x0) = w_points(c, th);
    let mut pts = Pts::new();
    for (k, p) in &c.pk { for y in orbit(*k) { *pts.entry(y).or_default() += (p * 48 * &d) << (e - c.f); } }
    let gs = signed_perms();
    for (y, x) in &w { let x = (x * &d) << (e - 2 * c.g); for g in &gs { *pts.entry(g(*y)).or_default() += &x; } }
    for (y, x) in &v_points(c) { let x = (x * &d) << (e - c.f); for g in &gs { *pts.entry(g(*y)).or_default() += &x; } }
    if let Some(h) = hp { for (y, x) in h.points() { *pts.entry(y).or_default() += x << (e - h.bits); } }
    pts.retain(|_, x| !x.is_zero());
    let gr = green::green(table as usize, &green::Rule::default());
    let gr: BTreeMap<_, _> = gr.iter().map(|(k, v)| (*k, v.bounds())).collect();
    let one = BigInt::one() << green::PR;
    let gi: BTreeMap<_, _> = gr.iter().map(|(k, (a, b))| (*k, ((a * &one).to_integer(), (b * &one).to_integer()))).collect();
    let (mut lo, mut hi) = (BigInt::zero(), BigInt::zero());
    for (y, x) in &pts {
        let (a, b) = gi.get(&key(*y)).ok_or(format!("no enclosure of Gamma at {y:?}, |y|_1 = {}", l1(*y)))?;
        if a > b { return Err(format!("empty enclosure of Gamma at {y:?}")); }
        if x.is_positive() { lo += x * a; hi += x * b; } else { lo += x * b; hi += x * a; }
    }
    let chi0 = BigRational::new(x0, BigInt::one() << (2 * c.g)) + BigRational::new(c.xk.get(&[0, 0]).cloned().unwrap_or_default(), BigInt::one() << c.f);
    let (jlo, jhi) = (BigRational::new(lo, &unit * &one) + &chi0, BigRational::new(hi, &unit * &one) + &chi0);
    let s60: BigInt = BigInt::one() << 60;
    let jstar = BigRational::new((&jhi * BigRational::from(s60.clone())).ceil().to_integer(), s60);
    if &jstar - &jlo > BigRational::new(1.into(), 1_000_000_000.into()) { return Err("J* - J <= 10^-9 is not proved: enclosures of Gamma too wide".into()); }
    Ok(Spectral { at0: BigRational::new(pts.values().sum(), unit.clone()), abs: BigRational::new(pts.values().map(|x| x.abs()).sum(), unit.clone()), range: pts.keys().map(|y| l1(*y)).max().unwrap_or(0), pts, unit, chi0, jlo, jhi, jstar })
}
pub fn check6(s: &Spectral, threads: usize) -> Stat { let ix = Idx::with(s.range.max(15) as usize); nonneg_sym(&ix, &expand_points(&ix, &s.pts, false), threads, 4_000_000, 0) }

fn par<T: Send, F: Fn(usize) -> T + Sync>(n: usize, th: usize, f: F) -> Vec<T> {
    let mut out: Vec<Option<T>> = (0..n).map(|_| None).collect();
    let ch = n.div_ceil(th);
    std::thread::scope(|s| for (t, o) in out.chunks_mut(ch).enumerate() { let f = &f; s.spawn(move || o.iter_mut().enumerate().for_each(|(i, x)| *x = Some(f(t * ch + i)))); });
    out.into_iter().map(|x| x.unwrap()).collect()
}
/// 2^(2h) |Gamma(I')| Y-bar for all words b' of the sub-window
fn y_table(p: &Plane, s: &Win, th: usize) -> R<Vec<i128>> {
    let ix = |x: Site| s.ix(x).unwrap();
    let mut raw = vec![0i128; 1 << s.ns];
    let hl: Vec<usize> = p.h.iter().map(|x| ix(*x)).collect();
    let hr: Vec<usize> = p.h.iter().map(|x| ix(theta(&p.name, *x))).collect();
    let spread = |v: &[usize], a: usize| v.iter().enumerate().map(|(i, j)| (a >> i & 1) << j).sum::<usize>();
    let n = 1usize << p.h.len();
    for (cs, b) in &p.b {
        let base: usize = cs.iter().map(|x| 1usize << ix(*x)).sum();
        let rows = par(n, th, |a| (0..n).map(|a2| b[a].iter().zip(&b[a2]).map(|(x, y)| *x as i128 * *y as i128).sum::<i128>()).collect::<Vec<_>>());
        for a in 0..n { for a2 in 0..n { raw[base | spread(&hl, a) | spread(&hr, a2)] = rows[a][a2]; } }
    }
    let mv = Mv::new(&s.group().0, s.ns);
    let full = (1u32 << s.ns) - 1;
    Ok(par(1 << s.ns, th, |b| mv.images(b as u32, full).map(|x| raw[x as usize]).sum()))
}
impl Cert4 { pub fn extra(&self) -> bool { !self.hs.is_empty() || !self.rs.is_empty() || !self.es.is_empty() } }
pub struct Out { pub min: BigRational, pub alpha: BigRational, pub beta: BigRational, pub arg: u32, pub fail: usize, pub words: usize, pub orbits: usize, pub sum_ok: bool, pub bits: u64, pub win: Win, eval: Eval }
struct Eval { del: Option<(Vec<BigInt>, BigInt)>, x: Vec<BigInt>, h: Vec<BigInt>, v: Vec<BigInt>, xden: BigInt, np: i64, c0: BigRational }
impl Out {
    /// margin(b) = alpha - beta J*
    pub fn affine(&self, b: u32) -> (BigRational, BigRational) {
        let (e, b) = (&self.eval, b as usize);
        (BigRational::new(e.x[b].clone(), &e.xden * &e.v[b]) + self.deficit(b as u32), &e.c0 - BigRational::new(&e.h[b] * 2, &e.v[b] * e.np))
    }
}
impl Out {
    /// lower bound of the mean of Delta over Gamma(I)
    pub fn deficit(&self, b: u32) -> BigRational { match &self.eval.del { Some((d, den)) => BigRational::new(d[b as usize].clone(), den * &self.eval.v[b as usize]), None => BigRational::zero() } }
}
impl Out { pub fn direct_margin(&self, b: u32, j: &BigRational) -> BigRational { let (p, q) = self.affine(b); p - q * j } }
/// the deficit term: the tables as polynomials on the window, and the enclosures of S_i
pub type Deficit = (Vec<crate::drow::Poly>, Vec<(BigRational, BigRational)>);
pub fn margins(c: &Cert4, j: &BigRational, th: usize, shell_bonds: bool) -> R<Out> { margins5(c, j, th, shell_bonds, None) }
/// check 8. `shell_bonds`: wrong count, for a control only
pub fn margins5(c: &Cert4, j: &BigRational, th: usize, shell_bonds: bool, def: Option<&Deficit>) -> R<Out> { assert!(!c.extra()); margins6(c, j, th, shell_bonds, def, None) }
pub fn margins6(c: &Cert4, j: &BigRational, th: usize, shell_bonds: bool, def: Option<&Deficit>, hp: Option<&HPart>) -> R<Out> {
    let w = Win::new(&c.inner, shell_bonds);
    let (ns, ni, nb) = (w.ns, w.sites.len() - w.ns, w.bonds.len());
    let full = (1u32 << ns) - 1;
    // sparse polynomial of the P and T rows, integer coefficients over den
    let ps: Vec<_> = c.pk.iter().filter(|x| x.0[0] > 0).map(|(k, p)| (pairs(&w, *k), p * orbit(*k).len())).collect();
    let l = ps.iter().fold(BigInt::one(), |a, p| a.lcm(&p.0.len().into()));
    let l = hp.iter().flat_map(|h| &h.poly).fold(l, |a, p| a.lcm(&p.1.into()));
    let d = hp.map_or(BigInt::one(), |h| h.den.clone()); // the common denominator of c1, c3, c5 and the powers of 2a
    let (lh, l) = (l.clone(), l * d); // l: everything but the H and R part; lh = l/d: that part, whose numerators contain d
    let e = c.f.max(hp.map_or(0, |h| h.bits)); // den = l 2^e
    let den: BigInt = &l << e;
    let mut co: BTreeMap<u32, BigInt> = BTreeMap::new();
    for (v, p) in &ps { for (i, j) in v { *co.entry(1 << i | 1 << j).or_default() += (p * (&l / v.len())) << (e - c.f); } }
    if let Some(p) = c.pk.get(&[0; 3]) { *co.entry(0).or_default() += (p * &l) << (e - c.f); }
    let mask = |a: &[Site]| a.iter().map(|x| 1u32 << w.ix(*x).unwrap()).sum::<u32>();
    for (t, a, b) in &c.t { *co.entry(mask(a)).or_default() += (t * &l) << (e - c.f); *co.entry(mask(b)).or_default() -= (t * &l) << (e - c.f); }
    // - U_H - R
    if let Some(h) = hp { for (x, n, v) in &h.poly { let x = (x * (&lh / n)) << (e - h.bits); for m in v { *co.entry(*m).or_default() -= &x; } } *co.entry(0).or_default() -= (&h.charge * &lh) << (e - h.bits); }
    let bits = (co.values().map(|x| x.abs()).sum::<BigInt>() << ni).bits();
    // pieces of 2^64: x = sum of digits 2^(64 i), the last digit signed; every sweep below stays inside i128
    let np64 = if bits <= 125 { 1 } else { bits.saturating_sub(125).div_ceil(64) as usize + 1 };
    let lowd = (BigInt::one() << 64) - 1;
    let co: Vec<Vec<(u32, i128)>> = (0..np64).map(|i| co.iter().map(|(m, x)| { let y: BigInt = x >> (64 * i); (*m, (if i + 1 < np64 { y & &lowd } else { y }).to_i128().unwrap()) }).filter(|x| x.1 != 0).collect()).collect();
    for p in &co { if (p.iter().map(|x| BigInt::from(x.1.abs())).sum::<BigInt>() << ni).bits() > 125 { return Err("i128 too small".into()); } }
    let nn: Vec<u32> = pairs(&w, [1, 0, 0]).iter().map(|(i, j)| 1 << i | 1 << j).collect();
    let pw: Vec<BigInt> = (0..=nb).map(|e| num_traits::pow(c.p.clone(), e) * num_traits::pow(c.q.clone(), nb - e)).collect();
    // sub-windows
    struct Sb { y: Vec<i128>, v: Vec<BigInt>, from: Vec<usize>, extra: Vec<usize>, grp: usize, nb: usize }
    let mut subs = vec![];
    for p in &c.planes {
        let s = Win::new(&p.inner, shell_bonds && p.inner.len() == c.inner.len());
        let y = y_table(p, &s, th)?;
        let k = s.bonds.len();
        let q: Vec<BigInt> = (0..=k).map(|e| num_traits::pow(c.p.clone(), e) * num_traits::pow(c.q.clone(), k - e)).collect();
        let v = par(1 << s.ns, th, |b| { let mut e = vec![0u8; 1 << (s.sites.len() - s.ns)]; s.energies(b as u32, &mut e); let mut n = vec![0u32; k + 1]; e.iter().for_each(|x| n[*x as usize] += 1); n.iter().zip(&q).map(|(a, b)| b * *a).sum::<BigInt>() });
        let from = s.sites[..s.ns].iter().map(|x| w.ix(*x).unwrap()).collect();
        // inner sites of W that are not inner sites of the sub-window
        let extra = (0..ni).filter(|i| !p.inner.contains(&w.sites[ns + i])).collect();
        subs.push(Sb { grp: 2 * s.group().0.len(), nb: k, y, v, from, extra });
    }
    let grp = subs.iter().fold(1usize, |a, s| a.lcm(&s.grp));
    let qk = |k: usize| num_traits::pow(c.q.clone(), k);
    // blocks of 2^lb words; for each word: x = q^nb V (L_A - sum U) * den * 2^(2h) * grp, h = q^nb V sum E_b[bond], v = q^nb V
    let lb = 12.min(ns);
    let blocks = par_dyn(1usize << (ns - lb), th, |hi| {
        let ni2 = 1usize << ni;
        let hb = (hi as u32) << lb;
        let mut parts: Vec<Vec<i128>> = co.iter().map(|co| {
        let mut a = vec![0i128; ni2 << lb];
        for (m, x) in co { let s = (m & full & hb).count_ones() % 2 == 1; a[((m & ((1 << lb) - 1)) as usize) * ni2 + (m >> ns) as usize] += if s { -x } else { *x }; }
        let mut d = 1;
        while d < 1 << lb { for ch in a.chunks_mut(2 * d * ni2) { let (x, y) = ch.split_at_mut(d * ni2); for (x, y) in x.iter_mut().zip(y) { (*x, *y) = (*x + *y, *x - *y); } } d *= 2; }
        a }).collect();
        let mut e = vec![0u8; ni2];
        (0..1usize << lb).map(|lo| {
            let b = hb | lo as u32;
            for a in &mut parts { let o = &mut a[lo * ni2..(lo + 1) * ni2]; let mut d = 1;
            while d < ni2 { for ch in o.chunks_mut(2 * d) { for i in 0..d { (ch[i], ch[i + d]) = (ch[i] + ch[i + d], ch[i] - ch[i + d]); } } d *= 2; } }
            w.energies(b, &mut e);
            let (mut bk, mut n, mut hk) = (vec![vec![0i128; nb + 1]; parts.len()], vec![0i64; nb + 1], vec![0i64; nb + 1]);
            for s in 0..ni2 {
                let k = e[s] as usize; let cfg = b | (s as u32) << ns;
                for (bk, a) in bk.iter_mut().zip(&parts) { bk[k] += a[lo * ni2 + s]; } n[k] += 1;
                hk[k] += nn.len() as i64 - 2 * nn.iter().filter(|m| (cfg & **m).count_ones() == 1).count() as i64;
            }
            let (mut x, mut h, mut v) = (BigInt::zero(), BigInt::zero(), BigInt::zero());
            for k in 0..=nb { if n[k] != 0 { x += &pw[k] * bk.iter().enumerate().map(|(i, b)| BigInt::from(b[k]) << (64 * i)).sum::<BigInt>(); h += &pw[k] * hk[k]; v += &pw[k] * n[k]; } }
            let mut y = BigInt::zero();
            for sb in &subs {
                // group the inner words of W by the spins outside I': these determine b'
                for t in 0..1usize << sb.extra.len() {
                    let ew: usize = sb.extra.iter().enumerate().map(|(i, j)| (t >> i & 1) << j).sum();
                    let cfg = b | (ew as u32) << ns;
                    let bp: usize = sb.from.iter().enumerate().map(|(i, j)| ((cfg >> j & 1) as usize) << i).sum();
                    if sb.y[bp] == 0 { continue; }
                    let em: usize = sb.extra.iter().map(|j| 1 << j).sum();
                    let mut cnt = vec![0i64; nb + 1];
                    for s in 0..ni2 { if s & em == ew { cnt[e[s] as usize] += 1; } }
                    let z: BigInt = (0..=nb).filter(|k| cnt[*k] != 0).map(|k| &pw[k] * cnt[k]).sum();
                    // z / V' with q^nb and q^nb' cleared; the division must be exact
                    let (qt, rm) = z.div_rem(&sb.v[bp]);
                    assert!(rm.is_zero(), "V' does not divide");
                    y += qt * qk(sb.nb) * sb.y[bp] * (grp / sb.grp);
                }
            }
            (((x * grp) << (2 * c.h)) - y * &den, h, v)
        }).collect::<Vec<_>>()
    });
    let (mut x, mut h, mut v) = (Vec::with_capacity(1 << ns), Vec::with_capacity(1 << ns), Vec::with_capacity(1 << ns));
    for (a, b, d) in blocks.into_iter().flatten() { x.push(a); h.push(b); v.push(d); }
    let (gp, _) = w.group();
    let mv = Mv::new(&gp, ns);
    let go = 2 * gp.len();
    let av = par(1 << ns, th, |b| {
        let (mut s, mut same, mut least) = (BigInt::zero(), true, true);
        for g in mv.images(b as u32, full) { let g = g as usize; s += &x[g]; same &= v[g] == v[b] && h[g] == h[b]; least &= b <= g; }
        (s, same, least)
    });
    if av.iter().any(|a| !a.1) { return Err("V or G(e1) not constant on an orbit".into()); }
    let sum_ok = av.iter().map(|a| &a.0).sum::<BigInt>() == x.iter().sum::<BigInt>() * go;
    let orbits = av.iter().filter(|a| a.2).count();
    let x: Vec<BigInt> = av.into_iter().map(|a| a.0).collect();
    let (p2, q2) = (&c.p * &c.p, &c.q * &c.q);
    let c0 = BigRational::new((&p2 + &q2) * 2, p2 - q2);
    let np = nn.len() as i64;
    let xden: BigInt = (&den * go * grp) << (2 * c.h);
    // margin = [x np + 2 J h xden - c0 J v xden np] / (xden np v); common factor cd = denominators of J and c0 J
    let cj = &c0 * j;
    let cd = cj.denom().lcm(j.denom());
    let (k1, k2, k3): (BigInt, BigInt, BigInt) = (&cd * np, (j * BigRational::from(&cd * &xden * 2)).to_integer(), (&cj * BigRational::from(&cd * &xden * np)).to_integer());
    let mut num = par(1 << ns, th, |b| &x[b] * &k1 + &h[b] * &k2 - &v[b] * &k3);
    let mut kd = &cd * &xden * np;
    let mut del = None;
    if let Some((ps, s)) = def { // margin + (mean over Gamma(I) of n(gb))/(v den)
        if shell_bonds { return Err("no control with shell bonds and the deficit row".into()); }
        let ri = crate::drow::RowInt::new(s, ps);
        let d = crate::drow::expect(&w, (&c.p, &c.q), ps, th, &|b, n, vb| if *vb == v[b as usize] { Some(ri.low(n, vb)) } else { None }).into_iter().collect::<Option<Vec<BigInt>>>().ok_or("V differs")?;
        let d = par(1 << ns, th, |b| mv.images(b as u32, full).map(|g| &d[g as usize]).sum::<BigInt>());
        let dd = &ri.den * go;
        num = par(1 << ns, th, |b| &num[b] * &dd + &kd * &d[b]);
        kd *= &dd;
        del = Some((d, dd));
    }
    let lim = &c.u * &kd;
    let (mut best, mut fail) = (0, 0);
    for b in 0..1usize << ns { if &num[b] * &v[best] < &num[best] * &v[b] { best = b; } if &num[b] * &c.v < &lim * &v[b] { fail += 1; } }
    let min = BigRational::new(num[best].clone(), &kd * &v[best]);
    let mut o = Out { min, alpha: BigRational::zero(), beta: BigRational::zero(), arg: best as u32, fail, words: 1 << ns, orbits, sum_ok, bits, win: w, eval: Eval { del, x, h, v, xden, np, c0 } };
    (o.alpha, o.beta) = o.affine(best as u32);
    if &o.alpha - &o.beta * j != o.min { return Err("affine form disagrees".into()); }
    Ok(o)
}
/// like `par`, but blocks are handed out one by one
pub fn par_dyn<T: Send, F: Fn(usize) -> T + Sync>(n: usize, th: usize, f: F) -> Vec<T> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut all: Vec<(usize, T)> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..th).map(|_| s.spawn(|| { let mut v = vec![]; loop { let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst); if i >= n { return v; } v.push((i, f(i))); } })).collect();
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}
