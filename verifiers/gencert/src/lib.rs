//! Exact verification of a `longcert 4`, `longcert 5` or `longcert 6` file (format: numerics/longdeg.md, sections 3 and 3B; numerics/joint.md, section 4): any window, any list of coordinate or diagonal planes with
//! sub-windows, long-range rows with the sum rule, spectral row with the exact constant sum P1^ Gamma.  Integers and rationals only.
pub mod deficit;
pub mod green;
pub mod hyb;
use diagcert::Diag;
use flagcert::{act, group, key_of, orbit3, show, Cert, P3, Q};
use longcert::{FRow, Kind, Long};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// reflection through the origin plane: x_i -> -x_i, or exchange of x_i and x_j
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Th { Ax(usize), Ex(usize, usize) }
impl Th {
    pub fn parse(s: &str) -> Th { match s { "x" => Th::Ax(0), "y" => Th::Ax(1), "z" => Th::Ax(2), "xy" => Th::Ex(0, 1), "yz" => Th::Ex(1, 2), "xz" => Th::Ex(0, 2), _ => panic!("plane {}", s) } }
    pub fn name(&self) -> &'static str { match self { Th::Ax(0) => "x", Th::Ax(1) => "y", Th::Ax(_) => "z", Th::Ex(0, 1) => "xy", Th::Ex(1, 2) => "yz", Th::Ex(_, _) => "xz" } }
    pub fn act(&self, x: P3) -> P3 { let mut y = x; match *self { Th::Ax(i) => y[i] = -x[i], Th::Ex(i, j) => { y[i] = x[j]; y[j] = x[i]; } } y }
    pub fn side(&self, x: P3) -> i32 { match *self { Th::Ax(i) => x[i], Th::Ex(i, j) => x[i] - x[j] } }
}
/// long-range rows sum_x f_x sigma_x squared: Diag on x1 >= x2 with the exchange of x1, x2; E and D on x1 >= 0: f_x f_y at (x1 + y1 - 1, x' - y'), and at (x1 + y1, .) minus (x1 + y1 + 1, .)
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Fk { Diag, E, D }
impl Fk { pub fn name(&self) -> &'static str { match self { Fk::Diag => "diag", Fk::E => "e", Fk::D => "d" } } }
#[derive(Clone)]
pub struct Block { pub c: Vec<P3>, pub rows: Vec<Vec<BigInt>> }
#[derive(Clone)]
pub struct Plane { pub th: Th, pub inner: Vec<P3>, pub half: Vec<P3>, pub b: Vec<Block> }
#[derive(Clone)]
pub struct Gen {
    pub p: BigInt, pub q: BigInt, pub flin: usize, pub fb: usize, pub ff: usize, pub vdeg: i32, pub claim: Q, pub inner: Vec<P3>, pub pc: Vec<(P3, BigInt)>,
    pub v: Vec<(P3, BigInt)>, pub chi: Vec<((i32, i32), BigInt)>, pub f: Vec<(Fk, Vec<(P3, BigInt)>)>, pub t: Vec<(BigInt, Vec<P3>, Vec<P3>)>, pub planes: Vec<Plane>, pub def: Option<deficit::Def>,
    /// lines H over 2^fh, and their expansion h(c) over hd (`hyb::expand`)
    pub fh: usize, pub h: Vec<hyb::HLine>, pub hx: BTreeMap<hyb::Set, BigInt>,
    /// lines R over 2^fg (`longcert 7`); hd: common denominator of hx (2^(2 fh) without lines R)
    pub fg: usize, pub rl: Vec<hyb::RLine>, pub hd: BigInt,
    /// lines E over 2^ge (`longcert 8`)
    pub ge: usize, pub el: Vec<hyb::ELine>,
}
fn site(s: &str) -> P3 { let c: Vec<i32> = s.split(',').map(|x| x.parse().unwrap()).collect(); assert_eq!(c.len(), 3, "site {}", s); [c[0], c[1], c[2]] }
fn sites(s: &str) -> Vec<P3> { if s == "-" { vec![] } else { s.split('/').map(site).collect() } }
fn int(s: &str) -> BigInt { s.parse().unwrap_or_else(|_| panic!("not an integer: {}", s)) }
impl Gen {
    pub fn parse(txt: &str) -> Gen {
        let mut ls = txt.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')); let head = ls.next().map(|l| l.trim()); assert!(["longcert 4", "longcert 5", "longcert 6", "longcert 7", "longcert 8"].iter().any(|x| head == Some(*x)), "header"); let eight = head == Some("longcert 8"); let seven = eight || head == Some("longcert 7"); let six = seven || head == Some("longcert 6"); let five = six || head == Some("longcert 5"); let mut ct: BTreeMap<(usize, usize), (usize, Vec<BigInt>)> = BTreeMap::new(); let z = BigInt::zero;
        let mut c = Gen { p: z(), q: z(), flin: 0, fb: 0, ff: 0, vdeg: 0, claim: Q::zero(), inner: vec![], pc: vec![], v: vec![], chi: vec![], f: vec![], t: vec![], planes: vec![], def: None, fh: 0, h: vec![], hx: BTreeMap::new(), fg: 0, rl: vec![], hd: BigInt::one(), ge: 0, el: vec![] }; let mut seen: HashMap<String, usize> = HashMap::new();
        while let Some(l) = ls.next() { let f: Vec<&str> = l.split_whitespace().collect(); *seen.entry(f[0].into()).or_insert(0) += 1; let n = |k: usize| assert_eq!(f.len(), k, "fields: {}", l); match f[0] {
            "r" => { n(3); c.p = int(f[1]); c.q = int(f[2]); } "flin" => { n(2); c.flin = f[1].parse().unwrap(); } "fb" => { n(2); c.fb = f[1].parse().unwrap(); } "ff" => { n(2); c.ff = f[1].parse().unwrap(); } "vdeg" => { n(2); c.vdeg = f[1].parse().unwrap(); }
            "claim" => { n(3); c.claim = Q::new(int(f[1]), int(f[2])); } "inner" => { n(2); c.inner = sites(f[1]); } "P" => { n(3); c.pc.push((site(f[1]), int(f[2]))); }
            "V" => { n(3); c.v.push((site(f[1]), int(f[2]))); }
            "X" => { n(3); let k: Vec<i32> = f[1].split(',').map(|x| x.parse().unwrap()).collect(); assert_eq!(k.len(), 2); c.chi.push(((k[0], k[1]), int(f[2]))); }
            "F" => { let k = match f[1] { "diag" => Fk::Diag, "e" => Fk::E, "d" => Fk::D, x => panic!("F {}", x) }; c.f.push((k, f[2..].iter().map(|t| { let (a, b) = t.split_once(':').unwrap(); (site(a), int(b)) }).collect())); } "T" => { n(4); c.t.push((int(f[1]), sites(f[2]), sites(f[3]))); }
            "plane" => { n(4); c.planes.push(Plane { th: Th::parse(f[1]), inner: sites(f[2]), half: sites(f[3]), b: vec![] }); }
            "B" => { n(3); let k: usize = f[2].parse().unwrap(); assert!(k > 0); let p = c.planes.last_mut().expect("B before plane"); let rows = (0..1usize << p.half.len()).map(|_| { let r: Vec<BigInt> = ls.next().expect("row of B").split_whitespace().map(int).collect(); assert_eq!(r.len(), k, "row length of B"); r }).collect(); p.b.push(Block { c: sites(f[1]), rows }); }
            "def" if five => { n(12); assert!(c.def.is_none(), "def twice"); assert!(!l.contains('.'), "decimals in {}", l); let v: Vec<Q> = f[1..].iter().map(|x| deficit::rat(x)).collect(); let g = |i: usize| v[i].clone(); c.def = Some(deficit::Def { phi: [g(0), g(1), g(2)], al: [g(3), g(4), g(5)], ga: [g(6), g(7)], kap: [g(8), g(9), g(10)], c: vec![] }); }
            "ctab" if five => { n(4); let k = (f[1].parse().unwrap(), f[2].parse().unwrap()); assert!(deficit::NB.contains(&k), "{}", l); let r: Vec<BigInt> = ls.next().expect("row of ctab").split_whitespace().map(int).collect(); assert_eq!(r.len(), 1024, "row length of ctab"); assert!(ct.insert(k, (f[3].parse().unwrap(), r)).is_none(), "ctab twice"); }
            "fh" if six => { n(2); c.fh = f[1].parse().expect("fh is an integer >= 0"); }
            "H" if six => { c.h.push((Th::parse(f[1]), f[2..].iter().map(|t| { let (a, b) = t.split_once(':').unwrap(); (sites(a), int(b)) }).collect())); }
            "fg" if seven => { n(2); c.fg = f[1].parse().expect("fg is an integer >= 0"); }
            "R" if seven => { n(4); c.rl.push((site(f[1]), sites(f[2]), int(f[3]))); }
            "fe" if eight => { n(2); c.ge = f[1].parse().expect("fe is an integer >= 0"); }
            "E" if eight => { c.el.push(f[1..].iter().map(|t| { let (a, b) = t.split_once(':').unwrap(); (sites(a), int(b)) }).collect()); }
            x => panic!("unknown line {}", x) } }
        assert_eq!(seen.get("fh").cloned().unwrap_or(0), usize::from(!c.h.is_empty()), "line fh"); assert_eq!(seen.get("fg").cloned().unwrap_or(0), usize::from(!c.rl.is_empty()), "line fg"); assert_eq!(seen.get("fe").cloned().unwrap_or(0), usize::from(!c.el.is_empty()), "line fe"); c.expand();
        assert_eq!(ct.len(), if c.def.is_some() { 3 } else { 0 }, "number of ctab lines"); if let Some(d) = c.def.as_mut() { d.c = deficit::NB.iter().map(|k| ct[k].clone()).collect(); }
        for k in ["r", "flin", "fb", "ff", "vdeg", "claim", "inner"] { assert_eq!(seen.get(k), Some(&1), "line {} must occur once", k); } c
    }
    pub fn write(&self) -> String {
        let mut t = format!("longcert {}\nr {} {}\nflin {}\nfb {}\nff {}\nvdeg {}\nclaim {} {}\ninner {}\n", if !self.el.is_empty() { 8 } else if !self.rl.is_empty() { 7 } else if !self.h.is_empty() { 6 } else if self.def.is_some() { 5 } else { 4 }, self.p, self.q, self.flin, self.fb, self.ff, self.vdeg, self.claim.numer(), self.claim.denom(), show(&self.inner));
        if let Some(d) = &self.def { t += "def"; for x in d.phi.iter().chain(&d.al).chain(&d.ga).chain(&d.kap) { t += &format!(" {}", x); } t += "\n"; for (k, (h, v)) in deficit::NB.iter().zip(&d.c) { t += &format!("ctab {} {} {}\n{}\n", k.0, k.1, h, v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")); } }
        for (k, x) in &self.pc { t += &format!("P {} {}\n", show(&[*k]), x); } for (k, x) in &self.v { t += &format!("V {} {}\n", show(&[*k]), x); } for (k, x) in &self.chi { t += &format!("X {},{} {}\n", k.0, k.1, x); }
        for (k, r) in &self.f { t += &format!("F {}", k.name()); for (p, x) in r { t += &format!(" {}:{}", show(&[*p]), x); } t += "\n"; } for (x, a, b) in &self.t { t += &format!("T {} {} {}\n", x, show(a), show(b)); }
        if !self.h.is_empty() { t += &format!("fh {}\n", self.fh); for (th, f) in &self.h { t += &format!("H {}", th.name()); for (a, x) in f { t += &format!(" {}:{}", show(a), x); } t += "\n"; } }
        if !self.rl.is_empty() { t += &format!("fg {}\n", self.fg); for (x, b, l) in &self.rl { t += &format!("R {} {} {}\n", show(&[*x]), show(b), l); } }
        if !self.el.is_empty() { t += &format!("fe {}\n", self.ge); for f in &self.el { t += "E"; for (a, x) in f { t += &format!(" {}:{}", show(a), x); } t += "\n"; } }
        for p in &self.planes { t += &format!("plane {} {} {}\n", p.th.name(), show(&p.inner), show(&p.half)); for b in &p.b { t += &format!("B {} {}\n", show(&b.c), b.rows[0].len()); for r in &b.rows { for (i, x) in r.iter().enumerate() { if i > 0 { t.push(' '); } t += &x.to_string(); } t.push('\n'); } } } t
    }
    /// the lines P, V, X, F diag as a `longcert 3` structure (without the lines F e, F d)
    pub fn diag(&self) -> Diag {
        let base = Cert { p: self.p.clone(), q: self.q.clone(), sn: BigInt::one(), sd: BigInt::one(), flin: self.flin, fb: self.fb, pc: self.pc.clone(), cp: BigInt::zero(), qc: vec![], t: vec![], half: vec![], y: vec![], claim: self.claim.clone() };
        Diag { long: Long { base, qdeg: 0, vdeg: self.vdeg, v: self.v.clone(), ff: self.ff, rows: self.f.iter().filter(|f| f.0 == Fk::Diag).map(|f| FRow { kind: Kind::Diag, f: f.1.clone() }).collect() }, half: vec![], z: vec![], chi: self.chi.clone() }
    }
    /// coefficients over 2^(2 ff) of the lines F e, F d at the points (n, z), n >= 0, and chi(z); the coefficient at n = -1 goes to chi(z) and to (1, z)
    pub fn axis_rows(&self) -> (BTreeMap<P3, BigInt>, BTreeMap<P3, BigInt>) {
        let (mut w, mut chi) = (BTreeMap::new(), BTreeMap::new()); let mut add = |x: P3, v: BigInt| { let x = if x[0] == -1 { *chi.entry([0, x[1], x[2]]).or_insert_with(BigInt::zero) += &v; [1, x[1], x[2]] } else { x }; *w.entry(x).or_insert_with(BigInt::zero) += v; };
        for (x, v) in self.products(Fk::E) { add([x[0] - 1, x[1], x[2]], v.into()); } for (x, v) in self.products(Fk::D) { add(x, v.into()); add([x[0] + 1, x[1], x[2]], (-v).into()); } (w, chi)
    }
    /// sum over the lines F of one kind and over pairs (x, y) of its sites of f(x) f(y), collected at the point (x0+y0, x1-y1, x2-y2) for e, d and (x0-y1, x1-y0, x2-y2) for diag.
    /// The point is a linear function of x plus one of y, so it is one index into an array; exact in i128 (the bound is asserted).
    pub fn products(&self, kind: Fk) -> Vec<(P3, i128)> {
        let ls: Vec<Vec<(P3, i64)>> = self.f.iter().filter(|f| f.0 == kind).map(|f| f.1.iter().map(|(x, a)| (*x, num_traits::ToPrimitive::to_i64(a).expect("coefficient of an F line above 63 bits"))).collect()).collect(); if ls.is_empty() { return vec![]; }
        let l2: f64 = ls.iter().map(|l| l.iter().map(|x| (x.1 as f64).abs()).sum::<f64>().powi(2)).sum(); assert!(l2 < 2f64.powi(125), "products of the F lines above i128"); let m = ls.iter().flatten().flat_map(|x| x.0).map(|v| v.abs()).max().unwrap() as i64; let s = 4 * m + 1; let ix = |v: [i32; 3]| (v[0] as i64 * s + v[1] as i64) * s + v[2] as i64; let off = 2 * m * (s * s + s + 1); let n = (s * s * s) as usize;
        let acc = ls.par_iter().fold(|| vec![0i128; n], |mut acc, l| { let b: Vec<(i64, i64)> = l.iter().map(|(y, v)| (ix(if kind == Fk::Diag { [-y[1], -y[0], -y[2]] } else { [y[0], -y[1], -y[2]] }) + off, *v)).collect(); for (x, a) in l { let i = ix(*x); for (j, v) in &b { acc[(i + j) as usize] += *a as i128 * *v as i128; } } acc }).reduce(|| vec![0i128; n], |mut x, y| { for (a, b) in x.iter_mut().zip(y) { *a += b; } x });
        acc.into_iter().enumerate().filter(|x| x.1 != 0).map(|(i, v)| { let i = i as i64; ([(i / (s * s) - 2 * m) as i32, (i / s % s - 2 * m) as i32, (i % s - 2 * m) as i32], v) }).collect()
    }
    pub fn chi0(&self) -> Q { Q::new(self.chi.iter().filter(|x| x.0 == (0, 0)).map(|x| x.1.clone()).sum(), BigInt::one() << self.flin) + Q::new(self.axis_rows().1.get(&[0; 3]).cloned().unwrap_or_default(), BigInt::one() << (2 * self.ff)) }
    /// hx and hd from the lines H, R and E
    pub fn expand(&mut self) { let (h, d) = hyb::expand(self, hyb::Wh::No, hyb::Rw::No); self.hx = h; self.hd = d; }
    pub fn has_h(&self) -> bool { !self.h.is_empty() || !self.rl.is_empty() || !self.el.is_empty() }
    /// denominator of P1^ / 48 = 2^pe odd: pe = max(flin + 2 ff, power of 2 in hd), odd = odd part of hd (1 without lines R)
    pub fn pe(&self) -> usize { (self.flin + 2 * self.ff).max(self.hd.trailing_zeros().unwrap() as usize) }
    pub fn odd(&self) -> BigInt { &self.hd >> self.hd.trailing_zeros().unwrap() }
    /// 48 2^pe odd P1^(y) at the cubic keys, P1^ = p + Sym(w) + the pairs and the empty set of the lines H
    pub fn p1(&self) -> Vec<(P3, BigInt)> { let mut dg = self.diag(); dg.long.rows.clear(); let mut m: BTreeMap<P3, BigInt> = dg.long.p1().into_iter().collect(); for (x, v) in self.axis_rows().0.into_iter().chain(self.products(Fk::Diag).into_iter().map(|x| (x.0, BigInt::from(x.1)))) { let k = key_of(x); *m.entry(k).or_insert_with(BigInt::zero) += (v * (48 / orbit3(k).len())) << self.flin; } let up = self.odd() << (self.pe() - self.flin - 2 * self.ff); for x in m.values_mut() { *x *= &up; } let uh = (self.odd() << self.pe()) / &self.hd; for (k, v) in hyb::p1_part(&self.hx) { *m.entry(k).or_insert_with(BigInt::zero) += v * &uh; } m.into_iter().filter(|x| !x.1.is_zero()).collect() }
    pub fn p1_den(&self) -> BigInt { (self.odd() * 48) << self.pe() }
    pub fn p1_0(&self) -> Q { Q::new(self.p1().iter().map(|x| &x.1 * orbit3(x.0).len()).sum(), self.p1_den()) }
    pub fn p1_pol(&self) -> longcert::Pol { let p = self.p1(); let n = p.iter().map(|x| x.0[0]).max().unwrap_or(0) as usize; longcert::Pol { n: [n; 3], c: flagcert::cos_poly(n, &p).c } }
    /// P1^ from the definition: literal average of the point coefficients over the 48 isometries
    pub fn p1_brute(&self) -> bool {
        let mut w: HashMap<P3, Q> = HashMap::new(); let mut add = |x: P3, v: Q| *w.entry(x).or_insert_with(Q::zero) += v; let l = |x: &BigInt| Q::new(x.clone(), BigInt::one() << self.flin); let g = |x: BigInt| Q::new(x, BigInt::one() << (2 * self.ff)); let two = Q::from_integer(2.into());
        for (k, x) in &self.pc { for y in orbit3(*k) { add(y, l(x)); } } for (k, x) in &self.v { for y in longcert::vorbit(*k) { add(y, l(x)); } }
        // the F lines: literal double sum over the sites in integers of a hash map (coefficients doubled because of the halves of e), nothing shared with `products`
        let gs: HashMap<P3, i128> = self.f.par_iter().fold(HashMap::new, |mut o: HashMap<P3, i128>, (k, f)| { let f: Vec<(P3, i128)> = f.iter().map(|x| (x.0, num_traits::ToPrimitive::to_i128(&x.1).unwrap())).collect(); for (x, a) in &f { for (y, b) in &f { let z = [x[1] - y[1], x[2] - y[2]]; let c = a * b; let mut put = |p: P3, v: i128| { let e = o.entry(p).or_insert(0); *e = e.checked_add(v).unwrap(); }; match k { Fk::Diag => put([x[0] - y[1], x[1] - y[0], z[1]], 2 * c), Fk::E => { let n = (x[0] + y[0] - 1).abs(); put([n, z[0], z[1]], c); put([-n, z[0], z[1]], c); } Fk::D => { put([x[0] + y[0], z[0], z[1]], 2 * c); put([-x[0] - y[0] - 1, z[0], z[1]], -2 * c); } } } } o }).reduce(HashMap::new, |mut x, y| { for (k, v) in y { *x.entry(k).or_insert(0) += v; } x });
        for (k, v) in gs { add(k, g(v.into()) / &two); }
        for (y, v) in hyb::p1_points(self) { add(y, v); }
        let have: HashMap<P3, BigInt> = self.p1().into_iter().collect(); let r = w.keys().map(|x| x.iter().map(|v| v.abs()).sum::<i32>()).max().unwrap_or(0); let gr = group(); let den = self.p1_den();
        flagcert::keys(r).iter().all(|k| gr.iter().filter_map(|g| w.get(&act(g, *k))).fold(Q::zero(), |s, x| s + x) / Q::from_integer(48.into()) == Q::new(have.get(k).cloned().unwrap_or_default(), den.clone()))
    }
}
/// Jbar = chi_0 + sum over the points of the larger end of P1^(y) [lo, hi], rounded up to a multiple of 2^-JB;  also the width of the sum of the enclosures
pub const JB: usize = 80;
pub fn green(c: &Gen) -> green::Green { let n = c.p1().iter().map(|x| x.0.iter().sum::<i32>()).max().unwrap_or(0) + if c.def.is_some() { 8 } else { 0 }; green::Green::new(std::env::var("GFAR").map(|x| x.parse().unwrap()).unwrap_or(if n > 26 { n + 46 } else { (n + 30).max(46) })) } // GFAR: smaller table, for controls
pub fn jbar(c: &Gen) -> (Q, Q) { jbar_with(c, &green(c)) }
pub fn jbar_with(c: &Gen, g: &green::Green) -> (Q, Q) {
    let den = c.p1_den(); let p1 = c.p1(); let (mut lo, mut hi) = (Q::zero(), Q::zero());
    for (k, x) in &p1 { let e = g.at(*k); let x = Q::new(x * orbit3(*k).len(), den.clone()); let (a, b) = (&x * &e.lo, &x * &e.hi); if a <= b { lo += a; hi += b; } else { lo += b; hi += a; } }
    let s = BigInt::one() << JB; let h = (&hi + c.chi0()) * Q::from_integer(s.clone()); (Q::new(h.ceil().to_integer(), s), hi - lo)
}

// ---------------------------------------------------------------- windows
const U: [P3; 6] = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]];
fn plus(a: P3, b: P3) -> P3 { [a[0] + b[0], a[1] + b[1], a[2] + b[2]] }
fn minus(a: P3, b: P3) -> P3 { [a[0] - b[0], a[1] - b[1], a[2] - b[2]] }
/// inner sites (sorted) first, then the shell: the other neighbours of inner sites (sorted).  bonds: all bonds with an end in the inner set.
/// perms, maps: the isometries of Z^3 that map the inner set to itself
pub struct Win { pub ni: usize, pub ns: usize, pub pos: Vec<P3>, pub idx: HashMap<P3, usize>, pub bonds: Vec<(usize, usize)>, pub perms: Vec<Vec<usize>>, pub maps: Vec<(([usize; 3], [i32; 3]), P3)> }
impl Win {
    pub fn new(inner: &[P3]) -> Win {
        let i: BTreeSet<P3> = inner.iter().cloned().collect(); assert!(i.len() == inner.len() && !i.is_empty(), "inner sites distinct"); let sh: BTreeSet<P3> = i.iter().flat_map(|x| U.iter().map(move |e| plus(*x, *e))).filter(|x| !i.contains(x)).collect();
        let pos: Vec<P3> = i.iter().chain(sh.iter()).cloned().collect(); let idx: HashMap<P3, usize> = pos.iter().enumerate().map(|(i, p)| (*p, i)).collect(); let ni = i.len(); assert!(pos.len() <= 32);
        let mut bonds = vec![]; for a in 0..ni { for e in U { let b = idx[&plus(pos[a], e)]; if b > a { bonds.push((a, b)); } } }
        let (mut perms, mut maps) = (vec![], vec![]); let first = *i.iter().next().unwrap();
        for g in group() { let im: BTreeSet<P3> = i.iter().map(|x| act(&g, *x)).collect(); let t = minus(first, *im.iter().next().unwrap()); if im.iter().all(|x| i.contains(&plus(*x, t))) { perms.push(pos.iter().map(|x| idx[&plus(act(&g, *x), t)]).collect()); maps.push((g, t)); } }
        Win { ni, ns: sh.len(), pos, idx, bonds, perms, maps }
    }
    pub fn mask(&self, v: &[P3]) -> u32 { let mut m = 0; for p in v { let b = 1u32 << self.idx.get(p).unwrap_or_else(|| panic!("site {:?} outside the window", p)); assert!(m & b == 0, "repeated site {:?}", p); m |= b; } m }
    /// all unordered pairs of window sites whose difference has the given key
    pub fn pairs(&self, key: P3) -> Vec<(P3, P3)> { let mut v = vec![]; for i in 0..self.pos.len() { for j in 0..i { if key_of(minus(self.pos[j], self.pos[i])) == key { v.push((self.pos[j], self.pos[i])); } } } v }
}
/// fast application of a site permutation to a mask of n <= 32 sites, by bytes
struct Pm { t: Vec<[u32; 256]> }
impl Pm { fn new(p: &[usize]) -> Pm { Pm { t: (0..p.len().div_ceil(8)).map(|k| { let mut a = [0u32; 256]; for (x, r) in a.iter_mut().enumerate() { for b in 0..8 { if (x >> b) & 1 == 1 && 8 * k + b < p.len() { *r |= 1 << p[8 * k + b]; } } } a }).collect() } }
    #[inline] fn ap(&self, m: u32) -> u32 { self.t.iter().enumerate().fold(0, |r, (k, t)| r | t[((m >> (8 * k)) & 255) as usize]) } }
fn is_image(a: &[P3], b: &[P3]) -> bool { let mut y = b.to_vec(); y.sort(); a.len() == b.len() && group().iter().any(|g| { let mut x: Vec<P3> = a.iter().map(|p| act(g, *p)).collect(); x.sort(); let t = minus(y[0], x[0]); x.iter().zip(&y).all(|(u, v)| plus(*u, t) == *v) }) }

/// all conditions on the file apart from the positivity statements, the constant J and the margins
pub fn static_checks(c: &Gen) -> Vec<String> {
    let mut bad = vec![]; let w = Win::new(&c.inner); let mut ck = |x: bool, s: String| if !x { bad.push(s); }; let uniq = |v: Vec<P3>| { let n = v.len(); v.into_iter().collect::<BTreeSet<_>>().len() == n };
    ck(c.q.is_positive() && c.p > c.q, "r = p/q > 1".into()); ck(c.claim.is_positive(), "claim > 0".into());
    ck(uniq(c.pc.iter().map(|x| x.0).collect()) && c.pc.iter().all(|x| key_of(x.0) == x.0 && (x.0 == [0; 3] || !w.pairs(x.0).is_empty())), "P keys".into());
    ck(uniq(c.v.iter().map(|x| x.0).collect()) && c.v.iter().all(|x| longcert::vkey(x.0) == x.0 && x.0.iter().sum::<i32>() <= c.vdeg), "V keys".into());
    ck(uniq(c.chi.iter().map(|x| [x.0 .0, x.0 .1, 0]).collect()) && c.chi.iter().all(|x| x.0 .0 >= x.0 .1 && x.0 .1 >= 0 && x.0 .0 + x.0 .1 <= c.vdeg), "X keys".into());
    for (k, f) in &c.f { ck(!f.is_empty() && uniq(f.iter().map(|x| x.0).collect()) && f.iter().all(|x| if *k == Fk::Diag { x.0[0] >= x.0[1] } else { x.0[0] >= 0 }), "F line outside its half space or with a repeated site".into()); }
    ck(c.p1_0().is_positive(), "P1(0) > 0".into());
    for (_, a, b) in &c.t { ck(a.len() % 2 == 0 && !a.is_empty() && uniq(a.clone()) && uniq(b.clone()) && a.iter().chain(b).all(|x| w.idx.contains_key(x)) && is_image(a, b), format!("T row {} {}", show(a), show(b))); }
    ck(uniq(c.planes.iter().map(|p| match p.th { Th::Ax(i) => [0, i as i32, 0], Th::Ex(i, j) => [1, i as i32, j as i32] }).collect()), "a plane occurs twice".into());
    for p in &c.planes { let n = p.th.name(); let v = Win::new(&p.inner); let i: BTreeSet<P3> = p.inner.iter().cloned().collect(); let sh = &v.pos[v.ni..];
        ck(i.iter().all(|x| c.inner.contains(x)), format!("plane {}: sub-window not inside", n)); ck(sh.iter().all(|x| w.idx.contains_key(x)), format!("plane {}: shell not inside the window", n));
        ck(i.iter().all(|x| i.contains(&p.th.act(*x))), format!("plane {}: sub-window not symmetric", n)); ck(w.maps.iter().all(|(g, t)| i.iter().all(|x| i.contains(&plus(act(g, *x), *t)))), format!("plane {}: sub-window not invariant under the symmetries of the window", n));
        ck(v.bonds.iter().all(|&(a, b)| p.th.side(v.pos[a]) * p.th.side(v.pos[b]) >= 0), format!("plane {}: a bond crosses the plane", n));
        let h: BTreeSet<P3> = p.half.iter().cloned().collect(); let s = p.half.first().map_or(1, |x| p.th.side(*x).signum()); ck(s != 0 && h.len() == p.half.len() && h == sh.iter().cloned().filter(|x| p.th.side(*x).signum() == s).collect(), format!("plane {}: half = the shell sites on one side", n));
        ck(p.b.iter().all(|b| uniq(b.c.clone()) && b.c.iter().all(|x| p.th.side(*x) == 0 && sh.contains(x))), format!("plane {}: plane word", n)); ck(p.b.iter().map(|b| b.c.iter().cloned().collect::<BTreeSet<_>>()).collect::<BTreeSet<_>>().len() == p.b.len(), format!("plane {}: repeated plane word", n)); }
    bad.extend(hyb::checks(c));
    if let (Some(d), true) = (&c.def, bad.is_empty()) { bad = deficit::checks(d, &Q::new(c.p.clone(), c.q.clone()), &w).0; }
    bad
}
/// tables of one plane: Y_C(a, a') = sum_j B[a][j] B[a'][j] over 2^(2 fb), in the shell coordinates of its own window
struct Tab { ns: usize, t: HashMap<u32, Vec<i128>>, pl: u32, h: Vec<usize>, m: Vec<usize>, pm: Vec<Pm>, place: Vec<usize>, extra: Vec<usize>, eb: Vec<(usize, usize)>, n: usize }
fn tab(p: &Plane, w: &Win) -> Tab {
    let v = Win::new(&p.inner); let n = 1usize << p.half.len(); let ni = v.ni; let sh = &v.pos[ni..]; let inn = |i: usize| v.idx.get(&w.pos[i]).map_or(false, |j| *j < ni);
    let t: HashMap<u32, Vec<i128>> = p.b.par_iter().map(|b| { let f: Vec<Vec<i64>> = b.rows.iter().map(|r| r.iter().map(|x| x.to_i64().filter(|x| x.abs() < 1 << 55).expect("entries of B below 2^55")).collect()).collect(); (v.mask(&b.c) >> ni, (0..n * n).map(|t| f[t % n].iter().zip(&f[t / n]).map(|(a, b)| *a as i128 * *b as i128).sum()).collect()) }).collect();
    Tab { ns: v.ns, t, pl: (0..v.ns).filter(|&j| p.th.side(sh[j]) == 0).map(|j| 1 << j).sum(), h: p.half.iter().map(|x| v.idx[x] - ni).collect(), m: p.half.iter().map(|x| v.idx[&p.th.act(*x)] - ni).collect(), n,
        pm: v.perms.iter().map(|q| Pm::new(&(0..v.ns).map(|j| q[ni + j] - ni).collect::<Vec<_>>())).collect(), place: sh.iter().map(|x| w.idx[x]).collect(), extra: (0..w.ni).filter(|&i| !inn(i)).collect(), eb: w.bonds.iter().cloned().filter(|&(a, b)| !inn(a) && !inn(b)).collect() }
}
impl Tab {
    fn at(&self, x: u32) -> i128 { match self.t.get(&(x & self.pl)) { None => 0, Some(t) => { let f = |v: &Vec<usize>| v.iter().enumerate().map(|(i, j)| (((x >> j) & 1) as usize) << i).sum::<usize>(); t[f(&self.h) + self.n * f(&self.m)] } } }
    /// sum over the 2 |Gamma'| images of a word of the sub-window
    fn sum(&self, x: u32) -> i128 { let full = ((1u64 << self.ns) - 1) as u32; self.pm.iter().map(|p| { let y = p.ap(x); self.at(y) + self.at(y ^ full) }).sum() }
}
/// one representative of every orbit of shell words under the symmetries and the flip; every word is visited
pub fn orbits(w: &Win) -> Vec<(u32, u32)> {
    let ns = w.ns; let full = ((1u64 << ns) - 1) as u32; let pm: Vec<Pm> = w.perms.iter().map(|p| Pm::new(&(0..ns).map(|j| p[w.ni + j] - w.ni).collect::<Vec<_>>())).collect(); let mut seen = vec![false; 1 << ns]; let mut reps = vec![];
    for b in 0..=full { if seen[b as usize] { continue; } let mut n = 0; for p in &pm { let x = p.ap(b); for y in [x, x ^ full] { if !seen[y as usize] { seen[y as usize] = true; n += 1; } } } reps.push((b, n)); }
    assert!(seen.iter().all(|x| *x) && reps.iter().map(|x| x.1 as u64).sum::<u64>() == 1 << ns); reps
}
pub struct Word { pub b: u32, pub margin: Q, pub g1: Q }
pub struct Stat { pub monos: usize, pub inner: usize, pub ybits: u32 }
type Table = Vec<(u32, Vec<(u32, i128)>)>;
/// margin(b) for one representative of every orbit, with the constant J.  want_g: also E_b sigma_0 sigma_e1 (the mean used for the key 1,0,0, averaged over the symmetries)
pub fn margins(c: &Gen, j: &Q, want_g: bool) -> (Vec<Word>, Stat) { let d = c.def.as_ref().map(|_| deficit::dtab(c, &Win::new(&c.inner), &green(c), deficit::Wd::No)); margins_wrong(c, j, want_g, Wrong::No, d.as_ref()) }
/// deliberate errors for the command `mutants`; the verifier uses `No`.  VforV1: V(b) instead of V'(b') in U_N.  ShellBonds: the bonds between shell sites counted in the weights
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Wrong { No, VforV1, ShellBonds }
/// def: the term of the deficit row (`deficit::dtab`), which must be given if the file has the row; the margins are then lower bounds, below the exact ones by at most 2 err
pub fn margins_wrong(c: &Gen, j: &Q, want_g: bool, wrong: Wrong, def: Option<&deficit::Dtab>) -> (Vec<Word>, Stat) { let h = if !c.has_h() { None } else { Some(hyb::htab(c, &Win::new(&c.inner))) }; margins_h(c, j, want_g, wrong, def, h.as_ref()) }
/// ht: window part and charge of the lines H (`hyb::htab`)
pub fn margins_h(c: &Gen, j: &Q, want_g: bool, wrong: Wrong, def: Option<&deficit::Dtab>, ht: Option<&hyb::Htab>) -> (Vec<Word>, Stat) {
    assert_eq!(c.def.is_some(), def.is_some()); assert_eq!(!c.has_h(), ht.is_none());
    let w = Win::new(&c.inner); let (ni, ng) = (w.ni, w.perms.len()); let nb = w.bonds.len() as u32; let (p2, q2) = (&c.p * &c.p, &c.q * &c.q); let dm = &p2 - &q2; let im = (1u32 << ni) - 1; let e1 = [1, 0, 0];
    let kp: HashMap<P3, Vec<(P3, P3)>> = c.pc.iter().map(|x| x.0).chain([e1]).filter(|k| *k != [0; 3]).map(|k| (k, w.pairs(k))).collect();
    // linear part without J, times s = np 2^flin:  sum_keys |orbit| p(key) mean_key + sum n (s_A - s_B)
    let np = kp.values().fold(1usize, |a, x| a.lcm(&x.len())); let u = BigInt::from(np); let s = &u << c.flin; let mut lin: BTreeMap<u32, BigInt> = BTreeMap::new(); let mut add = |m: u32, x: BigInt| *lin.entry(m).or_insert_with(BigInt::zero) += x;
    for (k, x) in &c.pc { if *k == [0; 3] { add(0, x * &u); continue; } let v = &kp[k]; for (a, b) in v { let y: BigInt = x * orbit3(*k).len() * (np / v.len()); add(w.mask(&[*a, *b]), y); } }
    for (x, a, b) in &c.t { add(w.mask(a), x * &u); let y: BigInt = x * &u; add(w.mask(b), -y); }
    // sum over the symmetries, grouped by the inner part of the monomial; all monomials are even, so the flip changes nothing
    let sym = |lin: &BTreeMap<u32, BigInt>| -> Table { let mut tab: BTreeMap<u32, BTreeMap<u32, BigInt>> = BTreeMap::new(); let mut tot = BigInt::zero(); for (m, x) in lin { assert!(m.count_ones() % 2 == 0); for p in &w.perms { let g = flagcert::perm_mask(p, *m); *tab.entry(g & im).or_default().entry(g >> ni).or_insert_with(BigInt::zero) += x; tot += x.abs(); } } if std::env::var("BITS").is_ok() { eprintln!("  linear part (P and T lines): {} bits of 127, {} sets", tot.bits(), tab.values().map(|v| v.len()).sum::<usize>()); } assert!(tot.bits() <= hyb::IB, "the linear part (P and T lines) does not fit into 128 bits: {} bits", tot.bits()); // bound of every partial sum, as in hyb.rs
        tab.into_iter().map(|(a, v)| (a, v.into_iter().filter(|x| !x.1.is_zero()).map(|(m, x)| (m, x.to_i128().expect("covered by the bound of tot"))).collect::<Vec<_>>())).filter(|x| !x.1.is_empty()).collect() };
    let tab_l = sym(&lin); let tab_g = { let mut l = BTreeMap::new(); for (a, b) in &kp[&e1] { *l.entry(w.mask(&[*a, *b])).or_insert_with(BigInt::zero) += 1; } sym(&l) };
    let ts: Vec<Tab> = c.planes.par_iter().map(|p| tab(p, &w)).collect(); let pw: Vec<BigInt> = (0..=nb).map(|e| c.p.pow(e) * c.q.pow(nb - e)).collect(); let fy = 2 * c.fb;
    let gy = ts.iter().fold(1usize, |a, t| a.lcm(&(2 * t.pm.len()))); let reps = orbits(&w); let stat = Stat { monos: tab_l.iter().map(|v| v.1.len()).sum::<usize>(), inner: tab_l.len(), ybits: ts.iter().flat_map(|t| t.t.values().flatten()).map(|x| 128 - x.unsigned_abs().leading_zeros()).max().unwrap_or(0) };
    let ev = |tab: &Table, mo: &Vec<BigInt>, b: u32| -> BigInt { let mut l = BigInt::zero(); for (a, v) in tab { let mut t = 0i128; for &(m, x) in v { if (m & b).count_ones() & 1 == 0 { t += x } else { t -= x } } l += &mo[*a as usize] * t; } l };
    // margin = l/(s ng V) - J (c0 - 2 g/(n1 ng V)) - y/(2^fy gy V), c0 = 2 (p^2 + q^2)/(p^2 - q^2); common denominator V * nrm
    let n1 = kp[&e1].len(); let jd: BigInt = j.denom() * &dm; let cl: BigInt = (&jd * n1 * gy) << fy; let cc: BigInt = (j.numer() * 2 * (&p2 + &q2) * &s * ng * n1 * gy) << fy; let cg: BigInt = (j.numer() * 2 * &dm * &s * gy) << fy; let cy: BigInt = &jd * &s * ng * n1; let nrm: BigInt = (&cy * gy) << fy;
    let out = reps.par_iter().map(|&(b, _)| {
        // inner sums M_A = sum_s (-1)^|A & s| p^e q^(nb - e), e = satisfied bonds
        let mut mo: Vec<BigInt> = (0..1u32 << ni).map(|x| { let x = x | (b << ni); pw[w.bonds.iter().filter(|&&(i, j)| (x >> i) & 1 == (x >> j) & 1).count()].clone() }).collect();
        for k in 0..ni { for i in 0..1usize << ni { if (i >> k) & 1 == 0 { let j = i | (1 << k); let (a, c) = (&mo[i] + &mo[j], &mo[i] - &mo[j]); mo[i] = a; mo[j] = c; } } }
        let l = ev(&tab_l, &mo, b); let mut y = BigInt::zero();
        // V(b) E_b[Y'(b')/V'(b')] = sum over the spins of the inner sites outside the sub-window of r^e Y'(b'), e = satisfied bonds that touch I but not I'
        for t in &ts { let f = gy / (2 * t.pm.len()); for z in 0..1u32 << t.extra.len() { let mut x = b << ni; for (i, k) in t.extra.iter().enumerate() { x |= ((z >> i) & 1) << k; } let mut b1 = 0u32; for (j, k) in t.place.iter().enumerate() { b1 |= ((x >> k) & 1) << j; }
            let v = t.sum(b1); if v != 0 { y += &pw[t.eb.iter().filter(|&&(i, j)| (x >> i) & 1 == (x >> j) & 1).count()] * v * f; } } }
        // pw[e] = q^nb r^e and mo[0] = q^nb V(b)
        let v = &mo[0]; let g = ev(&tab_g, &mo, b); let mut margin = Q::new(l * &cl - v * &cc + &g * &cg - &y * &cy, v * &nrm); 
        if wrong != Wrong::No { // take the block terms out, then subtract the wrong ones
            margin += Q::new(&y * &cy, v * &nrm); let mut ss = 0u32; for i in 0..w.ns { for l in 0..i { if minus(w.pos[ni + i], w.pos[ni + l]).iter().map(|t| t.abs()).sum::<i32>() == 1 && (b >> i) & 1 == (b >> l) & 1 { ss += 1; } } }
            for (t, p) in ts.iter().zip(&c.planes) { let own = Win::new(&p.inner); for z in 0..1u32 << t.extra.len() { let mut x = b << ni; for (i, k) in t.extra.iter().enumerate() { x |= ((z >> i) & 1) << k; } let mut b1 = 0u32; for (j, k) in t.place.iter().enumerate() { b1 |= ((x >> k) & 1) << j; } let a = t.sum(b1); if a == 0 { continue; }
                let mut u = Q::new(&pw[t.eb.iter().filter(|&&(i, j)| (x >> i) & 1 == (x >> j) & 1).count()] * a, (v * (2 * t.pm.len())) << fy);
                if wrong == Wrong::ShellBonds && t.extra.is_empty() { u *= Q::new(c.q.pow(ss), c.p.pow(ss)); }
                if wrong == Wrong::VforV1 && !t.extra.is_empty() { let no = own.bonds.len() as u32; let v1: BigInt = (0..1u32 << own.ni).map(|s| { let y = s | (b1 << own.ni); let e = own.bonds.iter().filter(|&&(i, j)| (y >> i) & 1 == (y >> j) & 1).count() as u32; c.p.pow(e) * c.q.pow(no - e) }).sum(); u *= Q::new(v1 * c.q.pow(nb), v * c.q.pow(no)); }
                margin -= u; } } }
        if let Some(d) = def { margin += Q::new(ev(&d.t, &mo, b), v << deficit::SH) - &d.err; }
        if let Some(h) = ht { margin -= Q::new(ev(&h.t, &mo, b), v * &h.den) + &h.charge + &h.delta + &h.delta_e + &h.werr; }
        let g1 = if want_g { Q::new(g, v * (ng * n1)) } else { Q::zero() }; Word { b, margin, g1 } }).collect(); (out, stat)
}
/// margin(b) from the definition: average over the symmetries and the flip of explicit sums over the inner spins, spins stored by site, block terms divided by V' and averaged
pub fn brute(c: &Gen, j: &Q, b: u32) -> Q {
    let w = Win::new(&c.inner); let hd = if !c.has_h() { None } else { Some(hyb::hdef(c, &w)) }; let r = Q::new(c.p.clone(), c.q.clone()); let two = Q::from_integer(2.into()); let c0 = &two * (&r * &r + Q::one()) / (&r * &r - Q::one()); let lin = |x: &BigInt| Q::new(x.clone(), BigInt::one() << c.flin); let nb = w.bonds.len(); let pw: Vec<BigInt> = (0..=nb as u32).map(|e| c.p.pow(e) * c.q.pow(nb as u32 - e)).collect(); let mut tot = Q::zero(); let subs: Vec<Win> = c.planes.iter().map(|p| Win::new(&p.inner)).collect();
    for (g, t) in &w.maps { for flip in [1, -1] {
        let sh: HashMap<P3, i32> = (0..w.ns).map(|k| (plus(act(g, w.pos[w.ni + k]), *t), if (b >> k) & 1 == 1 { -flip } else { flip })).collect();
        let st: Vec<(HashMap<P3, i32>, BigInt)> = (0..1u32 << w.ni).map(|s| { let mut m = sh.clone(); for i in 0..w.ni { m.insert(w.pos[i], 1 - 2 * ((s >> i) & 1) as i32); } let e = w.bonds.iter().filter(|x| m[&w.pos[x.0]] == m[&w.pos[x.1]]).count(); (m, pw[e].clone()) }).collect(); let z: BigInt = st.iter().map(|x| &x.1).sum();
        // numerators over z only: the sums of T rows stay cheap
        let num = |v: &[P3]| -> BigInt { let mut s = BigInt::zero(); for x in &st { if v.iter().map(|p| x.0[p]).product::<i32>() == 1 { s += &x.1 } else { s -= &x.1 } } s }; let key = |k: P3| { let v = w.pairs(k); Q::new(v.iter().map(|(a, d)| num(&[*a, *d])).sum::<BigInt>(), &z * v.len()) };
        tot -= j * (&c0 - &two * key([1, 0, 0])); for (k, x) in &c.pc { tot += lin(x) * if *k == [0; 3] { Q::one() } else { key(*k) * Q::from_integer(orbit3(*k).len().into()) }; } let ts: BigInt = c.t.iter().map(|(x, a, d)| x * (num(a) - num(d))).sum(); tot += Q::new(ts, &z << c.flin);
        if c.has_h() { tot -= hyb::brute(hd.as_ref().unwrap(), &w, &st, &z); }
        for (p, v) in c.planes.iter().zip(&subs) { let mut mem: HashMap<Vec<i32>, Q> = HashMap::new(); for (m, x) in &st { let key: Vec<i32> = v.pos[v.ni..].iter().map(|q| m[q]).collect();
            let y = mem.entry(key).or_insert_with(|| { let mut s = Q::zero(); for (h, u) in &v.maps { for fl in [1, -1] { let n: HashMap<P3, i32> = v.pos[v.ni..].iter().map(|q| (plus(act(h, *q), *u), fl * m[q])).collect(); let Some(bl) = p.b.iter().find(|bl| n.iter().all(|(q, s)| p.th.side(*q) != 0 || (*s == -1) == bl.c.contains(q))) else { continue; };
                let ix = |mir: bool| p.half.iter().enumerate().map(|(i, q)| if n[&if mir { p.th.act(*q) } else { *q }] == -1 { 1usize << i } else { 0 }).sum::<usize>(); let y: BigInt = bl.rows[ix(false)].iter().zip(&bl.rows[ix(true)]).map(|(a, b)| a * b).sum(); if y.is_zero() { continue; }
                let nv = v.bonds.len() as u32; let mut vv = BigInt::zero(); for i in 0..1u32 << v.ni { let mut n = n.clone(); for k in 0..v.ni { n.insert(v.pos[k], 1 - 2 * ((i >> k) & 1) as i32); } let e = v.bonds.iter().filter(|x| n[&v.pos[x.0]] == n[&v.pos[x.1]]).count() as u32; vv += c.p.pow(e) * c.q.pow(nv - e); } s += Q::new(y * c.q.pow(nv), vv << (2 * c.fb)); } } s / Q::from_integer((2 * v.maps.len()).into()) });
            tot -= &*y * Q::new(x.clone(), z.clone()); } } } }
    tot / Q::from_integer((2 * w.maps.len()).into())
}
/// a `longcert 3` file in the new format (cp, Q, sbar are dropped)
pub fn from_diag(d: &Diag) -> Gen { let b = &d.long.base; let inner: Vec<P3> = flagcert::Win::new().pos[..flagcert::NI].to_vec();
    Gen { p: b.p.clone(), q: b.q.clone(), flin: b.flin, fb: b.fb, ff: d.long.ff, vdeg: d.long.vdeg, claim: b.claim.clone(), inner: inner.clone(), pc: b.pc.clone(), v: d.long.v.clone(), chi: d.chi.clone(), f: d.long.rows.iter().map(|r| { assert!(r.kind == Kind::Diag); (Fk::Diag, r.f.clone()) }).collect(), t: b.t.clone(),
        planes: vec![Plane { th: Th::Ax(0), inner: inner.clone(), half: b.half.clone(), b: b.y.iter().map(|y| Block { c: y.plane.clone(), rows: y.rows.clone() }).collect() }, Plane { th: Th::Ex(0, 1), inner, half: d.half.clone(), b: d.z.iter().map(|z| Block { c: z.plane.clone(), rows: z.rows.clone() }).collect() }], def: None, fh: 0, h: vec![], hx: BTreeMap::new(), fg: 0, rl: vec![], hd: BigInt::one(), ge: 0, el: vec![] } }
