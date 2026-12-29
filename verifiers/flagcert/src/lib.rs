//! Exact verification of a `flagcert 1` file (format: numerics/flagcert.md).  Integers and rationals only.
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};

pub type P3 = [i32; 3];
pub type Q = BigRational;
pub const PDEG: i32 = 4;
pub const QDEG: i32 = 14;

// ---------------------------------------------------------------- geometry
pub fn group() -> Vec<([usize; 3], [i32; 3])> {
    let mut v = vec![];
    for p in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] { for s in 0..8 {
        v.push((p, [if s & 1 == 0 { 1 } else { -1 }, if s & 2 == 0 { 1 } else { -1 }, if s & 4 == 0 { 1 } else { -1 }])); } }
    v
}
pub fn act(g: &([usize; 3], [i32; 3]), x: P3) -> P3 { [g.1[0] * x[g.0[0]], g.1[1] * x[g.0[1]], g.1[2] * x[g.0[2]]] }
pub fn orbit3(k: P3) -> Vec<P3> { let mut v: Vec<P3> = group().iter().map(|g| act(g, k)).collect(); v.sort(); v.dedup(); v }
/// keys a >= b >= c >= 0, a + b + c <= d
pub fn keys(d: i32) -> Vec<P3> { let mut v = vec![]; for s in 0..=d { for a in 0..=s { for b in 0..=a { let c = s - a - b; if c >= 0 && c <= b { v.push([a, b, c]); } } } } v }
pub fn key_of(x: P3) -> P3 { let mut d = [x[0].abs(), x[1].abs(), x[2].abs()]; d.sort(); d.reverse(); d }

pub struct Win { pub pos: Vec<P3>, pub idx: HashMap<P3, usize>, pub bonds: Vec<(usize, usize)>, pub perms: Vec<Vec<usize>> }
pub const NI: usize = 7;
pub const NS: usize = 18;
impl Win {
    /// sites 0..7: the origin and its neighbours; sites 7..25: the other sites at l1 distance 2 (each list in lexicographic order)
    pub fn new() -> Win {
        let l1 = |x: &P3| x.iter().map(|v| v.abs()).sum::<i32>();
        let mut all = vec![]; for a in -2..=2 { for b in -2..=2 { for c in -2..=2 { all.push([a, b, c]); } } }
        let mut pos: Vec<P3> = all.iter().cloned().filter(|x| l1(x) <= 1).collect(); pos.extend(all.iter().cloned().filter(|x| l1(x) == 2));
        assert_eq!(pos.len(), NI + NS);
        let idx: HashMap<P3, usize> = pos.iter().enumerate().map(|(i, &p)| (p, i)).collect();
        let mut bonds = vec![]; for i in 0..pos.len() { for j in 0..i { if l1(&[pos[i][0] - pos[j][0], pos[i][1] - pos[j][1], pos[i][2] - pos[j][2]]) == 1 { bonds.push((j, i)); assert!(j < NI, "a bond between two shell sites"); } } }
        assert_eq!(bonds.len(), 36);
        let perms = group().iter().map(|g| pos.iter().map(|&p| idx[&act(g, p)]).collect()).collect();
        Win { pos, idx, bonds, perms }
    }
    /// all unordered pairs of window sites whose difference has the given key
    pub fn pairs(&self, key: P3) -> Vec<(P3, P3)> { let mut v = vec![]; for i in 0..self.pos.len() { for j in 0..i { let (a, b) = (self.pos[j], self.pos[i]); if key_of([a[0] - b[0], a[1] - b[1], a[2] - b[2]]) == key { v.push((a, b)); } } } v }
    pub fn mask(&self, v: &[P3]) -> u32 { let mut m = 0; for p in v { let b = 1u32 << self.idx.get(p).unwrap_or_else(|| panic!("site {:?} outside the window", p)); assert!(m & b == 0, "repeated site {:?}", p); m |= b; } m }
}
pub fn perm_mask(p: &[usize], m: u32) -> u32 { let mut r = 0; let mut x = m; while x != 0 { let i = x.trailing_zeros() as usize; r |= 1 << p[i]; x &= x - 1; } r }

// ---------------------------------------------------------------- certificate
#[derive(Clone)]
pub struct YBlock { pub plane: Vec<P3>, pub rows: Vec<Vec<BigInt>> } // rows[a] = the row of B with index a
#[derive(Clone)]
pub struct Cert {
    pub p: BigInt, pub q: BigInt, pub sn: BigInt, pub sd: BigInt, pub flin: usize, pub fb: usize,
    pub pc: Vec<(P3, BigInt)>, pub cp: BigInt, pub qc: Vec<(P3, BigInt)>,
    pub t: Vec<(BigInt, Vec<P3>, Vec<P3>)>, pub half: Vec<P3>, pub y: Vec<YBlock>, pub claim: Q,
}
fn site(s: &str) -> P3 { let c: Vec<i32> = s.split(',').map(|x| x.parse().unwrap()).collect(); assert_eq!(c.len(), 3); [c[0], c[1], c[2]] }
fn sites(s: &str) -> Vec<P3> { if s == "-" { vec![] } else { s.split('/').map(site).collect() } }
pub fn show(v: &[P3]) -> String { if v.is_empty() { "-".into() } else { v.iter().map(|p| format!("{},{},{}", p[0], p[1], p[2])).collect::<Vec<_>>().join("/") } }
fn int(s: &str) -> BigInt { s.parse().unwrap_or_else(|_| panic!("not an integer: {}", s)) }
impl Cert {
    pub fn parse(txt: &str) -> Cert {
        let mut c = Cert { p: BigInt::zero(), q: BigInt::zero(), sn: BigInt::zero(), sd: BigInt::zero(), flin: 0, fb: 0, pc: vec![], cp: BigInt::zero(), qc: vec![], t: vec![], half: vec![], y: vec![], claim: Q::zero() };
        let mut seen: HashMap<String, usize> = HashMap::new(); let mut ls = txt.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#'));
        assert_eq!(ls.next().map(|l| l.trim()), Some("flagcert 1"), "header");
        while let Some(l) = ls.next() { let f: Vec<&str> = l.split_whitespace().collect(); *seen.entry(f[0].into()).or_insert(0) += 1; match f[0] {
            "r" => { c.p = int(f[1]); c.q = int(f[2]); } "sbar" => { c.sn = int(f[1]); c.sd = int(f[2]); }
            "flin" => c.flin = f[1].parse().unwrap(), "fb" => c.fb = f[1].parse().unwrap(),
            "P" => c.pc.push((site(f[1]), int(f[2]))), "cp" => c.cp = int(f[1]), "Q" => c.qc.push((site(f[1]), int(f[2]))),
            "T" => c.t.push((int(f[1]), sites(f[2]), sites(f[3]))), "half" => c.half = f[1..].iter().map(|x| site(x)).collect(),
            "Y" => { let k: usize = f[2].parse().unwrap(); let rows: Vec<Vec<BigInt>> = (0..32).map(|_| { let r: Vec<BigInt> = ls.next().expect("row of B").split_whitespace().map(int).collect(); assert_eq!(r.len(), k, "row length of B"); r }).collect(); c.y.push(YBlock { plane: sites(f[1]), rows }); }
            "claim" => c.claim = Q::new(int(f[1]), int(f[2])), x => panic!("unknown line {}", x) } }
        for k in ["r", "sbar", "flin", "fb", "cp", "half", "claim"] { assert_eq!(seen.get(k), Some(&1), "line {} must occur once", k); }
        c
    }
    pub fn write(&self) -> String {
        let mut t = format!("flagcert 1\nr {} {}\nsbar {} {}\nflin {}\nfb {}\nclaim {} {}\ncp {}\n", self.p, self.q, self.sn, self.sd, self.flin, self.fb, self.claim.numer(), self.claim.denom(), self.cp);
        for (k, x) in &self.pc { t += &format!("P {} {}\n", show(&[*k]), x); }
        for (k, x) in &self.qc { t += &format!("Q {} {}\n", show(&[*k]), x); }
        for (x, a, b) in &self.t { t += &format!("T {} {} {}\n", x, show(a), show(b)); }
        t += &format!("half {}\n", self.half.iter().map(|x| show(&[*x])).collect::<Vec<_>>().join(" "));
        for y in &self.y { t += &format!("Y {} {}\n", show(&y.plane), y.rows[0].len()); for r in &y.rows { t += &(r.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ") + "\n"); } }
        t
    }
}

// ---------------------------------------------------------------- polynomials in X = cos k1, Y = cos k2, Z = cos k3
/// integer polynomial of degree <= n in each variable, dense; index (i (n+1) + j)(n+1) + l
#[derive(Clone)]
pub struct Poly { pub n: usize, pub c: Vec<BigInt> }
fn cheb(n: usize) -> Vec<BigInt> { let (mut a, mut b) = (vec![BigInt::one()], vec![BigInt::zero(), BigInt::one()]); if n == 0 { return a; } for _ in 1..n { let mut c = vec![BigInt::zero(); b.len() + 1]; for (i, x) in b.iter().enumerate() { c[i + 1] += x * 2; } for (i, x) in a.iter().enumerate() { c[i] -= x; } a = b; b = c; } b }
/// sum_keys coef * sum_{y in orbit(key)} cos(k . y): the sines cancel in the orbit sum, so cos(k.y) may be replaced by prod_i T_{|y_i|}(X_i)
pub fn cos_poly(n: usize, v: &[(P3, BigInt)]) -> Poly {
    let mut p = Poly { n, c: vec![BigInt::zero(); (n + 1).pow(3)] }; let ch: Vec<Vec<BigInt>> = (0..=n).map(cheb).collect();
    for (key, x) in v { let o = orbit3(*key); let mut m: BTreeMap<P3, i64> = BTreeMap::new(); for y in o { *m.entry([y[0].abs(), y[1].abs(), y[2].abs()]).or_insert(0) += 1; }
        for (y, mult) in m { let xx = x * mult; for (i, a) in ch[y[0] as usize].iter().enumerate() { if a.is_zero() { continue; } for (j, b) in ch[y[1] as usize].iter().enumerate() { if b.is_zero() { continue; } let ab = &xx * a * b; for (l, c) in ch[y[2] as usize].iter().enumerate() { if !c.is_zero() { p.c[(i * (n + 1) + j) * (n + 1) + l] += &ab * c; } } } } } }
    p
}
/// c' + lambda Q' - P with lambda = 6 - 2X - 2Y - 2Z
pub fn gap_poly(c: &Cert) -> Poly {
    let n = QDEG as usize + 1; let m = n + 1; let q = cos_poly(n, &c.qc); let p = cos_poly(n, &c.pc);
    let mut g = Poly { n, c: p.c.iter().map(|x| -x).collect() }; g.c[0] += &c.cp;
    for i in 0..n { for j in 0..n { for l in 0..n { let v = &q.c[(i * m + j) * m + l]; if v.is_zero() { continue; } g.c[(i * m + j) * m + l] += v * 6; g.c[((i + 1) * m + j) * m + l] -= v * 2; g.c[(i * m + j + 1) * m + l] -= v * 2; g.c[(i * m + j) * m + l + 1] -= v * 2; } } }
    g
}
fn binom(n: usize, k: usize) -> BigInt { let mut r = BigInt::one(); for i in 0..k { r = r * (n - i) / (i + 1); } r }
/// apply the (n+1)x(n+1) integer matrix `a` (list of rows) along axis `d`
fn axis(n: usize, c: &[BigInt], d: usize, a: &[Vec<BigInt>]) -> Vec<BigInt> {
    let m = n + 1; let st = [m * m, m, 1][d]; let mut r = vec![BigInt::zero(); c.len()];
    for t in 0..c.len() { let i = (t / st) % m; if i != 0 { continue; } for i in 0..m { let mut s = BigInt::zero(); for j in 0..m { let x = &c[t + j * st]; if !a[i][j].is_zero() && !x.is_zero() { s += &a[i][j] * x; } } r[t + i * st] = s; } }
    r
}
/// p >= 0 on [-1,1]^3 by Bernstein subdivision, for p symmetric under permutations of the variables (checked).
/// Boxes without a point X >= Y >= Z are dropped.  Returns (proved, boxes, depth).
pub fn nonneg(p: &Poly, maxdepth: usize, maxbox: usize) -> (bool, usize, usize) {
    let n = p.n; let m = n + 1; for i in 0..m { for j in 0..m { for l in 0..m { let v = &p.c[(i * m + j) * m + l]; assert!(v == &p.c[(j * m + i) * m + l] && v == &p.c[(i * m + l) * m + j], "polynomial not symmetric"); } } }
    // X = 2t - 1: x^e = sum_i C(e,i) 2^i (-1)^(e-i) t^i; then t^j = sum_{i>=j} C(i,j)/C(n,j) B_{i,n}; both scaled to integers
    let sh: Vec<Vec<BigInt>> = (0..m).map(|i| (0..m).map(|e| if e >= i { (binom(e, i) << i) * if (e - i) % 2 == 1 { -1 } else { 1 } } else { BigInt::zero() }).collect()).collect();
    let l = (0..m).fold(BigInt::one(), |a, j| a.lcm(&binom(n, j)));
    let be: Vec<Vec<BigInt>> = (0..m).map(|i| (0..m).map(|j| if j <= i { binom(i, j) * (&l / binom(n, j)) } else { BigInt::zero() }).collect()).collect();
    // halves of [0,1], scaled by 2^n: left b'_i = sum_{j<=i} C(i,j) b_j 2^(n-i); right b'_i = sum_{j>=i} C(n-i,j-i) b_j 2^i
    let le: Vec<Vec<BigInt>> = (0..m).map(|i| (0..m).map(|j| if j <= i { binom(i, j) << (n - i) } else { BigInt::zero() }).collect()).collect();
    let ri: Vec<Vec<BigInt>> = (0..m).map(|i| (0..m).map(|j| if j >= i { binom(n - i, j - i) << i } else { BigInt::zero() }).collect()).collect();
    let mut c = p.c.clone(); for d in 0..3 { c = axis(n, &c, d, &sh); } for d in 0..3 { c = axis(n, &c, d, &be); }
    // a box is (numerators lo_d of the lower corner over 2^depth_d) in t coordinates
    let mut level = vec![(c, [0u64; 3], [0u32; 3])]; let (mut nb, mut dep) = (0, 0);
    while !level.is_empty() {
        nb += level.len(); if nb > maxbox || dep > maxdepth { return (false, nb, dep); }
        let next: Vec<Option<Vec<_>>> = level.par_iter().map(|(b, lo, e)| {
            if b.iter().all(|x| !x.is_negative()) { return Some(vec![]); }
            for i in [0, n] { for j in [0, n] { for l in [0, n] { if b[(i * m + j) * m + l].is_negative() { return None; } } } }
            let g = b.iter().fold(BigInt::zero(), |a, x| a.gcd(x)); let b: Vec<BigInt> = b.iter().map(|x| x / &g).collect();
            let d = dep % 3; let mut out = vec![];
            for (h, mt) in [(0u64, &le), (1, &ri)] { let mut l2 = *lo; let mut e2 = *e; l2[d] = 2 * l2[d] + h; e2[d] += 1;
                let hi = |i: usize| Q::new(BigInt::from(l2[i] + 1), BigInt::one() << e2[i]); let lw = |i: usize| Q::new(BigInt::from(l2[i]), BigInt::one() << e2[i]);
                if hi(0) < lw(1) || hi(1) < lw(2) { continue; }
                out.push((axis(n, &b, d, mt), l2, e2)); }
            Some(out) }).collect();
        level = vec![]; for x in next { match x { None => return (false, nb, dep), Some(v) => level.extend(v) } } if !level.is_empty() { dep += 1; }
    }
    (true, nb, dep)
}

// ---------------------------------------------------------------- verification
pub struct Report { pub margin: Q, pub worst: u32, pub norb: usize, pub monos: usize, pub inner: usize, pub ybits: u64, pub tabbits: u64, pub hits: f64 }
/// the shell words, one representative per orbit of the 96 symmetries (48 isometries, global flip); every word is visited
pub fn orbits(w: &Win) -> Vec<(u32, u32)> {
    let full = (1u32 << NS) - 1; let mut seen = vec![false; 1 << NS]; let mut reps = vec![]; let sp: Vec<Vec<usize>> = w.perms.iter().map(|p| (0..NS).map(|j| p[NI + j] - NI).collect()).collect();
    for b in 0..=full { if seen[b as usize] { continue; } let mut n = 0; for p in &sp { let x = perm_mask(p, b); for y in [x, x ^ full] { if !seen[y as usize] { seen[y as usize] = true; n += 1; } } } reps.push((b, n)); }
    assert!(seen.iter().all(|x| *x)); assert_eq!(reps.iter().map(|x| x.1 as u64).sum::<u64>(), 1 << NS); reps
}
/// inner sums M_A(b) = sum_s (-1)^{|A & s|} p^e q^(36-e), e = number of agreeing bonds
pub fn moments(w: &Win, pw: &[BigInt], b: u32) -> Vec<BigInt> {
    let mut v: Vec<BigInt> = (0..1u32 << NI).map(|s| { let x = s | (b << NI); let e = w.bonds.iter().filter(|&&(i, j)| (x >> i) & 1 == (x >> j) & 1).count(); pw[e].clone() }).collect();
    for k in 0..NI { for i in 0..1 << NI { if (i >> k) & 1 == 0 { let j = i | (1 << k); let (a, c) = (&v[i] + &v[j], &v[i] - &v[j]); v[i] = a; v[j] = c; } } }
    v
}
/// residual part of the check: returns the least value over the orbits of  margin(b)  (numerics/flagcert.md, section 3)
pub fn residual(c: &Cert) -> Report { residual_with(c, &mut |_, _| ()) }
pub fn residual_with(c: &Cert, each: &mut dyn FnMut(u32, &Q)) -> Report {
    let w = Win::new(); let (p2, q2) = (&c.p * &c.p, &c.q * &c.q); let dm = &p2 - &q2;
    let mut lin: BTreeMap<u32, BigInt> = BTreeMap::new(); let mut add = |m: u32, x: BigInt| *lin.entry(m).or_insert_with(BigInt::zero) += x;
    // denominators: every linear coefficient over 2^flin * sd * (p^2 - q^2) * np, np = lcm of the numbers of pairs
    let prs: Vec<(P3, Vec<(P3, P3)>)> = c.pc.iter().filter(|x| x.0 != [0, 0, 0]).map(|x| (x.0, w.pairs(x.0))).collect(); let np = prs.iter().fold(1usize, |a, x| a.lcm(&x.1.len()));
    let u = &c.sd * &dm * np; let q0 = &c.qc.iter().find(|x| x.0 == [0, 0, 0]).unwrap().1; let rhs = &c.cp * &c.sn + q0 * &c.sd; let c0r: BigInt = &rhs * 2 * (&p2 + &q2) * np; add(0, -c0r);
    for (k, x) in &c.pc { if *k == [0, 0, 0] { add(0, x * &u); continue; } let v = &prs.iter().find(|y| y.0 == *k).unwrap().1; let mut y = x * &u * orbit3(*k).len(); if *k == [1, 0, 0] { y += &rhs * 2 * &dm * np; }
        assert!((&y % v.len()).is_zero()); for (a, b) in v { add(w.mask(&[*a, *b]), &y / v.len()); } }
    for (x, a, b) in &c.t { add(w.mask(a), x * &u); add(w.mask(b), -(x * &u)); }
    // symmetrise over the 48 isometries; even monomials are flip invariant, hence the factor 2
    let mut tab: BTreeMap<u32, BTreeMap<u32, BigInt>> = BTreeMap::new(); let im = (1u32 << NI) - 1;
    for (m, x) in &lin { assert!(m.count_ones() % 2 == 0); for p in &w.perms { let g = perm_mask(p, *m); *tab.entry(g & im).or_default().entry(g >> NI).or_insert_with(BigInt::zero) += x * 2; } }
    for v in tab.values_mut() { v.retain(|_, x| !x.is_zero()); } tab.retain(|_, v| !v.is_empty());
    // Y tables: Y_c(a, a') = sum_j B[a][j] B[a'][j] / 2^(2 fb)
    let hb: Vec<usize> = c.half.iter().map(|p| w.idx[p] - NI).collect(); let hm: Vec<usize> = c.half.iter().map(|p| w.idx[&[-p[0], p[1], p[2]]] - NI).collect();
    let pl: u32 = (0..NS).filter(|&j| w.pos[NI + j][0] == 0).map(|j| 1 << j).sum();
    let ytab: HashMap<u32, Vec<BigInt>> = c.y.iter().map(|y| { let m = w.mask(&y.plane) >> NI; assert!(m & !pl == 0); (m, (0..1024).map(|t| y.rows[t % 32].iter().zip(&y.rows[t / 32]).map(|(a, b)| a * b).sum()).collect()) }).collect(); assert_eq!(ytab.len(), c.y.len(), "repeated plane word");
    let mut pw = vec![]; for e in 0..=36u32 { pw.push(c.p.pow(e) * c.q.pow(36 - e)); }
    let q36 = c.q.pow(36); let den = (&u << c.flin) * &q36; let fy = 2 * c.fb; let fullw = (1u32 << NS) - 1; let reps = orbits(&w); let hits = std::sync::atomic::AtomicUsize::new(0);
    let all: Vec<(Q, u32)> = reps.par_iter().map(|&(b, _)| {
        let mo = moments(&w, &pw, b); let mut l = BigInt::zero();
        for (a, v) in &tab { let mut s = BigInt::zero(); for (m, x) in v { if (m & b).count_ones() % 2 == 0 { s += x } else { s -= x } } l += s * &mo[*a as usize]; }
        let mut y = BigInt::zero(); for p in &w.perms { let x = perm_mask(p, b << NI) >> NI; for x in [x, x ^ fullw] { if let Some(t) = ytab.get(&(x & pl)) { hits.fetch_add(1, std::sync::atomic::Ordering::Relaxed); let f = |v: &Vec<usize>| v.iter().enumerate().map(|(i, j)| (((x >> j) & 1) as usize) << i).sum::<usize>(); y += &t[f(&hb) + 32 * f(&hm)]; } } }
        // [ l / (2^flin u) - (y / 2^fy) q^36 / 1 ] / (96 N(b))
        (Q::new((l << fy) - y * &den, ((&u * &mo[0] * 96) << c.flin) << fy), b) }).collect();
    for (m, b) in &all { each(*b, m); } let (margin, worst) = all.into_iter().min_by(|a, b| a.0.cmp(&b.0)).unwrap();
    Report { margin, worst, norb: reps.len(), monos: tab.values().map(|v| v.len()).sum(), inner: tab.len(), ybits: ytab.values().flatten().map(|x| x.bits()).max().unwrap_or(0), tabbits: tab.values().flat_map(|v| v.values()).map(|x| x.bits()).max().unwrap(), hits: hits.into_inner() as f64 / reps.len() as f64 }
}
/// checks on the multipliers that do not involve the shell words; panics or returns the list of failures
pub fn static_checks(c: &Cert) -> Vec<String> {
    let mut bad = vec![]; let w = Win::new(); let mut ck = |b: bool, s: &str| if !b { bad.push(s.to_string()); };
    ck(c.q.is_positive() && c.p > c.q, "r = p/q > 1"); ck(c.sn.is_positive() && c.sd.is_positive(), "sbar > 0");
    let mut k: Vec<P3> = c.pc.iter().map(|x| x.0).collect(); k.sort(); let mut k0 = keys(PDEG); k0.sort(); ck(k == k0, "P keys"); let mut k: Vec<P3> = c.qc.iter().map(|x| x.0).collect(); k.sort(); let mut k0 = keys(QDEG); k0.sort(); ck(k == k0, "Q keys");
    ck(!c.cp.is_negative(), "c' >= 0"); ck(!c.qc.iter().map(|x| &x.1 * orbit3(x.0).len()).sum::<BigInt>().is_negative(), "Q'(0) >= 0"); ck(c.p0().is_positive(), "P(0) > 0");
    for (_, a, b) in &c.t { ck(a.len() % 2 == 0 && !a.is_empty() && w.mask(a) != 0 && w.mask(b) != 0, "T sets even, inside the window"); let (mut x, mut y) = (a.clone(), b.clone()); x.sort(); y.sort(); let d = [y[0][0] - x[0][0], y[0][1] - x[0][1], y[0][2] - x[0][2]]; ck(x.len() == y.len() && x.iter().zip(&y).all(|(u, v)| (0..3).all(|i| v[i] - u[i] == d[i])), &format!("T row not a translation: {} {}", show(a), show(b))); }
    let mut h = c.half.clone(); h.sort(); let h0: Vec<P3> = w.pos[NI..].iter().cloned().filter(|x| x[0] < 0).collect(); ck(h == h0, "half = the shell sites with x1 < 0");
    for y in &c.y { ck(y.plane.iter().all(|p| p[0] == 0 && w.idx.get(p).map_or(false, |i| *i >= NI)), "plane word outside the plane"); ck(y.rows.len() == 32, "B has 32 rows"); }
    bad
}
impl Cert { /// P(0) * 2^flin
    pub fn p0(&self) -> BigInt { self.pc.iter().map(|x| &x.1 * orbit3(x.0).len()).sum() } }
/// the margin of one word straight from the definition: 96 images, 2^7 inner states, no symmetrised table, no transform
pub fn brute(c: &Cert, b: u32) -> Q {
    let w = Win::new(); let r = Q::new(c.p.clone(), c.q.clone()); let qi = |x: &BigInt, e: usize| Q::new(x.clone(), BigInt::one() << e); let one = Q::one();
    let c0 = (&r * &r + &one) / (&r * &r - &one) * Q::from_integer(2.into()); let rhs = qi(&c.cp, c.flin) * Q::new(c.sn.clone(), c.sd.clone()) + qi(&c.qc.iter().find(|x| x.0 == [0; 3]).unwrap().1, c.flin);
    let rp: Vec<BigInt> = (0..=36u32).map(|e| c.p.pow(e) * c.q.pow(36 - e)).collect(); let q36 = c.q.pow(36); let mut tot = Q::zero();
    for g in 0..48 { for flip in [false, true] {
        let spin: HashMap<P3, i32> = (0..NS).map(|j| (w.pos[NI + w.perms[g][NI + j] - NI], if ((b >> j) & 1 == 1) != flip { -1 } else { 1 })).collect();
        let st: Vec<(HashMap<P3, i32>, BigInt)> = (0..128u32).map(|s| { let mut m = spin.clone(); for i in 0..NI { m.insert(w.pos[i], if (s >> i) & 1 == 1 { -1 } else { 1 }); } let e = w.bonds.iter().filter(|&&(i, j)| m[&w.pos[i]] == m[&w.pos[j]]).count(); (m, rp[e].clone()) }).collect();
        let z: BigInt = st.iter().map(|x| &x.1).sum(); let mean = |v: &[P3]| -> Q { Q::new(st.iter().fold(BigInt::zero(), |a, x| if v.iter().map(|p| x.0[p]).product::<i32>() == 1 { a + &x.1 } else { a - &x.1 }), z.clone()) };
        let mut l = -(&rhs * &c0); for (k, x) in &c.pc { let v = w.pairs(*k); let m = if *k == [0, 0, 0] { one.clone() } else { v.iter().map(|(a, d)| mean(&[*a, *d])).fold(Q::zero(), |a, x| a + x) / Q::from_integer(v.len().into()) }; if *k == [1, 0, 0] { l += &rhs * &m * Q::from_integer(2.into()); } l += qi(x, c.flin) * m * Q::from_integer(orbit3(*k).len().into()); }
        for (x, a, d) in &c.t { l += qi(x, c.flin) * (mean(a) - mean(d)); }
        for y in &c.y { if w.pos[NI..].iter().filter(|p| p[0] == 0).all(|p| (spin[p] == -1) == y.plane.contains(p)) { let ix = |s: i32| c.half.iter().enumerate().map(|(i, p)| if spin[&[s * p[0], p[1], p[2]]] == -1 { 1usize << i } else { 0 }).sum::<usize>(); let v: BigInt = y.rows[ix(1)].iter().zip(&y.rows[ix(-1)]).map(|(u, v)| u * v).sum(); l -= qi(&(v * &q36), 2 * c.fb) / Q::from_integer(z.clone()); } }
        tot += l; } }
    tot / Q::from_integer(96.into())
}
