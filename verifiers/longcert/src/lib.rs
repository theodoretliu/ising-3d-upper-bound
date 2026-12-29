//! Exact verification of a `longcert 1` file (format: numerics/longcert.md).  Integers and rationals only.
//! The window part (orbits, conditional expectations, reflection blocks) is the one of `flagcert`; new here are the long-range
//! rows w1, the polynomial P1 = P + Sym(w1), a majorant of any degree, and the condition W >= 0.
pub mod mc;
use flagcert::{act, group, keys, orbit3, show, P3, Q};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use rayon::prelude::*;
use std::collections::{BTreeMap, HashMap};

/// F = sum f_x sigma_x on the half space x1 <= 0.  With a_n = sum_{x,y} f_x f_y G(x1 + y1 - n, x_perp - y_perp) the row is
/// a_0 >= 0 (site: reflection in x1 = 0), a_1 >= 0 (bond: F shifted by one, reflection in x1 = -1/2), a_0 - a_1 >= -C/(L - 2R - 2) (step)
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind { Site, Bond, Step, /// longcert 2 only (crate diagcert): half space x1 >= x2, reflection exchanging x1 and x2; holds on the torus up to an error
    Diag }
#[derive(Clone)]
pub struct FRow { pub kind: Kind, pub f: Vec<(P3, BigInt)> }
#[derive(Clone)]
pub struct Long { pub base: flagcert::Cert, pub qdeg: i32, pub vdeg: i32, pub v: Vec<(P3, BigInt)>, pub ff: usize, pub rows: Vec<FRow> }
fn site(s: &str) -> P3 { let c: Vec<i32> = s.split(',').map(|x| x.parse().unwrap()).collect(); assert_eq!(c.len(), 3); [c[0], c[1], c[2]] }
fn int(s: &str) -> BigInt { s.parse().unwrap_or_else(|_| panic!("not an integer: {}", s)) }
/// keys (n; a, b), n >= 0, a >= b >= 0, n + a + b <= d
pub fn vkeys(d: i32) -> Vec<P3> { let mut v = vec![]; for s in 0..=d { for n in 0..=s { for b in 0..=(s - n) / 2 { v.push([n, s - n - b, b]); } } } v }
pub fn vkey(x: P3) -> P3 { let (a, b) = (x[1].abs(), x[2].abs()); [x[0].abs(), a.max(b), a.min(b)] }
/// the points with key x: sign of x1, and the symmetries of the square in (x2, x3)
pub fn vorbit(x: P3) -> Vec<P3> { let mut o: Vec<P3> = orbit3(x).into_iter().chain(orbit3([x[0], x[2], x[1]])).filter(|y| vkey(*y) == x).collect(); o.sort(); o.dedup(); o }
impl Long {
    pub fn parse(txt: &str) -> Long {
        let mut rest = vec!["flagcert 1".to_string()]; let mut head = false; let (mut qd, mut vd, mut ff, mut v, mut rows) = (None, None, None, vec![], vec![]);
        for l in txt.lines() { if l.trim().is_empty() || l.starts_with('#') { continue; } if !head { assert_eq!(l.trim(), "longcert 1", "header"); head = true; continue; }
            let f: Vec<&str> = l.split_whitespace().collect(); match f[0] {
                "qdeg" => { assert!(qd.is_none()); qd = Some(f[1].parse().unwrap()); } "vdeg" => { assert!(vd.is_none()); vd = Some(f[1].parse().unwrap()); } "ff" => { assert!(ff.is_none()); ff = Some(f[1].parse().unwrap()); }
                "V" => v.push((site(f[1]), int(f[2]))),
                "F" => { let kind = match f[1] { "site" => Kind::Site, "bond" => Kind::Bond, "step" => Kind::Step, x => panic!("F {}", x) }; rows.push(FRow { kind, f: f[2..].iter().map(|t| { let (a, b) = t.split_once(':').unwrap(); (site(a), int(b)) }).collect() }); }
                _ => rest.push(l.to_string()) } }
        Long { base: flagcert::Cert::parse(&rest.join("\n")), qdeg: qd.expect("qdeg"), vdeg: vd.expect("vdeg"), v, ff: ff.unwrap_or(0), rows }
    }
    pub fn write(&self) -> String {
        let b = self.base.write(); let mut t = b.replacen("flagcert 1\n", &format!("longcert 1\nqdeg {}\nvdeg {}\nff {}\n", self.qdeg, self.vdeg, self.ff), 1);
        for (k, x) in &self.v { t += &format!("V {} {}\n", show(&[*k]), x); }
        for r in &self.rows { t += &format!("F {}{}\n", match r.kind { Kind::Site => "site", Kind::Bond => "bond", Kind::Step => "step", Kind::Diag => "diag" }, r.f.iter().map(|(p, x)| format!(" {}:{}", show(&[*p]), x)).collect::<String>()); }
        t
    }
    /// 2^(flin + 2 ff) * w1hat(x) for the F rows, all points
    pub fn frows(&self) -> BTreeMap<P3, BigInt> { let mut m = BTreeMap::new(); for r in &self.rows { for (x, a) in &r.f { for (y, b) in &r.f { let v = (a * b) << self.base.flin; if r.kind == Kind::Diag { *m.entry([x[0] - y[1], x[1] - y[0], x[2] - y[2]]).or_insert_with(BigInt::zero) += &v; continue; } for (n, s) in match r.kind { Kind::Diag => unreachable!(), Kind::Site => vec![(0, 1)], Kind::Bond => vec![(1, 1)], Kind::Step => vec![(0, 1), (1, -1)] } { *m.entry([x[0] + y[0] - n, x[1] - y[1], x[2] - y[2]]).or_insert_with(BigInt::zero) += &v * s; } } } } m }
    /// 48 * 2^(flin + 2 ff) * P1hat(x) at the keys of the cubic group, P1 = P + Sym(w1)
    pub fn p1(&self) -> Vec<(P3, BigInt)> {
        let mut m: BTreeMap<P3, BigInt> = BTreeMap::new(); let g = group(); let s = 2 * self.ff;
        for (k, x) in &self.base.pc { *m.entry(*k).or_insert_with(BigInt::zero) += (x * 48) << s; }
        // Sym spreads the total weight of an orbit evenly over the cubic orbit of its points
        let mut add = |p: P3, x: BigInt| { let k = flagcert::key_of(p); let n = orbit3(k).len(); *m.entry(k).or_insert_with(BigInt::zero) += x * (g.len() / n); };
        for (k, x) in &self.v { let n = vorbit(*k).len(); add(*k, (x * n) << s); }
        for (p, x) in self.frows() { add(p, x); }
        m.into_iter().filter(|x| !x.1.is_zero()).collect()
    }
    pub fn p1_0(&self) -> Q { Q::new(self.p1().iter().map(|x| &x.1 * orbit3(x.0).len()).sum(), BigInt::from(48) << (self.base.flin + 2 * self.ff)) }
    /// M = sum over all points of (vdeg - |x1|) |w1hat(x)| for the V lines: the constant of the finite-volume error M / (L - vdeg)
    pub fn mconst(&self) -> Q { Q::new(self.v.iter().map(|(k, x)| x.abs() * vorbit(*k).len() * (self.vdeg - k[0])).sum(), BigInt::one() << self.base.flin) }
    /// (R, C) for the step rows: error C / (L - 2R - 2), R = largest |x1|, C = sum over the rows of (sum |f_x|)^2
    pub fn step_error(&self) -> (i32, Q) { let v: Vec<&FRow> = self.rows.iter().filter(|r| r.kind == Kind::Step).collect(); (v.iter().flat_map(|r| r.f.iter()).map(|x| -x.0[0]).max().unwrap_or(0), Q::new(v.iter().map(|r| { let s: BigInt = r.f.iter().map(|x| x.1.abs()).sum(); &s * &s }).sum(), BigInt::one() << (2 * self.ff))) }
    /// the least even L for which the finite-volume inequality is stated
    pub fn lmin(&self) -> i32 { let r = self.rows.iter().flat_map(|r| r.f.iter()).map(|x| x.0.iter().map(|y| y.abs()).max().unwrap()).max().unwrap_or(0); let l = (self.qdeg + 1).max(2 * self.vdeg + 2).max(4 * r + 4).max(16); l + l % 2 }
}

// ---------------------------------------------------------------- polynomials in three variables, degree n[d] in variable d
#[derive(Clone)]
pub struct Pol { pub n: [usize; 3], pub c: Vec<BigInt> }
impl Pol { pub fn zero(n: [usize; 3]) -> Pol { Pol { n, c: vec![BigInt::zero(); (n[0] + 1) * (n[1] + 1) * (n[2] + 1)] } }
    pub fn ix(&self, i: usize, j: usize, l: usize) -> usize { (i * (self.n[1] + 1) + j) * (self.n[2] + 1) + l } }
fn cheb(n: usize) -> Vec<BigInt> { let (mut a, mut b) = (vec![BigInt::one()], vec![BigInt::zero(), BigInt::one()]); if n == 0 { return a; } for _ in 1..n { let mut c = vec![BigInt::zero(); b.len() + 1]; for (i, x) in b.iter().enumerate() { c[i + 1] += x * 2; } for (i, x) in a.iter().enumerate() { c[i] -= x; } a = b; b = c; } b }
/// c' + lambda Q' - P1, multiplied by 48 * 2^(flin + 2 ff); also P1 itself
pub fn gap(c: &Long) -> Pol {
    let n = c.qdeg as usize + 1; let s = 2 * c.ff; let q: Vec<(P3, BigInt)> = c.base.qc.iter().map(|x| (x.0, (&x.1 * 48) << s)).collect(); let q = flagcert::cos_poly(n, &q); let p = flagcert::cos_poly(n, &c.p1()); let m = n + 1;
    let mut g = Pol { n: [n; 3], c: p.c.iter().map(|x| -x).collect() }; g.c[0] += (&c.base.cp * 48) << s;
    for i in 0..n { for j in 0..n { for l in 0..n { let v = &q.c[(i * m + j) * m + l]; if v.is_zero() { continue; } g.c[(i * m + j) * m + l] += v * 6; g.c[((i + 1) * m + j) * m + l] -= v * 2; g.c[(i * m + j + 1) * m + l] -= v * 2; g.c[(i * m + j) * m + l + 1] -= v * 2; } } }
    g
}
pub fn p1_pol(c: &Long) -> Pol { let p = c.p1(); let n = p.iter().map(|x| x.0[0]).max().unwrap_or(0) as usize; Pol { n: [n; 3], c: flagcert::cos_poly(n, &p).c } }
/// W(t, X2, X3) = sum_x w1hat(x) t^|x1| T_|x2|(X2) T_|x3|(X3) for the V lines, times 2^flin
pub fn w_pol(c: &Long) -> Pol {
    let d = c.vdeg as usize; let mut p = Pol::zero([d; 3]); let ch: Vec<Vec<BigInt>> = (0..=d).map(cheb).collect();
    for (k, x) in &c.v { let mut m: BTreeMap<P3, i64> = BTreeMap::new(); for y in vorbit(*k) { *m.entry([y[0].abs(), y[1].abs(), y[2].abs()]).or_insert(0) += 1; }
        for (y, mult) in m { for (j, a) in ch[y[1] as usize].iter().enumerate() { for (l, b) in ch[y[2] as usize].iter().enumerate() { if a.is_zero() || b.is_zero() { continue; } let i = p.ix(y[0] as usize, j, l); p.c[i] += x * mult * a * b; } } } }
    p
}
fn binom(n: usize, k: usize) -> BigInt { let mut r = BigInt::one(); for i in 0..k { r = r * (n - i) / (i + 1); } r }
type Mat = Vec<Vec<BigInt>>;
fn axis(n: [usize; 3], c: &[BigInt], d: usize, a: &Mat) -> Vec<BigInt> {
    let st = [(n[1] + 1) * (n[2] + 1), n[2] + 1, 1][d]; let m = n[d] + 1; let mut r = vec![BigInt::zero(); c.len()];
    for t in 0..c.len() { if (t / st) % m != 0 { continue; } for i in 0..m { let mut s = BigInt::zero(); for j in 0..m { let x = &c[t + j * st]; if !a[i][j].is_zero() && !x.is_zero() { s += &a[i][j] * x; } } r[t + i * st] = s; } }
    r
}
/// Which part of the box may be dropped by symmetry (checked): All = invariant under all permutations (keep X1 >= X2 >= X3), Last = under X2 <-> X3
#[derive(Clone, Copy, PartialEq)]
pub enum Sym { All, Last }
/// p >= 0 on D1 x [-1,1]^2 by Bernstein subdivision, D1 = [-1,1] (unit = false) or [0,1] (unit = true).  The axis to split is the one with
/// the largest variation of the coefficients.  Returns (proved, boxes, depth, bits of the largest coefficient of a leaf).
pub fn nonneg(p: &Pol, unit: bool, sym: Sym, maxdepth: u32, maxbox: usize) -> (bool, usize, u32, u64) { subdivide(p, unit, sym, maxdepth, maxbox, None) }
/// With a list, boxes with a negative corner are recorded there (corner in unit coordinates) and dropped, and the search goes on
pub fn subdivide(p: &Pol, unit: bool, sym: Sym, maxdepth: u32, maxbox: usize, neg: Option<&std::sync::Mutex<Vec<[f64; 3]>>>) -> (bool, usize, u32, u64) {
    let n = p.n; for i in 0..=n[0] { for j in 0..=n[1] { for l in 0..=n[2] { let v = &p.c[p.ix(i, j, l)]; assert!(v == &p.c[p.ix(i, l, j)], "not symmetric"); if sym == Sym::All { assert!(v == &p.c[p.ix(j, i, l)], "not symmetric"); } } } }
    let mk = |f: &dyn Fn(usize, usize, usize) -> BigInt| -> Vec<Mat> { (0..3).map(|d| (0..=n[d]).map(|i| (0..=n[d]).map(|j| f(n[d], i, j)).collect()).collect()).collect() };
    let sh = mk(&|_, i, e| if e >= i { (binom(e, i) << i) * if (e - i) % 2 == 1 { -1 } else { 1 } } else { BigInt::zero() });
    let be = mk(&|n, i, j| if j <= i { let l = (0..=n).fold(BigInt::one(), |a, j| a.lcm(&binom(n, j))); binom(i, j) * (l / binom(n, j)) } else { BigInt::zero() });
    let le = mk(&|n, i, j| if j <= i { binom(i, j) << (n - i) } else { BigInt::zero() }); let ri = mk(&|n, i, j| if j >= i { binom(n - i, j - i) << i } else { BigInt::zero() });
    let mut c = p.c.clone(); for d in 0..3 { if !(d == 0 && unit) { c = axis(n, &c, d, &sh[d]); } } for d in 0..3 { c = axis(n, &c, d, &be[d]); }
    let mut level = vec![(c, [0u64; 3], [0u32; 3])]; let (mut nb, mut dep, mut bits) = (0, 0, 0);
    while !level.is_empty() {
        nb += level.len(); if nb > maxbox || dep > maxdepth { return (false, nb, dep, bits); }
        let next: Vec<(Option<Vec<_>>, u64)> = level.par_iter().map(|(b, lo, e)| {
            if b.iter().all(|x| !x.is_negative()) { return (Some(vec![]), b.iter().map(|x| x.bits()).max().unwrap()); }
            for i in [0, n[0]] { for j in [0, n[1]] { for l in [0, n[2]] { if b[p.ix(i, j, l)].is_negative() { if let Some(m) = neg { let c = [i, j, l]; m.lock().unwrap().push([0, 1, 2].map(|d| (lo[d] + (c[d] > 0) as u64) as f64 / (1u64 << e[d]) as f64)); return (Some(vec![]), 0); } return (None, 0); } } } }
            let g = b.iter().fold(BigInt::zero(), |a, x| a.gcd(x)); let b: Vec<BigInt> = b.iter().map(|x| x / &g).collect();
            let top = b.iter().map(|x| x.bits()).max().unwrap(); let f: Vec<f64> = b.iter().map(|x| { let s = top.saturating_sub(60); let y: BigInt = x >> s; num_traits::ToPrimitive::to_f64(&y).unwrap() }).collect(); // floats choose the axis only
            let mut var = [0.0f64; 3]; for i in 0..=n[0] { for j in 0..=n[1] { for l in 0..=n[2] { let q = f[p.ix(i, j, l)]; if i > 0 { var[0] = var[0].max((q - f[p.ix(i - 1, j, l)]).abs() * n[0] as f64); } if j > 0 { var[1] = var[1].max((q - f[p.ix(i, j - 1, l)]).abs() * n[1] as f64); } if l > 0 { var[2] = var[2].max((q - f[p.ix(i, j, l - 1)]).abs() * n[2] as f64); } } } }
            let d = (0..3).fold(0, |a, i| if var[i] > var[a] { i } else { a }); let mut out = vec![];
            for (h, mt) in [(0u64, &le[d]), (1, &ri[d])] { let mut l2 = *lo; let mut e2 = *e; l2[d] = 2 * l2[d] + h; e2[d] += 1;
                let below = |i: usize, j: usize| (BigInt::from(l2[i] + 1) << e2[j]) < (BigInt::from(l2[j]) << e2[i]); // the box has x_i < x_j everywhere
                if below(1, 2) || sym == Sym::All && below(0, 1) { continue; }
                out.push((axis(n, &b, d, mt), l2, e2)); }
            (Some(out), 0) }).collect();
        level = vec![]; for (x, b) in next { bits = bits.max(b); match x { None => return (false, nb, dep, bits), Some(v) => level.extend(v) } } if !level.is_empty() { dep += 1; }
    }
    (true, nb, dep, bits)
}
/// checks on the multipliers apart from positivity and the window part
pub fn static_checks(c: &Long) -> Vec<String> {
    let mut b = c.base.clone(); // the checks of flagcert on T, half, Y, r, sbar; the ones on P and Q' differ
    b.qc = keys(flagcert::QDEG).into_iter().map(|k| (k, if k == [0, 0, 0] { BigInt::one() } else { BigInt::zero() })).collect(); b.pc.iter_mut().find(|x| x.0 == [0, 0, 0]).unwrap().1 = BigInt::one() << 200;
    let mut bad = flagcert::static_checks(&b); let mut ck = |x: bool, s: &str| if !x { bad.push(s.to_string()); };
    let mut k: Vec<P3> = c.base.qc.iter().map(|x| x.0).collect(); k.sort(); let mut k0 = keys(c.qdeg); k0.sort(); ck(k == k0, "Q keys"); ck(&c.base.sn * 1_000_000 >= &c.base.sd * 252_751, "sbar below the proved bound 252751/10^6");
    let mut k: Vec<P3> = c.v.iter().map(|x| x.0).collect(); k.sort(); let n = k.len(); k.dedup(); ck(k.len() == n && k.iter().all(|x| vkey(*x) == *x && x[0] + x[1] + x[2] <= c.vdeg), "V keys");
    ck(!c.base.qc.iter().map(|x| &x.1 * orbit3(x.0).len()).sum::<BigInt>().is_negative(), "Q'(0) >= 0"); ck(c.p1_0().is_positive(), "P1(0) > 0");
    ck(c.p1().iter().all(|x| x.0.iter().sum::<i32>() <= c.qdeg), "range of P1 at most qdeg");
    for r in &c.rows { ck(!r.f.is_empty() && r.f.iter().all(|x| if r.kind == Kind::Diag { x.0[0] >= x.0[1] } else { x.0[0] <= 0 }), "F row outside its half space"); let mut s: Vec<P3> = r.f.iter().map(|x| x.0).collect(); s.sort(); let n = s.len(); s.dedup(); ck(s.len() == n, "F row repeats a site"); }
    bad
}
/// P1hat straight from the definition: average over the 48 isometries of w1hat, point by point (check of `p1`)
pub fn p1_brute(c: &Long) -> bool {
    let mut w: HashMap<P3, Q> = HashMap::new(); let one = BigInt::one(); for (k, x) in &c.v { for y in vorbit(*k) { *w.entry(y).or_insert_with(Q::zero) += Q::new(x.clone(), &one << c.base.flin); } } for (p, x) in c.frows() { *w.entry(p).or_insert_with(Q::zero) += Q::new(x, &one << (c.base.flin + 2 * c.ff)); }
    let r = c.qdeg; let have: HashMap<P3, BigInt> = c.p1().into_iter().collect(); let den = BigInt::from(48) << (c.base.flin + 2 * c.ff); let pc: HashMap<P3, BigInt> = c.base.pc.iter().cloned().collect();
    keys(r).iter().all(|k| { let mut s = Q::zero(); for g in group() { if let Some(x) = w.get(&act(&g, *k)) { s += x; } } s /= Q::from_integer(48.into()); if let Some(x) = pc.get(k) { s += Q::new(x.clone(), &one << c.base.flin); } s == Q::new(have.get(k).cloned().unwrap_or_default(), den.clone()) })
}
