//! Parts of a verifier for the row (D) of deficit.md that follow from that text alone: the checks (24) to (26), the eight tables as functions on a window,
//! and the coefficients S_i with two-sided enclosures. Report: numerics/genverify5.md
use crate::deficit::{c_table, check26, cone25, d_table, Par};
use crate::gen::{par_dyn, Win};
use crate::geom::signed_perms;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;
pub type K3 = [i32; 3];
pub const NAMES: [&str; 8] = ["n0", "n1", "E", "v0", "v1", "D", "b0", "b1"];
pub fn qi(n: i64) -> Q { Q::from(BigInt::from(n)) }
fn key(y: K3) -> K3 { let mut v = y.map(|x| x.abs()); v.sort(); [v[2], v[1], v[0]] }
pub fn norm1(y: K3) -> i32 { y.iter().map(|x| x.abs()).sum() }

/// What a file has to give. c: the tables c(1,1), c(1,2), c(2,2), 1024 values each; bit 1 = spin -1; bits: the common pairs (sigma_m, tau_m), those of I first,
/// then the tips next to sigma and next to tau, then the exclusive pairs (sigma, tau).
#[derive(Clone)]
pub struct Data { pub r: Q, pub phi: [Q; 3], pub t: Q, pub u: [Q; 2], pub c: [Vec<Q>; 3] }
pub const CASES: [(usize, usize); 3] = [(1, 1), (1, 2), (2, 2)];
impl Data {
    pub fn par(&self) -> Par<Q> { Par::new(self.r.clone(), self.phi.clone()) }
    /// the equality solution of (26), rounded up to 2^-bits
    pub fn fill_c(&mut self, bits: u32) {
        let d = Q::from(BigInt::one() << bits);
        for (k, (n, beta)) in CASES.iter().enumerate() { self.c[k] = c_table(&self.par(), *n, *beta, &self.t, &self.u[beta - 1]).iter().map(|x| (x * &d).ceil() / &d).collect(); }
    }
    /// r > 1, t, U > 1, (24), (25), (26). Ok: the least relative room of (24), (25, beta = 1), (25, beta = 2), (26) x 3
    pub fn checks(&self) -> Result<Vec<f64>, String> {
        let one = Q::one();
        if self.r <= one || self.t <= one || self.u.iter().any(|u| *u <= one) { return Err("r, t, U1, U2 must be > 1".into()); }
        if self.c.iter().any(|c| c.len() != 1024) { return Err("a table c does not have 1024 values".into()); }
        let p = self.par();
        let mut out = vec![];
        let (l, m) = (&self.t * (p.r(5) + p.r(1)), p.r(4) * (p.r(6) + &one));
        if l < m { return Err("(24) fails".into()); }
        out.push((l / m - &one).to_f64().unwrap());
        for beta in 1..=2 { let (lo, hi) = cone25(&p, beta, &self.u[beta - 1]); if lo.is_negative() { return Err(format!("(25) fails for beta = {beta}")); } out.push((lo / hi).to_f64().unwrap()); }
        for (k, (n, beta)) in CASES.iter().enumerate() { let (bad, all, room) = check26(&p, *n, *beta, &self.t, &self.u[beta - 1], &self.c[k]); if bad > 0 { return Err(format!("(26) fails for (n, beta) = ({n}, {beta}): {bad} of {all}")); } out.push(room.to_f64().unwrap()); }
        Ok(out)
    }
    /// each entry as a sum of weight * table; a table = positions (layer, x, y) of the spins it depends on, and a value for each word of them.
    /// n0, E, b0 have six sites: the star of i in the first layer, and tau_i
    pub fn tables(&self) -> Tables {
        let p = self.par();
        let s = |k: usize, i: usize| crate::deficit::sp(k, i);
        let sum = |k: usize, a: usize, b: usize| (a..b).map(|i| s(k, i)).sum::<i32>();
        let all = |f: &dyn Fn(usize) -> Q| (0..1024).map(f).collect::<Vec<Q>>();
        let all6 = |f: &dyn Fn(usize) -> Q| (0..64).map(f).collect::<Vec<Q>>();
        let (phi, pb) = (|x: i32| p.phi(x), |x: i32| p.phib(x));
        let star: [K3; 10] = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1], [1, 1, 0], [1, -1, 0], [1, 0, 1], [1, 0, -1]]; // i in both layers and its neighbours
        // i = (0,0), j = (1,0): sigma_i, sigma_j, tau_i, tau_j, neighbours of i (layer l), neighbours of j (layer 0)
        let six = star[..6].to_vec();
        let two = |l: i32| -> Vec<K3> { vec![[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 0], [l, -1, 0], [l, 0, 1], [l, 0, -1], [0, 2, 0], [0, 1, 1], [0, 1, -1]] };
        let ten = |m: &[(i32, i32)], e: &[(i32, i32)]| -> Vec<K3> { let mut v = vec![]; for (x, y) in m { v.push([0, *x, *y]); v.push([1, *x, *y]); } v.extend([[-1, 0, 0], [2, 0, 0]]); for (x, y) in e { v.push([0, *x, *y]); v.push([1, *x, *y]); } v };
        let (s1, s2) = (ten(&[(1, 0)], &[(-1, 0), (0, 1), (0, -1)]), ten(&[(1, 0), (0, 1)], &[(-1, 0), (0, -1)]));
        let n0 = |f: &dyn Fn(i32) -> Q| vec![(1, six.clone(), all6(&|k| p.n0(f, s(k, 0), s(k, 1), sum(k, 2, 6))))];
        let n1 = |f: &dyn Fn(i32) -> Q| vec![(1, two(0), all(&|k| p.n1(f, s(k, 0), s(k, 1), s(k, 2), s(k, 3), s(k, 1) + sum(k, 4, 7), s(k, 0) + sum(k, 7, 10))))];
        vec![n0(&phi), n1(&phi), vec![(1, six.clone(), all6(&|k| p.e(s(k, 0), s(k, 1), sum(k, 2, 6))))],
            vec![(1, star.to_vec(), all(&|k| p.v0(s(k, 0), s(k, 1), &[2, 3, 4, 5].map(|i| s(k, i)), &[6, 7, 8, 9].map(|i| s(k, i)))))],
            vec![(1, two(1), all(&|k| p.v1(s(k, 0), s(k, 2), s(k, 1), s(k, 3), sum(k, 4, 7), sum(k, 7, 10))))],
            vec![(4, s1, d_table(&p, 1, &self.c[0])), (8, s2.clone(), d_table(&p, 1, &self.c[1])), (4, s2, d_table(&p, 2, &self.c[2]))],
            n0(&pb), n1(&pb)]
    }
}
/// all ways to put the labelled positions into the window by an isometry of Z^3, as lists of site numbers
pub fn placements(pos: &[K3], w: &Win) -> Vec<Vec<usize>> {
    let ix: BTreeMap<_, usize> = w.sites.iter().enumerate().map(|(i, s)| (*s, i)).collect();
    let mut out = vec![];
    for g in signed_perms() { let im: Vec<_> = pos.iter().map(|p| g((p[0], p[1], p[2]))).collect();
        for s in &w.sites { let d = (s.0 - im[0].0, s.1 - im[0].1, s.2 - im[0].2);
            let v: Vec<usize> = im.iter().filter_map(|p| ix.get(&(p.0 + d.0, p.1 + d.1, p.2 + d.2)).copied()).collect();
            if v.len() == pos.len() { out.push(v); } } }
    out.sort(); out.dedup();
    out
}
/// which copies of a table are averaged. Origin: the 48 signed coordinate permutations about the origin and the global flip (longcert 5); All: every isometry with the image in the window
#[derive(Clone, Copy, PartialEq)]
pub enum Copies { Origin, All }
fn copies(pos: &[K3], w: &Win, m: Copies) -> Vec<Vec<usize>> {
    if m == Copies::All { return placements(pos, w); }
    let ix: BTreeMap<_, usize> = w.sites.iter().enumerate().map(|(i, s)| (*s, i)).collect();
    signed_perms().iter().filter_map(|g| pos.iter().map(|p| ix.get(&g((p[0], p[1], p[2]))).copied()).collect::<Option<Vec<usize>>>()).collect()
}
/// a polynomial in the spins with integer coefficients: value = (sum co)/den, and true table mean in [value, value + err]
pub struct Poly { pub co: Vec<(u32, i128)>, pub den: BigInt, pub err: Q, pub copies: Vec<usize> }
/// the mean over all placements; table values rounded down to 2^-bits
pub fn polys(d: &Data, w: &Win, bits: u32) -> Result<Vec<Poly>, String> { polys_of(&d.tables(), w, bits, Copies::All) }
pub type Tables = Vec<Vec<(i64, Vec<K3>, Vec<Q>)>>;
pub fn polys_of(t: &Tables, w: &Win, bits: u32, m: Copies) -> Result<Vec<Poly>, String> {
    let one = BigInt::one() << bits;
    t.iter().zip(NAMES).map(|(e, name)| {
        let pl: Vec<_> = e.iter().map(|x| copies(&x.1, w, m)).collect();
        if pl.iter().any(|p| p.is_empty() || m == Copies::Origin && p.len() != 48) { return Err(format!("the table {name} has no copy in the window")); }
        let l = pl.iter().fold(1usize, |a, p| a.lcm(&p.len()));
        let mut co: BTreeMap<u32, BigInt> = BTreeMap::new();
        for ((wt, _, tab), pl) in e.iter().zip(&pl) {
            if *wt < 0 { return Err("negative weight".into()); }
            let mut a: Vec<BigInt> = tab.iter().map(|x| (x * &Q::from(one.clone())).floor().to_integer()).collect();
            let z = tab.len(); let mut h = 1; while h < z { for i in 0..z { if i & h == 0 { let (x, y) = (&a[i] + &a[i | h], &a[i] - &a[i | h]); a[i] = x; a[i | h] = y; } } h *= 2; }
            for p in pl { for (m, x) in a.iter().enumerate() { if !x.is_zero() { let mask: u32 = (0..p.len()).filter(|i| m >> i & 1 == 1).map(|i| 1u32 << p[i]).sum(); *co.entry(mask).or_default() += x * *wt * (l / pl.len()) * (1024 / z); } } }
        }
        co.retain(|m2, x| !x.is_zero() && (m == Copies::All || m2.count_ones() % 2 == 0)); // the mean over the flip has no odd part
        let ni = w.sites.len() - w.ns;
        if (co.values().map(|x| x.abs()).sum::<BigInt>() << ni).bits() > 125 { return Err(format!("i128 too small for {name}")); }
        Ok(Poly { co: co.into_iter().map(|(m, x)| (m, x.to_i128().unwrap())).collect(), den: &one * 1024 * l, err: Q::new(e.iter().map(|x| x.0).sum::<i64>().into(), one.clone()), copies: pl.iter().map(|p| p.len()).collect() })
    }).collect()
}
/// for every shell word b: f(b, numerators n_i, v) with E_b[poly i] = n_i/(v den_i)
pub fn expect<T: Send>(w: &Win, r: (&BigInt, &BigInt), ps: &[Poly], th: usize, f: &(dyn Fn(u32, &[BigInt], &BigInt) -> T + Sync)) -> Vec<T> {
    let (ns, ni, nb) = (w.ns, w.sites.len() - w.ns, w.bonds.len());
    let pw: Vec<BigInt> = (0..=nb).map(|e| num_traits::pow(r.0.clone(), e) * num_traits::pow(r.1.clone(), nb - e)).collect();
    let (full, lb, n2) = ((1u32 << ns) - 1, 12.min(ns), 1usize << ni);
    par_dyn(1usize << (ns - lb), th, |hi| {
        let hb = (hi as u32) << lb;
        let mut e = vec![vec![0u8; n2]; 1 << lb];
        for (lo, e) in e.iter_mut().enumerate() { w.energies(hb | lo as u32, e); }
        let mut num = vec![vec![BigInt::zero(); ps.len()]; 1 << lb];
        for (i, p) in ps.iter().enumerate() {
            let mut a = vec![0i128; n2 << lb];
            for (m, x) in &p.co { let s = (m & full & hb).count_ones() % 2 == 1; a[((m & ((1 << lb) - 1)) as usize) * n2 + (m >> ns) as usize] += if s { -x } else { *x }; }
            let mut d = 1; while d < a.len() { for ch in a.chunks_mut(2 * d) { let (x, y) = ch.split_at_mut(d); for (x, y) in x.iter_mut().zip(y) { (*x, *y) = (*x + *y, *x - *y); } } d *= 2; }
            for (lo, o) in a.chunks(n2).enumerate() { let mut bk = vec![0i128; nb + 1]; for (x, k) in o.iter().zip(&e[lo]) { bk[*k as usize] += x; } num[lo][i] = (0..=nb).filter(|k| bk[*k] != 0).map(|k| &pw[k] * bk[k]).sum(); }
        }
        num.iter().enumerate().map(|(lo, n)| { let mut c = vec![0i64; nb + 1]; for k in &e[lo] { c[*k as usize] += 1; } let v: BigInt = (0..=nb).filter(|k| c[*k] != 0).map(|k| &pw[k] * c[k]).sum(); f(hb | lo as u32, n, &v) }).collect::<Vec<_>>()
    }).into_iter().flatten().collect()
}
/// enclosures of m_i(b) from the numerators
pub fn moments(ps: &[Poly], n: &[BigInt], v: &BigInt) -> Vec<(Q, Q)> { ps.iter().zip(n).map(|(p, x)| { let a = Q::new(x.clone(), v * &p.den); let b = &a + &p.err; (a, b) }).collect() }
/// (34): sum over i of the least product, a lower bound of sum S_i m_i(b)
pub fn row_low(s: &[(Q, Q)], m: &[(Q, Q)]) -> Q { s.iter().zip(m).map(|(s, m)| [&s.0 * &m.0, &s.0 * &m.1, &s.1 * &m.0, &s.1 * &m.1].into_iter().min().unwrap()).fold(Q::zero(), |a, x| a + x) }
/// the same bound in integers for a sweep: `low` gives n with sum S_i m_i(b) >= n/(v den). S_i rounded outwards to 2^-96
pub struct RowInt { s: Vec<(BigInt, BigInt)>, k: Vec<BigInt>, e: Vec<BigInt>, pub den: BigInt }
impl RowInt {
    pub fn new(s: &[(Q, Q)], ps: &[Poly]) -> RowInt {
        assert_eq!(s.len(), ps.len());
        let d = ps.iter().fold(BigInt::one(), |a, p| a.lcm(&p.den).lcm(p.err.denom()));
        let u = Q::from(BigInt::one() << 96);
        RowInt { s: s.iter().map(|(a, b)| ((a * &u).floor().to_integer(), (b * &u).ceil().to_integer())).collect(), k: ps.iter().map(|p| &d / &p.den).collect(), e: ps.iter().map(|p| (&p.err * &Q::from(d.clone())).to_integer()).collect(), den: d << 96 }
    }
    pub fn low(&self, n: &[BigInt], v: &BigInt) -> BigInt {
        (0..n.len()).map(|i| { let a = &n[i] * &self.k[i]; let b = &a + v * &self.e[i]; let (l, h) = &self.s[i]; [l * &a, l * &b, h * &a, h * &b].into_iter().min().unwrap() }).sum()
    }
}
/// m_i(b) as exact rationals, by enumeration of the inner words
pub fn exact_moments(d: &Data, w: &Win, words: &[u32]) -> Vec<Vec<Q>> { exact_of(&d.tables(), &d.r, w, words, Copies::All) }
pub fn exact_of(t: &Tables, r: &Q, w: &Win, words: &[u32], m: Copies) -> Vec<Vec<Q>> {
    let pl: Vec<Vec<_>> = t.iter().map(|e| e.iter().map(|x| copies(&x.1, w, m)).collect()).collect();
    words.iter().map(|b| {
        let mut e = vec![0u8; 1 << (w.sites.len() - w.ns)]; w.energies(*b, &mut e);
        let wt: Vec<Q> = e.iter().map(|k| num_traits::pow(r.clone(), *k as usize)).collect();
        let v = wt.iter().fold(Q::zero(), |a, x| a + x);
        t.iter().zip(&pl).map(|(e, pl)| { let mut tot = Q::zero();
            for ((c, _, tab), pl) in e.iter().zip(pl) { let mut sum = Q::zero(); let z = tab.len() - 1;
                for (s, wt) in wt.iter().enumerate() { let cfg = b | (s as u32) << w.ns; let mut cnt = BTreeMap::<usize, i64>::new(); for p in pl { *cnt.entry((0..p.len()).map(|i| ((cfg >> p[i] & 1) as usize) << i).sum()).or_default() += 1; } for (k, n) in cnt { sum += wt * &(if m == Copies::Origin { (&tab[k] + &tab[z ^ k]) / qi(2) } else { tab[k].clone() }) * qi(n); } }
                tot += sum * qi(*c) / qi(pl.len() as i64); }
            tot / &v }).collect() }).collect()
}

// ---- the coefficients S_i
/// Laurent polynomial in z_1, z_2, z_3
pub type Pol = BTreeMap<K3, Q>;
fn mul(a: &Pol, b: &Pol) -> Pol { let mut c = Pol::new(); for (x, p) in a { for (y, q) in b { *c.entry([x[0] + y[0], x[1] + y[1], x[2] + y[2]]).or_insert_with(Q::zero) += p * q; } } c.retain(|_, x| !x.is_zero()); c }
fn add(a: &Pol, b: &Pol, f: &Q) -> Pol { let mut c = a.clone(); for (y, q) in b { *c.entry(*y).or_insert_with(Q::zero) += f * q; } c.retain(|_, x| !x.is_zero()); c }
fn con(x: Q) -> Pol { if x.is_zero() { Pol::new() } else { [([0; 3], x)].into() } }
/// coefficient of t^i eta^j is c[i][j]; the text has one row (i = 0) only
fn eval(c: &[Vec<Q>], t: &Pol, eta: &Pol) -> Pol { c.iter().rev().fold(Pol::new(), |a, row| add(&mul(&a, t), &row.iter().rev().fold(Pol::new(), |a, x| add(&mul(&a, eta), &con(x.clone()), &Q::one())), &Q::one())) }
/// the eight polynomials s_i(k) of (30), as coefficients of z^v
pub fn s_polys(al: &[Vec<Q>], ga: &[Vec<Q>]) -> Result<Vec<Pol>, String> { s_polys_ph(al, ga, -2) }
/// ph = 4 + `slope` eta; -2 is right, +2 a control
pub fn s_polys_ph(al: &[Vec<Q>], ga: &[Vec<Q>], slope: i64) -> Result<Vec<Pol>, String> {
    let x: Vec<Pol> = (0..3).map(|a| { let mut p = con(qi(1)); for d in [-1, 1] { let mut e = [0; 3]; e[a] = d; p.insert(e, Q::new((-1).into(), 2.into())); } p }).collect();
    let mut s = vec![Pol::new(); 8];
    for i in 0..3 { let (j, l) = ((i + 1) % 3, (i + 2) % 3);
        for (eta, den) in [(Pol::new(), 3), (x[j].clone(), 6), (x[l].clone(), 6), (add(&x[j], &x[l], &qi(1)), 3)] {
            let (a, g) = (eval(al, &x[i], &eta), eval(ga, &x[i], &eta));
            let ph = add(&con(qi(4)), &eta, &qi(slope)); let aa = mul(&a, &a);
            let y0 = mul(&mul(&add(&con(qi(2)), &x[i], &qi(-1)), &aa), &g);
            let (xx, y) = (add(&add(&a, &a, &qi(1)), &y0, &qi(2)), mul(&y0, &g));
            let neg = |p: &Pol| add(&Pol::new(), p, &qi(-1));
            let w = [xx.clone(), mul(&ph, &xx), add(&Pol::new(), &mul(&a, &eta), &qi(-2)), neg(&aa), neg(&mul(&ph, &aa)), neg(&aa), neg(&y), neg(&mul(&ph, &y))];
            for (s, c) in s.iter_mut().zip(&w) { *s = add(s, &mul(c, &x[i]), &Q::new(1.into(), den.into())); }
        } }
    for (p, n) in s.iter().zip(NAMES) {
        if !p.values().fold(Q::zero(), |a, x| a + x).is_zero() { return Err(format!("s_{n}(0) is not 0")); }
        if p.iter().any(|(v, x)| p.get(&key(*v)) != Some(x)) { return Err(format!("s_{n} is not symmetric")); }
    }
    Ok(s)
}
/// H(y) as a combination of Green values Gamma(z) (g = 2 Gamma), by (32) and (33). `first`: reduce the smallest coordinate >= 2 first instead of the largest (another path, for tests)
pub fn h_form(y: K3, first: bool, h100: &Q) -> BTreeMap<K3, Q> {
    let mut v = key(y);
    let mut f: BTreeMap<K3, Q> = BTreeMap::new();
    let two = qi(2);
    loop {
        let a = if first { (0..3).rev().find(|a| v[*a] >= 2) } else { (0..3).find(|a| v[*a] >= 2) };
        let Some(a) = a else { break };
        let mut m = v; m[a] -= 1;
        *f.entry(key(m)).or_insert_with(Q::zero) += qi(4 * m[a] as i64);
        v[a] -= 2;
    }
    let mut put = |k: K3, x: Q| *f.entry(k).or_insert_with(Q::zero) += x;
    match key(v) { [0, 0, 0] => {}, [1, 0, 0] => put([0; 3], &two * h100), [1, 1, 0] => put([0; 3], qi(1)), _ => { put([0; 3], Q::new(5.into(), 3.into())); put([1, 1, 0], -two); } }
    f
}
/// S_i = sum over keys z of coefficient * Gamma(z), from P1-hat (one value for each key) by (31)
pub fn s_forms(s: &[Pol], p1: &BTreeMap<K3, Q>, first: bool, h100: &Q) -> Vec<BTreeMap<K3, Q>> {
    let size = |k: K3| { let mut n = if k[0] == k[1] && k[1] == k[2] { 1 } else if k[0] == k[1] || k[1] == k[2] { 3 } else { 6 }; for x in k { if x != 0 { n *= 2; } } n };
    let mut memo: BTreeMap<K3, BTreeMap<K3, Q>> = BTreeMap::new();
    let dp = p1.values().fold(BigInt::one(), |a, x| a.lcm(x.denom()));
    s.iter().map(|s| {
        let ds = s.values().fold(BigInt::one(), |a, x| a.lcm(x.denom()));
        let si: Vec<(K3, BigInt)> = s.iter().map(|(v, x)| (*v, (x * &Q::from(ds.clone())).to_integer())).collect();
        let mut hc: BTreeMap<K3, BigInt> = BTreeMap::new();
        for (y, p) in p1 { assert_eq!(key(*y), *y); let p = (p * &Q::from(dp.clone())).to_integer() * size(*y); for (v, x) in &si { *hc.entry(key([y[0] + v[0], y[1] + v[1], y[2] + v[2]])).or_default() -= &p * x; } }
        let den = &dp * &ds;
        let mut out: BTreeMap<K3, Q> = BTreeMap::new();
        for (y, c) in hc { if c.is_zero() { continue; } let c = Q::new(c, den.clone()); for (z, x) in memo.entry(y).or_insert_with(|| h_form(y, first, h100)) { *out.entry(*z).or_insert_with(Q::zero) += &c * &*x; } }
        out.retain(|_, x| !x.is_zero());
        out
    }).collect()
}
/// greatest |z|_1 of a Green value that occurs
pub fn range(f: &[BTreeMap<K3, Q>]) -> i32 { f.iter().flat_map(|f| f.keys().map(|k| norm1(*k))).max().unwrap_or(0) }
/// two-sided bound of a combination; a value that is not in the table is an error
pub fn enclose(f: &BTreeMap<K3, Q>, table: &BTreeMap<K3, (Q, Q)>) -> Result<(Q, Q), String> {
    let (mut lo, mut hi) = (Q::zero(), Q::zero());
    for (k, c) in f { let (a, b) = table.get(k).ok_or(format!("no enclosure of Gamma at {k:?}, |z|_1 = {}", norm1(*k)))?; if a > b { return Err(format!("empty enclosure at {k:?}")); } if c.is_negative() { lo += c * b; hi += c * a; } else { lo += c * a; hi += c * b; } }
    Ok((lo, hi))
}
pub fn green_table(n: usize) -> BTreeMap<K3, (Q, Q)> { crate::green::green(n, &crate::green::Rule::default()).iter().map(|(k, v)| (*k, v.bounds())).collect() }

/// the data of a `def` line and three `ctab` rows. The slots of longcert 5: m = (0, delta_m), 4 + m = (1, delta_m), 8 and 9 the sites below and above
pub fn data5(r: &Q, def: &[Q], c: [&Vec<Q>; 3]) -> Data {
    let slot: [K3; 10] = [[0, 1, 0], [0, 0, 1], [0, -1, 0], [0, 0, -1], [1, 1, 0], [1, 0, 1], [1, -1, 0], [1, 0, -1], [-1, 0, 0], [2, 0, 0]];
    let mut d = Data { r: r.clone(), phi: [def[0].clone(), def[1].clone(), def[2].clone()], t: def[8].clone(), u: [def[9].clone(), def[10].clone()], c: [vec![qi(0); 1024], vec![qi(0); 1024], vec![qi(0); 1024]] };
    let pos: Vec<Vec<K3>> = d.tables()[5].iter().map(|x| x.1.clone()).collect();
    for k in 0..3 { let to: Vec<usize> = slot.iter().map(|s| pos[k].iter().position(|p| p == s).unwrap()).collect(); d.c[k] = vec![qi(0); 1024]; for q in 0..1024usize { d.c[k][(0..10).map(|i| (q >> i & 1) << to[i]).sum::<usize>()] = c[k][q].clone(); } }
    d
}
// ---- a small text format for the tests (not the format of any certificate)
pub struct Test { pub d: Data, pub al: Vec<Vec<Q>>, pub ga: Vec<Vec<Q>>, pub inner: Vec<(i32, i32, i32)>, pub p1: BTreeMap<K3, Q> }
pub fn read(text: &str) -> Test {
    let q = |s: &str| s.parse::<Q>().unwrap();
    let mut t = Test { d: Data { r: qi(1), phi: [qi(0), qi(0), qi(0)], t: qi(0), u: [qi(0), qi(0)], c: Default::default() }, al: vec![], ga: vec![], inner: vec![], p1: BTreeMap::new() };
    let mut den = Q::one();
    for l in text.lines() { let w: Vec<&str> = l.split_whitespace().collect(); if w.is_empty() || w[0].starts_with('#') { continue; } let v = &w[1..];
        match w[0] { "r" => t.d.r = q(v[0]), "phi" => t.d.phi = [q(v[0]), q(v[1]), q(v[2])], "tip" => t.d.t = q(v[0]), "pair" => t.d.u = [q(v[0]), q(v[1])], "cbits" => den = Q::from(BigInt::one() << v[0].parse::<u32>().unwrap()),
            "alpha" => t.al.push(v.iter().map(|x| q(x)).collect()), "gamma" => t.ga.push(v.iter().map(|x| q(x)).collect()),
            "inner" => t.inner = v.iter().map(|s| { let x: Vec<i32> = s.split(',').map(|x| x.parse().unwrap()).collect(); (x[0], x[1], x[2]) }).collect(),
            "P1" => { let x: Vec<i32> = v[0].split(',').map(|x| x.parse().unwrap()).collect(); t.p1.insert([x[0], x[1], x[2]], q(v[1])); }
            "c11" => t.d.c[0] = v.iter().map(|x| q(x) / &den).collect(), "c12" => t.d.c[1] = v.iter().map(|x| q(x) / &den).collect(), "c22" => t.d.c[2] = v.iter().map(|x| q(x) / &den).collect(),
            _ => panic!("line {}", w[0]) } }
    t
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn s_against_the_formula() { // identities of rational functions, checked at rational z
        let f = |a: i64, b: i64| Q::new(a.into(), b.into());
        let (al, ga) = (vec![vec![f(4, 5), f(-3, 20), f(1, 50)], vec![f(1, 7), f(1, 9)]], vec![vec![f(3, 5), f(1, 10)], vec![f(-1, 11)]]);
        for one_row in [true, false] {
            let (al, ga) = if one_row { (al[..1].to_vec(), ga[..1].to_vec()) } else { (al.clone(), ga.clone()) };
            let s = s_polys(&al, &ga).unwrap();
            let z = [f(2, 1), f(-1, 3), f(5, 7)];
            let x: Vec<Q> = z.iter().map(|z| qi(1) - (z + z.recip()) / qi(2)).collect();
            let at = |c: &Vec<Vec<Q>>, t: &Q, e: &Q| { let mut v = qi(0); for (i, r) in c.iter().enumerate() { for (j, k) in r.iter().enumerate() { v += k * num_traits::pow(t.clone(), i) * num_traits::pow(e.clone(), j); } } v };
            let m = [f(1, 2), f(-2, 3), f(3, 1), f(1, 5), f(7, 4), f(-1, 6), f(2, 9), f(5, 1)];
            let mut want = qi(0);
            for o in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] { let mut e = qi(0); for i in o { // (1), (2) literally
                let t = &x[i]; let (a, g) = (at(&al, t, &e), at(&ga, t, &e)); let ph = qi(4) - qi(2) * &e;
                let (n, b, v) = (&m[0] + &ph * &m[1], &m[6] + &ph * &m[7], &m[3] + &ph * &m[4] + &m[5]);
                want += t * (qi(2) * &a * (&n - &e * &m[2]) - &a * &a * v + (qi(2) - t) * &a * &a * (qi(2) * &g * &n - &g * &g * b)) / qi(6); e += t; } }
            let pw = |z: &Q, n: i32| { let p = num_traits::pow(z.clone(), n.unsigned_abs() as usize); if n < 0 { p.recip() } else { p } };
            let got = s.iter().zip(&m).map(|(s, m)| m * s.iter().map(|(v, c)| c * pw(&z[0], v[0]) * pw(&z[1], v[1]) * pw(&z[2], v[2])).fold(qi(0), |a, x| a + x)).fold(qi(0), |a, x| a + x);
            assert_eq!(got, want);
        }
    }
}
