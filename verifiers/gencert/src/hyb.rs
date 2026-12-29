//! `longcert 6` (numerics/joint.md, section 4 with the clarifications at its end): lines `H N A:c ..` = functions f = 2^-g sum c sigma_A on one side of a plane through the origin, A any finite nonempty site sets.
//! f theta f is expanded over ordered pairs into the sets A xor theta(B); these are collected by class under the isometries of Z^3.  Empty set and pairs go to P1^, classes with a copy in the window to the margin,
//! the others ("free") are charged with sum |h|.  Integers and rationals only.
//! `longcert 7` (numerics/longcert7.md): lines `R x B l` add l 2^-fg (sigma_x sigma_B - sum_T c_|T| sigma_(B xor T)), T odd subset of the neighbours of x, to the class weights before they are sorted.
//! `longcert 8` (numerics/exponent-referee.md, section 4): lines `E A:c ..` = functions f = 2^-g'' sum c sigma_A on x_1 >= 0; they add the weights of M_-1(A, B) - <sigma_(A xor theta B)> over all ordered pairs, M_-1 by equation (1) with 2a = 2 coth 2K.
use crate::{Gen, Th, Win};
use flagcert::{act, group, key_of, orbit3, P3, Q};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
pub type Set = Vec<P3>;
pub type HLine = (Th, Vec<(Set, BigInt)>);
fn sub(a: P3, b: P3) -> P3 { [a[0] - b[0], a[1] - b[1], a[2] - b[2]] }
/// least image under the 48 signed permutations, moved so that the least site is the origin
pub fn canon(a: &[P3], gr: &[([usize; 3], [i32; 3])]) -> Set {
    if a.is_empty() { return vec![]; } gr.iter().map(|g| { let mut b: Set = a.iter().map(|x| act(g, *x)).collect(); b.sort(); let m = b[0]; for x in b.iter_mut() { *x = sub(*x, m); } b }).min().unwrap()
}
pub fn xor(a: &[P3], b: &[P3]) -> Set { let (x, y): (BTreeSet<P3>, BTreeSet<P3>) = (a.iter().cloned().collect(), b.iter().cloned().collect()); x.symmetric_difference(&y).cloned().collect() }
/// deliberate errors for the controls of 4.9 (the verifier uses `No`)
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Wh { No, NoTheta, FreeZero, AbsEarly, PairsTwice, EmptyTwice, DistinctByRepeated, RepeatedByDistinct, FlipAfterAbs, NoDelta }
/// one line R: site x, set B, integer l
pub type RLine = (P3, Set, BigInt);
/// deliberate errors in the lines R (longcert7.md section 5)
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Rw { No, C3Sign, OneLeft, Dist2, Union, PlusC }
/// c_1, c_3, c_5 of tanh(K S) = c_1 e_1 + c_3 e_3 + c_5 e_5 in six signs, r = e^(2K)
pub fn coef(r: &Q) -> [Q; 3] { let t = |j: usize| { let x = num_traits::pow(r.clone(), j); (&x - Q::one()) / (&x + Q::one()) }; let n = |x: i64| Q::from_integer(x.into()); let (a, b, d) = (t(6), t(4), t(2)); [(&a + n(4) * &b + n(5) * &d) / n(32), (&a - n(3) * &d) / n(32), (&a - n(4) * &b + n(5) * &d) / n(32)] }
/// the coefficients the verifier uses: longcert7.md section 3, arithmetic (c): floor(2^e c_k) / 2^e, e = 44, and delta is charged; environment CE = another e, or CE = exact: way (a)
pub fn cused(r: &Q) -> [Q; 3] { let c = coef(r); let e: usize = match std::env::var("CE").as_deref() { Ok("exact") => return c, Ok(x) => x.parse().unwrap(), Err(_) => 44 }; let t = Q::from_integer(BigInt::one() << e); c.map(|x| (x * &t).floor() / &t) }
/// delta = sum over the lines of |l| 2^-fg (6 |c_1 - c~_1| + 20 |c_3 - c~_3| + 6 |c_5 - c~_5|), exact
pub fn delta(c: &Gen) -> Q { let r = Q::new(c.p.clone(), c.q.clone()); let (a, b) = (coef(&r), cused(&r)); let s = [6, 20, 6].iter().enumerate().map(|(i, n)| (&a[i] - &b[i]).abs() * Q::from_integer((*n).into())).fold(Q::zero(), |x, y| x + y); s * Q::new(c.rl.iter().map(|x| x.2.abs()).sum(), BigInt::one() << c.fg) }
pub const NB6: [P3; 6] = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]];
/// the 33 sets of one line: B with x (kind 0), and B xor T for the 32 odd subsets T of the neighbours of x (kind |T|)
pub fn flip_sets(x: &P3, b: &[P3], wr: Rw) -> Vec<(Set, usize)> {
    let mut nb: Vec<P3> = NB6.iter().map(|e| [x[0] + e[0], x[1] + e[1], x[2] + e[2]]).collect(); if wr == Rw::Dist2 { nb[0][0] += 1; } let mut v = vec![(xor(b, &[*x]), 0)];
    for m in 1u32..64 { let k = m.count_ones() as usize; if k % 2 == 0 || (wr == Rw::OneLeft && m == 7) { continue; } let t: Vec<P3> = (0..6).filter(|i| m >> i & 1 == 1).map(|i| nb[i]).collect(); v.push((if wr == Rw::Union { b.iter().chain(&t).cloned().collect::<BTreeSet<P3>>().into_iter().collect() } else { xor(b, &t) }, k)); } v
}
/// weights of the lines R per class, and their common denominator 2^fg den(c_1, c_3, c_5); a wrong verifier may meet sets of odd size: they are left out
pub fn flips(rl: &[RLine], r: &Q, fg: usize, wr: Rw) -> (BTreeMap<Set, BigInt>, BigInt) {
    let gr = group(); let mut c = cused(r); let d = c.iter().fold(BigInt::one(), |a, x| a.lcm(x.denom())); if wr == Rw::C3Sign { c[1] = -c[1].clone(); } if wr == Rw::PlusC { c = c.map(|x| -x); } let w: Vec<BigInt> = std::iter::once(d.clone()).chain(c.iter().map(|x| -(x * Q::from_integer(d.clone())).to_integer())).collect(); // by kind 0, 1, 3, 5
    let v: Vec<(Set, BigInt)> = rl.par_iter().flat_map_iter(|(x, b, l)| flip_sets(x, b, wr).into_iter().filter(|s| s.0.len() % 2 == 0).map(|(s, k)| (canon(&s, &gr), l * &w[(k + 1) / 2])).collect::<Vec<_>>()).collect(); let mut o: BTreeMap<Set, BigInt> = BTreeMap::new(); for (s, y) in v { *o.entry(s).or_insert_with(BigInt::zero) += y; } (o, d << fg)
}
/// one line E: sets and integers over 2^ge
pub type ELine = Vec<(Set, BigInt)>;
/// deliberate errors in the lines E (exponent-referee.md 4.7): 2 coth K or coth 2K for 2a, + for (-1)^(|S|-|U|), theta for vartheta in the first part, the second part left out, S = all common sites, weights over 2^-ge in place of 2^(-2 ge)
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Ew { No, CothK, Coth2K, Plus, Theta, NoSecond, AllCommon, Scale }
/// (2a)^k, k = 0..=n, 2a = 2 (p^2 + q^2) / (p^2 - q^2), exact
pub fn epow(r: &Q, n: usize, ew: Ew) -> Vec<Q> { let r2 = r * r; let one = Q::one(); let two = Q::from_integer(2.into()); let a = match ew { Ew::CothK => &two * (r + &one) / (r - &one), Ew::Coth2K => (&r2 + &one) / (&r2 - &one), _ => &two * (&r2 + &one) / (&r2 - &one) }; let mut v = vec![one]; for k in 0..n { let y = &v[k] * &a; v.push(y); } v }
/// u_k = floor(2^e (2a)^k) / 2^e (4.4, way (c)) with the same e as for the lines R (44; environment CE = another e, or exact)
pub fn eused(v: &[Q]) -> Vec<Q> { let e: usize = match std::env::var("CE").as_deref() { Ok("exact") => return v.to_vec(), Ok(x) => x.parse().unwrap(), Err(_) => 44 }; let t = Q::from_integer(BigInt::one() << e); v.iter().map(|x| (x * &t).floor() / &t).collect() }
pub fn vth(x: &P3) -> P3 { [1 - x[0], x[1], x[2]] }
/// the common sites that are replaced: x_1 = 0
pub fn esites(a: &[P3], b: &[P3], ew: Ew) -> Vec<P3> { let v: Vec<P3> = a.iter().filter(|x| b.contains(x) && (x[0] == 0 || ew == Ew::AllCommon)).cloned().collect(); assert!(v.len() < 20, "more than 19 common sites in one pair of sets"); v }
/// expansion of one ordered pair without the coefficient: (set, k, sign) stands for sign (2a)^k; the last entry is the second part
pub fn epair(a: &[P3], b: &[P3], ew: Ew) -> Vec<(Set, usize, i32)> {
    let s = esites(a, b, ew); let th = |v: &[P3]| -> Set { v.iter().map(|x| [-x[0], x[1], x[2]]).collect() }; let vt = |v: &[P3]| -> Set { if ew == Ew::Theta { th(v) } else { v.iter().map(vth).collect() } }; let base = xor(a, &vt(b)); let mut o = vec![];
    for m in 0..1u32 << s.len() { let u: Set = (0..s.len()).filter(|i| m >> i & 1 == 1).map(|i| s[i]).collect(); let k = u.len(); o.push((xor(&xor(&base, &u), &vt(&u)), k, if (s.len() - k) % 2 == 0 || ew == Ew::Plus { 1 } else { -1 })); }
    if ew != Ew::NoSecond { o.push((xor(a, &th(b)), 0, -1)); } o
}
/// the lines E as a matrix over the ordered pairs of their sets: sets, sum over the lines of c_A c_B, sum of |c_A c_B| (i128, checked)
pub fn ematrix(el: &[ELine]) -> (Vec<Set>, Vec<Vec<Option<(i128, i128)>>>) {
    let mut ix: BTreeMap<Set, usize> = BTreeMap::new(); let mut sets: Vec<Set> = vec![]; let m: Vec<Vec<(usize, i128)>> = el.iter().map(|l| l.iter().map(|(a, c)| { let mut a = a.clone(); a.sort(); let n = ix.len(); let i = *ix.entry(a.clone()).or_insert(n); if i == n { sets.push(a); } (i, c.to_i128().filter(|x| x.abs() < 1 << 55).expect("coefficients of E below 2^55")) }).collect()).collect(); assert!(el.len() < 1 << 15, "number of E lines"); let n = sets.len();
    let rows = (0..n).into_par_iter().map(|i| { let mut r = vec![None; n]; for l in &m { for (_, ci) in l.iter().filter(|x| x.0 == i) { for (j, c) in l { let e = r[*j].get_or_insert((0i128, 0i128)); e.0 += ci * c; e.1 += (ci * c).abs(); } } } r }).collect(); (sets, rows)
}
/// weights of the lines E per class, and their common denominator 2^(2 ge) den(u_k); a wrong verifier may meet sets of odd size: they are left out
pub fn eweights(el: &[ELine], r: &Q, ge: usize, ew: Ew) -> (BTreeMap<Set, BigInt>, BigInt) {
    let gr = group(); let (sets, rows) = ematrix(el); let n = sets.len(); let u = eused(&epow(r, sets.iter().map(|s| s.len()).max().unwrap_or(0), ew)); let km = (0..n).flat_map(|i| (0..n).map(move |j| (i, j))).filter(|&(i, j)| rows[i][j].is_some()).map(|(i, j)| esites(&sets[i], &sets[j], ew).len()).max().unwrap_or(0); let u = &u[..=km];
    let d = u.iter().fold(BigInt::one(), |a, x| a.lcm(x.denom())); let w: Vec<BigInt> = u.iter().map(|x| (x * Q::from_integer(d.clone())).to_integer()).collect();
    let raw = (0..n).into_par_iter().fold(HashMap::new, |mut o: HashMap<Set, BigInt>, i| { for j in 0..n { if let Some((x, _)) = rows[i][j] { for (s, k, g) in epair(&sets[i], &sets[j], ew) { if s.len() % 2 == 0 { *o.entry(s).or_insert_with(BigInt::zero) += &w[k] * (x * g as i128); } } } } o }).reduce(HashMap::new, |mut a, b| { for (s, x) in b { *a.entry(s).or_insert_with(BigInt::zero) += x; } a });
    let v: Vec<(Set, BigInt)> = raw.into_par_iter().map(|(s, x)| (canon(&s, &gr), x)).collect(); let mut o: BTreeMap<Set, BigInt> = BTreeMap::new(); for (s, x) in v { *o.entry(s).or_insert_with(BigInt::zero) += x; } (o, d << if ew == Ew::Scale { ge } else { 2 * ge })
}
/// delta_E = sum over the lines of 2^(-2 ge) sum_(A,B) |c_A c_B| sum_k binom(|S|, k) ((2a)^k - u_k), exact
pub fn delta_e(c: &Gen) -> Q {
    if c.el.is_empty() { return Q::zero(); } let (sets, rows) = ematrix(&c.el); let n = sets.len(); let v = epow(&Q::new(c.p.clone(), c.q.clone()), sets.iter().map(|s| s.len()).max().unwrap(), Ew::No); let u = eused(&v);
    let mut by: BTreeMap<usize, BigInt> = BTreeMap::new(); for i in 0..n { for j in 0..n { if let Some((_, y)) = rows[i][j] { *by.entry(esites(&sets[i], &sets[j], Ew::No).len()).or_insert_with(BigInt::zero) += y; } } }
    let mut t = Q::zero(); for (s, y) in by { let mut b = BigInt::one(); for k in 1..=s { b = b * (s - k + 1) / k; t += Q::from_integer(&y * &b) * (&v[k] - &u[k]); } } t / Q::from_integer(BigInt::one() << (2 * c.ge))
}
/// h(c) = h_H(c) + h_R(c) + h_E(c) and the common denominator of all h(c): 2^(2 fh) without lines R and E
pub fn expand(c: &Gen, wh: Wh, wr: Rw) -> (BTreeMap<Set, BigInt>, BigInt) { expand_e(c, wh, wr, Ew::No) }
pub fn expand_e(c: &Gen, wh: Wh, wr: Rw, ew: Ew) -> (BTreeMap<Set, BigInt>, BigInt) {
    let r = Q::new(c.p.clone(), c.q.clone()); let mut o = classes_wrong(&c.h, wh).0; let mut one = BigInt::one() << (2 * c.fh); let mut parts = vec![]; if !c.rl.is_empty() { parts.push(flips(&c.rl, &r, c.fg, wr)); } if !c.el.is_empty() { parts.push(eweights(&c.el, &r, c.ge, ew)); }
    for (f, d) in parts { let l = one.lcm(&d); let (a, b) = (&l / &one, &l / d); for x in o.values_mut() { *x *= &a; } for (s, x) in f { *o.entry(s).or_insert_with(BigInt::zero) += x * &b; } one = l; } (o, one)
}
/// h(c) over 2^(2 fh) for every class c that occurs in the expansion of the lines, also if h(c) = 0
pub fn classes(h: &[HLine]) -> BTreeMap<Set, BigInt> { classes_wrong(h, Wh::No).0 }
/// the second value: the sum of the absolute values per raw set, for the control `AbsEarly`
pub fn classes_wrong(h: &[HLine], wh: Wh) -> (BTreeMap<Set, BigInt>, BTreeMap<Set, BigInt>) {
    let gr = group(); let mut raw: HashMap<Set, i128> = HashMap::new(); let mut names: Vec<Th> = vec![]; for l in h { if !names.contains(&l.0) { names.push(l.0); } }
    for th in names { let ls: Vec<&HLine> = h.iter().filter(|l| l.0 == th).collect(); let mut ix: BTreeMap<Set, usize> = BTreeMap::new(); let mut sets: Vec<Set> = vec![]; let mut m = vec![]; // coefficients per line, by number of the set
        for l in &ls { m.push(l.1.iter().map(|(a, c)| { let mut a = a.clone(); a.sort(); let n = ix.len(); let i = *ix.entry(a.clone()).or_insert(n); if i == n { sets.push(a); } (i, c.to_i128().filter(|x| x.abs() < 1 << 55).expect("coefficients of H below 2^55")) }).collect::<Vec<_>>()); }
        assert!(ls.len() < 1 << 15, "number of H lines"); let n = sets.len(); let img: Vec<Set> = sets.iter().map(|a| if wh == Wh::NoTheta { a.clone() } else { a.iter().map(|x| th.act(*x)).collect() }).collect();
        let rows: Vec<Vec<Option<i128>>> = (0..n).into_par_iter().map(|i| { let mut r = vec![None; n]; for l in &m { for (_, ci) in l.iter().filter(|x| x.0 == i) { for (j, c) in l { *r[*j].get_or_insert(0) += ci * c; } } } r }).collect();
        for i in 0..n { for j in 0..n { if let Some(x) = rows[i][j] { *raw.entry(xor(&sets[i], &img[j])).or_insert(0) += x; } } } }
    let v: Vec<(Set, i128)> = raw.into_par_iter().map(|(s, x)| (canon(&s, &gr), x)).collect(); let (mut o, mut ab): (BTreeMap<Set, BigInt>, BTreeMap<Set, BigInt>) = Default::default(); for (s, x) in v { *ab.entry(s.clone()).or_insert_with(BigInt::zero) += x.abs(); *o.entry(s).or_insert_with(BigInt::zero) += x; } (o, ab)
}
/// checks 13, 14, 16 and 17
pub fn checks(c: &Gen) -> Vec<String> {
    let mut bad = vec![]; let uniq = |v: &Set| v.iter().collect::<BTreeSet<_>>().len() == v.len();
    for (n, (th, f)) in c.h.iter().enumerate() { if f.is_empty() || f.iter().any(|x| x.0.is_empty()) { bad.push(format!("H line {}: no entry, or the empty set", n)); continue; }
        if !f.iter().all(|x| uniq(&x.0)) || f.iter().map(|x| x.0.iter().cloned().collect::<BTreeSet<P3>>()).collect::<BTreeSet<_>>().len() != f.len() { bad.push(format!("H line {}: repeated site or set", n)); }
        if !f.iter().all(|x| x.0.iter().all(|s| th.side(*s) >= 0)) { bad.push(format!("H line {}: a site on the wrong side of {}", n, th.name())); }
        if f.iter().any(|x| x.0.len() % 2 != f[0].0.len() % 2) { bad.push(format!("H line {}: sets of different parity", n)); } }
    // check 16
    for (n, (x, b, l)) in c.rl.iter().enumerate() { if !uniq(b) { bad.push(format!("R line {}: repeated site in B", n)); } if b.contains(x) { bad.push(format!("R line {}: x lies in B", n)); } if b.len() % 2 == 0 { bad.push(format!("R line {}: |B| is even", n)); } if l.is_zero() { bad.push(format!("R line {}: l = 0", n)); } if x.iter().chain(b.iter().flatten()).any(|t| t.unsigned_abs() > 1000) { bad.push(format!("R line {}: a coordinate above 1000", n)); } }
    // check 17
    for (n, f) in c.el.iter().enumerate() { if f.is_empty() || f.iter().any(|x| x.0.is_empty()) { bad.push(format!("E line {}: no entry, or the empty set", n)); continue; }
        if !f.iter().all(|x| uniq(&x.0)) || f.iter().map(|x| x.0.iter().cloned().collect::<BTreeSet<P3>>()).collect::<BTreeSet<_>>().len() != f.len() { bad.push(format!("E line {}: repeated site or set", n)); }
        if f.iter().any(|x| x.0.iter().any(|s| s[0] < 0)) { bad.push(format!("E line {}: a site with x_1 < 0", n)); } if f.iter().any(|x| x.0.iter().flatten().any(|t| t.unsigned_abs() > 1000)) { bad.push(format!("E line {}: a coordinate above 1000", n)); }
        if f.iter().any(|x| x.0.len() % 2 != f[0].0.len() % 2) { bad.push(format!("E line {}: sets of different parity", n)); } } bad
}
/// part of P1^ at the cubic key k (value at EACH point of the orbit): (key, numerator over 48 hd)
pub fn p1_part(hx: &BTreeMap<Set, BigInt>) -> Vec<(P3, BigInt)> { hx.iter().filter(|x| x.0.is_empty() || x.0.len() == 2).map(|(s, x)| { let k = if s.is_empty() { [0; 3] } else { key_of(sub(s[1], s[0])) }; (k, x * (48 / orbit3(k).len())) }).collect() }
/// all distinct copies of a class inside the window, as masks, and the number of (signed permutation, translation) that move the set into the window
pub fn copies(a: &Set, w: &Win) -> (Vec<u32>, usize) { let mut r = HashSet::new(); let mut n = 0; for g in group() { let b: Set = a.iter().map(|x| act(&g, *x)).collect(); for s in &w.pos { let t = sub(*s, b[0]); let y: Vec<Option<&usize>> = b.iter().map(|x| w.idx.get(&[x[0] + t[0], x[1] + t[1], x[2] + t[2]])).collect(); if y.iter().all(|x| x.is_some()) { n += 1; r.insert(y.iter().fold(0u32, |m, i| m | 1 << *i.unwrap())); } } } let mut v: Vec<u32> = r.into_iter().collect(); v.sort(); (v, n) }
/// the window function sum phi(A) sigma_A, coefficients over den, grouped by the inner part of A, and the charge R.  count: classes per kind (empty, pairs, window, free), all and with h != 0
/// delta, delta_e: charges for the rounding of c_1, c_3, c_5 and of (2a)^k (0 without lines R, E).  If hd has more than 81 bits (CE = exact, or large fg) the h(c) of the window classes are rounded to multiples of 1/wd = 2^-ws, ws <= WS, and `werr` = sum of the exact changes |h - h~| is charged as well (|E_b[mean of sigma_A]| <= 1), so the margin is a lower bound of the exact one.
/// Everything else (P1^, charge) is exact in the numbers used; else werr = 0.
pub struct Htab { pub t: Vec<(u32, Vec<(u32, i128)>)>, pub den: BigInt, pub charge: Q, pub delta: Q, pub delta_e: Q, pub werr: Q, pub count: [[usize; 2]; 4], pub wd: BigInt, pub bits: u64 }
/// Width of the window table.  With l = lcm of the copy numbers n_c the entries are y_A = l h~(c) wd / n_c, one for every copy A of c.  Every number that is formed from the table in i128 (an entry while it is collected, and the
/// signed sums over any part of the table in `ev`, `window_part` and `hident`, at any point of the summation) is a sum of some of the +-y_A, each at most once, so its absolute value is at most tot = sum_A |y_A|.  tot is computed with
/// integers of any length; tot < 2^IB = 2^127 is required, hence nothing can wrap.  If the first unit does not fit, the largest power 2^-ws, ws <= WS, that fits is taken and the exact rounding error is charged (werr).
/// ws < WSMIN is refused: the charge could then reach about 2^-41 per class (the file would still not be judged wrongly, only badly).
pub const WS: usize = 72; pub const IB: u64 = 127; pub const WSMIN: usize = 40;
/// first choice for the denominator of the window classes in the table
pub fn unit(c: &Gen) -> BigInt { if (c.rl.is_empty() && c.el.is_empty()) || (c.hd.bits() <= 81 && c.odd().is_one()) { c.hd.clone() } else { BigInt::one() << WS } }
pub fn htab(c: &Gen, w: &Win) -> Htab { htab_wrong(c, w, Wh::No) }
pub fn htab_wrong(c: &Gen, w: &Win, wh: Wh) -> Htab {
    // AbsEarly: absolute value per raw set of H plus |h_R| + |h_E| per class; FlipAfterAbs: |h_H| + |h_R| + |h_E|
    let hx = if wh == Wh::NoTheta { expand(c, wh, Rw::No).0 } else { c.hx.clone() }; let ab: BTreeMap<Set, BigInt> = if [Wh::AbsEarly, Wh::FlipAfterAbs].contains(&wh) { let (o, a) = classes_wrong(&c.h, wh); let k = &c.hd / (BigInt::one() << (2 * c.fh)); let mut m: BTreeMap<Set, BigInt> = if wh == Wh::AbsEarly { a } else { o }.into_iter().map(|(s, x)| (s, x.abs() * &k)).collect(); if !c.rl.is_empty() { let (f, d) = flips(&c.rl, &Q::new(c.p.clone(), c.q.clone()), c.fg, Rw::No); let k = &c.hd / d; for (s, x) in f { *m.entry(s).or_insert_with(BigInt::zero) += x.abs() * &k; } } if !c.el.is_empty() { let (f, d) = eweights(&c.el, &Q::new(c.p.clone(), c.q.clone()), c.ge, Ew::No); let k = &c.hd / d; for (s, x) in f { *m.entry(s).or_insert_with(BigInt::zero) += x.abs() * &k; } } m } else { BTreeMap::new() };
    let one = c.hd.clone(); let werr; let mut wd = unit(c); let mut count = [[0; 2]; 4]; let mut r = BigInt::zero(); let mut win: Vec<(BigInt, Vec<u32>, usize)> = vec![];
    let cp: Vec<(&Set, &BigInt, (Vec<u32>, usize))> = hx.par_iter().map(|(s, x)| (s, x, if s.is_empty() { (vec![], 0) } else { copies(s, w) })).collect();
    for (s, x, (v, n)) in cp { let kind = match s.len() { 0 => 0, 2 => 1, _ if !v.is_empty() => 2, _ => 3 }; count[kind][0] += 1; if !x.is_zero() { count[kind][1] += 1; }
        match kind { 0 => if wh == Wh::EmptyTwice { r += x; }, 1 => if wh == Wh::PairsTwice && !v.is_empty() { win.push((x.clone(), v, n)); }, 2 => if !x.is_zero() { win.push((x.clone(), v, n)); }, _ => r += if [Wh::AbsEarly, Wh::FlipAfterAbs].contains(&wh) { ab[s].clone() } else if wh == Wh::FreeZero { BigInt::zero() } else { x.abs() } } }
    let nd = |x: &(BigInt, Vec<u32>, usize)| if wh == Wh::DistinctByRepeated { x.2 } else { x.1.len() }; let l = win.iter().fold(BigInt::one(), |a, x| a.lcm(&BigInt::from(nd(x)))); let ni = w.ni;
    // the weights over wd, the exact sum of the changes, and the entries with their sum tot
    let round = |wd: &BigInt| -> (Vec<BigInt>, Q) { if *wd == one { return (win.iter().map(|x| x.0.clone()).collect(), Q::zero()); } let mut er = Q::zero(); (win.iter().map(|x| { let e = Q::new(&x.0 * wd, one.clone()); let y = e.round(); er += (&e - &y).abs() / Q::from_integer(wd.clone()); y.to_integer() }).collect(), er) };
    let ents = |x: Vec<BigInt>| -> (Vec<BigInt>, BigInt) { let mut tot = BigInt::zero(); (x.into_iter().zip(&win).map(|(h, x)| { let mut y: BigInt = h * (&l / nd(x)); if wh == Wh::RepeatedByDistinct { y *= x.2 / x.1.len(); } tot += y.abs() * x.1.len(); y }).collect(), tot) };
    let mut ws: Option<usize> = if wd == BigInt::one() << WS { Some(WS) } else { None }; let (ys, tot) = loop { let (x, er) = round(&wd); let (y, tot) = ents(x); if tot.bits() <= IB { werr = er; break (y, tot); } let k = (tot.bits() - IB) as usize; let n = match ws { None => WS, Some(s) => { assert!(s >= WSMIN + k, "the window table of the lines H, R, E does not fit into 128 bits: {} bits with the unit 2^-{}, lcm of the copy numbers {}; a unit coarser than 2^-{} would be needed and is refused", tot.bits(), s, l, WSMIN); s - k } }; ws = Some(n); wd = BigInt::one() << n; };
    let mut t: BTreeMap<u32, BTreeMap<u32, i128>> = BTreeMap::new(); for (x, y) in win.iter().zip(&ys) { let y = y.to_i128().expect("entry of the window table: covered by the bound of tot"); for m in &x.1 { let e = t.entry(m & ((1 << ni) - 1)).or_default().entry(m >> ni).or_insert(0); *e = e.checked_add(y).expect("window table: covered by the bound of tot"); } }
    Htab { t: t.into_iter().map(|(a, v)| (a, v.into_iter().collect())).collect(), den: &l * &wd, charge: Q::new(r, one), delta: if wh == Wh::NoDelta { Q::zero() } else { delta(c) }, delta_e: if wh == Wh::NoDelta { Q::zero() } else { delta_e(c) }, werr, count, bits: tot.bits(), wd }
}
/// the lines H from the definition, for `brute`: each class of at least four sites as the mean over ALL pairs (signed permutation, translation) that move it into the window, found by trying every translation; sets as masks, coefficients over den
pub struct Hdef { pub l: Vec<(u32, BigInt)>, pub den: BigInt, pub charge: Q }
pub fn hdef(c: &Gen, w: &Win) -> Hdef {
    let gr = group(); let one = c.hd.clone(); let v: Vec<(&BigInt, u64, HashMap<u32, u64>)> = c.hx.par_iter().filter(|x| x.0.len() > 2 && !x.1.is_zero()).map(|(s, x)| { let mut n = 0u64; let mut im: HashMap<u32, u64> = HashMap::new();
        for g in &gr { let b: Set = s.iter().map(|p| act(g, *p)).collect(); let lo: Vec<i32> = (0..3).map(|i| b.iter().map(|p| p[i]).min().unwrap()).collect(); let e = |i: usize| (-4 - lo[i])..=(4 - lo[i]); for a in e(0) { for f in e(1) { for h in e(2) { let y: Vec<Option<&usize>> = b.iter().map(|p| w.idx.get(&[p[0] + a, p[1] + f, p[2] + h])).collect(); if y.iter().all(|p| p.is_some()) { n += 1; *im.entry(y.iter().map(|i| 1u32 << *i.unwrap()).sum()).or_insert(0) += 1; } } } } } (x, n, im) }).collect();
    let l = v.iter().filter(|x| x.1 > 0).fold(BigInt::one(), |a, x| a.lcm(&BigInt::from(x.1))); let charge = Q::new(v.iter().filter(|x| x.1 == 0).map(|x| x.0.abs()).sum(), one.clone());
    let l2 = v.iter().filter(|x| x.1 > 0).flat_map(|(x, n, im)| { let y: BigInt = *x * (&l / BigInt::from(*n)); im.iter().map(move |(m, k)| (*m, &y * *k)).collect::<Vec<_>>() }).collect(); let r = Q::new(c.p.clone(), c.q.clone()); let (a, b) = (coef(&r), cused(&r)); let mut dl = Q::zero(); for (_, _, x) in &c.rl { let y = Q::new(x.abs(), BigInt::one() << c.fg); for m in 0..64u32 { let k = m.count_ones() as usize; if k % 2 == 1 { dl += (&a[k / 2] - &b[k / 2]).abs() * &y; } } }
    for f in &c.el { let n = f.iter().map(|x| x.0.len()).max().unwrap(); let v = epow(&r, n, Ew::No); let u = eused(&v); for (a, x) in f { for (b, y) in f { let s = a.iter().filter(|t| t[0] == 0 && b.contains(t)).count(); let y = Q::new((x * y).abs(), BigInt::one() << (2 * c.ge)); for m in 0..1usize << s { let k = m.count_ones() as usize; dl += (&v[k] - &u[k]) * &y; } } } }
    Hdef { l: l2, den: l * one, charge: charge + dl }
}
/// U_H(b) + R: st = list of (spins by site, weight), z = sum of the weights
pub fn brute(h: &Hdef, w: &Win, st: &[(HashMap<P3, i32>, BigInt)], z: &BigInt) -> Q {
    let mut t = BigInt::zero(); for (sp, wt) in st { let b: u32 = w.pos.iter().enumerate().filter(|x| sp[x.1] == -1).map(|x| 1u32 << x.0).sum(); let mut u = BigInt::zero(); for (m, x) in &h.l { if (m & b).count_ones() % 2 == 0 { u += x } else { u -= x } } t += wt * u; } Q::new(t, z * &h.den) + &h.charge
}
/// P1^ part from the definition: ordered pairs of single lines, no collection by number; (point, value)
pub fn p1_points(c: &Gen) -> Vec<(P3, Q)> { let mut m: HashMap<P3, BigInt> = HashMap::new(); for (th, f) in &c.h { let im: Vec<Set> = f.iter().map(|x| x.0.iter().map(|p| th.act(*p)).collect()).collect(); for (a, x) in f { for ((_, y), b) in f.iter().zip(&im) { if (a.len() as i32 - b.len() as i32).abs() > 2 { continue; } let e = xor(a, b); let d = match e.len() { 0 => [0; 3], 2 => sub(e[1], e[0]), _ => continue }; *m.entry(d).or_insert_with(BigInt::zero) += x * y; } } } let mut o: Vec<(P3, Q)> = m.into_iter().map(|(d, x)| (d, Q::new(x, BigInt::one() << (2 * c.fh)))).collect();
    // lines R from the definition: every odd subset T by its sites, symmetric difference by counting
    let k = cused(&Q::new(c.p.clone(), c.q.clone())); for (x, b, l) in &c.rl { let l = Q::new(l.clone(), BigInt::one() << c.fg); if b.len() == 1 { o.push((sub(b[0], *x), l.clone())); } for m in 0..64u32 { let t: Vec<P3> = (0..6).filter(|i| m >> i & 1 == 1).map(|i| { let mut y = *x; y[i / 2] += if i % 2 == 0 { 1 } else { -1 }; y }).collect(); if t.len() % 2 == 0 { continue; } let e: Vec<P3> = b.iter().chain(&t).filter(|p| b.contains(p) != t.contains(p)).cloned().collect(); let d = match e.len() { 0 => [0; 3], 2 => sub(e[1], e[0]), _ => continue }; o.push((d, -(&l * &k[t.len() / 2]))); } }
    // lines E from the definition: each site of the product counted, sum over the choices "2a" or "minus the pair" at every common site of layer 0
    for f in &c.el { let n = f.iter().map(|x| x.0.len()).max().unwrap(); let u = eused(&epow(&Q::new(c.p.clone(), c.q.clone()), n, Ew::No)); for (a, x) in f { for (b, y) in f { let co = Q::new(x * y, BigInt::one() << (2 * c.ge)); let two = |m: &HashMap<P3, u32>| -> Option<P3> { let v: Vec<P3> = m.iter().filter(|e| e.1 % 2 == 1).map(|e| *e.0).collect(); match v.len() { 0 => Some([0; 3]), 2 => Some(sub(v[1], v[0])), _ => None } };
        let mut m: HashMap<P3, u32> = HashMap::new(); for p in a { *m.entry(*p).or_insert(0) += 1; } for p in b { *m.entry([-p[0], p[1], p[2]]).or_insert(0) += 1; } if let Some(d) = two(&m) { o.push((d, -co.clone())); }
        let s: Vec<&P3> = a.iter().filter(|t| t[0] == 0 && b.contains(t)).collect(); for z in 0..1usize << s.len() { let mut m: HashMap<P3, u32> = HashMap::new(); let mut g = 1; for p in a { if !s.contains(&p) { *m.entry(*p).or_insert(0) += 1; } } for p in b { if !s.contains(&p) { *m.entry([1 - p[0], p[1], p[2]]).or_insert(0) += 1; } } for (i, p) in s.iter().enumerate() { if z >> i & 1 == 0 { g = -g; *m.entry(**p).or_insert(0) += 1; *m.entry([1, p[1], p[2]]).or_insert(0) += 1; } } if let Some(d) = two(&m) { o.push((d, &co * &u[z.count_ones() as usize] * Q::from_integer(g.into()))); } } } } } o }
/// U_H(b) = E_b[sum phi(A) sigma_A] at one shell word (bit = 1 for spin -1), from the table
pub fn window_part(c: &Gen, w: &Win, h: &Htab, b: u32) -> Q { let nb = w.bonds.len() as u32; let (mut z, mut t) = (BigInt::zero(), BigInt::zero()); for s in 0..1u32 << w.ni { let x = s | (b << w.ni); let e = w.bonds.iter().filter(|&&(i, j)| (x >> i) & 1 == (x >> j) & 1).count() as u32; let p = c.p.pow(e) * c.q.pow(nb - e); let mut u = 0i128; for (i, v) in &h.t { for (m, y) in v { if ((i | m << w.ni) & x).count_ones() % 2 == 0 { u += y } else { u -= y } } } t += &p * u; z += p; } Q::new(t, z * &h.den) }
/// the same number by the moments of the inner spins (Walsh transform), as in `margins_h`: for many words
pub fn window_part_fast(c: &Gen, w: &Win, h: &Htab, b: u32) -> Q { let nb = w.bonds.len() as u32; let mut mo: Vec<BigInt> = (0..1u32 << w.ni).map(|s| { let x = s | (b << w.ni); let e = w.bonds.iter().filter(|&&(i, j)| (x >> i) & 1 == (x >> j) & 1).count() as u32; c.p.pow(e) * c.q.pow(nb - e) }).collect();
    let mut l = 1; while l < mo.len() { for i in 0..mo.len() { if i & l == 0 { let (x, y) = (&mo[i] + &mo[i | l], &mo[i] - &mo[i | l]); mo[i] = x; mo[i | l] = y; } } l *= 2; } let mut t = BigInt::zero(); for (i, v) in &h.t { let mut u = 0i128; for (m, y) in v { if (m & b).count_ones() % 2 == 0 { u += y } else { u -= y } } t += &mo[*i as usize] * u; } Q::new(t, &mo[0] * &h.den) }
