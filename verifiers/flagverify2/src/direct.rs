//! Tables of the row (D) by matrix algebra on a patch of the plane, exact: from T = DVD and the commutators (10) and (16) of deficit.md.
//! Shares no code with deficit.rs, drow.rs and gen.rs.
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, HashMap};
pub type P = [i32; 3];
type Sp = BTreeMap<(usize, usize), Q>; // sparse matrix
pub fn n(x: i64) -> Q { Q::from(BigInt::from(x)) }
pub fn pow(r: &Q, e: i32) -> Q { let x = num_traits::pow(r.clone(), e.unsigned_abs() as usize); if e < 0 { x.recip() } else { x } }
pub fn spin(w: usize, i: usize) -> i32 { if w >> i & 1 == 1 { -1 } else { 1 } }
/// patch: site 0 = i, site 1 = j, then the other neighbours of i and of j; `star`: only i and its four neighbours
struct Patch { m: usize, bonds: Vec<(usize, usize)>, r: Q }
impl Patch {
    fn energy(&self, w: usize) -> i32 { self.bonds.iter().map(|(a, b)| spin(w, *a) * spin(w, *b)).sum() }
    /// D_a/D_b = r^((B_a - B_b)/4)
    fn dratio(&self, a: usize, b: usize) -> Q { let d = self.energy(a) - self.energy(b); assert!(d % 4 == 0); pow(&self.r, d / 4) }
    fn v(&self, a: usize, b: usize) -> Q { pow(&self.r, self.m as i32 - (a ^ b).count_ones() as i32) }
    fn sum(&self, w: usize, i: usize) -> i32 { self.bonds.iter().filter(|(a, b)| *a == i || *b == i).map(|(a, b)| spin(w, a + b - i)).sum() }
    /// multiply each row of x (rows given as vectors over the patch words) by V or V^-1 from the right, site by site
    fn apply(&self, x: &mut [Q], inv: bool) {
        let d = &self.r * &self.r - Q::one();
        for i in 0..self.m { let h = 1 << i; for w in 0..x.len() { if w & h == 0 { let (a, b) = (x[w].clone(), x[w | h].clone()); if inv { x[w] = (&self.r * &a - &b) / &d; x[w | h] = (&self.r * &b - &a) / &d; } else { x[w] = &self.r * &a + &b; x[w | h] = &self.r * &b + &a; } } } }
    }
    fn right(x: &[Q], s: &Sp) -> Vec<Q> { let mut y = vec![Q::zero(); x.len()]; for ((a, b), c) in s { if !x[*a].is_zero() { y[*b] += &x[*a] * c; } } y }
    /// conjugation of V Z_i V^-1 (sign = 1) or V^-1 Z_i V (sign = -1) by D or D^-1: the matrix T Z_i T^-1 or T^-1 Z_i T
    fn tzt(&self, i: usize, plus: bool) -> Sp {
        let mut out = Sp::new();
        for a in 0..1usize << self.m { let mut x = vec![Q::zero(); 1 << self.m]; x[a] = Q::one(); self.apply(&mut x, !plus); for (w, y) in x.iter_mut().enumerate() { if spin(w, i) < 0 { *y = -y.clone(); } } self.apply(&mut x, plus);
            for (b, y) in x.into_iter().enumerate() { if !y.is_zero() { let d = if plus { self.dratio(a, b) } else { self.dratio(b, a) }; out.insert((a, b), y * d); } } }
        out
    }
}
fn comb(a: &Sp, x: &Q, b: &Sp, y: &Q) -> Sp { let mut c = Sp::new(); for (k, v) in a { *c.entry(*k).or_insert_with(Q::zero) += v * x; } for (k, v) in b { *c.entry(*k).or_insert_with(Q::zero) += v * y; } c.retain(|_, v| !v.is_zero()); c }
fn prod(a: &Sp, b: &Sp, m: usize) -> Sp { let mut rows: Vec<Vec<(usize, &Q)>> = vec![vec![]; 1 << m]; for ((i, j), v) in b { rows[*i].push((*j, v)); } let mut c = Sp::new(); for ((i, j), v) in a { for (k, w) in &rows[*j] { *c.entry((*i, *k)).or_insert_with(Q::zero) += v * *w; } } c.retain(|_, v| !v.is_zero()); c }
/// a table: positions (layer, x, y) of ten spins, and the values at the words of these spins
pub struct Tab { pub pos: Vec<P>, pub val: Vec<Q> }
/// E[(A T)/T] as a function of the listed spins; the spins that are not listed are set to `rest` (independence is tested by two choices)
fn ratio_table(p: &Patch, a: &Sp, sites: &[(i32, i32)], pos: &[P], rest: usize) -> Tab {
    let mut rows: Vec<Vec<(usize, &Q)>> = vec![vec![]; 1 << p.m]; for ((i, j), v) in a { rows[*i].push((*j, v)); }
    let val = (0..1usize << pos.len()).map(|k| { let mut st = [rest & ((1 << p.m) - 1), rest >> p.m]; for (b, q) in pos.iter().enumerate() { let s = sites.iter().position(|x| *x == (q[1], q[2])).unwrap(); let l = q[0] as usize; st[l] = st[l] & !(1 << s) | (k >> b & 1) << s; }
        let (s, t) = (st[0], st[1]);
        rows[s].iter().map(|(w, v)| *v * p.dratio(*w, s) * p.v(*w, t) / p.v(s, t)).fold(Q::zero(), |a, x| a + x) }).collect();
    Tab { pos: pos.to_vec(), val }
}
/// (16): (V U_i V^-1 U_j^T V - U_j^T V U_i)/(2V)
fn v_table(p: &Patch, o: &[Sp; 2], j: usize, sites: &[(i32, i32)], pos: &[P], rest: usize) -> Tab {
    let u: Vec<Sp> = o.iter().map(|o| o.iter().map(|((a, b), v)| ((*a, *b), v * p.dratio(*a, *b))).collect()).collect();
    let ujt: Sp = u[j].iter().map(|((a, b), v)| ((*b, *a), v.clone())).collect();
    let mut memo: HashMap<usize, Vec<Q>> = HashMap::new();
    let val = (0..1usize << pos.len()).map(|k| { let mut st = [rest & ((1 << p.m) - 1), rest >> p.m]; for (b, q) in pos.iter().enumerate() { let s = sites.iter().position(|x| *x == (q[1], q[2])).unwrap(); let l = q[0] as usize; st[l] = st[l] & !(1 << s) | (k >> b & 1) << s; }
        let (s, t) = (st[0], st[1]);
        let row = memo.entry(s).or_insert_with(|| { let mut e = vec![Q::zero(); 1 << p.m]; e[s] = Q::one();
            let mut x = e.clone(); p.apply(&mut x, false); x = Patch::right(&x, &u[0]); p.apply(&mut x, true); x = Patch::right(&x, &ujt); p.apply(&mut x, false);
            let mut y = Patch::right(&e, &ujt); p.apply(&mut y, false); y = Patch::right(&y, &u[0]);
            x.iter().zip(&y).map(|(a, b)| a - b).collect() });
        &row[t] / (n(2) * p.v(s, t)) }).collect();
    Tab { pos: pos.to_vec(), val }
}
/// n0, n1, E, v0, v1, (D: left empty), b0, b1
pub fn tables(r: &Q, phi: &[Q]) -> Vec<Vec<(i64, Tab)>> {
    let f = |s: i32| phi[(s.abs() / 2) as usize].clone();
    // --- tables from the matrices. Patch of i = (0,0), j = (1,0) and all their neighbours
    let sites: Vec<(i32, i32)> = vec![(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (1, 1), (1, -1)];
    let near = |a: &(i32, i32), b: &(i32, i32)| (a.0 - b.0).abs() + (a.1 - b.1).abs() == 1;
    let bonds: Vec<(usize, usize)> = (0..2).flat_map(|x| (x + 1..8).map(move |y| (x, y))).filter(|(x, y)| near(&sites[*x], &sites[*y])).collect();
    assert_eq!(bonds.len(), 7);
    let p = Patch { m: 8, bonds, r: r.clone() };
    let star = Patch { m: 5, bonds: vec![(0, 1), (0, 2), (0, 3), (0, 4)], r: r.clone() };
    let ssites: Vec<(i32, i32)> = vec![(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)];
    let diag = |i: usize| -> Sp { (0..256).map(|w| ((w, w), n(spin(w, i) as i64))).collect() };
    let o = |i: usize| -> Sp { (0..256).map(|w| ((w, w ^ 1 << i), n(spin(w, i) as i64) * f(p.sum(w, i)))).filter(|x| !x.1.is_zero()).collect() };
    let half = Q::new(1.into(), 2.into());
    let (tp, tm) = ([p.tzt(0, true), p.tzt(1, true)], [p.tzt(0, false), p.tzt(1, false)]);
    let h = comb(&comb(&tp[0], &half, &tm[0], &half), &n(1), &diag(0), &n(-1));
    let ob: Vec<Sp> = (0..2).map(|i| comb(&tp[i], &-half.clone(), &tm[i], &half)).collect(); // O^B from its definition
    let com = |x: &Sp, y: &Sp| comb(&prod(x, y, 8), &half, &prod(y, x, 8), &-half.clone());
    let one = |j: usize| -> Vec<P> { if j == 0 { vec![[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]] } else { let mut v: Vec<P> = sites.iter().map(|s| [0, s.0, s.1]).collect(); v.extend([[1, 0, 0], [1, 1, 0]]); v } };
    let mk = |x: &Sp, y: &Sp, j: usize| { let c = com(x, y); let (t, t2) = (ratio_table(&p, &c, &sites, &one(j), 0), ratio_table(&p, &c, &sites, &one(j), 0b1011_0110_0101_1010)); assert!(t.val == t2.val, "the table depends on other spins"); t };
    let v0pos: Vec<P> = (0..2).flat_map(|l| ssites.iter().map(move |s| [l, s.0, s.1])).collect();
    let v1pos: Vec<P> = [vec![[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 0]], [(-1, 0), (0, 1), (0, -1)].iter().map(|s| [1, s.0, s.1]).collect(), [(2, 0), (1, 1), (1, -1)].iter().map(|s| [0, s.0, s.1]).collect()].concat();
    let so: Sp = (0..32).map(|w| ((w, w ^ 1), n(spin(w, 0) as i64) * f(star.sum(w, 0)))).filter(|x| !x.1.is_zero()).collect();
    let oo = [o(0), o(1)];
    let v1 = v_table(&p, &oo, 1, &sites, &v1pos, 0);
    assert!(v1.val == v_table(&p, &oo, 1, &sites, &v1pos, 0b0100_1101_1110_0011).val, "v1 depends on other spins");
    vec![vec![(1, mk(&h, &oo[0], 0))], vec![(1, mk(&h, &oo[1], 1))], vec![(1, mk(&diag(0), &oo[0], 0))], vec![(1, v_table(&star, &[so.clone(), so], 0, &ssites, &v0pos, 0))], vec![(1, v1)], vec![], vec![(1, mk(&h, &ob[0], 0))], vec![(1, mk(&h, &ob[1], 1))]]
}
