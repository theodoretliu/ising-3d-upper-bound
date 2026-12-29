//! Tables of the local deficit bound, written from deficit.md (sections 6 to 8) for the referee report numerics/deficit-referee.md.
//! Generic over the number type: f64 or BigRational.
use num_traits::Num;
use std::ops::Neg;
pub trait Nu: Num + Clone + PartialOrd + Neg<Output = Self> {}
impl<T: Num + Clone + PartialOrd + Neg<Output = T>> Nu for T {}
pub fn sp(w: usize, i: usize) -> i32 { 1 - 2 * (w >> i & 1) as i32 }
#[derive(Clone)]
pub struct Par<T> { pw: Vec<T>, pub a: T, pub b: T, pub phi: [T; 3] }
pub fn small<T: Nu>(n: i32) -> T { let mut x = T::zero(); for _ in 0..n.abs() { x = x + T::one(); } if n < 0 { -x } else { x } }
impl<T: Nu> Par<T> {
    pub fn new(r: T, phi: [T; 3]) -> Par<T> {
        let mut pw = vec![T::one(); 81];
        for k in 1..=40 { pw[40 + k] = pw[39 + k].clone() * r.clone(); pw[40 - k] = pw[41 - k].clone() / r.clone(); }
        let r2 = r.clone() * r.clone();
        let d = r2.clone() - T::one();
        Par { pw, a: (r2 + T::one()) / d.clone(), b: small::<T>(2) * r / d, phi }
    }
    pub fn r(&self, k: i32) -> T { self.pw[(k + 40) as usize].clone() }
    pub fn phi(&self, s: i32) -> T { self.phi[match s.abs() { 0 => 0, 2 => 1, 4 => 2, _ => panic!("S = {s}") }].clone() }
    pub fn phib(&self, s: i32) -> T { self.b.clone() * (self.r(s / 2) + self.r(-s / 2)) / small(2) }
    pub fn sh(&self, s: i32) -> T { (self.r(s / 2) - self.r(-s / 2)) / small(2) }
    pub fn u(&self, e: i32, s: i32) -> T { small::<T>(e) * self.phi(s) * self.r(e * s / 2) }
    fn v(&self, c: i32, d: i32) -> T { if c == d { self.r(1) } else { T::one() } }
    fn vi(&self, c: i32, d: i32) -> T { small::<T>(c * d) * self.v(c, d) / (self.r(2) - T::one()) }
    /// (12)
    pub fn e(&self, si: i32, ti: i32, s: i32) -> T { self.phi(s) * self.r(-si * s / 2 - si * ti) }
    /// (13), psi = phi or phi_B
    pub fn n0(&self, psi: &dyn Fn(i32) -> T, si: i32, ti: i32, s: i32) -> T { (self.a.clone() - T::one()) * psi(s) * self.r(-si * s / 2 - si * ti) + self.b.clone() * psi(s) * self.sh(s) * small(si) }
    /// (14)
    pub fn n1(&self, psi: &dyn Fn(i32) -> T, si: i32, sj: i32, ti: i32, tj: i32, s_i: i32, s_j: i32) -> T {
        -self.b.clone() / small(2) * small(sj) * (self.sh(s_i) * psi(s_j - 2 * si) - psi(s_j) * self.sh(s_i - 2 * sj)) * self.r(-(si * s_i + sj * s_j - 2 * si * sj) / 2 - si * ti - sj * tj)
    }
    /// (17), s[m], t[m] the four neighbours in the two layers
    pub fn v0(&self, a: i32, b: i32, s: &[i32; 4], t: &[i32; 4]) -> T {
        let mut x = T::zero();
        // weight of (sum c, sum d), site by site
        let mut w = vec![T::zero(); 81];
        w[40] = T::one();
        for m in 0..4 {
            let mut n = vec![T::zero(); 81];
            for c in [-1, 1] { for d in [-1, 1] {
                let th = self.v(s[m], c) * self.vi(c, d) * self.v(d, t[m]) / self.v(s[m], t[m]);
                for i in 0..81 { if !w[i].is_zero() { let j = (i as i32 + 9 * c + d) as usize; n[j] = n[j].clone() + w[i].clone() * th.clone(); } }
            } }
            w = n;
        }
        for e in [-1, 1] { for g in [-1, 1] {
            let f = self.v(a, e) * self.vi(-e, g) * self.v(-g, b) / self.v(a, b);
            for c in [-4, -2, 0, 2, 4] { for d in [-4, -2, 0, 2, 4] { x = x + f.clone() * w[(40 + 9 * c + d) as usize].clone() * self.u(e, c) * self.u(-g, d); } }
        } }
        (x - self.u(-a, s.iter().sum()) * self.u(-b, t.iter().sum())) / small(2)
    }
    /// (18)
    pub fn v1(&self, a: i32, b: i32, c: i32, d1: i32, l: i32, m: i32) -> T {
        let mut x = T::zero();
        for e in [-1, 1] { for f in [-1, 1] { for g in [-1, 1] { for h in [-1, 1] {
            x = x + self.v(a, e) * self.v(c, f) * self.u(e, f + l) * self.vi(-e, g) * self.vi(f, -h) * self.u(h, g + m) * self.v(g, b) * self.v(h, d1);
        } } } }
        (x / (self.v(a, b) * self.v(c, d1)) - self.u(-c, m + a) * self.u(-b, l + d1) * self.r(-a * b - c * d1)) / small(2)
    }
    /// one factor of (20): r^(-si ti) 2^-n sum_t prod t U(-e, rest + sum t)
    pub fn lr(&self, st: i32, e: i32, rest: i32, n: usize) -> T {
        let mut x = T::zero();
        for w in 0..1usize << n { let t: Vec<i32> = (0..n).map(|i| sp(w, i)).collect(); x = x + small::<T>(t.iter().product()) * self.u(-e, rest + t.iter().sum::<i32>()); }
        self.r(-st) * x / small(1 << n)
    }
}
/// The cone of (24), (25): smallest value of the left side of (25), over everything, divided by its largest value
pub fn cone25<T: Nu>(p: &Par<T>, beta: usize, u: &T) -> (T, T) {
    let m = |x: usize, y: usize| 2 - ((x ^ y) & 3).count_ones() as i32;
    let (mut lo, mut hi) = (None::<T>, T::zero());
    let mut z = [0usize; 2];
    for zz in 0..1usize << (2 * beta) { z[0] = zz & 3; z[1] = zz >> 2; for c in 0..4 {
        let w: Vec<T> = (0..4).map(|q| (0..beta).fold(p.r((4 - beta as i32) * m(c, q)), |a, n| a * (0..4).fold(T::zero(), |s, f| s + p.r(4 * m(z[n], f) + m(f, q) + (sp(f, 0) == sp(f, 1)) as i32)))).collect();
        for x in 0..4 {
            let v = (0..4).fold(T::zero(), |s, q| s + w[q].clone() * (0..2).fold(T::one(), |a, l| if (x ^ q) >> l & 1 == 0 { a * u.clone() } else { -a }));
            if v > hi { hi = v.clone(); }
            if lo.as_ref().map_or(true, |l| v < *l) { lo = Some(v); }
        }
    } }
    (lo.unwrap(), hi)
}
/// apply the tensor product; diag[i] = diagonal entry for spin i, off-diagonal 1; `inv`: the inverse matrix
fn tensor<T: Nu>(x: &mut [T], diag: &[T], inv: bool) {
    for (i, d) in diag.iter().enumerate() {
        let h = 1 << i;
        let k = d.clone() * d.clone() - T::one();
        for w in 0..x.len() { if w & h == 0 {
            let (a, b) = (x[w].clone(), x[w | h].clone());
            if inv { x[w] = (d.clone() * a.clone() - b.clone()) / k.clone(); x[w | h] = (d.clone() * b - a) / k.clone(); }
            else { x[w] = d.clone() * a.clone() + b.clone(); x[w | h] = d.clone() * b + a; }
        } }
    }
}
/// u and w of (22) for all words: bits 0..2beta the common spins (s_m, t_m), then tip of A, tip of B, exclusive pairs (s_e, t_e). I = the first n of M.
pub fn uw<T: Nu>(p: &Par<T>, n: usize, beta: usize) -> (Vec<T>, Vec<T>) {
    let (mut u, mut w) = (vec![], vec![]);
    for k in 0..1usize << 10 {
        let s = |i| sp(k, i);
        let ta = 2 * beta;
        let ex = 4 - beta;
        let (ss, st) = ((0..beta).map(|m| s(2 * m)).sum::<i32>() + (0..ex).map(|m| s(ta + 2 + 2 * m)).sum::<i32>(), (0..beta).map(|m| s(2 * m + 1)).sum::<i32>() + (0..ex).map(|m| s(ta + 3 + 2 * m)).sum::<i32>());
        let (ha, hb) = (ss + s(ta), st + s(ta + 1));
        let j = (0..ex).filter(|m| s(ta + 2 + 2 * m) == s(ta + 3 + 2 * m)).count() as i32;
        let rest = st - (0..n).map(|m| s(2 * m + 1)).sum::<i32>();
        let (mut x, mut y) = (T::zero(), T::zero());
        for a in [-1, 1] { for b in [-1, 1] { let q = p.r(j + (11 + a * b + a * ha + b * hb) / 2); x = x + q.clone(); y = y + q * p.lr(a * b, b, rest, n); } }
        u.push(x); w.push(y);
    }
    (u, w)
}
pub fn diag<T: Nu>(beta: usize, t: &T, ub: &T) -> Vec<T> { let mut d = vec![t.clone(), t.clone()]; d.extend(vec![ub.clone(); 8 - 2 * beta]); d }
/// the equality solution of (26)
pub fn c_table<T: Nu>(p: &Par<T>, n: usize, beta: usize, t: &T, ub: &T) -> Vec<T> {
    let (u, w) = uw(p, n, beta);
    let d = diag(beta, t, ub);
    let mut c = vec![T::zero(); 1024];
    for z in 0..1usize << (2 * beta) {
        let g = |v: &Vec<T>| (0..1usize << d.len()).map(|q| v[z | q << (2 * beta)].clone()).collect::<Vec<T>>();
        let (mut a, mut b) = (g(&u), g(&w));
        tensor(&mut a, &d, false); tensor(&mut b, &d, false);
        let mut x: Vec<T> = a.iter().zip(&b).map(|(a, b)| b.clone() * b.clone() / a.clone()).collect();
        tensor(&mut x, &d, true);
        for (q, x) in x.into_iter().enumerate() { let k = z | q << (2 * beta); c[k] = x / u[k].clone(); }
    }
    c
}
/// (26) for a given table: number of violated inequalities, number tested, least value of 1 - (Tw)^2/(T(uc) Tu)
pub fn check26<T: Nu>(p: &Par<T>, n: usize, beta: usize, t: &T, ub: &T, c: &[T]) -> (usize, usize, T) {
    let (u, w) = uw(p, n, beta);
    let d = diag(beta, t, ub);
    let (mut bad, mut all, mut room) = (0, 0, T::one());
    for z in 0..1usize << (2 * beta) {
        let g = |f: &dyn Fn(usize) -> T| (0..1usize << d.len()).map(|q| f(z | q << (2 * beta))).collect::<Vec<T>>();
        let (mut a, mut b, mut x) = (g(&|k| u[k].clone()), g(&|k| w[k].clone()), g(&|k| u[k].clone() * c[k].clone()));
        tensor(&mut a, &d, false); tensor(&mut b, &d, false); tensor(&mut x, &d, false);
        for ((a, b), x) in a.iter().zip(&b).zip(&x) {
            all += 1;
            let (l, r) = (x.clone() * a.clone(), b.clone() * b.clone());
            if l < r { bad += 1; }
            if !(l.is_zero()) { let m = T::one() - r / l; if m < room { room = m; } }
        }
    }
    (bad, all, room)
}
/// 1/2 Omega_I c: the table of d_{n,beta}
pub fn d_table<T: Nu>(p: &Par<T>, n: usize, c: &[T]) -> Vec<T> { (0..1024usize).map(|k| (0..n).fold(c[k].clone() / small(2), |a, m| a * small(2) * (p.a.clone() - small(sp(k, 2 * m) * sp(k, 2 * m + 1))))).collect() }
