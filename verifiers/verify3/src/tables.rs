//! Section 6 and 11.5: the eight local tables, the functions s_i, checks 10, 11, 12.
//!
//! v0 is not computed from the 1024-term sum (6.18) but from the operator form of 6.7: over the
//! four neighbours the theta-sum is prod_y (evaluate at c = tau_y, d = sigma_y, plus Omega_y times
//! the coefficient of c_y d_y), that is a sum over 16 subsets of neighbours.
use crate::geom::Site;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use rayon::prelude::*;

pub type Q = BigRational;
pub fn qi(n: i64) -> Q {
    Q::from_integer(n.into())
}
pub fn qr(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

pub struct Par {
    pub pw: Vec<Q>, // r^-32 .. r^32
    pub r2m1: Q,
    pub a: Q,
    pub ap: Q,
    pub phi: [Q; 5], // phi(-4), phi(-2), phi(0), phi(2), phi(4)
    pub phb: [Q; 5],
    pub al: [Q; 3],
    pub ga: [Q; 2],
    pub kt: Q,
    pub k: [Q; 2],
}
fn ix(s: i32) -> usize {
    assert!(s % 2 == 0 && s.abs() <= 4);
    ((s + 4) / 2) as usize
}
impl Par {
    pub fn new(p: &BigInt, q: &BigInt, def: &[Q]) -> Par {
        let r = Q::new(p.clone(), q.clone());
        let ri = Q::new(q.clone(), p.clone());
        let mut pw = vec![Q::one(); 65];
        for k in 1..=32 {
            pw[32 + k] = &pw[31 + k] * &r;
            pw[32 - k] = &pw[33 - k] * &ri;
        }
        let r2 = &r * &r;
        let r2m1 = &r2 - qi(1);
        let a = (&r2 + qi(1)) / &r2m1;
        let ap = &r * qi(2) / &r2m1;
        let phb = std::array::from_fn(|i| {
            let h = i as i32 - 2; // S/2
            &ap * (&pw[(32 + h) as usize] + &pw[(32 - h) as usize]) / qi(2)
        });
        let d = |i: usize| def[i].clone();
        Par {
            phi: [d(2), d(1), d(0), d(1), d(2)],
            al: [d(3), d(4), d(5)],
            ga: [d(6), d(7)],
            kt: d(8),
            k: [d(9), d(10)],
            pw,
            r2m1,
            a,
            ap,
            phb,
        }
    }
    pub fn rp(&self, e: i32) -> &Q {
        &self.pw[(32 + e) as usize]
    }
    /// r^{e/2}, e even
    fn rh(&self, e: i32) -> &Q {
        assert!(e % 2 == 0);
        self.rp(e / 2)
    }
    fn sh(&self, s: i32) -> Q {
        (self.rh(s) - self.rh(-s)) / qi(2)
    }
    pub fn v(&self, c: i32, d: i32) -> Q {
        if c == d { self.rp(1).clone() } else { Q::one() }
    }
    pub fn vi(&self, c: i32, d: i32) -> Q {
        self.v(c, d) * qi((c * d) as i64) / &self.r2m1
    }
    pub fn u(&self, e: i32, s: i32) -> Q {
        &self.phi[ix(s)] * qi(e as i64) * self.rh(e * s)
    }
    pub fn omega(&self, s: i32, t: i32) -> Q {
        (&self.a - qi((s * t) as i64)) * qi(2)
    }
    /// coefficient of prod_{i<n} c_i in U(e, rest + sum c_i)
    pub fn coef(&self, e: i32, rest: i32, n: usize) -> Q {
        let mut x = Q::zero();
        for w in 0u32..1 << n {
            let k = w.count_ones() as i32;
            let u = self.u(e, rest + n as i32 - 2 * k);
            if k % 2 == 1 { x -= u } else { x += u }
        }
        x / qi(1 << n)
    }

    pub fn e(&self, x: &[i32]) -> Q {
        let s = x[2] + x[3] + x[4] + x[5];
        &self.phi[ix(s)] * self.rh(-x[0] * s - 2 * x[0] * x[1])
    }
    pub fn n0(&self, psi: &[Q; 5], x: &[i32]) -> Q {
        let s = x[2] + x[3] + x[4] + x[5];
        let f = &psi[ix(s)];
        (&self.a - qi(1)) * f * self.rh(-x[0] * s - 2 * x[0] * x[1]) + &self.ap * f * self.sh(s) * qi(x[0] as i64)
    }
    /// spins: s_i, t_i, s_j, t_j, three more neighbours of i, three more neighbours of j (layer 0)
    pub fn n1(&self, psi: &[Q; 5], x: &[i32]) -> Q {
        let (si, ti, sj, tj) = (x[0], x[1], x[2], x[3]);
        let a = sj + x[4] + x[5] + x[6];
        let b = si + x[7] + x[8] + x[9];
        let br = self.sh(a) * &psi[ix(b - 2 * si)] - &psi[ix(b)] * self.sh(a - 2 * sj);
        -(&self.ap / qi(2)) * qi(sj as i64) * br * self.rh(-(si * a + sj * b - 2 * si * sj) - 2 * si * ti - 2 * sj * tj)
    }
    /// spins: s_i, t_i, sigma at four neighbours, tau at four neighbours
    pub fn v0(&self, x: &[i32]) -> Q {
        let (a, a1) = (x[0], x[1]);
        let (sg, ta) = (&x[2..6], &x[6..10]);
        let mut om = vec![];
        for w in 0usize..16 {
            let mut o = Q::one();
            for y in 0..4 {
                if w >> y & 1 == 1 {
                    o *= self.omega(sg[y], ta[y]);
                }
            }
            om.push(o);
        }
        let mut tot = Q::zero();
        for e in [1, -1] {
            for g in [1, -1] {
                let mut inner = Q::zero();
                for (w, o) in om.iter().enumerate() {
                    let n = w.count_ones() as usize;
                    let rest = |z: &[i32]| (0..4).filter(|y| w >> y & 1 == 0).map(|y| z[y]).sum::<i32>();
                    inner += o * self.coef(e, rest(ta), n) * self.coef(-g, rest(sg), n);
                }
                tot += inner * self.v(a, e) * self.vi(-e, g) * self.v(-g, a1);
            }
        }
        let s: i32 = sg.iter().sum();
        let t: i32 = ta.iter().sum();
        (tot / self.v(a, a1) - self.u(-a, s) * self.u(-a1, t)) / qi(2)
    }
    /// spins: s_i, t_i, s_j, t_j, three tau near i, three sigma near j
    pub fn v1(&self, x: &[i32]) -> Q {
        let (a, a1, d0, d1) = (x[0], x[1], x[2], x[3]);
        let l = x[4] + x[5] + x[6];
        let lp = x[7] + x[8] + x[9];
        let mut tot = Q::zero();
        for e in [1, -1] {
            for f in [1, -1] {
                for g in [1, -1] {
                    for h in [1, -1] {
                        tot += self.v(a, e)
                            * self.v(d0, f)
                            * self.u(e, f + l)
                            * self.vi(-e, g)
                            * self.vi(f, -h)
                            * self.u(h, g + lp)
                            * self.v(g, a1)
                            * self.v(h, d1);
                    }
                }
            }
        }
        (tot / (self.v(a, a1) * self.v(d0, d1))
            - self.u(-d0, lp + a) * self.u(-a1, l + d1) * self.rp(-a * a1 - d0 * d1))
            / qi(2)
    }
}

pub fn spins(q: usize, n: usize) -> Vec<i32> {
    (0..n).map(|i| if q >> i & 1 == 1 { -1 } else { 1 }).collect()
}

pub struct Table {
    pub name: &'static str,
    pub sites: Vec<Site>,
    pub val: Vec<Q>,
}

/// slots of the ten-spin tables v0 and d (delta_0.. = (1,0),(0,1),(-1,0),(0,-1))
const DL: [(i32, i32); 4] = [(1, 0), (0, 1), (-1, 0), (0, -1)];

/// ctabs in the order (1,1), (1,2), (2,2), as rationals
pub fn all_tables(p: &Par, c: &[Vec<Q>; 3]) -> Vec<Table> {
    let nb = |x: i32| DL.iter().map(move |d| [x, d.0, d.1]);
    let mut s6: Vec<Site> = vec![[0, 0, 0], [1, 0, 0]];
    s6.extend(nb(0));
    let n1s: Vec<Site> = vec![
        [0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0], [0, 0, 1], [0, 0, -1], [0, -1, 0], [0, 2, 0], [0, 1, 1], [0, 1, -1],
    ];
    let mut v0s = s6.clone();
    v0s.extend(nb(1));
    let v1s: Vec<Site> = vec![
        [0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0], [1, 0, 1], [1, 0, -1], [1, -1, 0], [0, 2, 0], [0, 1, 1], [0, 1, -1],
    ];
    let mut ds: Vec<Site> = nb(0).chain(nb(1)).collect();
    ds.push([-1, 0, 0]);
    ds.push([2, 0, 0]);
    let mk = |name, sites: Vec<Site>, f: &(dyn Fn(&[i32], usize) -> Q + Sync)| {
        let n = sites.len();
        let val = (0..1usize << n).into_par_iter().map(|q| f(&spins(q, n), q)).collect();
        Table { name, sites, val }
    };
    vec![
        mk("n0", s6.clone(), &|x, _| p.n0(&p.phi, x)),
        mk("n1", n1s.clone(), &|x, _| p.n1(&p.phi, x)),
        mk("e", s6.clone(), &|x, _| p.e(x)),
        mk("v0", v0s, &|x, _| p.v0(x)),
        mk("v1", v1s, &|x, _| p.v1(x)),
        mk("d", ds, &|x, q| {
            let o0 = p.omega(x[0], x[4]);
            let o1 = p.omega(x[1], x[5]);
            // 4 (1/2) O0 c11 + 8 (1/2) O0 c12 + 4 (1/2) O0 O1 c22
            &o0 * qi(2) * &c[0][q] + &o0 * qi(4) * &c[1][q] + o0 * o1 * qi(2) * &c[2][q]
        }),
        mk("b0", s6, &|x, _| p.n0(&p.phb, x)),
        mk("b1", n1s, &|x, _| p.n1(&p.phb, x)),
    ]
}

/// check 10: the slack kappa_t (r^5 + r) - r^4 (r^6 + 1), and whether everything holds
pub fn check10(p: &Par) -> (Q, bool) {
    let s = &p.kt * (p.rp(5) + p.rp(1)) - p.rp(4) * (p.rp(6) + qi(1));
    let ok = p.kt > qi(1) && p.k[0] > qi(1) && p.k[1] > qi(1) && s >= Q::zero();
    (s, ok)
}

/// check 11: least left side of (6.26), number of inequalities, number violated
pub fn check11(p: &Par, beta: usize) -> (Q, usize, usize) {
    let sp = |i: usize| spins(i, 2);
    let eq = |x: usize, y: usize| 2 - (x ^ y).count_ones() as i32;
    let kap = &p.k[beta - 1];
    // extra pair with extreme z, exclusive pair g
    let pair = |z: usize, g: usize| -> Q {
        (0..4)
            .map(|h| {
                let s = sp(h);
                p.rp(4 * eq(z, h) + eq(h, g) + (s[0] == s[1]) as i32).clone()
            })
            .fold(Q::zero(), |a, b| a + b)
    };
    let tab: Vec<Vec<Q>> = (0..4).map(|z| (0..4).map(|g| pair(z, g)).collect()).collect();
    let mut least: Option<Q> = None;
    let (mut n, mut bad) = (0, 0);
    for c in 0..4 {
        for zs in 0..1usize << (2 * beta) {
            for f in 0..4usize {
                let mut s = Q::zero();
                for g in 0..4usize {
                    let mut t = p.rp((4 - beta as i32) * eq(c, g)).clone();
                    for nu in 0..beta {
                        t *= &tab[zs >> (2 * nu) & 3][g];
                    }
                    for l in 0..2 {
                        t *= if (f ^ g) >> l & 1 == 0 { kap.clone() } else { qi(-1) };
                    }
                    s += t;
                }
                n += 1;
                if s < Q::zero() {
                    bad += 1;
                }
                if least.as_ref().map_or(true, |m| s < *m) {
                    least = Some(s);
                }
            }
        }
    }
    (least.unwrap(), n, bad)
}

/// check 12 for one (n, beta): least value of [T(uc)][Tu] - [Tw]^2 relative to [Tu]^2, count, violated
pub fn check12(p: &Par, n: usize, beta: usize, c: &[Q]) -> (Q, usize, usize) {
    let uw: Vec<(Q, Q)> = (0..1024usize)
        .into_par_iter()
        .map(|q| {
            let x = spins(q, 10);
            let ha: i32 = x[0] + x[1] + x[2] + x[3] + x[8];
            let hb: i32 = x[4] + x[5] + x[6] + x[7] + x[9];
            let j = (beta..4).filter(|&m| x[m] == x[4 + m]).count() as i32;
            let rest: i32 = (n..4).map(|m| x[4 + m]).sum();
            let (mut u, mut w) = (Q::zero(), Q::zero());
            for a in [1, -1] {
                for b in [1, -1] {
                    let k = 11 + a * b + a * ha + b * hb;
                    assert!(k % 2 == 0 && k >= 0);
                    let g = p.rp(j + k / 2);
                    u += g;
                    w += g * p.rp(-a * b) * p.coef(-b, rest, n);
                }
            }
            (u, w)
        })
        .collect();
    let mut u: Vec<Q> = uw.iter().map(|x| x.0.clone()).collect();
    let mut w: Vec<Q> = uw.into_iter().map(|x| x.1).collect();
    let mut uc: Vec<Q> = u.iter().zip(c).map(|(a, b)| a * b).collect();
    let mut slots = vec![(8, &p.kt), (9, &p.kt)];
    for m in beta..4 {
        slots.push((m, &p.k[beta - 1]));
        slots.push((4 + m, &p.k[beta - 1]));
    }
    for v in [&mut u, &mut w, &mut uc] {
        for &(s, k) in &slots {
            for i in 0..1024usize {
                if i >> s & 1 == 0 {
                    let j = i | 1 << s;
                    let (x, y) = (v[i].clone(), v[j].clone());
                    v[i] = k * &x + &y;
                    v[j] = x + k * y;
                }
            }
        }
    }
    let mut least: Option<Q> = None;
    let mut bad = 0;
    for i in 0..1024 {
        assert!(u[i] > Q::zero());
        let d = &uc[i] * &u[i] - &w[i] * &w[i];
        if d < Q::zero() {
            bad += 1;
        }
        let d = d / (&u[i] * &u[i]);
        if least.as_ref().map_or(true, |m| d < *m) {
            least = Some(d);
        }
    }
    (least.unwrap(), 1024, bad)
}

// ---------------------------------------------------------------- the functions s_i(k)

/// polynomial in x_1, x_2, x_3 (x = 1 - cos k): coefficient array by exponents
pub type Poly3 = std::collections::BTreeMap<[usize; 3], Q>;

/// polynomials in (t, eta) as coefficient tables
type P2 = Vec<Vec<Q>>;
fn p2mul(a: &P2, b: &P2) -> P2 {
    let d1 = a.len() + b.len() - 1;
    let d2 = a[0].len() + b[0].len() - 1;
    let mut r = vec![vec![Q::zero(); d2]; d1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in x.iter().enumerate() {
            for (k, z) in b.iter().enumerate() {
                for (l, u) in z.iter().enumerate() {
                    r[i + k][j + l] += y * u;
                }
            }
        }
    }
    r
}
fn p2add(a: &P2, b: &P2) -> P2 {
    let d1 = a.len().max(b.len());
    let d2 = a[0].len().max(b[0].len());
    let g = |p: &P2, i: usize, j: usize| p.get(i).and_then(|x| x.get(j)).cloned().unwrap_or_else(Q::zero);
    (0..d1).map(|i| (0..d2).map(|j| g(a, i, j) + g(b, i, j)).collect()).collect()
}
fn p2sc(a: &P2, s: &Q) -> P2 {
    a.iter().map(|x| x.iter().map(|y| y * s).collect()).collect()
}

/// h_i(t, eta) of (6.30), derived from (6.2): order n0, n1, e, v0, v1, d, b0, b1
pub fn h_polys(p: &Par) -> Vec<P2> {
    let al: P2 = vec![p.al.to_vec()];
    let ga: P2 = vec![p.ga.to_vec()];
    let ph: P2 = vec![vec![qi(4), qi(-2)]];
    let eta: P2 = vec![vec![qi(0), qi(1)]];
    let tt: P2 = vec![vec![qi(2)], vec![qi(-1)]]; // 2 - t
    let a2 = p2mul(&al, &al);
    let ta2 = p2mul(&tt, &a2);
    // coefficient of N and of B in st
    let cn = p2add(&p2sc(&al, &qi(2)), &p2sc(&p2mul(&ta2, &ga), &qi(2)));
    let cb = p2sc(&p2mul(&p2mul(&ta2, &ga), &ga), &qi(-1));
    let cv = p2sc(&a2, &qi(-1));
    vec![
        cn.clone(),
        p2mul(&cn, &ph),
        p2sc(&p2mul(&al, &eta), &qi(-2)),
        cv.clone(),
        p2mul(&cv, &ph),
        cv,
        cb.clone(),
        p2mul(&cb, &ph),
    ]
}

/// (6.3): mean over the six orders, multiplied out
pub fn s_poly(h: &P2) -> Poly3 {
    let mut out = Poly3::new();
    let sixth = qr(1, 6);
    for (i, j, l) in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] {
        for (deg_t, row) in h.iter().enumerate() {
            for (deg_e, c) in row.iter().enumerate() {
                if c.is_zero() {
                    continue;
                }
                let c = c * &sixth;
                // first step: eta = 0
                if deg_e == 0 {
                    let mut e = [0; 3];
                    e[i] = deg_t + 1;
                    *out.entry(e).or_insert_with(Q::zero) += &c;
                }
                // second: eta = x_i
                let mut e = [0; 3];
                e[j] = deg_t + 1;
                e[i] = deg_e;
                *out.entry(e).or_insert_with(Q::zero) += &c;
                // third: eta = x_i + x_j
                let mut bin = BigInt::one();
                for k in 0..=deg_e {
                    let mut e = [0; 3];
                    e[l] = deg_t + 1;
                    e[i] = k;
                    e[j] = deg_e - k;
                    *out.entry(e).or_insert_with(Q::zero) += &c * Q::from_integer(bin.clone());
                    bin = bin * (deg_e - k) / (k + 1);
                }
            }
        }
    }
    out
}

/// Fourier coefficients: (1 - cos k)^m = 2^-m sum_j (-1)^j binom(2m, m+j) e^{ijk}
pub fn fourier(s: &Poly3) -> std::collections::BTreeMap<Site, Q> {
    let mx = s.keys().flat_map(|e| e.iter()).max().cloned().unwrap_or(0);
    let mut one: Vec<Vec<Q>> = vec![];
    for m in 0..=mx {
        let mut b = vec![BigInt::one()];
        for k in 0..2 * m {
            let l = b.last().unwrap() * (2 * m - k) / (k + 1);
            b.push(l);
        }
        one.push(
            (0..=2 * m)
                .map(|i| {
                    let v = Q::new(b[i].clone(), BigInt::one() << m);
                    if (i + m) % 2 == 1 { -v } else { v }
                })
                .collect(),
        );
    }
    let mut out = std::collections::BTreeMap::new();
    for (e, c) in s {
        for (i, a) in one[e[0]].iter().enumerate() {
            let ca = c * a;
            for (j, b) in one[e[1]].iter().enumerate() {
                let cb = &ca * b;
                for (k, d) in one[e[2]].iter().enumerate() {
                    let y = [i as i32 - e[0] as i32, j as i32 - e[1] as i32, k as i32 - e[2] as i32];
                    *out.entry(y).or_insert_with(Q::zero) += &cb * d;
                }
            }
        }
    }
    out.retain(|_, v| !v.is_zero());
    out
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::fx::Iv;
    pub fn par() -> Par {
        let d: Vec<Q> = [(3, 7), (-2, 5), (4, 9), (5, 11), (-1, 6), (1, 50), (-3, 8), (1, 12), (40, 3), (9, 1), (30, 1)]
            .iter()
            .map(|x| qr(x.0, x.1))
            .collect();
        Par::new(&626.into(), &401.into(), &d)
    }
    type M = Vec<Vec<Q>>;
    fn mm(a: &M, b: &M) -> M {
        let n = a.len();
        (0..n)
            .map(|i| {
                let mut r = vec![Q::zero(); n];
                for k in 0..n {
                    if !a[i][k].is_zero() {
                        for j in 0..n {
                            if !b[k][j].is_zero() {
                                r[j] += &a[i][k] * &b[k][j];
                            }
                        }
                    }
                }
                r
            })
            .collect()
    }
    fn tr(a: &M) -> M {
        (0..a.len()).map(|i| (0..a.len()).map(|j| a[j][i].clone()).collect()).collect()
    }
    /// (6.17) as matrices on a small planar cluster; spins outside the cluster do not enter.
    /// nbi, nbj: positions of the neighbours of i and j in the cluster.
    fn vij(p: &Par, n: usize, i: usize, nbi: &[usize], j: usize, nbj: &[usize], inv: bool) -> Vec<Vec<Q>> {
        let d = 1usize << n;
        let v: M = (0..d).map(|s| (0..d).map(|t| p.rp((n as u32 - (s ^ t).count_ones()) as i32).clone()).collect()).collect();
        let vi: M = (0..d)
            .map(|s| {
                (0..d)
                    .map(|t| {
                        let x = (s ^ t).count_ones();
                        let mut z = v[s][t].clone();
                        for _ in 0..n {
                            z /= &p.r2m1;
                        }
                        if x % 2 == 1 { -z } else { z }
                    })
                    .collect()
            })
            .collect();
        if inv {
            let id = mm(&v, &vi);
            for (s, r) in id.iter().enumerate() {
                for (t, x) in r.iter().enumerate() {
                    assert_eq!(*x, if s == t { Q::one() } else { Q::zero() });
                }
            }
        }
        let um = |i: usize, nb: &[usize]| -> M {
            (0..d)
                .map(|s| {
                    let x = spins(s, n);
                    let mut r = vec![Q::zero(); d];
                    r[s ^ (1 << i)] = p.u(x[i], nb.iter().map(|&k| x[k]).sum());
                    r
                })
                .collect()
        };
        let (ui, ujt) = (um(i, nbi), tr(&um(j, nbj)));
        let m1 = mm(&mm(&mm(&mm(&v, &ui), &vi), &ujt), &v);
        let m2 = mm(&mm(&ujt, &v), &ui);
        (0..d).map(|s| (0..d).map(|t| (&m1[s][t] - &m2[s][t]) / (qi(2) * &v[s][t])).collect()).collect()
    }
    #[test]
    fn v0_is_the_commutator() {
        let p = par();
        let m = vij(&p, 5, 0, &[1, 2, 3, 4], 0, &[1, 2, 3, 4], true);
        for s in 0..32 {
            for t in 0..32 {
                let (a, b) = (spins(s, 5), spins(t, 5));
                let x = [&[a[0], b[0]][..], &a[1..], &b[1..]].concat();
                assert_eq!(p.v0(&x), m[s][t]);
            }
        }
    }
    #[test]
    fn v0_is_formula_6_18() {
        let p = par();
        for q in (0..1024).step_by(37) {
            let x = spins(q, 10);
            let (a, a1) = (x[0], x[1]);
            let mut tot = Q::zero();
            for e in [1, -1] {
                for g in [1, -1] {
                    for cd in 0..256 {
                        let z = spins(cd, 8);
                        let mut t = p.v(a, e) * p.vi(-e, g) * p.v(-g, a1) / p.v(a, a1);
                        for y in 0..4 {
                            let (s, ta) = (x[2 + y], x[6 + y]);
                            t *= p.v(s, z[y]) * p.vi(z[y], z[4 + y]) * p.v(z[4 + y], ta) / p.v(s, ta);
                        }
                        tot += t * p.u(e, z[..4].iter().sum()) * p.u(-g, z[4..].iter().sum());
                    }
                }
            }
            let s: i32 = x[2..6].iter().sum();
            let t: i32 = x[6..10].iter().sum();
            assert_eq!((tot - p.u(-a, s) * p.u(-a1, t)) / qi(2), p.v0(&x));
        }
    }
    #[test]
    fn v1_is_the_commutator() {
        // cluster: i=0, j=1, neighbours of i: 1,2,3,4; of j: 0,5,6,7. A few hundred entries.
        let p = par();
        let m = vij(&p, 8, 0, &[1, 2, 3, 4], 1, &[0, 5, 6, 7], false);
        let mut rng = 88172645463325252u64;
        for _ in 0..3000 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            let (s, t) = ((rng & 255) as usize, (rng >> 20 & 255) as usize);
            let (a, b) = (spins(s, 8), spins(t, 8));
            let x = [a[0], b[0], a[1], b[1], b[2], b[3], b[4], a[5], a[6], a[7]];
            assert_eq!(p.v1(&x), m[s][t]);
        }
    }
    #[test]
    fn distance_two_expansion() {
        // diagonal: i=0, j=1, common 2,3, others of i 4,5, of j 6,7;  (6.21)
        let p = par();
        let m = vij(&p, 8, 0, &[2, 3, 4, 5], 1, &[2, 3, 6, 7], false);
        for (s, t) in [(0usize, 0usize), (37, 201), (255, 3), (170, 85), (99, 99), (12, 240), (5, 77), (200, 31)] {
            let (a, b) = (spins(s, 8), spins(t, 8));
            let mut tot = Q::zero();
            for w in 1usize..4 {
                let n = w.count_ones() as usize;
                let mut o = qr(1, 2);
                for y in 0..2 {
                    if w >> y & 1 == 1 {
                        o *= p.omega(a[2 + y], b[2 + y]);
                    }
                }
                let ri: i32 = b[4] + b[5] + (0..2).filter(|y| w >> y & 1 == 0).map(|y| b[2 + y]).sum::<i32>();
                let rj: i32 = a[6] + a[7] + (0..2).filter(|y| w >> y & 1 == 0).map(|y| a[2 + y]).sum::<i32>();
                tot += o * p.rp(-a[0] * b[0]) * p.coef(-b[0], ri, n) * p.rp(-a[1] * b[1]) * p.coef(-a[1], rj, n);
            }
            assert_eq!(tot, m[s][t]);
        }
    }
    /// e, n0, n1, b0, b1 against matrices T, O, Z on the full layer (Z/3)^2 (512 states), float
    #[test]
    fn commutator_tables_on_a_small_torus() {
        let p = par();
        let r: f64 = 626.0 / 401.0;
        let f = |q: &Q| Iv::rat(q).f64();
        let n = 9usize;
        let d = 1usize << n;
        let nb = |i: usize| {
            let (x, y) = (i % 3, i / 3);
            [(x + 1) % 3 + 3 * y, (x + 2) % 3 + 3 * y, x + 3 * ((y + 1) % 3), x + 3 * ((y + 2) % 3)]
        };
        let sp = |s: usize, i: usize| if s >> i & 1 == 1 { -1.0 } else { 1.0 };
        let sum = |s: usize, i: usize| nb(i).iter().map(|&k| sp(s, k)).sum::<f64>();
        let en: Vec<f64> = (0..d).map(|s| (0..n).map(|i| sp(s, i) * sum(s, i)).sum::<f64>() / 2.0).collect();
        // T = D V D, D = r^{sum of bonds / 4}
        let t: Vec<Vec<f64>> = (0..d)
            .map(|a| (0..d).map(|b| r.powf((en[a] + en[b]) / 4.0) * r.powi((n as u32 - (a ^ b).count_ones()) as i32)).collect())
            .collect();
        let ti: Vec<Vec<f64>> = (0..d)
            .map(|a| {
                (0..d)
                    .map(|b| {
                        let x = (a ^ b).count_ones() as i32;
                        let sg = if x % 2 == 1 { -1.0 } else { 1.0 };
                        sg * r.powi(n as i32 - x) / (r * r - 1.0).powi(n as i32) * r.powf(-(en[a] + en[b]) / 4.0)
                    })
                    .collect()
            })
            .collect();
        // rows of 1/2 [H_0, O_j] T compared with the table times T, for j = 0 and a neighbour of 0
        let phi = |s: f64| f(&p.phi[((s + 4.0) / 2.0) as usize]);
        // K_i = T Z_i T^-1, G_i = T^-1 Z_i T, only some rows needed; build fully (512^3 = 1.3e8)
        let mul = |a: &Vec<Vec<f64>>, b: &Vec<Vec<f64>>| -> Vec<Vec<f64>> {
            a.iter()
                .map(|ra| {
                    let mut o = vec![0.0; d];
                    for k in 0..d {
                        if ra[k] != 0.0 {
                            for j in 0..d {
                                o[j] += ra[k] * b[k][j];
                            }
                        }
                    }
                    o
                })
                .collect()
        };
        let zt: Vec<Vec<f64>> = (0..d).map(|a| (0..d).map(|b| sp(a, 0) * ti[a][b]).collect()).collect();
        let k = mul(&t, &zt);
        let h: Vec<Vec<f64>> =
            (0..d).map(|a| (0..d).map(|b| (k[a][b] + k[b][a]) / 2.0 - if a == b { sp(a, 0) } else { 0.0 }).collect()).collect();
        let ob: Vec<Vec<f64>> = (0..d).map(|a| (0..d).map(|b| -(k[a][b] - k[b][a]) / 2.0).collect()).collect();
        let omat = |i: usize| -> Vec<Vec<f64>> {
            (0..d)
                .map(|a| {
                    let mut o = vec![0.0; d];
                    o[a ^ (1 << i)] = sp(a, i) * phi(sum(a, i));
                    o
                })
                .collect()
        };
        // O^B_j for the neighbour j = 1 by translation: entries sigma_j phi_B(S_j)
        let obj = |i: usize| -> Vec<Vec<f64>> {
            (0..d)
                .map(|a| {
                    let mut o = vec![0.0; d];
                    o[a ^ (1 << i)] = sp(a, i) * f(&p.phb[((sum(a, i) + 4.0) / 2.0) as usize]);
                    o
                })
                .collect()
        };
        let ob0 = obj(0);
        for a in 0..d {
            for b in 0..d {
                assert!((ob[a][b] - ob0[a][b]).abs() < 1e-6, "(6.12) O^B");
            }
        }
        let comm = |x: &Vec<Vec<f64>>, y: &Vec<Vec<f64>>| {
            let (xy, yx) = (mul(x, y), mul(y, x));
            let c: Vec<Vec<f64>> = (0..d).map(|a| (0..d).map(|b| (xy[a][b] - yx[a][b]) / 2.0).collect()).collect();
            mul(&c, &t)
        };
        let z0: Vec<Vec<f64>> = (0..d).map(|a| (0..d).map(|b| if a == b { sp(a, 0) } else { 0.0 }).collect()).collect();
        let is = |s: usize, i: usize| sp(s, i) as i32;
        let e6 = |a: usize, b: usize| {
            let q = nb(0);
            vec![is(a, 0), is(b, 0), is(a, q[0]), is(a, q[1]), is(a, q[2]), is(a, q[3])]
        };
        // j = 1 = nb(0)[0]; other neighbours of 0: 2, 3, 6; of 1: 2, 4, 7
        let e10 = |a: usize, b: usize| {
            vec![is(a, 0), is(b, 0), is(a, 1), is(b, 1), is(a, 2), is(a, 3), is(a, 6), is(a, 2), is(a, 4), is(a, 7)]
        };
        let ce = comm(&z0, &omat(0));
        let c0 = comm(&h, &omat(0));
        let c1 = comm(&h, &omat(1));
        let cb0 = comm(&h, &obj(0));
        let cb1 = comm(&h, &obj(1));
        for a in (0..d).step_by(7) {
            for b in (0..d).step_by(11) {
                let (x, y) = (e6(a, b), e10(a, b));
                let chk = |m: &Vec<Vec<f64>>, q: Q| {
                    let u = m[a][b] / t[a][b];
                    assert!((u - f(&q)).abs() < 1e-5, "{u} {}", f(&q));
                };
                chk(&ce, p.e(&x));
                chk(&c0, p.n0(&p.phi, &x));
                chk(&c1, p.n1(&p.phi, &y));
                chk(&cb0, p.n0(&p.phb, &x));
                chk(&cb1, p.n1(&p.phb, &y));
            }
        }
    }
    #[test]
    fn step_function() {
        // s(k; m) from (6.2), (6.3) in floats against polynomial and Fourier forms
        let p = par();
        let f = |q: &Q| Iv::rat(q).f64();
        let m = [0.3, -0.7, 1.1, 0.4, -0.2, 0.9, 1.3, -0.6];
        let k = [0.4f64, 1.3, 2.2];
        let x = k.map(|t| 1.0 - t.cos());
        let st = |t: f64, e: f64| {
            let al = f(&p.al[0]) + f(&p.al[1]) * e + f(&p.al[2]) * e * e;
            let ga = f(&p.ga[0]) + f(&p.ga[1]) * e;
            let ph = 4.0 - 2.0 * e;
            let (n, b, v) = (m[0] + ph * m[1], m[6] + ph * m[7], m[3] + ph * m[4] + m[5]);
            2.0 * al * (n - e * m[2]) - al * al * v + (2.0 - t) * al * al * (2.0 * ga * n - ga * ga * b)
        };
        let mut s = 0.0;
        for (i, j, l) in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] {
            s += (x[i] * st(x[i], 0.0) + x[j] * st(x[j], x[i]) + x[l] * st(x[l], x[i] + x[j])) / 6.0;
        }
        let (mut s1, mut s2) = (0.0, 0.0);
        for (i, h) in h_polys(&p).iter().enumerate() {
            let q = s_poly(h);
            for (e, c) in &q {
                s1 += m[i] * f(c) * (0..3).map(|a| x[a].powi(e[a] as i32)).product::<f64>();
            }
            let fo = fourier(&q);
            assert!(fo.values().fold(Q::zero(), |a, b| a + b).is_zero());
            for (v, c) in &fo {
                assert_eq!(c, &fo[&crate::geom::orbit_key(*v)]);
                s2 += m[i] * f(c) * (0..3).map(|a| (k[a] * v[a] as f64).cos()).product::<f64>();
            }
        }
        assert!((s - s1).abs() < 1e-9 && (s - s2).abs() < 1e-9, "{s} {s1} {s2}");
    }
}
