//! Section 8: expansion of the lines H, R, E and classes under the isometries of Z^3.
//!
//! Canonical form: not the least of 48 images. For each axis the sorted list of the coordinates
//! (measured from the lower end of the bounding box) is compared with the list measured from the
//! upper end, and the three axes are ordered by their lists. This fixes the signed permutation up
//! to ties; only the tied ones are tried and the least sorted site list is taken. The marginal
//! lists transform with the set, so the result depends on the class only, and it is itself a
//! member of the class, so different classes have different forms.
//!
//! Weights: h(c) is kept as an exact integer vector in the basis 1, c1, c3, c5, (2a)^1, (2a)^2, ...
use crate::geom::*;
use rayon::prelude::*;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::sync::Mutex;

pub type Key = Box<[u32]>;

#[derive(Default, Clone)]
pub struct Fh(u64);
impl Hasher for Fh {
    fn write(&mut self, b: &[u8]) {
        for c in b.chunks(8) {
            let mut x = [0u8; 8];
            x[..c.len()].copy_from_slice(c);
            self.write_u64(u64::from_le_bytes(x));
        }
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(23) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64)
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x as u64)
    }
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 29)
    }
}
pub type Bh = BuildHasherDefault<Fh>;

const MAXN: usize = 64;

/// Canonical form of a set of distinct sites. Panics (hence no acceptance) beyond 64 sites or
/// extent 1023.
pub fn canon(a: &[Site], out: &mut Vec<u32>) {
    let n = a.len();
    out.clear();
    if n == 0 {
        return;
    }
    assert!(n <= MAXN, "set with more than {MAXN} sites");
    let mut lo = a[0];
    let mut hi = a[0];
    for x in a {
        for i in 0..3 {
            lo[i] = lo[i].min(x[i]);
            hi[i] = hi[i].max(x[i]);
        }
    }
    // up[i], dn[i]: sorted coordinates measured from below / from above
    let mut up = [[0u32; MAXN]; 3];
    let mut dn = [[0u32; MAXN]; 3];
    let mut flip = [0u8; 3]; // 0: keep, 1: flip, 2: both
    for i in 0..3 {
        let e = (hi[i] - lo[i]) as u32;
        assert!(e < 1024, "set with extent above 1023");
        for (k, x) in a.iter().enumerate() {
            let c = (x[i] - lo[i]) as u32;
            let mut j = k;
            while j > 0 && up[i][j - 1] > c {
                up[i][j] = up[i][j - 1];
                j -= 1;
            }
            up[i][j] = c;
        }
        for k in 0..n {
            dn[i][k] = e - up[i][n - 1 - k];
        }
        flip[i] = match up[i][..n].cmp(&dn[i][..n]) {
            std::cmp::Ordering::Less => 0,
            std::cmp::Ordering::Greater => 1,
            std::cmp::Ordering::Equal => 2,
        };
    }
    let best: [&[u32]; 3] = std::array::from_fn(|i| if flip[i] == 1 { &dn[i][..n] } else { &up[i][..n] });
    let mut first = true;
    let mut cur = [0u32; MAXN];
    for p in [[0usize, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        if best[p[0]] > best[p[1]] || best[p[1]] > best[p[2]] {
            continue;
        }
        'sg: for m in 0..8u8 {
            for i in 0..3 {
                let f = m >> i & 1;
                if flip[i] != 2 && flip[i] != f {
                    continue 'sg;
                }
            }
            for (k, x) in a.iter().enumerate() {
                let mut v = 0u32;
                for &i in &p {
                    let c = if m >> i & 1 == 1 { hi[i] - x[i] } else { x[i] - lo[i] };
                    v = v << 10 | c as u32;
                }
                let mut j = k;
                while j > 0 && cur[j - 1] > v {
                    cur[j] = cur[j - 1];
                    j -= 1;
                }
                cur[j] = v;
            }
            if first || cur[..n] < out[..] {
                out.clear();
                out.extend_from_slice(&cur[..n]);
                first = false;
            }
        }
    }
    assert!(!first);
}
pub fn unpack(k: &[u32]) -> Vec<Site> {
    k.iter().map(|&v| [(v >> 20) as i32, (v >> 10 & 1023) as i32, (v & 1023) as i32]).collect()
}

/// symmetric difference of all sites in v (sorts, removes pairs)
pub fn cancel(v: &mut Vec<Site>) {
    v.sort_unstable();
    let mut w = 0;
    let mut r = 0;
    while r < v.len() {
        let mut e = r;
        while e < v.len() && v[e] == v[r] {
            e += 1;
        }
        if (e - r) % 2 == 1 {
            v[w] = v[r];
            w += 1;
        }
        r = e;
    }
    v.truncate(w);
}

const SH: usize = 512;
pub struct Shard {
    pub map: HashMap<Key, u32, Bh>,
    pub w: Vec<i128>,
}
pub struct Classes {
    pub stride: usize,
    pub shards: Vec<Mutex<Shard>>,
}

pub const B1: usize = 0;
pub const BC1: usize = 1; // c1, c3, c5 at 1, 2, 3
pub const BA: usize = 4; // (2a)^k at BA + k - 1

pub struct Acc<'a> {
    cl: &'a Classes,
    buf: Vec<u32>,
}
impl Acc<'_> {
    pub fn put(&mut self, set: &[Site], basis: usize, w: i128) {
        canon(set, &mut self.buf);
        let mut h = Fh::default();
        for &x in &self.buf {
            h.write_u32(x);
        }
        let s = (h.finish() >> 20) as usize % SH;
        let g = &mut *self.cl.shards[s].lock().unwrap();
        let id = match g.map.get(&self.buf[..]) {
            Some(&i) => i as usize,
            None => {
                let i = g.map.len();
                g.map.insert(self.buf.clone().into_boxed_slice(), u32::try_from(i).unwrap());
                g.w.resize(g.w.len() + self.cl.stride, 0);
                i
            }
        };
        g.w[id * self.cl.stride + basis] += w;
    }
}

/// lines with integer coefficients; weights in units 2^-g, `gs` = [2g_H, g_R, 2g_E] <= g
pub fn expand(
    hl: &[(Plane, Vec<(Vec<Site>, i64)>)],
    rl: &[(Site, Vec<Site>, i64)],
    el: &[Vec<(Vec<Site>, i64)>],
    gs: [usize; 3],
    g: usize,
) -> (Classes, [u64; 3]) {
    let mut kmax = 0;
    for l in el {
        for (a, _) in l {
            kmax = kmax.max(a.iter().filter(|x| x[0] == 0).count());
        }
    }
    let cl = Classes {
        stride: BA + kmax,
        shards: (0..SH).map(|_| Mutex::new(Shard { map: HashMap::default(), w: vec![] })).collect(),
    };
    let sc: Vec<i128> = gs.iter().map(|&x| 1i128 << (g - x)).collect();
    let mk = || (Acc { cl: &cl, buf: vec![] }, Vec::<Site>::with_capacity(64));
    // H: every ordered pair (A, B)
    let jobs: Vec<(usize, usize)> = hl.iter().enumerate().flat_map(|(i, l)| (0..l.1.len()).map(move |j| (i, j))).collect();
    let nh: u64 = jobs
        .par_iter()
        .map_init(mk, |(acc, v), &(i, j)| {
            let (pl, l) = &hl[i];
            let (a, ca) = &l[j];
            for (b, cb) in l {
                v.clear();
                v.extend_from_slice(a);
                v.extend(b.iter().map(|&x| pl.theta(x)));
                cancel(v);
                acc.put(v, B1, *ca as i128 * *cb as i128 * sc[0]);
            }
            l.len() as u64
        })
        .sum();
    // R: 1 + 32 sets
    let nr: u64 = rl
        .par_iter()
        .map_init(mk, |(acc, v), (x, b, l)| {
            v.clear();
            v.extend_from_slice(b);
            v.push(*x);
            cancel(v);
            acc.put(v, B1, *l as i128 * sc[1]);
            for m in 1u32..64 {
                let k = m.count_ones() as usize;
                if k % 2 == 1 {
                    v.clear();
                    v.extend_from_slice(b);
                    v.extend((0..6).filter(|i| m >> i & 1 == 1).map(|i| add(*x, NB[i])));
                    cancel(v);
                    acc.put(v, BC1 + (k - 1) / 2, -(*l as i128) * sc[1]);
                }
            }
            33
        })
        .sum();
    // E
    let jobs: Vec<(usize, usize)> = el.iter().enumerate().flat_map(|(i, l)| (0..l.len()).map(move |j| (i, j))).collect();
    let up = |x: Site| [1 - x[0], x[1], x[2]];
    let ne: u64 = jobs
        .par_iter()
        .map_init(mk, |(acc, v), &(i, j)| {
            let (a, ca) = &el[i][j];
            let mut cnt = 0;
            for (b, cb) in &el[i] {
                let w = *ca as i128 * *cb as i128 * sc[2];
                v.clear();
                v.extend_from_slice(a);
                v.extend(b.iter().map(|&x| [-x[0], x[1], x[2]]));
                cancel(v);
                acc.put(v, B1, -w);
                let s: Vec<Site> = a.iter().filter(|x| x[0] == 0 && b.contains(x)).cloned().collect();
                for u in 0u32..1 << s.len() {
                    v.clear();
                    v.extend_from_slice(a);
                    v.extend(b.iter().map(|&x| up(x)));
                    for (k, &x) in s.iter().enumerate() {
                        if u >> k & 1 == 1 {
                            v.push(x);
                            v.push(up(x));
                        }
                    }
                    cancel(v);
                    let n = u.count_ones() as usize;
                    let sg = if (s.len() - n) % 2 == 1 { -w } else { w };
                    acc.put(v, if n == 0 { B1 } else { BA + n - 1 }, sg);
                    cnt += 1;
                }
                cnt += 1;
            }
            cnt
        })
        .sum();
    (cl, [nh, nr, ne])
}

/// all distinct subsets of W (as masks) that are isometric to `set`
pub fn copies(set: &[Site], w: &Window, gs: &[Sp], wext: Site, out: &mut Vec<u64>) {
    out.clear();
    let mut e = [0; 3];
    for i in 0..3 {
        e[i] = set.iter().map(|x| x[i]).max().unwrap() - set.iter().map(|x| x[i]).min().unwrap();
    }
    let (mut es, mut ws) = (e, wext);
    es.sort();
    ws.sort();
    if (0..3).any(|i| es[i] > ws[i]) || set.len() > w.sites.len() {
        return;
    }
    for g in gs {
        if (0..3).any(|i| e[g.p[i]] > wext[i]) {
            continue;
        }
        let a0 = g.ap(set[0]);
        'tr: for &z in &w.sites {
            let t = sub(z, a0);
            let mut m = 0u64;
            for &x in set {
                match w.index.get(&add(g.ap(x), t)) {
                    Some(&k) => m |= 1 << k,
                    None => continue 'tr,
                }
            }
            out.push(m);
        }
    }
    out.sort_unstable();
    out.dedup();
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeMap, BTreeSet};
    pub struct Rng(pub u64);
    impl Rng {
        pub fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }
    fn brute(a: &[Site]) -> Vec<Site> {
        signed_perms()
            .iter()
            .map(|g| {
                let mut v: Vec<Site> = a.iter().map(|&x| g.ap(x)).collect();
                v.sort();
                let o = std::array::from_fn(|i| v.iter().map(|x| x[i]).min().unwrap());
                v.iter().map(|&x| sub(x, o)).collect::<Vec<_>>()
            })
            .min()
            .unwrap()
    }
    #[test]
    fn canonical_form_is_a_class_function_and_separates() {
        let mut r = Rng(12345);
        let gs = signed_perms();
        let mut seen: BTreeMap<Vec<u32>, Vec<Site>> = BTreeMap::new();
        let mut rev: BTreeMap<Vec<Site>, Vec<u32>> = BTreeMap::new();
        for it in 0..200000 {
            let n = 1 + (r.next() % 6) as usize;
            let m = 2 + (it % 3) as u64;
            let mut s = BTreeSet::new();
            while s.len() < n {
                s.insert([(r.next() % m) as i32, (r.next() % m) as i32, (r.next() % 3) as i32]);
            }
            let a: Vec<Site> = s.into_iter().collect();
            let mut k = vec![];
            canon(&a, &mut k);
            let g = gs[(r.next() % 48) as usize];
            let mut b: Vec<Site> = a.iter().map(|&x| add(g.ap(x), [7, -90, 13])).collect();
            b.reverse();
            let mut k2 = vec![];
            canon(&b, &mut k2);
            assert_eq!(k, k2);
            let br = brute(&a);
            assert_eq!(brute(&unpack(&k)), br);
            assert_eq!(seen.entry(k.clone()).or_insert_with(|| br.clone()), &br);
            assert_eq!(rev.entry(br).or_insert_with(|| k.clone()), &k);
        }
        assert!(seen.len() > 1000);
    }
    #[test]
    fn copies_against_all_subsets() {
        let w = Window::new(&[[0, 0, 0], [1, 0, 0]]); // 12 sites
        let mut by: BTreeMap<Vec<u32>, Vec<u64>> = BTreeMap::new();
        for m in 1u64..1 << 12 {
            let s: Vec<Site> = (0..12).filter(|i| m >> i & 1 == 1).map(|i| w.sites[i]).collect();
            let mut k = vec![];
            canon(&s, &mut k);
            by.entry(k).or_default().push(m);
        }
        let gs = signed_perms();
        for (k, v) in by {
            let mut o = vec![];
            copies(&unpack(&k), &w, &gs, [3, 2, 2], &mut o);
            assert_eq!(o, v);
        }
    }
    #[test]
    fn flip_identity_coefficients() {
        // c1 e1 + c3 e3 + c5 e5 = tanh(K S) for all 64 neighbour words (float)
        let r: f64 = 1.561;
        let t = |j: i32| (r.powi(j) - 1.0) / (r.powi(j) + 1.0);
        let c = [(t(6) + 4.0 * t(4) + 5.0 * t(2)) / 32.0, (t(6) - 3.0 * t(2)) / 32.0, (t(6) - 4.0 * t(4) + 5.0 * t(2)) / 32.0];
        for w in 0u32..64 {
            let s = |i: u32| if w >> i & 1 == 1 { -1.0 } else { 1.0 };
            let mut v = 0.0;
            for m in 1u32..64 {
                let k = m.count_ones() as usize;
                if k % 2 == 1 {
                    v += c[(k - 1) / 2] * (0..6).filter(|i| m >> i & 1 == 1).map(s).product::<f64>();
                }
            }
            let ss: f64 = (0..6).map(s).sum();
            assert!((v - (0.5 * r.ln() * ss).tanh()).abs() < 1e-13);
        }
    }
}
