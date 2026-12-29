//! Check 6. The function O(sigma, b) with V(b) L(b) = sum_sigma r^e O(sigma, b) is a sparse polynomial in the
//! 25 window spins. Its values at all 2^25 window configurations are obtained by one exact integer
//! Walsh-Hadamard transform, then summed over sigma in buckets of equal e, then over the 96 images of each word.
use crate::cert::*;
use crate::geom::*;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;

pub const NW: usize = 1 << NS;
const THREADS: usize = 4;

/// O times `den`, as mask -> integer coefficient (mask bit = window index)
pub struct Observable {
    pub coef: BTreeMap<u32, BigInt>,
    pub den: BigInt,
}

pub fn observable(c: &Cert, w: &Window) -> Observable {
    let f = BigInt::one() << c.flin;
    let (p2, q2) = (&c.p * &c.p, &c.q * &c.q);
    let c0n: BigInt = (&p2 + &q2) * 2;
    let c0d: BigInt = &p2 - &q2;
    let pairs: BTreeMap<[i32; 3], Vec<(usize, usize)>> =
        c.pk.keys().filter(|k| k[0] > 0).map(|k| (*k, w.pairs(*k))).collect();
    let mut m = BigInt::one();
    for (k, v) in &pairs {
        assert!(!v.is_empty(), "no pairs for {k:?}");
        m = m.lcm(&BigInt::from(v.len()));
    }
    let den = &f * &c.d * &c0d * &m;
    let j_num: BigInt = c.j_num(); // J = j_num / (f d)
    let mut coef: BTreeMap<u32, BigInt> = BTreeMap::new();
    let mut add = |mask: u32, x: BigInt| *coef.entry(mask).or_insert_with(BigInt::zero) += x;
    for (k, pw) in &c.pk {
        let n = BigInt::from(orbit(*k).len());
        if k[0] == 0 {
            add(0, pw * &n * &c.d * &c0d * &m);
            continue;
        }
        let ps = &pairs[k];
        let each = pw * n * &c.d * &c0d * (&m / BigInt::from(ps.len()));
        for &(i, j) in ps {
            add(1 << i | 1 << j, each.clone());
        }
    }
    add(0, -(&c0n * &j_num * &m));
    let e1 = &pairs[&[1, 0, 0]];
    let each = BigInt::from(2) * &j_num * &c0d * (&m / BigInt::from(e1.len()));
    for &(i, j) in e1 {
        add(1 << i | 1 << j, each.clone());
    }
    let mask = |s: &[Site]| s.iter().fold(0u32, |a, &x| a | 1 << w.idx(x).unwrap());
    for (t, a, b) in &c.t {
        let x = t * &c.d * &c0d * &m;
        add(mask(a), x.clone());
        add(mask(b), -x);
    }
    Observable { coef, den }
}

/// Y(b) * 2^(2 fb) for every word
pub fn y_table(c: &Cert, w: &Window) -> Vec<BigInt> {
    let mut plane_ix = vec![];
    for i in 0..NS {
        if w.sites[i].0 == 0 { plane_ix.push(i); }
    }
    let li: Vec<usize> = c.half.iter().map(|&s| w.idx(s).unwrap()).collect();
    let ri: Vec<usize> = c.half.iter().map(|&s| w.idx((-s.0, s.1, s.2)).unwrap()).collect();
    let mut gram: BTreeMap<u32, Vec<BigInt>> = BTreeMap::new();
    for bl in &c.y {
        let m = bl.plane.iter().fold(0u32, |a, &x| a | 1 << w.idx(x).unwrap());
        let mut g = vec![];
        for a in 0..32 {
            for a2 in 0..32 {
                g.push(bl.b[a].iter().zip(&bl.b[a2]).map(|(x, y)| x * y).sum::<BigInt>());
            }
        }
        assert!(gram.insert(m, g).is_none());
    }
    let pm = plane_ix.iter().fold(0u32, |a, &i| a | 1 << i);
    (0..NW as u32)
        .map(|b| match gram.get(&(b & pm)) {
            None => BigInt::zero(),
            Some(g) => {
                let rd = |ix: &[usize]| ix.iter().enumerate().fold(0, |a, (i, &j)| a | ((b >> j & 1) as usize) << i);
                g[rd(&li) * 32 + rd(&ri)].clone()
            }
        })
        .collect()
}

/// Z(b) * 2^(2 fb) for every word; the plane x1 = x2, the half x1 > x2 and its mirror image under x1 <-> x2
pub fn z_table(c: &Cert, w: &Window) -> Vec<BigInt> {
    let mut out = vec![BigInt::zero(); NW];
    let Some(l) = &c.long else { return out };
    let Some(hd) = &l.halfd else { return out };
    let ix = |s: Site| w.idx(s).unwrap();
    for bl in &l.z {
        let base = bl.plane.iter().fold(0usize, |a, &s| a | 1 << ix(s));
        // go through (a, a') and write the word that has them, instead of decoding each word
        for a in 0..128usize { for a2 in 0..128usize {
            let mut b = base;
            for (i, &s) in hd.iter().enumerate() {
                b |= (a >> i & 1) << ix(s) | (a2 >> i & 1) << ix((s.1, s.0, s.2));
            }
            out[b] = bl.b[a].iter().zip(&bl.b[a2]).map(|(x, y)| x * y).sum();
        } }
    }
    out
}

pub struct Report {
    pub min: BigRational,
    pub argmin: u32,
    pub words: usize,
    pub below: usize, // words with margin < claim
    pub orbits: usize,
    pub raw_neg: usize, // words with negative non-averaged value
    pub coef_bits: u64,
    pub sum_check: bool,
    pub all: Vec<(BigInt, BigInt)>, // margin(b) = n / (d * common)
}

fn par<T: Send, F: Fn(usize) -> T + Sync>(n: usize, f: F) -> Vec<T> {
    let mut out: Vec<Option<T>> = (0..n).map(|_| None).collect();
    let ch = n.div_ceil(THREADS);
    std::thread::scope(|s| {
        for (t, o) in out.chunks_mut(ch).enumerate() {
            let f = &f;
            s.spawn(move || o.iter_mut().enumerate().for_each(|(i, x)| *x = Some(f(t * ch + i))));
        }
    });
    out.into_iter().map(|x| x.unwrap()).collect()
}

pub fn margins(c: &Cert, w: &Window) -> Result<Report, String> {
    let ob = observable(c, w);
    let total: BigInt = ob.coef.values().map(|x| x.abs()).sum();
    // every partial sum of the transform and of the 128-fold sum is bounded by 128 * total
    let bits = (&total * BigInt::from(128)).bits();
    if bits > 126 {
        return Err(format!("i128 is too small for this file ({bits} bits)"));
    }
    let mut a = vec![0i128; 1 << 25];
    for (m, x) in &ob.coef {
        a[*m as usize] = x.to_i128().unwrap();
    }
    // transform in the 18 shell bits, block by block
    std::thread::scope(|s| {
        for part in a.chunks_mut(NW * 128usize.div_ceil(THREADS)) {
            s.spawn(move || {
                for bl in part.chunks_mut(NW) {
                    let mut h = 1;
                    while h < NW {
                        for ch in bl.chunks_mut(2 * h) {
                            let (x, y) = ch.split_at_mut(h);
                            for (x, y) in x.iter_mut().zip(y) {
                                (*x, *y) = (*x + *y, *x - *y);
                            }
                        }
                        h *= 2;
                    }
                }
            });
        }
    });
    // r^e q^36
    let pw: Vec<BigInt> = (0..=36u32).map(|e| pow(&c.p, e) * pow(&c.q, 36 - e)).collect();
    let mut y = y_table(c, w);
    for (y, z) in y.iter_mut().zip(z_table(c, w)) { *y += z; }
    let ycommon = &ob.den * pow(&c.q, 36);
    let ar = &a;
    // z(b) = q^36 den 2^(2fb) (V L - Y)(b), v(b) = q^36 V(b), and the value at sigma for the checksum
    let vals: Vec<(BigInt, BigInt)> = par(NW, |b| {
        let mut o = [0i128; 128];
        for (s, o) in o.iter_mut().enumerate() { *o = ar[s << NS | b]; }
        let mut h = 1;
        while h < 128 {
            for ch in o.chunks_mut(2 * h) {
                for i in 0..h { (ch[i], ch[i + h]) = (ch[i] + ch[i + h], ch[i] - ch[i + h]); }
            }
            h *= 2;
        }
        let mut bk = [0i128; 37];
        let mut n = [0u32; 37];
        for (s, o) in o.iter().enumerate() {
            let cfg = (s << NS | b) as u32;
            let e = w.bonds.iter().filter(|&&(i, j)| (cfg >> i ^ cfg >> j) & 1 == 0).count();
            bk[e] += o;
            n[e] += 1;
        }
        let mut vl = BigInt::zero();
        let mut v = BigInt::zero();
        for e in 0..37 {
            vl += BigInt::from(bk[e]) * &pw[e];
            v += BigInt::from(n[e]) * &pw[e];
        }
        ((vl << (2 * c.fb)) - &y[b] * &ycommon, v)
    });
    drop(a);
    // the 96 images of each word, literally
    let perms = w.shell_perms();
    let tabs: Vec<(Vec<u32>, Vec<u32>)> = perms
        .iter()
        .map(|p| {
            let t = |off: usize| (0..512u32).map(|x| (0..9).fold(0, |a, i| a | (x >> i & 1) << p[i + off])).collect();
            (t(0), t(9))
        })
        .collect();
    let res: Vec<(BigInt, bool, bool)> = par(NW, |b| {
        let mut s = BigInt::zero();
        let mut same = true;
        let mut least = true;
        for (lo, hi) in &tabs {
            let g = lo[b & 511] | hi[b >> 9];
            for g in [g, !g & (NW as u32 - 1)] {
                s += &vals[g as usize].0;
                same &= vals[g as usize].1 == vals[b].1;
                least &= b as u32 <= g;
            }
        }
        (s, same, least)
    });
    if res.iter().any(|x| !x.1) {
        return Err("V is not constant on an orbit".into());
    }
    let common = &ob.den * (BigInt::from(96) << (2 * c.fb));
    // global identity: sum_b of the averaged and of the plain values agree
    let s1: BigInt = res.iter().map(|x| &x.0).sum();
    let s2: BigInt = vals.iter().map(|x| &x.0).sum();
    let mut best = 0;
    let mut below = 0;
    let lim = &c.u * &common;
    for b in 0..NW {
        if &res[b].0 * &vals[best].1 < &res[best].0 * &vals[b].1 { best = b; }
        if &res[b].0 * &c.v < &lim * &vals[b].1 { below += 1; }
    }
    Ok(Report {
        min: BigRational::new(res[best].0.clone(), &common * &vals[best].1),
        argmin: best as u32,
        words: res.len(),
        below,
        orbits: res.iter().filter(|x| x.2).count(),
        raw_neg: vals.iter().filter(|x| x.0.is_negative()).count(),
        coef_bits: bits,
        sum_check: s1 == s2 * BigInt::from(96),
        all: res.into_iter().zip(vals).map(|(r, v)| (r.0, v.1 * &common)).collect(),
    })
}

/// margin(b) from the sentences of section 2 with rational arithmetic and no shared tables.
pub fn literal_margin(c: &Cert, w: &Window, b: u32) -> BigRational {
    let rat = |n: &BigInt, d: &BigInt| BigRational::new(n.clone(), d.clone());
    let one = BigInt::one();
    let f = &one << c.flin;
    let r = rat(&c.p, &c.q);
    let c0 = (&r * &r + BigRational::one()) * BigRational::from(BigInt::from(2)) / (&r * &r - BigRational::one());
    let j = rat(&c.cp, &f) * rat(&c.s, &c.d) + rat(&c.qk[&[0, 0, 0]], &f) + rat(&c.long.as_ref().and_then(|l| l.x.as_ref()).and_then(|x| x.get(&[0, 0]).cloned()).unwrap_or_default(), &f);
    let mut total = BigRational::zero();
    for g in signed_perms() {
        for flip in [1i32, -1] {
            // (g b)(g x) = b(x), then the flip
            let mut spin: BTreeMap<Site, i32> = BTreeMap::new();
            for i in 0..NS {
                spin.insert(g(w.sites[i]), if b >> i & 1 == 1 { -flip } else { flip });
            }
            let mut v = BigRational::zero();
            let mut confs = vec![];
            for s in 0..128u32 {
                let mut sp = spin.clone();
                for i in 0..7 {
                    sp.insert(w.sites[NS + i], if s >> i & 1 == 1 { -1 } else { 1 });
                }
                let mut e = 0;
                for &x in &w.sites {
                    for y in [(x.0 + 1, x.1, x.2), (x.0, x.1 + 1, x.2), (x.0, x.1, x.2 + 1)] {
                        if let Some(t) = sp.get(&y) { if *t == sp[&x] { e += 1; } }
                    }
                }
                let wt = BigRational::new(pow(&c.p, e), pow(&c.q, e));
                v += &wt;
                confs.push((sp, wt));
            }
            let ex = |a: &[Site]| {
                let mut s = BigRational::zero();
                for (sp, wt) in &confs {
                    if a.iter().map(|x| sp[x]).product::<i32>() == 1 { s += wt } else { s -= wt }
                }
                s / &v
            };
            let gb = |k: [i32; 3]| {
                if k == [0, 0, 0] { return BigRational::one(); }
                let ps = w.pairs(k);
                let s: BigRational = ps.iter().map(|&(i, j)| ex(&[w.sites[i], w.sites[j]])).fold(BigRational::zero(), |a, x| a + x);
                s / BigRational::from(BigInt::from(ps.len()))
            };
            let mut l = BigRational::zero();
            for (k, p) in &c.pk {
                l += rat(p, &f) * BigRational::from(BigInt::from(orbit(*k).len())) * gb(*k);
            }
            l -= (&c0 - gb([1, 0, 0]) * BigRational::from(BigInt::from(2))) * &j;
            for (t, a, b) in &c.t {
                l += rat(t, &f) * (ex(a) - ex(b));
            }
            let plane: Vec<Site> = w.sites[..NS].iter().copied().filter(|x| x.0 == 0 && spin[x] == -1).collect();
            if let Some(bl) = c.y.iter().find(|bl| bl.plane == plane) {
                let mut a = 0;
                let mut a2 = 0;
                for (i, s) in c.half.iter().enumerate() {
                    if spin[s] == -1 { a += 1 << i; }
                    if spin[&(-s.0, s.1, s.2)] == -1 { a2 += 1 << i; }
                }
                let n: BigInt = bl.b[a].iter().zip(&bl.b[a2]).map(|(x, y)| x * y).sum();
                l -= rat(&n, &(&one << (2 * c.fb))) / &v;
            }
            if let Some((lg, hd)) = c.long.as_ref().and_then(|lg| lg.halfd.as_ref().map(|h| (lg, h))) {
                let plane: Vec<Site> = [(-1, -1, 0), (0, 0, -2), (0, 0, 2), (1, 1, 0)].into_iter().filter(|x| spin[x] == -1).collect();
                if let Some(bl) = lg.z.iter().find(|bl| bl.plane == plane) {
                    let row = |f: &dyn Fn(Site) -> Site| (0..7).map(|i| if spin[&f(hd[i])] == -1 { 1usize << i } else { 0 }).sum::<usize>();
                    let (a, a2) = (row(&|s| s), row(&|s| (s.1, s.0, s.2)));
                    let n: BigInt = (0..bl.b[a].len()).map(|j| &bl.b[a][j] * &bl.b[a2][j]).sum();
                    l -= rat(&n, &(&one << (2 * c.fb))) / &v;
                }
            }
            total += l;
        }
    }
    total / BigRational::from(BigInt::from(96))
}
