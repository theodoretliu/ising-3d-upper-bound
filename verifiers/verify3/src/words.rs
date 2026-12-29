//! Check 8: the sum over all words, by exponents.
//!
//! The margin is E_b[F] minus the blocks, F = sum over A in W of F(A) sigma_A, one integer function
//! on the 2^|W| spin configurations. F is tabulated by a fast Walsh transform over the words (in
//! slices with the top bits of the word fixed) and over the inner spins. For each word the values
//! are added up by the number e of satisfied bonds: N_e(b), integers. Then
//!     V(b) margin(b) = sum_e r^e N_e(b),    V(b) = sum_e r^e cnt_e(b),
//! and the comparison with the claim is one of big integers. Nothing is rounded here.
use crate::geom::*;
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use rayon::prelude::*;

pub struct BlockSum {
    /// value of the block for each word b' (bit k = site sh[k] of S(I'))
    pub val: Vec<i128>,
    /// positions in W of the sites of S(I')
    pub pos: Vec<usize>,
    /// inner sites not in I', positions in W
    pub free: Vec<usize>,
    /// bonds of B(I) that are not in B(I'), positions in W
    pub rest: Vec<(usize, usize)>,
}

pub struct Res {
    pub least: Vec<(BigInt, BigInt, u64)>, // N, V, word; smallest N/V first
    pub bad: u64,
    pub words: u64,
    pub probes: Vec<(u64, f64)>,
}

fn ratio(n: &BigInt, v: &BigInt) -> f64 {
    let s = v.bits().max(1) as i64 - 90;
    let f = |x: &BigInt| if s > 0 { (x >> s as usize).to_f64().unwrap() } else { x.to_f64().unwrap() };
    f(n) / f(v)
}

/// `f`: distinct masks with coefficients (unit 1/scale); claim m = u/v; accept a word iff
/// v * sum r^e N_e >= u * scale * V.
pub fn run(
    w: &Window,
    p: &BigInt,
    q: &BigInt,
    f: &[(u64, i128)],
    blocks: &[BlockSum],
    scale: &BigInt,
    (cu, cv): (&BigInt, &BigInt),
    probe: &[u64],
) -> Res {
    let ns = w.shell.len();
    let ni = w.inner.len();
    assert!(ns <= 26 && ni <= 12 && ns + ni <= 40, "window too large for this program");
    // proof that i128 cannot overflow: every partial sum below is at most `cap`
    let mut cap = BigInt::zero();
    for (_, c) in f {
        cap += BigInt::from(*c).abs();
    }
    cap <<= ni;
    for b in blocks {
        let m = b.val.iter().map(|x| x.unsigned_abs()).max().unwrap_or(0);
        cap += BigInt::from(m) << b.free.len();
    }
    assert!(cap.bits() < 126, "numbers too large for 128 bits");

    let nb = w.bonds.len();
    let pows: Vec<BigInt> = (0..=nb).map(|e| p.pow(e as u32) * q.pow((nb - e) as u32)).collect();
    // inner bonds and, for each inner site, its neighbours in the shell
    let id = |x: &Site| w.index[x];
    let mut e0 = vec![0u32; 1 << ni];
    let mut sm = vec![0u32; ni]; // mask of shell neighbours
    for (x, y) in &w.bonds {
        let (a, b) = (id(x), id(y));
        let (lo, hi) = (a.min(b), a.max(b));
        assert!(hi >= ns);
        if lo >= ns {
            for (s, e) in e0.iter_mut().enumerate() {
                *e += ((s >> (lo - ns) ^ s >> (hi - ns)) & 1 == 0) as u32;
            }
        } else {
            sm[hi - ns] |= 1 << lo;
        }
    }
    let nl = ns.min(14);
    let nn = 1usize << ni;
    let cut = u128::BITS; // (only to make the shift below obviously safe)
    let _ = cut;
    // terms: (low shell bits, inner bits, top shell bits, coefficient)
    let terms: Vec<(u32, u32, i128)> =
        f.iter().map(|&(m, c)| ((m & ((1 << ns) - 1)) as u32, (m >> ns) as u32, c)).collect();
    let keep = 8usize;
    let ucl = cu * scale;
    let parts: Vec<(Vec<(BigInt, BigInt, u64)>, u64, u64, Vec<(u64, f64)>)> = (0..1usize << (ns - nl))
        .into_par_iter()
        .map(|top| {
            let mut a = vec![0i128; nn << nl];
            for &(s, i, c) in &terms {
                let odd = ((s as usize >> nl) & top).count_ones() & 1 == 1;
                let k = ((s as usize & ((1 << nl) - 1)) << ni) | i as usize;
                a[k] += if odd { -c } else { c };
            }
            // Walsh transform over all index bits: coefficient of sets -> values at spins
            let len = a.len();
            for b in 0..nl + ni {
                let h = 1usize << b;
                for ch in a.chunks_exact_mut(2 * h) {
                    let (x, y) = ch.split_at_mut(h);
                    for (u, v) in x.iter_mut().zip(y) {
                        let t = *u;
                        *u = t + *v;
                        *v = t - *v;
                    }
                }
            }
            assert_eq!(len, nn << nl);
            let mut least: Vec<(f64, BigInt, BigInt, u64)> = vec![];
            let (mut bad, mut cnt_w) = (0u64, 0u64);
            let mut probes = vec![];
            let mut acc = vec![0i128; nb + 1];
            let mut cnt = vec![0u32; nb + 1];
            let mut es = vec![0u32; nn];
            for low in 0..1usize << nl {
                let b = (top << nl) | low;
                acc.iter_mut().for_each(|x| *x = 0);
                cnt.iter_mut().for_each(|x| *x = 0);
                // satisfied bonds between inner sites and the shell
                es[0] = 0;
                for i in 0..ni {
                    let minus = (b as u32 & sm[i]).count_ones();
                    let plus = sm[i].count_ones() - minus;
                    for s in 0..1usize << i {
                        es[s | 1 << i] = es[s] + minus;
                        es[s] += plus;
                    }
                }
                let row = &a[low << ni..(low + 1) << ni];
                for s in 0..nn {
                    let e = (es[s] + e0[s]) as usize;
                    acc[e] += row[s];
                    cnt[e] += 1;
                }
                for bl in blocks {
                    for t in 0..1usize << bl.free.len() {
                        let mut full = b as u64;
                        for (k, &pos) in bl.free.iter().enumerate() {
                            full |= ((t >> k & 1) as u64) << pos;
                        }
                        let mut ix = 0usize;
                        for (k, &pos) in bl.pos.iter().enumerate() {
                            ix |= ((full >> pos & 1) as usize) << k;
                        }
                        let e = bl.rest.iter().filter(|&&(x, y)| (full >> x ^ full >> y) & 1 == 0).count();
                        acc[e] -= bl.val[ix];
                    }
                }
                let mut n = BigInt::zero();
                let mut v = BigInt::zero();
                for e in 0..=nb {
                    if acc[e] != 0 {
                        n += &pows[e] * acc[e];
                    }
                    if cnt[e] != 0 {
                        v += &pows[e] * cnt[e];
                    }
                }
                cnt_w += 1;
                if &n * cv < &v * &ucl {
                    bad += 1;
                }
                let r = ratio(&n, &v);
                if probe.contains(&(b as u64)) {
                    probes.push((b as u64, r / scale.to_f64().unwrap()));
                }
                // keep the smallest few; the order between nearly equal floats is settled exactly below
                if least.len() < 4 * keep || r <= least.last().unwrap().0 {
                    let k = least.partition_point(|x| x.0 <= r);
                    least.insert(k, (r, n, v, b as u64));
                    least.truncate(4 * keep);
                }
            }
            (least.into_iter().map(|x| (x.1, x.2, x.3)).collect(), bad, cnt_w, probes)
        })
        .collect();
    let mut least = vec![];
    let (mut bad, mut words, mut probes) = (0, 0, vec![]);
    for (l, b, c, pr) in parts {
        least.extend(l);
        bad += b;
        words += c;
        probes.extend(pr);
    }
    least.sort_by(|x: &(BigInt, BigInt, u64), y| (&x.0 * &y.1).cmp(&(&y.0 * &x.1)).then(x.2.cmp(&y.2)));
    least.truncate(4 * keep);
    probes.sort_by_key(|x| x.0);
    Res { least, bad, words, probes }
}
