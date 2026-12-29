//! (5.5) and (5.10) of the specification on a ring of L layers, layer = cycle of 5 sites
//! (the statements hold for every layer graph): float matrices 32 x 32.
use std::collections::{BTreeMap, BTreeSet};
type M = Vec<Vec<f64>>;
type S = BTreeSet<(i32, usize)>; // (layer, site)
const N: usize = 32;
fn mul(a: &M, b: &M) -> M {
    (0..N).map(|i| (0..N).map(|j| (0..N).map(|k| a[i][k] * b[k][j]).sum()).collect()).collect()
}
fn pw(a: &M, k: usize) -> M {
    (0..k).fold((0..N).map(|i| (0..N).map(|j| (i == j) as u8 as f64).collect()).collect(), |x, _| mul(&x, a))
}
fn tr(a: &M) -> f64 {
    (0..N).map(|i| a[i][i]).sum()
}
fn sp(s: usize, i: usize) -> f64 {
    if s >> i & 1 == 1 { -1.0 } else { 1.0 }
}
fn xor(v: &[&S]) -> S {
    v.iter().fold(S::new(), |a, b| a.symmetric_difference(b).cloned().collect())
}
#[test]
fn exponent_minus_one() {
    let r: f64 = 626.0 / 401.0;
    let a = (r * r + 1.0) / (r * r - 1.0);
    let l = 7i32;
    let d: Vec<f64> = (0..N).map(|s| r.powf((0..5).map(|i| sp(s, i) * sp(s, (i + 1) % 5)).sum::<f64>() / 4.0)).collect();
    let nrm = 40.0;
    let t: M = (0..N).map(|x| (0..N).map(|y| d[x] * d[y] * r.powi(5 - (x ^ y).count_ones() as i32) / nrm).collect()).collect();
    let ti: M = (0..N)
        .map(|x| (0..N).map(|y| {
            let k = (x ^ y).count_ones() as i32;
            (-1f64).powi(k) * r.powi(5 - k) / (r * r - 1.0).powi(5) / d[x] / d[y] * nrm
        }).collect())
        .collect();
    let z = tr(&pw(&t, l as usize));
    let mom = |s: &S| -> f64 {
        let mut by: BTreeMap<i32, Vec<usize>> = BTreeMap::new();
        for x in s {
            by.entry(x.0.rem_euclid(l)).or_default().push(x.1);
        }
        let mut m = pw(&t, 0);
        for j in 0..l {
            for row in m.iter_mut() {
                for (k, v) in row.iter_mut().enumerate() {
                    *v *= by.get(&j).map_or(1.0, |q| q.iter().map(|&i| sp(k, i)).product());
                }
            }
            m = mul(&m, &t);
        }
        tr(&m) / z
    };
    let mut g = 987654321u64;
    let mut rn = |m: u64| {
        g ^= g << 13;
        g ^= g >> 7;
        g ^= g << 17;
        (g >> 9) % m
    };
    for w in [0i32, 1, 1, 2] {
        let f: Vec<(S, f64)> = (0..4)
            .map(|_| {
                let mut s = S::new();
                while s.len() < 3 {
                    s.insert((rn(w as u64 + 1) as i32, rn(5) as usize));
                }
                (s, rn(200) as f64 / 100.0 - 1.0)
            })
            .collect();
        let w = f.iter().flat_map(|x| x.0.iter().map(|y| y.0)).max().unwrap();
        let mut lhs = 0.0;
        for (x, cx) in &f {
            for (y, cy) in &f {
                let th: S = y.iter().map(|q| (-q.0, q.1)).collect();
                let vt = |s: &S| -> S { s.iter().map(|q| (1 - q.0, q.1)).collect() };
                let s: Vec<_> = x.intersection(y).filter(|q| q.0 == 0).cloned().collect();
                for u in 0..1usize << s.len() {
                    let uu: S = (0..s.len()).filter(|i| u >> i & 1 == 1).map(|i| s[i]).collect();
                    lhs += cx * cy * (2.0 * a).powi(uu.len() as i32) * (-1f64).powi((s.len() - uu.len()) as i32)
                        * mom(&xor(&[x, &vt(y), &uu, &vt(&uu)]));
                }
                lhs -= cx * cy * mom(&xor(&[x, &th]));
            }
        }
        let mut c = vec![vec![0.0; N]; N];
        for (x, cx) in &f {
            let mut m = pw(&t, 0);
            for j in (0..=w).rev() {
                for row in m.iter_mut() {
                    for (k, v) in row.iter_mut().enumerate() {
                        *v *= x.iter().filter(|q| q.0 == j).map(|q| sp(k, q.1)).product::<f64>();
                    }
                }
                if j > 0 {
                    m = mul(&m, &t);
                }
            }
            for i in 0..N {
                for j in 0..N {
                    c[i][j] += cx * m[i][j];
                }
            }
        }
        let ct: M = (0..N).map(|i| (0..N).map(|j| c[j][i]).collect()).collect();
        let k = (l - 2 * w) as usize;
        let rhs = (tr(&mul(&mul(&mul(&pw(&t, k + 1), &c), &ti), &ct)) - tr(&mul(&mul(&pw(&t, k), &c), &ct))) / z;
        println!("(5.10): moments {lhs} traces {rhs}");
        assert!((lhs - rhs).abs() < 1e-8);
        let s: f64 = f.iter().map(|x| x.1.abs()).sum();
        assert!(lhs >= -s * s / (k as f64 + 1.0));
    }
    // (5.5) for one site: (H_{-1} - H_1)/2 = a - g; for two different sites the difference vanishes
    for j in 0..3usize {
        let zm = |i: usize| -> M { (0..N).map(|x| (0..N).map(|y| if x == y { sp(x, i) } else { 0.0 }).collect()).collect() };
        let hm = tr(&mul(&mul(&mul(&pw(&t, l as usize + 1), &zm(0)), &ti), &zm(j))) / z;
        let h1 = mom(&[(0, 0), (1, j)].into_iter().collect());
        let want = if j == 0 { a - h1 } else { 0.0 };
        assert!(((hm - h1) / 2.0 - want).abs() < 1e-8);
    }
}
