//! Synthetic certificates (random lines of every kind at r = 3, where a trivial certificate has
//! room) and a literal float evaluation of sections 8 and 9, sharing with the program only the
//! parser, the geometry and the exact tables (tested against matrices in src/tables.rs).
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use verify3::fx::Iv;
use verify3::geom::*;
use verify3::parse::{parse, Cert};
use verify3::run::{verify, Opt};
use verify3::tables::*;

struct Rng(u64);
impl Rng {
    fn n(&mut self, m: u64) -> i32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % m) as i32
    }
}
fn ss(a: &[Site]) -> String {
    a.iter().map(|x| format!("{},{},{}", x[0], x[1], x[2])).collect::<Vec<_>>().join("/")
}

pub fn synth(seed: u64, inner: &[Site], all: bool) -> String {
    let mut r = Rng(seed);
    let w = Window::new(inner);
    let mut o = String::new();
    let _ = writeln!(o, "# synthetic\nlongcert 8\nr 3 1\nflin 20\nfb 12\nff 12\nvdeg 0\nclaim 1 1000\ninner {}", ss(inner));
    let _ = writeln!(o, "P 0,0,0 {}\nP 1,0,0 2000\nP 1,1,0 -1500\nP 2,1,0 700", 1 << 20);
    let _ = writeln!(o, "def 1/30 1/40 -1/50 1/20 -1/90 1/500 1/3 -1/7 300 20000 200000");
    for (n, b) in [(1, 1), (1, 2), (2, 2)] {
        // large and slightly uneven: (6.27) holds with much room
        let row: Vec<String> = (0..1024).map(|_| (900 + r.n(100)).to_string()).collect();
        let _ = writeln!(o, "ctab {n} {b} 8\n{}", row.join(" "));
    }
    if !all {
        return o;
    }
    for k in 0..3 {
        let _ = writeln!(o, "F diag 1,0,0:{} 0,0,{}:{} 2,-1,1:{}", 60 + r.n(50), k, r.n(90) - 45, r.n(60) - 30);
        let _ = writeln!(o, "F e 0,0,0:{} 1,1,0:{} 0,1,0:{}", 50 + r.n(50), r.n(60) - 30, r.n(60) - 30);
        let _ = writeln!(o, "F d 0,0,0:{} 1,0,1:{} 2,1,0:{}", 50 + r.n(50), r.n(60) - 30, r.n(60) - 30);
    }
    let _ = writeln!(o, "T 5000 0,0,0/1,0,0 0,0,0/0,1,0\nT -3000 0,0,0/1,0,0/0,1,0/1,1,0 0,0,0/-1,0,0/-1,0,1/0,0,1");
    let _ = writeln!(o, "T 2500 1,0,0/0,0,1 0,1,0/-1,0,0");
    // blocks: y and yz on I, xy on the cross
    let cross: Vec<Site> = [[0, 0, 0]].into_iter().chain(NB).collect();
    for (n, ii) in [("y", inner), ("yz", inner), ("xy", &cross[..])] {
        let p = Plane::parse(n).unwrap();
        let sh = shell(ii);
        let mut side: Vec<Site> = sh.iter().filter(|&&x| if n == "yz" { p.side(x) < 0 } else { p.side(x) > 0 }).cloned().collect();
        side.rotate_left(1);
        let pl: Vec<Site> = sh.iter().filter(|&&x| p.side(x) == 0).cloned().collect();
        let _ = writeln!(o, "plane {n} {} {}", ss(ii), ss(&side));
        for m in 0..1usize << pl.len() {
            if r.n(3) == 0 {
                continue;
            }
            let c: Vec<Site> = (0..pl.len()).filter(|i| m >> i & 1 == 1).map(|i| pl[i]).collect();
            let k = 1 + r.n(3);
            let _ = writeln!(o, "B {} {k}", if c.is_empty() { "-".into() } else { ss(&c) });
            for _ in 0..1usize << side.len() {
                let v: Vec<String> = (0..k).map(|_| (r.n(4000) * 25 - 50000).to_string()).collect();
                let _ = writeln!(o, "{}", v.join(" "));
            }
        }
    }
    let rs = |r: &mut Rng, n: usize, ok: &dyn Fn(Site) -> bool| -> Vec<Site> {
        let mut s = BTreeSet::new();
        while s.len() < n {
            let x = [r.n(4) - 1, r.n(4) - 2, r.n(3) - 1];
            if ok(x) {
                s.insert(x);
            }
        }
        s.into_iter().collect()
    };
    let _ = writeln!(o, "fh 9\nfg 17\nfe 10");
    let _ = w;
    for n in ["x", "y", "z", "xy", "yz", "xz", "xy"] {
        let p = Plane::parse(n).unwrap();
        let odd = r.n(2) as usize;
        let sets: BTreeSet<Vec<Site>> = (0..5)
            .map(|_| {
                let k = 2 * r.n(2) as usize + 2 - odd;
                rs(&mut r, k, &|x| p.side(x) >= 0)
            })
            .collect();
        let l: Vec<String> = sets.iter().map(|a| format!("{}:{}", ss(a), r.n(40) - 20)).collect();
        let _ = writeln!(o, "H {n} {}", l.join(" "));
    }
    for _ in 0..40 {
        let k = 2 * r.n(3) as usize + 1;
        let x = rs(&mut r, 1, &|_| true)[0];
        let b = rs(&mut r, k, &|y| y != x);
        let _ = writeln!(o, "R {} {} {}", ss(&[x]), ss(&b), 1 + r.n(300) - 400);
    }
    for _ in 0..6 {
        let odd = r.n(2) as usize;
        let sets: BTreeSet<Vec<Site>> = (0..4)
            .map(|_| {
                let k = 2 * r.n(2) as usize + 2 - odd;
                rs(&mut r, k, &|x| x[0] >= 0 && x[0] <= 1)
            })
            .collect();
        let l: Vec<String> = sets.iter().map(|a| format!("{}:{}", ss(a), r.n(40) - 20)).collect();
        let _ = writeln!(o, "E {}", l.join(" "));
    }
    o
}

fn norm(a: &[Site]) -> Vec<Site> {
    signed_perms()
        .iter()
        .map(|g| {
            let mut v: Vec<Site> = a.iter().map(|&x| g.ap(x)).collect();
            v.sort();
            let o = v.first().cloned().unwrap_or([0; 3]);
            v.iter().map(|&x| sub(x, o)).collect::<Vec<_>>()
        })
        .max()
        .unwrap()
}
fn xor(a: &[Site], b: &[Site]) -> Vec<Site> {
    let (x, y): (BTreeSet<Site>, BTreeSet<Site>) = (a.iter().cloned().collect(), b.iter().cloned().collect());
    x.symmetric_difference(&y).cloned().collect()
}
fn subsets(a: &[Site]) -> Vec<Vec<Site>> {
    (0..1usize << a.len()).map(|m| (0..a.len()).filter(|i| m >> i & 1 == 1).map(|i| a[i]).collect()).collect()
}

struct Naive {
    c: Cert,
    w: Window,
    r: f64,
    classes: BTreeMap<Vec<Site>, f64>,
    phi: Vec<(Vec<Site>, f64)>,
    free: f64,
    tabs: Vec<(Vec<Site>, Vec<f64>)>,
    jstar: f64,
    si: Vec<f64>,
}
impl Naive {
    fn new(text: &str, jstar: f64, si: Vec<f64>) -> Naive {
        let c = parse(text).unwrap();
        let f = |q: &Q| Iv::rat(q).f64();
        let r = f(&Q::new(c.p.clone(), c.q.clone()));
        let t = |j: i32| (r.powi(j) - 1.0) / (r.powi(j) + 1.0);
        let ck = [0.0, (t(6) + 4.0 * t(4) + 5.0 * t(2)) / 32.0, 0.0, (t(6) - 3.0 * t(2)) / 32.0, 0.0, (t(6) - 4.0 * t(4) + 5.0 * t(2)) / 32.0];
        let two_a = 2.0 * (r * r + 1.0) / (r * r - 1.0);
        let mut h: BTreeMap<Vec<Site>, f64> = BTreeMap::new();
        let mut put = |s: Vec<Site>, v: f64| *h.entry(norm(&s)).or_default() += v;
        for (p, l) in &c.hl {
            for (a, x) in l {
                for (b, y) in l {
                    let tb: Vec<Site> = b.iter().map(|&z| p.theta(z)).collect();
                    put(xor(a, &tb), (x * y) as f64 / 4f64.powi(c.fh.unwrap() as i32));
                }
            }
        }
        for (x, b, l) in &c.rl {
            let l = *l as f64 / 2f64.powi(c.fg.unwrap() as i32);
            put(xor(b, &[*x]), l);
            let nb: Vec<Site> = NB.iter().map(|&d| add(*x, d)).collect();
            for t in subsets(&nb) {
                if t.len() % 2 == 1 {
                    put(xor(b, &t), -l * ck[t.len()]);
                }
            }
        }
        for l in &c.el {
            for (a, x) in l {
                for (b, y) in l {
                    let v = (x * y) as f64 / 4f64.powi(c.fe.unwrap() as i32);
                    let tb: Vec<Site> = b.iter().map(|z| [-z[0], z[1], z[2]]).collect();
                    put(xor(a, &tb), -v);
                    let vb: Vec<Site> = b.iter().map(|z| [1 - z[0], z[1], z[2]]).collect();
                    let s: Vec<Site> = a.iter().filter(|z| z[0] == 0 && b.contains(z)).cloned().collect();
                    for u in subsets(&s) {
                        let vu: Vec<Site> = u.iter().map(|z| [1 - z[0], z[1], z[2]]).collect();
                        let sg = if (s.len() - u.len()) % 2 == 1 { -1.0 } else { 1.0 };
                        put(xor(&xor(a, &vb), &xor(&u, &vu)), v * sg * two_a.powi(u.len() as i32));
                    }
                }
            }
        }
        let w = Window::new(&c.inner);
        let ws: BTreeSet<Site> = w.sites.iter().cloned().collect();
        let mut phi = vec![];
        let mut free = 0.0;
        for (k, v) in &h {
            if k.len() < 4 {
                continue;
            }
            let mut cs: BTreeSet<Vec<Site>> = BTreeSet::new();
            for g in signed_perms() {
                for &z in &ws {
                    let t = sub(z, g.ap(k[0]));
                    let mut m: Vec<Site> = k.iter().map(|&x| add(g.ap(x), t)).collect();
                    if m.iter().all(|x| ws.contains(x)) {
                        m.sort();
                        cs.insert(m);
                    }
                }
            }
            if cs.is_empty() {
                free += v.abs();
            }
            let n = cs.len() as f64;
            phi.extend(cs.into_iter().map(|s| (s, v / n)));
        }
        let par = Par::new(&c.p, &c.q, &c.def);
        let ct = [(1, 1), (1, 2), (2, 2)].map(|k| {
            let t = c.ctabs.iter().find(|t| (t.n, t.beta) == k).unwrap();
            t.row.iter().map(|x| Q::new(x.clone(), num_bigint::BigInt::from(1) << t.h)).collect::<Vec<_>>()
        });
        let tabs = all_tables(&par, &ct).into_iter().map(|t| (t.sites, t.val.iter().map(f).collect())).collect();
        Naive { c, w, r, classes: h, phi, free, tabs, jstar, si }
    }
    /// everything in (9.1) before the average over Gamma(I)
    fn raw(&self, b: &BTreeMap<Site, i32>) -> f64 {
        let w = &self.w;
        let ni = w.inner.len();
        let flin = 2f64.powi(self.c.flin as i32);
        let a = (self.r * self.r + 1.0) / (self.r * self.r - 1.0);
        let (mut v, mut tot) = (0.0, 0.0);
        let gs = signed_perms();
        // the function whose E_b is taken, block divisor V'(b') included
        for s in 0..1usize << ni {
            let mut x = b.clone();
            for (i, &z) in w.inner.iter().enumerate() {
                x.insert(z, if s >> i & 1 == 1 { -1 } else { 1 });
            }
            let e = w.bonds.iter().filter(|(p, q)| x[p] == x[q]).count();
            let wt = self.r.powi(e as i32);
            let pr = |m: &[Site]| m.iter().map(|z| x[z]).product::<i32>() as f64;
            let gb = |y: Site| {
                let (mut n, mut t) = (0, 0);
                for (i, p) in w.sites.iter().enumerate() {
                    for q in &w.sites[..i] {
                        if orbit_key(sub(*p, *q)) == y {
                            n += 1;
                            t += x[p] * x[q];
                        }
                    }
                }
                t as f64 / n as f64
            };
            let mut f = 0.0;
            for (y, n) in &self.c.pkeys {
                let n = n.to_string().parse::<f64>().unwrap() / flin;
                f += if *y == [0; 3] { n } else { n * orbit(*y).len() as f64 * gb(*y) };
            }
            f -= 2.0 * (a - gb([1, 0, 0])) * self.jstar;
            for (t, p, q) in &self.c.tl {
                f += t.to_string().parse::<f64>().unwrap() / flin * (pr(p) - pr(q));
            }
            for (i, (sites, val)) in self.tabs.iter().enumerate() {
                let mut m = 0.0;
                for g in &gs {
                    for fl in [1, -1] {
                        let k = sites.iter().enumerate().fold(0usize, |k, (n, z)| k | ((x[&g.ap(*z)] * fl < 0) as usize) << n);
                        m += val[k] / 96.0;
                    }
                }
                f += self.si[i] * m;
            }
            for (m, c) in &self.phi {
                f -= c * pr(m);
            }
            for bl in &self.c.blocks {
                f -= self.ybar(bl, &x) / self.vprime(bl, &x);
            }
            v += wt;
            tot += wt * f;
        }
        tot / v - self.free
    }
    fn vprime(&self, bl: &verify3::parse::Block, x: &BTreeMap<Site, i32>) -> f64 {
        let bo = bonds(&bl.inner);
        let mut z = x.clone();
        (0..1usize << bl.inner.len())
            .map(|s| {
                for (i, &q) in bl.inner.iter().enumerate() {
                    z.insert(q, if s >> i & 1 == 1 { -1 } else { 1 });
                }
                self.r.powi(bo.iter().filter(|(p, q)| z[p] == z[q]).count() as i32)
            })
            .sum()
    }
    fn ybar(&self, bl: &verify3::parse::Block, x: &BTreeMap<Site, i32>) -> f64 {
        let sh = shell(&bl.inner);
        let st = stabilizer(&bl.inner);
        let mut t = 0.0;
        for (g, tr) in &st {
            for fl in [1, -1] {
                let y: BTreeMap<Site, i32> = sh.iter().map(|&z| (z, fl * x[&add(g.ap(z), *tr)])).collect();
                let c: Vec<Site> = sh.iter().filter(|&&z| bl.plane.side(z) == 0 && y[&z] < 0).cloned().collect();
                let Some(m) = bl.mats.iter().find(|m| m.0 == c) else { continue };
                let u = bl.side.iter().enumerate().fold(0usize, |a, (i, z)| a | ((y[z] < 0) as usize) << i);
                let u2 = bl.side.iter().enumerate().fold(0usize, |a, (i, z)| a | ((y[&bl.plane.theta(*z)] < 0) as usize) << i);
                t += (0..m.1).map(|j| m.2[u][j] as f64 * m.2[u2][j] as f64).sum::<f64>() / 4f64.powi(self.c.fb as i32);
            }
        }
        t / (2.0 * st.len() as f64)
    }
    fn margin(&self, word: u64) -> f64 {
        let mut t = 0.0;
        for (g, tr) in &self.w.group {
            for fl in [1, -1] {
                let b: BTreeMap<Site, i32> = self
                    .w
                    .shell
                    .iter()
                    .map(|&z| {
                        let k = self.w.index[&add(g.ap(z), *tr)];
                        (z, if word >> k & 1 == 1 { -fl } else { fl })
                    })
                    .collect();
                t += self.raw(&b);
            }
        }
        t / (2.0 * self.w.group.len() as f64)
    }
}

fn compare(text: &str, words: &[u64]) -> verify3::run::Verdict {
    let v = verify(text, &Opt { probe: words.to_vec(), quiet: false });
    let n = Naive::new(text, v.jstar, v.si.clone());
    assert!((n.free - v.r_free).abs() < 1e-10, "{} {}", n.free, v.r_free);
    assert_eq!(v.probes.len(), words.len());
    for (w, m) in &v.probes {
        let x = n.margin(*w);
        println!("word {w}: program {m} naive {x}");
        assert!((x - m).abs() < 1e-9);
    }
    // P^ from the definition: p + Sym(w_A + w_D) + w_H
    let mut ph: BTreeMap<Site, f64> = BTreeMap::new();
    let mut put = |y: Site, v: f64| *ph.entry(orbit_key(y)).or_default() += v / orbit(y).len() as f64;
    let u = 4f64.powi(-(n.c.ff as i32));
    for (k, l) in [(0, &n.c.fdiag), (1, &n.c.fe_ax), (2, &n.c.fd_ax)] {
        for l in l {
            for (y, a) in l {
                for (z, b) in l {
                    let ab = u * (a * b) as f64;
                    let (d1, d2) = (y[1] - z[1], y[2] - z[2]);
                    match k {
                        0 => put(sub(*y, [z[1], z[0], z[2]]), ab),
                        1 if y[0] + z[0] == 0 => put([1, d1, d2], ab),
                        1 => put([y[0] + z[0] - 1, d1, d2], ab),
                        _ => {
                            put([y[0] + z[0], d1, d2], ab);
                            put([y[0] + z[0] + 1, d1, d2], -ab);
                        }
                    }
                }
            }
        }
    }
    for (k, h) in &n.classes {
        if k.is_empty() {
            put([0; 3], *h);
        } else if k.len() == 2 {
            put(sub(k[0], k[1]), *h);
        }
    }
    for (y, p) in &n.c.pkeys {
        *ph.entry(*y).or_default() += p.to_string().parse::<f64>().unwrap() / 2f64.powi(n.c.flin as i32);
    }
    for (y, x) in &ph {
        assert!((x - v.phat.get(y).cloned().unwrap_or(0.0)).abs() < 1e-10, "{y:?}");
    }
    v
}

fn cross() -> Vec<Site> {
    [[0, 0, 0]].into_iter().chain(NB).collect()
}

#[test]
fn eighteen_sites_every_line() {
    for seed in [3, 77] {
        let t = synth(seed, &cross(), true);
        let v = compare(&t, &[0, 1, 5, 77, 1234, 99999, 262143, 131072 + 4567]);
        assert!(v.accept, "{:?}", v.failed);
    }
}

#[test]
fn twenty_two_sites_every_line() {
    let mut i = cross();
    i.push([2, 0, 0]);
    let v = compare(&synth(5, &i, true), &[0, 3, 1 << 21, 1234567, 4000001]);
    assert!(v.accept, "{:?}", v.failed);
}

/// J0 and S_i against a direct integration over the Brillouin zone (float, midpoint, extrapolated)
#[test]
fn momentum_integrals() {
    let t = synth(3, &cross(), true);
    let v = verify(&t, &Opt { probe: vec![], quiet: true });
    let c = parse(&t).unwrap();
    let par = Par::new(&c.p, &c.q, &c.def);
    let hs: Vec<_> = h_polys(&par);
    let polys: Vec<Vec<([usize; 3], f64)>> =
        hs.iter().map(|h| s_poly(h).iter().map(|(e, c)| (*e, Iv::rat(c).f64())).collect()).collect();
    let run = |n: usize| -> Vec<f64> {
        use rayon::prelude::*;
        let h = std::f64::consts::PI / n as f64;
        (0..n)
            .into_par_iter()
            .map(|a| {
                let mut o = vec![0.0; 9];
                for b in 0..n {
                    for d in 0..n {
                        let k = [a, b, d].map(|i| (i as f64 + 0.5) * h);
                        let co: Vec<Vec<f64>> = k.iter().map(|x| (0..12).map(|m| (m as f64 * x).cos()).collect()).collect();
                        let mut p = 0.0;
                        for (y, c) in &v.phat {
                            for z in orbit(*y) {
                                p += c * (0..3).map(|i| co[i][z[i].unsigned_abs() as usize]).product::<f64>();
                            }
                        }
                        let x = k.map(|t| 1.0 - t.cos());
                        let e: f64 = x.iter().sum();
                        o[8] += p / (2.0 * e);
                        for i in 0..8 {
                            let s: f64 = polys[i].iter().map(|(m, c)| c * (0..3).map(|j| x[j].powi(m[j] as i32)).product::<f64>()).sum();
                            o[i] += p * s / (e * e);
                        }
                    }
                }
                o
            })
            .reduce(|| vec![0.0; 9], |a, b| a.iter().zip(&b).map(|(x, y)| x + y).collect())
            .iter()
            .map(|x| x / (n * n * n) as f64)
            .collect()
    };
    // leading error 1/n from the 1/|k|^2 singularity
    let (a, b) = (run(24), run(48));
    let ex: Vec<f64> = a.iter().zip(&b).map(|(x, y)| 2.0 * y - x).collect();
    for i in 0..8 {
        println!("S{i}: {} direct {}", v.si[i], ex[i]);
        assert!((v.si[i] - ex[i]).abs() < 3e-3 * (0.01 + v.si[i].abs()));
    }
    let chi: f64 = c.fe_ax.iter().map(|l| l.iter().flat_map(|x| l.iter().map(move |y| (x, y)))
        .filter(|(x, y)| x.0[0] + y.0[0] == 0 && x.0 == y.0).map(|(x, y)| (x.1 * y.1) as f64).sum::<f64>()).sum::<f64>()
        / 4f64.powi(c.ff as i32);
    println!("J*: {} direct {}", v.jstar, ex[8] + chi);
    assert!((v.jstar - ex[8] - chi).abs() < 1e-3);
}

/// writes a synthetic certificate for a dry run of `controls` when SYNTH_OUT is set
#[test]
fn synthetic_file() {
    if let Ok(p) = std::env::var("SYNTH_OUT") {
        std::fs::write(p, synth(3, &cross(), true)).unwrap();
    }
}
