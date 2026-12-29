//! The 17 checks in order, and the assembly of the margin.
use crate::classes::*;
use crate::fx::*;
use crate::geom::*;
use crate::green::*;
use crate::parse::*;
use crate::tables::*;
use crate::words::*;
use crate::{cube, words};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::time::Instant;

#[derive(Default)]
pub struct Opt {
    /// words (masks on the sorted shell) whose margin is wanted
    pub probe: Vec<u64>,
    pub quiet: bool,
}

pub struct Verdict {
    pub accept: bool,
    pub failed: Vec<(u32, String)>,
    pub margin: Option<f64>,
    pub margin_dec: String,
    pub least_words: Vec<(u64, f64)>,
    pub probes: Vec<(u64, f64)>,
    pub log: String,
    // for tests
    pub phat: BTreeMap<Site, f64>,
    pub jstar: f64,
    pub si: Vec<f64>,
    pub r_free: f64,
}

struct Ctx {
    t0: Instant,
    quiet: bool,
    log: String,
    failed: Vec<(u32, String)>,
}
impl Ctx {
    fn say(&mut self, s: String) {
        let l = format!("[{:7.1}s] {s}", self.t0.elapsed().as_secs_f64());
        if !self.quiet {
            println!("{l}");
        }
        let _ = writeln!(self.log, "{l}");
    }
    fn fail(&mut self, k: u32, s: String) {
        self.say(format!("check {k}: FAILED: {s}"));
        self.failed.push((k, s));
    }
    fn pass(&mut self, k: u32, s: String) {
        if !self.failed.iter().any(|x| x.0 == k) {
            self.say(format!("check {k}: ok. {s}"));
        }
    }
}

fn distinct(a: &[Site]) -> bool {
    a.iter().collect::<BTreeSet<_>>().len() == a.len()
}
fn show(a: &[Site]) -> String {
    a.iter().map(|x| format!("{},{},{}", x[0], x[1], x[2])).collect::<Vec<_>>().join("/")
}
pub fn e8(x: &BigInt) -> String {
    format!("{:.12e}", big_f64(x, PREC))
}

pub fn verify(text: &str, opt: &Opt) -> Verdict {
    let mut cx = Ctx { t0: Instant::now(), quiet: opt.quiet, log: String::new(), failed: vec![] };
    let mut out = Verdict {
        accept: false,
        failed: vec![],
        margin: None,
        margin_dec: String::new(),
        least_words: vec![],
        probes: vec![],
        log: String::new(),
        phat: BTreeMap::new(),
        jstar: 0.0,
        si: vec![],
        r_free: 0.0,
    };
    inner(text, opt, &mut cx, &mut out);
    out.accept = cx.failed.is_empty() && out.margin.is_some();
    if out.accept {
        cx.say(format!("VERDICT: ACCEPT, least margin {}", out.margin_dec));
    } else {
        let l: Vec<String> = cx.failed.iter().map(|x| format!("{}", x.0)).collect();
        cx.say(format!("VERDICT: REJECT, failed checks: {}", l.join(" ")));
    }
    out.failed = cx.failed;
    out.log = cx.log;
    out
}

fn inner(text: &str, opt: &Opt, cx: &mut Ctx, out: &mut Verdict) {
    let c = match parse(text) {
        Ok(c) => c,
        Err(e) => {
            cx.fail(1, e);
            return;
        }
    };
    cx.say(format!(
        "file: P {} F diag/e/d {}/{}/{} T {} ctab {} planes {} (matrices {}) H {} R {} E {}; flin {} fb {} ff {} fh {:?} fg {:?} fe {:?}",
        c.pkeys.len(), c.fdiag.len(), c.fe_ax.len(), c.fd_ax.len(), c.tl.len(), c.ctabs.len(), c.blocks.len(),
        c.blocks.iter().map(|b| b.mats.len()).sum::<usize>(), c.hl.len(), c.rl.len(), c.el.len(),
        c.flin, c.fb, c.ff, c.fh, c.fg, c.fe
    ));
    // ---- 1
    if !(c.q.is_positive() && c.p > c.q) {
        cx.fail(1, "p > q > 0 is false".into());
        return;
    }
    if c.inner.is_empty() || c.inner.len() > 12 {
        cx.fail(1, "inner set empty or too large for this program".into());
        return;
    }
    let w = Window::new(&c.inner);
    if w.shell.len() > 26 {
        cx.fail(1, "window too large for this program".into());
        return;
    }
    // unordered pairs of W by difference orbit
    let mut pairs: BTreeMap<Site, Vec<u64>> = BTreeMap::new();
    for i in 0..w.sites.len() {
        for j in 0..i {
            pairs.entry(orbit_key(sub(w.sites[i], w.sites[j]))).or_default().push(1 << i | 1 << j);
        }
    }
    for k in c.pkeys.keys() {
        if *k != [0, 0, 0] && !pairs.contains_key(k) {
            cx.fail(1, format!("P key {k:?} is not the difference of a pair in W"));
        }
    }
    cx.pass(1, format!("r = {}/{}, claim {}", c.p, c.q, c.claim.as_ref().unwrap()));
    cx.say(format!(
        "window: |I| {} |S| {} bonds {} |Gamma(I)| with flip {}",
        w.inner.len(), w.shell.len(), w.bonds.len(), 2 * w.group.len()
    ));
    // ---- 3
    let mut tm = vec![];
    for (n, (t, a, b)) in c.tl.iter().enumerate() {
        let bad = |cx: &mut Ctx, s: &str| cx.fail(3, format!("T line {}: {s}", n + 1));
        if a.is_empty() || b.is_empty() {
            bad(cx, "empty set");
            continue;
        }
        if a.len() != b.len() || a.len() % 2 == 1 {
            bad(cx, "sizes differ or odd");
            continue;
        }
        let (Some(ma), Some(mb)) = (w.mask(a), w.mask(b)) else {
            bad(cx, "site outside W");
            continue;
        };
        let (mut ka, mut kb) = (vec![], vec![]);
        canon(a, &mut ka);
        canon(b, &mut kb);
        if ka != kb {
            bad(cx, "sets are not isometric");
            continue;
        }
        tm.push((t.clone(), ma, mb));
    }
    cx.pass(3, format!("{} T lines", c.tl.len()));
    // ---- 4
    for l in &c.fdiag {
        if !distinct(&l.iter().map(|x| x.0).collect::<Vec<_>>()) || l.iter().any(|x| x.0[0] < x.0[1]) {
            cx.fail(4, "F diag: site repeated or y1 < y2".into());
        }
    }
    for l in c.fe_ax.iter().chain(&c.fd_ax) {
        if !distinct(&l.iter().map(|x| x.0).collect::<Vec<_>>()) || l.iter().any(|x| x.0[0] < 0) {
            cx.fail(4, "F e/d: site repeated or y1 < 0".into());
        }
    }
    cx.pass(4, "F lines".into());
    // ---- 5
    for b in &c.blocks {
        let i: BTreeSet<Site> = b.inner.iter().cloned().collect();
        let mut f5 = |s: String| cx.fail(5, format!("plane {:?}: {s}", b.plane));
        if i.is_empty() || !i.iter().all(|x| w.inner.contains(x)) {
            f5("I' empty or not in I".into());
            continue;
        }
        let sh = shell(&b.inner);
        if !sh.iter().all(|x| w.index.contains_key(x)) {
            f5("S(I') not in W".into());
        }
        if !b.inner.iter().all(|&x| i.contains(&b.plane.theta(x))) {
            f5("I' not invariant".into());
        }
        if bonds(&b.inner).iter().any(|&(x, y)| b.plane.side(x).signum() * b.plane.side(y).signum() == -1) {
            f5("a bond crosses the plane".into());
        }
        let s: BTreeSet<Site> = b.side.iter().cloned().collect();
        let up: BTreeSet<Site> = sh.iter().filter(|&&x| b.plane.side(x) > 0).cloned().collect();
        let dn: BTreeSet<Site> = sh.iter().filter(|&&x| b.plane.side(x) < 0).cloned().collect();
        if s.len() != b.side.len() || (s != up && s != dn) {
            f5("site list is not one open side of S(I')".into());
        }
        if b.mats.iter().any(|m| m.0.iter().any(|x| b.plane.side(*x) != 0 || !sh.contains(x))) {
            f5("C not in the plane".into());
        }
        // needed by this program (block sums are averaged over Gamma(I) by invariance)
        if !w.group.iter().all(|(g, t)| i.iter().all(|&x| i.contains(&add(g.ap(x), *t)))) {
            f5("Gamma(I) does not map I' to itself (not supported here)".into());
        }
    }
    cx.pass(5, format!("{} planes", c.blocks.len()));
    // ---- 9
    if !w.inner.contains(&[0, 0, 0]) || !NB.iter().all(|x| w.inner.contains(x)) {
        cx.fail(9, "I does not contain the origin and its neighbours".into());
    }
    if c.ctabs.len() != 3 {
        cx.fail(9, format!("{} ctab rows", c.ctabs.len()));
    }
    cx.pass(9, "I and three ctab rows".into());
    // ---- 13, 14
    if c.fh.is_some() == c.hl.is_empty() {
        cx.fail(13, "`fh` and `H` lines do not go together".into());
    }
    for (n, (pl, l)) in c.hl.iter().enumerate() {
        let sets: BTreeSet<&Vec<Site>> = l.iter().map(|x| &x.0).collect();
        if l.is_empty() || sets.len() != l.len() || l.iter().any(|x| x.0.is_empty()) {
            cx.fail(13, format!("H line {}: empty or repeated set", n + 1));
        }
        // the closed half space: the orientation of a diagonal plane is not named in 11.1, one side for the line
        let sg = |s: i32| l.iter().all(|x| x.0.iter().all(|&y| s * pl.side(y) >= 0));
        if !sg(1) {
            cx.fail(14, format!("H line {}: a site on the negative side", n + 1));
        }
        if l.iter().any(|x| (x.0.len() + l[0].0.len()) % 2 == 1) {
            cx.fail(14, format!("H line {}: parities differ", n + 1));
        }
    }
    cx.pass(13, format!("{} H lines", c.hl.len()));
    cx.pass(14, "half spaces and parities of H lines".into());
    // ---- 16, 17
    if c.fg.is_some() == c.rl.is_empty() {
        cx.fail(16, "`fg` and `R` lines do not go together".into());
    }
    for (n, (x, b, l)) in c.rl.iter().enumerate() {
        if *l == 0 || b.contains(x) || b.len() % 2 == 0 || !distinct(b) {
            cx.fail(16, format!("R line {}: l = 0, x in B, or |B| even", n + 1));
        }
    }
    cx.pass(16, format!("{} R lines", c.rl.len()));
    if c.fe.is_some() == c.el.is_empty() {
        cx.fail(17, "`fe` and `E` lines do not go together".into());
    }
    for (n, l) in c.el.iter().enumerate() {
        let sets: BTreeSet<&Vec<Site>> = l.iter().map(|x| &x.0).collect();
        if l.is_empty() || sets.len() != l.len() || l.iter().any(|x| x.0.is_empty()) {
            cx.fail(17, format!("E line {}: empty or repeated set", n + 1));
        } else if l.iter().any(|x| x.0.iter().any(|y| y[0] < 0)) {
            cx.fail(17, format!("E line {}: x1 < 0", n + 1));
        } else if l.iter().any(|x| (x.0.len() + l[0].0.len()) % 2 == 1) {
            cx.fail(17, format!("E line {}: parities differ", n + 1));
        }
    }
    cx.pass(17, format!("{} E lines", c.el.len()));
    if !cx.failed.is_empty() {
        cx.say("structure is wrong: the numerical checks are not run".into());
        return;
    }

    // ---- 10, 11, 12
    let par = Par::new(&c.p, &c.q, &c.def);
    let (s10, ok) = check10(&par);
    if !ok {
        cx.fail(10, format!("slack {}", e8(&Iv::rat(&s10).lo)));
    }
    cx.pass(10, format!("slack {}", e8(&Iv::rat(&s10).lo)));
    for beta in 1..=2 {
        let (l, n, bad) = check11(&par, beta);
        let m = format!("beta {beta}: {n} inequalities, least left side {}", e8(&Iv::rat(&l).lo));
        if bad > 0 { cx.fail(11, format!("{m}, {bad} violated")) } else { cx.pass(11, m) }
    }
    let ct: [Vec<Q>; 3] = [(1, 1), (1, 2), (2, 2)].map(|k| {
        let t = c.ctabs.iter().find(|t| (t.n, t.beta) == k).unwrap();
        t.row.iter().map(|x| Q::new(x.clone(), BigInt::one() << t.h)).collect()
    });
    for (i, (n, beta)) in [(1, 1), (1, 2), (2, 2)].into_iter().enumerate() {
        let (l, k, bad) = check12(&par, n, beta, &ct[i]);
        let m = format!("(n, beta) = ({n}, {beta}): {k} inequalities, least relative slack {}", e8(&Iv::rat(&l).lo));
        if bad > 0 { cx.fail(12, format!("{m}, {bad} violated")) } else { cx.pass(12, m) }
    }

    // ---- section 8
    let (gh, gr, ge) = (c.fh.unwrap_or(0), c.fg.unwrap_or(0), c.fe.unwrap_or(0));
    let g = (2 * gh).max(gr).max(2 * ge);
    if g > 110 {
        cx.fail(1, "exponents too large for this program".into());
        return;
    }
    let (cl, num) = expand(&c.hl, &c.rl, &c.el, [2 * gh, gr, 2 * ge], g);
    let ncl: usize = cl.shards.iter().map(|s| s.lock().unwrap().map.len()).sum();
    cx.say(format!("expansion: sets from H {} R {} E {}; classes touched {ncl}", num[0], num[1], num[2]));
    let r = BigRational::new(c.p.clone(), c.q.clone());
    let t = |j: usize| {
        let rj = num_traits::pow(r.clone(), j);
        (&rj - qi(1)) / (rj + qi(1))
    };
    let (t2, t4, t6) = (t(2), t(4), t(6));
    let two_a = &par.a * qi(2);
    let mut basis = vec![
        Iv::int(1),
        Iv::rat(&((&t6 + &t4 * qi(4) + &t2 * qi(5)) / qi(32))),
        Iv::rat(&((&t6 - &t2 * qi(3)) / qi(32))),
        Iv::rat(&((&t6 - &t4 * qi(4) + &t2 * qi(5)) / qi(32))),
    ];
    let mut x = two_a.clone();
    while basis.len() < cl.stride {
        basis.push(Iv::rat(&x));
        x *= &two_a;
    }
    let gs = signed_perms();
    let ext: Site = std::array::from_fn(|i| {
        w.sites.iter().map(|x| x[i]).max().unwrap() - w.sites.iter().map(|x| x[i]).min().unwrap()
    });
    #[derive(Default)]
    struct Part {
        two: Vec<(Site, Iv)>,
        win: Vec<(Iv, Vec<u64>)>,
        free: BigInt,
        nfree: u64,
        nzero: u64,
        odd: bool,
    }
    let parts: Vec<Part> = cl
        .shards
        .par_iter()
        .map(|s| {
            let s = s.lock().unwrap();
            let mut p = Part::default();
            let mut masks = vec![];
            for (k, &i) in &s.map {
                let wv = &s.w[i as usize * cl.stride..(i as usize + 1) * cl.stride];
                if wv.iter().all(|x| *x == 0) {
                    p.nzero += 1;
                    continue;
                }
                let mut h = Iv::zero();
                for (x, b) in wv.iter().zip(&basis) {
                    if *x != 0 {
                        h.add_assign(&b.mul_big(&BigInt::from(*x)));
                    }
                }
                let h = Iv { lo: shr_floor(&h.lo, g), hi: shr_ceil(&h.hi, g) };
                match k.len() {
                    0 => p.two.push(([0, 0, 0], h)),
                    2 => {
                        let v = unpack(k);
                        p.two.push((orbit_key(sub(v[0], v[1])), h));
                    }
                    n if n % 2 == 1 => p.odd = true,
                    _ => {
                        copies(&unpack(k), &w, &gs, ext, &mut masks);
                        if masks.is_empty() {
                            p.free += h.mag();
                            p.nfree += 1;
                        } else {
                            p.win.push((h, masks.clone()));
                        }
                    }
                }
            }
            p
        })
        .collect();
    drop(cl);
    assert!(!parts.iter().any(|p| p.odd), "odd set in the expansion");
    let mut wh: BTreeMap<Site, Iv> = BTreeMap::new();
    let mut free = BigInt::zero();
    let (mut nfree, mut nwin, mut nsets, mut nzero) = (0, 0, 0, 0);
    for p in &parts {
        for (y, h) in &p.two {
            assert!(wh.insert(*y, h.div_i(orbit(*y).len() as i64)).is_none());
        }
        free += &p.free;
        nfree += p.nfree;
        nzero += p.nzero;
        nwin += p.win.len();
        nsets += p.win.iter().map(|x| x.1.len()).sum::<usize>();
    }
    out.r_free = big_f64(&free, PREC);
    cx.say(format!(
        "classes: pairs (with empty set) {} window {nwin} ({nsets} sets in W) free {nfree} cancelled exactly {nzero}",
        wh.len()
    ));
    cx.say(format!("free charge R = {} (weights exact, so delta = delta_E = 0)", e8(&free)));

    // ---- P^
    // integer sums over each orbit, unit 2^{-2 g_F}; i128 with overflow checks on
    let mut pi: HashMap<Site, i128, Bh> = HashMap::default();
    let ffq = BigRational::new(BigInt::one(), BigInt::one() << (2 * c.ff));
    let mut chi0 = BigInt::zero();
    {
        let mut put = |y: Site, v: i128| {
            *pi.entry(orbit_key(y)).or_default() += v;
        };
        for l in &c.fdiag {
            for (y, a) in l {
                for (z, b) in l {
                    put([y[0] - z[1], y[1] - z[0], y[2] - z[2]], *a as i128 * *b as i128);
                }
            }
        }
        for l in &c.fe_ax {
            for (y, a) in l {
                for (z, b) in l {
                    let n = y[0] + z[0] - 1;
                    let ab = *a as i128 * *b as i128;
                    let d = [n, y[1] - z[1], y[2] - z[2]];
                    if n >= 0 {
                        put(d, ab);
                    } else {
                        put([1, d[1], d[2]], ab);
                        if d[1] == 0 && d[2] == 0 {
                            chi0 += ab;
                        }
                    }
                }
            }
        }
        for l in &c.fd_ax {
            for (y, a) in l {
                for (z, b) in l {
                    let n = y[0] + z[0];
                    let ab = *a as i128 * *b as i128;
                    put([n, y[1] - z[1], y[2] - z[2]], ab);
                    put([n + 1, y[1] - z[1], y[2] - z[2]], -ab);
                }
            }
        }
    }
    let ph: BTreeMap<Site, BigRational> =
        pi.into_iter().map(|(y, v)| (y, &ffq * BigRational::from_integer(BigInt::from(v)))).collect();
    let chi0 = &ffq * BigRational::from_integer(chi0);
    let flq = BigRational::new(BigInt::one(), BigInt::one() << c.flin);
    let mut phat: BTreeMap<Site, Iv> = wh.clone();
    for (y, v) in &ph {
        let v = Iv::rat(&(v / qi(orbit(*y).len() as i64)));
        phat.entry(*y).or_insert_with(Iv::zero).add_assign(&v);
    }
    for (y, v) in &c.pkeys {
        let v = Iv::rat(&(&flq * BigRational::from_integer(v.clone())));
        phat.entry(*y).or_insert_with(Iv::zero).add_assign(&v);
    }
    phat.retain(|_, v| !(v.lo.is_zero() && v.hi.is_zero()));
    let range = phat.keys().map(|y| y[0]).max().unwrap_or(0);
    let mut p0 = Iv::zero();
    for (y, v) in &phat {
        p0.add_assign(&v.mul_i(orbit(*y).len() as i64));
        out.phat.insert(*y, v.f64());
    }
    cx.say(format!("P^: {} orbits, range {range}; chi0 = {}", phat.len(), e8(&Iv::rat(&chi0).lo)));
    if p0.lo.is_positive() {
        cx.pass(2, format!("P(0) = {}", dec(&p0.lo, 20)));
    } else {
        cx.fail(2, format!("P(0) = {}", dec(&p0.lo, 20)));
    }

    // ---- 15: Gamma, J*, S_i
    let hs = h_polys(&par);
    let fo: Vec<Vec<(Site, Iv)>> =
        hs.iter().map(|h| fourier(&s_poly(h)).iter().map(|(v, q)| (*v, Iv::rat(q))).collect()).collect();
    let vr = fo.iter().flat_map(|f| f.iter().map(|x| x.0.iter().map(|a| a.abs()).max().unwrap())).max().unwrap_or(0);
    let need = (range + vr).max(1) as usize;
    if need > 80 {
        cx.fail(15, format!("range {need} beyond this program"));
        return;
    }
    let gr = Green::new(need);
    let g0 = gr.gamma([0, 0, 0]).unwrap().clone();
    if !g0.overlaps(&watson()) {
        cx.fail(15, "Gamma(0) disagrees with Watson's closed form".into());
        return;
    }
    let ph_v: Vec<(Site, Iv)> = phat.iter().map(|(y, v)| (*y, v.mul_i(orbit(*y).len() as i64))).collect();
    let mut miss = false;
    let mut j0 = Iv::zero();
    for (y, v) in &ph_v {
        match gr.gamma(*y) {
            Some(x) => j0.add_assign(&v.mul(x)),
            None => miss = true,
        }
    }
    let mut si = vec![];
    for f in &fo {
        let s: Vec<Option<Iv>> = ph_v
            .par_iter()
            .map(|(y, v)| {
                let mut a = Iv::zero();
                for (z, u) in f {
                    a.add_assign(&u.mul(gr.hval(add(*y, *z))?));
                }
                Some(a.mul(v))
            })
            .collect();
        let mut a = Iv::zero();
        for x in s {
            match x {
                Some(x) => a.add_assign(&x),
                None => miss = true,
            }
        }
        si.push(a.neg());
    }
    if miss {
        cx.fail(15, "a needed value of Gamma is missing".into());
        return;
    }
    let jst = j0.add(&Iv::rat(&chi0));
    let wd = si.iter().map(|x| x.width()).max().unwrap().max(jst.width());
    cx.pass(
        15,
        format!("Gamma for |y| <= {need}, widths below 1e-{}; Gamma(0) = {}", digits(&wd), dec(&g0.lo, 40)),
    );
    cx.say(format!("J0 = {}  J* = {}", dec(&j0.lo, 25), dec(&jst.hi, 25)));
    if wd > BigInt::one() << (PREC - 34) {
        cx.fail(15, "enclosures too wide".into());
        return;
    }
    out.jstar = jst.f64();
    out.si = si.iter().map(|x| x.f64()).collect();
    let tables = all_tables(&par, &ct);
    for (t, s) in tables.iter().zip(&si) {
        cx.say(format!("S[{}] = {}", t.name, dec(&s.lo, 25)));
    }

    // ---- 6
    let o = cube::check(&phat.iter().map(|(y, v)| (*y, v.clone())).collect::<Vec<_>>());
    let m = format!(
        "{} boxes, depth {}, lower bound {:.6e} (rounding {:.1e}), least centre value {:.8e} at X = {:.6?}",
        o.boxes, o.depth, o.lower, o.err, o.seen.0, o.seen.1
    );
    if o.ok { cx.pass(6, m) } else { cx.fail(6, format!("{}; {m}", o.note)) }

    // ---- the function F on W (units 1/(lam 2^qq)), already averaged over Gamma(I)
    let ng = w.group.len() as i64;
    let mut lam = ng;
    for b in &c.blocks {
        lam = lam.lcm(&(2 * stabilizer(&b.inner).len() as i64));
    }
    let qq = (2 * c.fb).max(c.flin).max(84);
    let scale = BigInt::from(lam) << qq;
    if qq > 110 {
        cx.fail(1, "exponents too large for this program".into());
        return;
    }
    let mut err = BigInt::zero(); // in units of F
    // interval -> integer below it, the rest charged (every |sigma_A| = 1)
    let conv = |v: &Iv, err: &mut BigInt| -> i128 {
        let l = shr_floor(&(&v.lo * &scale), PREC);
        *err += shr_ceil(&(&v.hi * &scale), PREC) - &l;
        l.to_i128().expect("coefficient too large")
    };
    let mut f: HashMap<u64, i128, Bh> = HashMap::default();
    let mut constant = Iv::zero();
    for (y, v) in &c.pkeys {
        let v = Iv::rat(&(&flq * BigRational::from_integer(v.clone())));
        if *y == [0, 0, 0] {
            constant.add_assign(&v);
        } else {
            let ps = &pairs[y];
            let x = conv(&v.mul_i(orbit(*y).len() as i64).div_i(ps.len() as i64), &mut err);
            for m in ps {
                *f.entry(*m).or_default() += x;
            }
        }
    }
    // -2 (a - G_b(e1)) J*, J* the upper end point
    let j = Iv { lo: jst.hi.clone(), hi: jst.hi.clone() }.mul_i(2);
    constant = constant.sub(&j.mul(&Iv::rat(&par.a)));
    let ps = &pairs[&[1, 0, 0]];
    let before = err.clone();
    let x = conv(&j.div_i(ps.len() as i64), &mut err);
    err = &before + (&err - &before) * ps.len();
    for m in ps {
        *f.entry(*m).or_default() += x;
    }
    // the same for the P keys: one rounding per pair
    err *= 1 + pairs.values().map(|p| p.len()).max().unwrap();
    // T
    let act: Vec<Vec<usize>> =
        w.group.iter().map(|(g, t)| w.sites.iter().map(|&x| w.index[&add(g.ap(x), *t)]).collect()).collect();
    let mv = |m: u64, a: &[usize]| -> u64 {
        let mut r = 0;
        let mut m = m;
        while m != 0 {
            r |= 1 << a[m.trailing_zeros() as usize];
            m &= m - 1;
        }
        r
    };
    for (t, a, b) in &tm {
        let v = t * BigInt::from(lam / ng) << (qq - c.flin);
        let v = v.to_i128().expect("T coefficient too large");
        for g in &act {
            *f.entry(mv(*a, g)).or_default() += v;
            *f.entry(mv(*b, g)).or_default() -= v;
        }
    }
    // tables: sum_i S_i m_i(b), S_i as an interval, through the Fourier coefficients of each table
    for (t, s) in tables.iter().zip(&si) {
        let n = t.sites.len();
        let mut a: Vec<Iv> = t.val.iter().map(Iv::rat).collect();
        for b in 0..n {
            for i in 0..1usize << n {
                if i >> b & 1 == 0 {
                    let (x, y) = (a[i].clone(), a[i | 1 << b].clone());
                    a[i] = x.add(&y);
                    a[i | 1 << b] = x.sub(&y);
                }
            }
        }
        for (i, v) in a.iter().enumerate() {
            if i.count_ones() % 2 == 1 {
                continue; // the average over the flip
            }
            let v = v.mul(s).div_i(1 << n).div_i(48 * ng);
            let mut e1 = BigInt::zero();
            let x = conv(&v, &mut e1);
            err += e1 * (48 * ng);
            let set: Vec<Site> = (0..n).filter(|k| i >> k & 1 == 1).map(|k| t.sites[k]).collect();
            for g in &gs {
                let m = w.mask(&set.iter().map(|&x| g.ap(x)).collect::<Vec<_>>()).expect("table outside W");
                for a in &act {
                    *f.entry(mv(m, a)).or_default() += x;
                }
            }
        }
    }
    // window classes: - phi(A)
    for p in &parts {
        for (h, ms) in &p.win {
            let mut e1 = BigInt::zero();
            let x = conv(&h.div_i(ms.len() as i64), &mut e1);
            err += e1 * ms.len();
            for m in ms {
                // -phi <= -x; the difference is charged
                *f.entry(*m).or_default() -= x;
            }
        }
    }
    let mut c0 = constant;
    c0.lo -= &free;
    let c0 = shr_floor(&(&c0.lo * &scale), PREC) - &err;
    *f.entry(0).or_default() += c0.to_i128().expect("constant too large");
    f.retain(|_, v| *v != 0);
    let fv: Vec<(u64, i128)> = f.into_iter().collect();
    cx.say(format!(
        "function on W: {} sets, unit 1/({lam}*2^{qq}), rounding charge {:.3e}",
        fv.len(),
        err.to_f64().unwrap() / scale.to_f64().unwrap()
    ));

    // ---- blocks
    let mut bs = vec![];
    for b in &c.blocks {
        let v = Window::new(&b.inner);
        let n = v.shell.len();
        let ns = b.side.len();
        let hp: Vec<usize> = b.side.iter().map(|x| v.index[x]).collect();
        let tp: Vec<usize> = b.side.iter().map(|&x| v.index[&b.plane.theta(x)]).collect();
        let mut y = vec![0i128; 1 << n];
        let vals: Vec<Vec<(usize, i128)>> = b
            .mats
            .par_iter()
            .map(|(cc, _, rows)| {
                let m0 = cc.iter().fold(0usize, |a, x| a | 1 << v.index[x]);
                let spread = |u: usize, p: &[usize]| (0..ns).fold(0usize, |a, i| a | (u >> i & 1) << p[i]);
                let mut o = Vec::with_capacity(1 << (2 * ns));
                for u in 0..1usize << ns {
                    for u2 in 0..=u {
                        let s: i128 = rows[u].iter().zip(&rows[u2]).map(|(a, b)| *a as i128 * *b as i128).sum();
                        o.push((m0 | spread(u, &hp) | spread(u2, &tp), s));
                        if u != u2 {
                            o.push((m0 | spread(u2, &hp) | spread(u, &tp), s));
                        }
                    }
                }
                o
            })
            .collect();
        for l in vals {
            for (k, s) in l {
                assert_eq!(y[k], 0);
                y[k] = s;
            }
        }
        // sum over Gamma(I') with the flip, times lam 2^qq / (|Gamma| 2^{2 g_B})
        let ord = 2 * v.group.len() as i64;
        let mul = (lam / ord) as i128 * (1i128 << (qq - 2 * c.fb));
        let act: Vec<Vec<usize>> =
            v.group.iter().map(|(g, t)| v.shell.iter().map(|&x| v.index[&add(g.ap(x), *t)]).collect()).collect();
        let all = (1usize << n) - 1;
        let val: Vec<i128> = (0..1usize << n)
            .into_par_iter()
            .map(|k| {
                let mut s = 0i128;
                for a in &act {
                    let m = (0..n).fold(0usize, |r, i| r | (k >> i & 1) << a[i]);
                    s += y[m] + y[all ^ m];
                }
                s * mul
            })
            .collect();
        let inb: BTreeSet<(Site, Site)> = v.bonds.iter().cloned().collect();
        bs.push(BlockSum {
            val,
            pos: v.shell.iter().map(|x| w.index[x]).collect(),
            free: w.inner.iter().filter(|x| !b.inner.contains(x)).map(|x| w.index[x]).collect(),
            rest: w.bonds.iter().filter(|x| !inb.contains(x)).map(|(a, b)| (w.index[a], w.index[b])).collect(),
        });
        cx.say(format!("block {:?}: |I'| {} |S(I')| {n} side {ns} matrices {}", b.plane, b.inner.len(), b.mats.len()));
    }

    // ---- 8
    let cla = c.claim.as_ref().unwrap();
    let res = words::run(&w, &c.p, &c.q, &fv, &bs, &scale, (cla.numer(), cla.denom()), &opt.probe);
    let fr = |x: &(BigInt, BigInt, u64)| Iv::ratio(&x.0, &(&x.1 * &scale));
    let l = &res.least[0];
    let mg = fr(l);
    out.margin = Some(mg.f64());
    out.margin_dec = dec(&mg.lo, 24);
    out.least_words = res.least.iter().map(|x| (x.2, fr(x).f64())).collect();
    out.probes = res.probes;
    let minus = |b: u64| show(&(0..w.shell.len()).filter(|k| b >> k & 1 == 1).map(|k| w.shell[k]).collect::<Vec<_>>());
    cx.say(format!("least margin = {} at the word with minus spins at {{{}}}", out.margin_dec, minus(l.2)));
    let mut shown = 0;
    let mut last = mg.lo.clone();
    for x in &res.least {
        let v = fr(x);
        if v.lo != last && shown < 4 {
            cx.say(format!("  next {} at {{{}}}", dec(&v.lo, 24), minus(x.2)));
            last = v.lo;
            shown += 1;
        }
    }
    let m = format!("{} words, {} below the claim, least {}", res.words, res.bad, e8(&mg.lo));
    if res.bad == 0 && res.words == 1 << w.shell.len() { cx.pass(8, m) } else { cx.fail(8, m) }
}
