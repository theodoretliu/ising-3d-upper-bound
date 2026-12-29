//! Verifier for `longcert 4` to `longcert 8`. usage: genverify FILE [threads] [options: bad=v1sites|mark12|lambda|h100|n1sign|dhalf|ph|htheta|hfree0|hearly|hpairs|hempty|hmean|hdiv|rsign|rdrop|rfar|rafter|runion|rpairs|rplus|rnodelta|ecothk|ecoth2k|eplus|etheta|efirst|eall|enodelta|eafter (wrong versions, controls), nocheck12, dyad=e (longcert 7 and 8: c_k and (2a)^k rounded down to multiples of 2^-e, delta and delta_E charged; without it exact), quick (no exact m_i), sout=FILE (exact S_i and J*), nochi (drop chi_0 from J*), shellbonds, table=N, nocheck6, jadd=a/b, ghole=a,b,c / gwide=a,b,c:n / gswap=a,b,c (damage one Green value)]
use flagverify2::drow::*;
use flagverify2::gen::*;
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use std::time::Instant;
/// n decimals from the exact fraction, cut off (not rounded)
fn dec(x: &BigRational, n: usize) -> String { let t = (x.abs() * BigRational::from(num_bigint::BigInt::from(10).pow(n as u32))).to_integer().to_string(); let t = format!("{t:0>w$}", w = n + 1); format!("{}{}.{}", if x.is_negative() { "-" } else { "" }, &t[..t.len() - n], &t[t.len() - n..]) }
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let th = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(8);
    let has = |s: &str| a.iter().any(|x| x == s);
    let val = |s: &str| a.iter().find_map(|x| x.strip_prefix(s).map(String::from));
    let t0 = Instant::now();
    let rej = |m: String| -> ! { println!("VERDICT: REJECT ({m})"); std::process::exit(1) };
    let c = parse(&std::fs::read_to_string(&a[1]).unwrap()).unwrap_or_else(|e| rej(e));
    println!("r = {}/{}, K = {:.10}, claim {}/{}", c.p, c.q, 0.5 * (c.p.to_f64().unwrap() / c.q.to_f64().unwrap()).ln(), c.u, c.v);
    println!("checks 1, 3, 4, 5: ok; {}", structure(&c).unwrap_or_else(|e| rej(e)));
    let tn: i32 = val("table=").map_or(40, |x| x.parse().unwrap());
    let bad = val("bad=").unwrap_or_default();
    let hbad = { use flagverify2::hline::Bad::*; match bad.as_str() { "htheta" => Theta, "hfree0" => Free0, "hearly" => Early, "hpairs" => PairsTwice, "hempty" => EmptyTwice, "hmean" => RepeatedMean, "hdiv" => RepeatedDivisor, "rsign" => FlipSign, "rdrop" => FlipDrop, "rfar" => FlipFar, "rafter" => FlipAfter, "runion" => FlipUnion, "rpairs" => FlipPairs, "rplus" => FlipPlus, "rnodelta" => FlipNoDelta, "ecothk" => ExpCothK, "ecoth2k" => ExpCoth2K, "eplus" => ExpPlus, "etheta" => ExpTheta, "efirst" => ExpFirst, "eall" => ExpAll, "enodelta" => ExpNoDelta, "eafter" => ExpAfter, _ => No } };
    let w = Win::new(&c.inner, false);
    let hp = c.extra().then(|| flagverify2::hline::sort(&c, &w, hbad, val("dyad=").map(|x| x.parse().unwrap())));
    if let Some(h) = &hp {
        let q = |x: &num_bigint::BigInt| BigRational::new(x.clone(), h.unit()); let g = |x: &BigRational| x.to_f64().unwrap();
        let nz = |v: &mut dyn Iterator<Item = bool>| { let v: Vec<bool> = v.collect(); format!("{} that occur, {} with h != 0", v.len(), v.iter().filter(|x| **x).count()) };
        println!("checks 13, 14: ok; H lines {} (at most {} sets in one), fh {}; distinct sets E {}", c.hs.len(), c.hs.iter().map(|r| r.f.len()).max().unwrap_or(0), c.gh, h.sets);
        if let Some(k) = &h.flip { println!("check 16: ok; R lines {}, fg {}, sizes of B {:?}, sum |lambda| = {:.6e}", c.rs.len(), c.gr, c.rs.iter().map(|r| r.b.len()).collect::<std::collections::BTreeSet<_>>(), c.rs.iter().map(|r| r.l.abs()).sum::<num_bigint::BigInt>().to_f64().unwrap() / 2f64.powi(c.gr as i32));
            for (i, k) in [1, 3, 5].iter().zip(k) { println!("  c{i} = {} = {k}", dec(k, 20)); }
            if let Some((u, d, up)) = &h.dyad { println!("  way (c): rounded c1, c3, c5 = {}, {}, {}; delta = {:.15e} = {d}; charged {}", u[0], u[1], u[2], g(d), q(up)); } else { println!("  way (a): c1, c3, c5 exact"); }
            println!("  all weights h are over 2^{} times {} (the common denominator of c1, c3, c5, or 1)", h.bits, h.den);
            println!("  free classes: sum |part of the H lines| = {:.6e}, sum |part of the R lines| = {:.6e}", g(&q(&h.r_h)), g(&q(&h.r_r))); }
        if let Some(i) = &h.e { println!("check 17: ok; E lines {} (at most {} sets in one, {} distinct), fe {}, largest x1 {}, at most {} sites with x1 = 0 in one set", c.es.len(), c.es.iter().map(|r| r.f.len()).max().unwrap(), i.sets, c.ge, c.es.iter().flat_map(|r| r.f.iter().flat_map(|x| x.0.iter().map(|s| s.0))).max().unwrap(), i.k);
            println!("  2a = 2 coth 2K = {} = {}", dec(&i.two_a, 20), i.two_a);
            if let Some((d, up)) = &i.delta { println!("  way (c): e = {}, u_k = {}; delta_E = {:.15e} = {d}; charged {}", val("dyad=").unwrap(), i.u.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "), g(d), q(up)); } else { println!("  way (a): powers of 2a exact"); }
            println!("  all weights h are over 2^{} times {}", h.bits, h.den);
            println!("  free classes: sum |part of the E lines| = {:.6e}, sum |part of the H lines| = {:.6e}", g(&q(&h.r_e)), g(&q(&h.r_h))); }
        println!("  empty set: {}; h(empty) = {:.15} = {}", nz(&mut h.empty_occurs.then(|| !h.empty.is_zero()).into_iter()), g(&q(&h.empty)), q(&h.empty));
        println!("  pair classes: {}", nz(&mut h.pairs.iter().map(|x| !x.1.is_zero())));
        println!("  window classes: {}, copies in W {}", nz(&mut h.win.iter().map(|x| !x.1.is_zero())), h.win.iter().map(|x| x.2.len()).sum::<usize>());
        println!("  free classes: {}", nz(&mut h.free.iter().map(|x| !x.1.is_zero())));
        println!("  R = {:.15e} = {}; charge used in the margin {:.15e}; with absolute values before the classes are collected {:.6e} [{:.0} s]", g(&q(&h.r)), q(&h.r), g(&q(&h.charge)), g(&q(&h.early)), t0.elapsed().as_secs_f64());
        if has("classes") { for (k, x) in &h.pairs { println!("  pair {k:?}: h = {}", q(x)); } for (e, x, m) in &h.win { println!("  window {e:?}: h = {}, copies {}", q(x), m.len()); } for (e, x) in &h.free { println!("  free {e:?}: h = {}", q(x)); } }
        if has("honly") { return; }
    }
    for (o, n) in [("ghole=", None), ("gwide=", Some(0)), ("gswap=", Some(u32::MAX))] { if let Some(x) = val(o) { let (k, w) = x.split_once(':').unwrap_or((&x, "")); let k: Vec<i32> = k.split(',').map(|x| x.parse().unwrap()).collect(); flagverify2::green::CONTROL.set(([k[0], k[1], k[2]], if o == "gwide=" { Some(w.parse().unwrap()) } else { n })).unwrap(); println!("CONTROL: {o}{x}"); } }
    let mut s = spectral6(&c, tn, hp.as_ref(), th).unwrap_or_else(|e| rej(e));
    if !s.at0.is_positive() { rej("check 2: P1(0) <= 0".into()); }
    let f = |x: &BigRational| x.to_f64().unwrap();
    println!("check 2: P1(0) = {:.12} = {}", f(&s.at0), s.at0);
    println!("range of P1-hat {}, points {}, sum |P1-hat| = {:.6}; chi_0 = {:.15} = {}", s.range, s.pts.len(), f(&s.abs), f(&s.chi0), s.chi0);
    println!("J in [{:.18}, +{:.1e}]; J* - J <= {:.1e}; J* = {:.18} = {}", f(&s.jlo), f(&(&s.jhi - &s.jlo)), f(&(&s.jstar - &s.jlo)), f(&s.jstar), s.jstar);
    if has("nochi") { s.jstar = &s.jstar - &s.chi0; println!("CONTROL: chi_0 dropped"); }
    if let Some(x) = val("jadd=") { s.jstar += x.parse::<BigRational>().unwrap(); println!("CONTROL: J* + {x}"); }
    if has("nocheck6") { println!("check 6 NOT RUN"); } else {
        let t6 = Instant::now();
        let st = check6(&s, th);
        println!("check 6: P1 >= 0 on the cube: {} ({} boxes, {} dropped by symmetry, depth {}, cover {}) {} [{:.0} s since the start, {:.1} s for this check]", st.ok, st.accepted, st.dropped, st.maxdepth, st.cover, st.why, t0.elapsed().as_secs_f64(), t6.elapsed().as_secs_f64());
        if !st.ok { rej("check 6".into()); }
    }
    if c.vk.is_empty() && c.xk.is_empty() { println!("check 7: no V or X lines, nothing to check"); }
    else if has("nocheck7") { println!("check 7 NOT RUN"); }
    else {
        let st = check7(&c, th);
        println!("check 7: V keys {}, X keys {}, A >= 0 on [0,1] x [-1,1]^2: {} ({} boxes, {} dropped by symmetry, depth {}, cover {}) {} [{:.0} s]", c.vk.len(), c.xk.len(), st.ok, st.accepted, st.dropped, st.maxdepth, st.cover, st.why, t0.elapsed().as_secs_f64());
        if !st.ok { rej("check 7".into()); }
    }
    // the deficit row
    let q = |a: i64, b: i64| BigRational::new(a.into(), b.into());
    if !bad.is_empty() { println!("CONTROL: {bad}"); }
    let mut dd: Option<(Tables, Deficit)> = None;
    if let Some(def) = &c.def {
        let near: Vec<_> = std::iter::once((0, 0, 0)).chain(neighbours((0, 0, 0))).collect();
        if !near.iter().all(|x| c.inner.contains(x)) { rej("check 9: I does not contain the origin and its neighbours".into()); }
        println!("check 9: ok; phi = {}, {}, {}; alpha = {} + {} eta + {} eta^2; gamma = {} + {} eta; kappa = {}, {}, {}", def[0], def[1], def[2], def[3], def[4], def[5], def[6], def[7], def[8], def[9], def[10]);
        let r = BigRational::new(c.p.clone(), c.q.clone());
        let mut d = data5(&r, def, [&c.ctab[&(1, 1)], &c.ctab[&(1, 2)], &c.ctab[&(2, 2)]]);
        if bad == "mark12" { let o = d.c[1].clone(); for k in 0..1024 { d.c[1][k & !15 | (k & 3) << 2 | (k >> 2 & 3)] = o[k].clone(); } }
        if has("nocheck12") { println!("checks 10 to 12 NOT RUN"); } else {
            let v = d.checks().unwrap_or_else(|e| rej(format!("checks 10 to 12, in the numbering of deficit.md: {e}")));
            println!("check 10: ok, room {:.6e}; check 11: ok, least/greatest left side {:.6e} (beta = 1), {:.6e} (beta = 2); check 12: ok, least 1 - (Tw)^2/(T(uc) Tu): {:.6e}, {:.6e}, {:.6e}", v[0], v[1], v[2], v[3], v[4], v[5]);
        }
        let mut t = d.tables();
        match bad.as_str() { "v1sites" => { let p = &mut t[4][0].1; for i in 4..7 { p.swap(i, i + 3); } }, "n1sign" => for i in [1, 7] { t[i][0].2.iter_mut().for_each(|x| *x = -x.clone()); }, "dhalf" => for e in &mut t[5] { e.0 /= 2; }, "" | "mark12" | "lambda" | "h100" | "ph" | "htheta" | "hfree0" | "hearly" | "hpairs" | "hempty" | "hmean" | "hdiv" | "rsign" | "rdrop" | "rfar" | "rafter" | "runion" | "rpairs" | "rplus" | "rnodelta" | "ecothk" | "ecoth2k" | "eplus" | "etheta" | "efirst" | "eall" | "enodelta" | "eafter" => {}, _ => panic!("bad=") }
        let sp = s_polys_ph(&[def[3..6].to_vec()], &[def[6..8].to_vec()], if bad == "ph" { 2 } else { -2 }).unwrap_or_else(|e| rej(e));
        let p1: std::collections::BTreeMap<K3, BigRational> = s.pts.iter().filter(|(y, _)| y.0 >= y.1 && y.1 >= y.2 && y.2 >= 0).map(|(y, x)| ([y.0, y.1, y.2], BigRational::new(x.clone(), s.unit.clone()))).collect();
        let fm = s_forms(&sp, &p1, false, &if bad == "h100" { q(1, 2) } else { q(1, 3) });
        println!("support of R_i: |v|_1 <= {:?}; Green values used for S_i up to |y|_1 = {}, for J up to {}", sp.iter().map(|p| p.keys().map(|k| norm1(*k)).max().unwrap_or(0)).collect::<Vec<_>>(), range(&fm), s.range);
        let tab = green_table(tn as usize);
        let mut se: Vec<_> = fm.iter().map(|g| enclose(g, &tab).unwrap_or_else(|e| rej(e))).collect();
        if bad == "lambda" { for x in &mut se { *x = (&x.0 / q(4, 1), &x.1 / q(4, 1)); } }
        for (n, (a, b)) in NAMES.iter().zip(&se) { println!("  S_{n} = {:.18} (width {:.1e})", f(a), f(&(b - a))); if b - a > q(1, 1_000_000_000) { rej(format!("S_{n} too wide")); } }
        if let Some(p) = val("sout=") { std::fs::write(p, format!("J {}\n{}", s.jstar, NAMES.iter().zip(&se).map(|(n, x)| format!("S {n} {} {}\n", x.0, x.1)).collect::<String>())).unwrap(); }
        let ps = polys_of(&t, &w, 64, Copies::Origin).unwrap_or_else(|e| rej(e));
        dd = Some((t, (ps, se)));
    }
    if has("nomargin") { println!("check 8 NOT RUN"); return; }
    let o = margins6(&c, &s.jstar, th, has("shellbonds"), dd.as_ref().map(|x| &x.1), hp.as_ref()).unwrap_or_else(|e| rej(e));
    println!("check 8: words {}, orbits {}, words below the claim {}, coefficient bits {}, orbit sum identity {}", o.words, o.orbits, o.fail, o.bits, o.sum_ok);
    println!("least margin {:.15e} at word {} (bit i = 1: spin -1 at site i, shell sites lexicographic)", f(&o.min), o.arg);
    println!("  sites with spin -1: {:?}", (0..o.win.ns).filter(|i| o.arg >> i & 1 == 1).map(|i| o.win.sites[i]).collect::<Vec<_>>());
    println!("  exact: {}", o.min);
    println!("  margin(J*) = alpha - beta J*, alpha = {:.18} = {}\n  beta = {:.18} = {}", f(&o.alpha), o.alpha, f(&o.beta), o.beta);
    // the part of the deficit row, exact
    let show = |b: u32| { let Some((t, (_, se))) = &dd else { return };
        let r = BigRational::new(c.p.clone(), c.q.clone());
        let (gp, _) = w.group(); let full = (1u32 << w.ns) - 1;
        let mut im: Vec<u32> = gp.iter().flat_map(|p| { let x = (0..w.ns).map(|i| (b >> i & 1) << p[i]).sum::<u32>(); [x, full ^ x] }).collect(); im.insert(0, b);
        let mut un = im.clone(); un.sort(); un.dedup();
        let m = exact_of(t, &r, &w, &un, Copies::Origin); let at = |x: u32| &m[un.binary_search(&x).unwrap()];
        let del = |x: u32| se.iter().zip(at(x)).map(|(s, m)| (&s.0 * m).min(&s.1 * m)).fold(q(0, 1), |a, x| a + x);
        println!("  m_i at word {b}: {}", NAMES.iter().zip(at(b)).map(|(n, x)| format!("{n} {:.15}", f(x))).collect::<Vec<_>>().join(", "));
        println!("    exact: {}", NAMES.iter().zip(at(b)).map(|(n, x)| format!("{n} {x}")).collect::<Vec<_>>().join(", "));
        println!("    mean over Gamma(I): {}", (0..8).map(|i| format!("{} {:.15}", NAMES[i], im[1..].iter().map(|x| f(&at(*x)[i])).sum::<f64>() / (im.len() - 1) as f64)).collect::<Vec<_>>().join(", "));
        let ex = im[1..].iter().map(|x| del(*x)).fold(q(0, 1), |a, x| a + x) / q(im.len() as i64 - 1, 1); let low = o.deficit(b);
        assert!(low <= ex);
        let wj = o.affine(b).1.abs() * (&s.jstar - &s.jlo); let ws = im[1..].iter().map(|x| se.iter().zip(at(*x)).map(|(s, m)| (&s.1 - &s.0) * m.abs()).fold(q(0, 1), |a, x| a + x)).fold(q(0, 1), |a, x| a + x) / q(im.len() as i64 - 1, 1); let wt = &ex - &low;
        println!("    total width in the margin at word {b}: at most {:.2e} = {:.2e} (J*) + {:.2e} (S_i) + {:.2e} (rounding of the tables); the margin is a lower bound", f(&(&wj + &ws + &wt)), f(&wj), f(&ws), f(&wt));
        println!("    Delta({b}) = {:.18}, mean over Gamma(I) {:.18}, minus the lower bound in the margin {:.1e}; margin with the exact mean {:.18} = {}", f(&del(b)), f(&ex), f(&(&ex - &low)), f(&(o.direct_margin(b, &s.jstar) - &low + &ex)), o.direct_margin(b, &s.jstar) - &low + &ex);
    };
    let rq = BigRational::new(c.p.clone(), c.q.clone());
    let showh = |b: u32| if let Some(h) = &hp { let win: Vec<_> = h.win.iter().map(|x| (x.1.clone(), x.2.len(), x.2.clone())).collect(); let u = flagverify2::hline::u_h(&win, &h.unit(), &w, &rq, b); println!("  U_H({b}) = {} = {u}", dec(&u, 40)); if h.poly != win { let u = flagverify2::hline::u_h(&h.poly, &h.unit(), &w, &rq, b); println!("  U_H({b}) of the wrong version = {}", dec(&u, 40)); } };
    showh(o.arg);
    if !has("quick") { show(o.arg); }
    if let Some(x) = val("words=") { for b in x.split(',') { let b: u32 = b.parse().unwrap(); let (p, q) = o.affine(b); let m = &p - &q * &s.jstar; println!("word {b}: margin {:.15e} = {m}", f(&m)); showh(b); if !has("quick") { show(b); } } }
    if !o.sum_ok || o.fail > 0 { rej(format!("check 8: {} words below the claim", o.fail)); }
    println!("VERDICT: {} [{:.0} s, {th} threads]", if has("nocheck6") || has("nocheck7") || has("nochi") || !bad.is_empty() || has("nocheck12") || has("shellbonds") || val("jadd=").is_some() || flagverify2::green::CONTROL.get().is_some() { "margins pass (run with options, no verdict)" } else { "ACCEPT" }, t0.elapsed().as_secs_f64());
}
