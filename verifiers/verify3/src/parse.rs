//! The file format of section 11.1. Every deviation is an error.
use crate::geom::{Plane, Site};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};

pub struct Ctab {
    pub n: usize,
    pub beta: usize,
    pub h: usize,
    pub row: Vec<BigInt>,
}
pub struct Block {
    pub plane: Plane,
    pub inner: Vec<Site>,
    pub side: Vec<Site>,
    /// C -> (k, matrix by rows)
    pub mats: Vec<(Vec<Site>, usize, Vec<Vec<i64>>)>,
}
pub type Term = (Vec<Site>, i64);

#[derive(Default)]
pub struct Cert {
    pub p: BigInt,
    pub q: BigInt,
    pub flin: usize,
    pub fb: usize,
    pub ff: usize,
    pub claim: Option<BigRational>,
    pub inner: Vec<Site>,
    pub pkeys: BTreeMap<Site, BigInt>,
    pub fdiag: Vec<Vec<(Site, i64)>>,
    pub fe_ax: Vec<Vec<(Site, i64)>>,
    pub fd_ax: Vec<Vec<(Site, i64)>>,
    pub tl: Vec<(BigInt, Vec<Site>, Vec<Site>)>,
    pub def: Vec<BigRational>,
    pub ctabs: Vec<Ctab>,
    pub blocks: Vec<Block>,
    pub fh: Option<usize>,
    pub hl: Vec<(Plane, Vec<Term>)>,
    pub fg: Option<usize>,
    pub rl: Vec<(Site, Vec<Site>, i64)>,
    pub fe: Option<usize>,
    pub el: Vec<Vec<Term>>,
}

type R<T> = Result<T, String>;

fn int(s: &str) -> R<BigInt> {
    let d = s.strip_prefix('-').unwrap_or(s);
    if d.is_empty() || !d.bytes().all(|c| c.is_ascii_digit()) {
        return Err(format!("not a decimal integer: {s:.40}"));
    }
    s.parse().map_err(|_| format!("not a decimal integer: {s:.40}"))
}
fn i64_(s: &str) -> R<i64> {
    i64::try_from(int(s)?).map_err(|_| format!("integer beyond 64 bits (not supported): {s:.40}"))
}
fn expo(s: &str) -> R<usize> {
    let v = i64_(s)?;
    if !(0..=400).contains(&v) {
        return Err(format!("exponent out of range 0..400: {v}"));
    }
    Ok(v as usize)
}
fn rational(s: &str) -> R<BigRational> {
    match s.split_once('/') {
        None => Ok(BigRational::from_integer(int(s)?)),
        Some((a, b)) => {
            let d = int(b)?;
            if d <= BigInt::zero() {
                return Err("denominator not positive".into());
            }
            Ok(BigRational::new(int(a)?, d))
        }
    }
}
pub fn site(s: &str) -> R<Site> {
    let v: Vec<&str> = s.split(',').collect();
    if v.len() != 3 {
        return Err(format!("not a site: {s:.40}"));
    }
    let mut x = [0; 3];
    for i in 0..3 {
        let c = i64_(v[i])?;
        // representation limit of this program, far above every use; larger values are rejected
        if c.abs() > 1000 {
            return Err(format!("coordinate beyond 1000: {s:.40}"));
        }
        x[i] = c as i32;
    }
    Ok(x)
}
/// a list of distinct sites, order kept
fn sites(s: &str) -> R<Vec<Site>> {
    if s == "-" {
        return Ok(vec![]);
    }
    let v = s.split('/').map(site).collect::<R<Vec<_>>>()?;
    if v.iter().collect::<BTreeSet<_>>().len() != v.len() {
        return Err(format!("site repeated in a set: {s:.60}"));
    }
    Ok(v)
}
fn terms(t: &[&str]) -> R<Vec<Term>> {
    t.iter()
        .map(|x| {
            let (a, c) = x.split_once(':').ok_or(format!("no ':' in {x:.40}"))?;
            let mut a = sites(a)?;
            a.sort();
            Ok((a, i64_(c)?))
        })
        .collect()
}
fn sterms(t: &[&str]) -> R<Vec<(Site, i64)>> {
    t.iter()
        .map(|x| {
            let (a, c) = x.split_once(':').ok_or(format!("no ':' in {x:.40}"))?;
            Ok((site(a)?, i64_(c)?))
        })
        .collect()
}
fn need(t: &[&str], n: usize) -> R<()> {
    if t.len() != n { Err(format!("line `{}`: {} fields instead of {}", t[0], t.len() - 1, n - 1)) } else { Ok(()) }
}

pub fn parse(text: &str) -> R<Cert> {
    let mut c = Cert::default();
    let mut once: BTreeSet<&str> = BTreeSet::new();
    let mut lines = text
        .lines()
        .enumerate()
        .map(|(n, l)| (n + 1, l.trim()))
        .filter(|(_, l)| !l.is_empty() && !l.starts_with('#'));
    match lines.next() {
        Some((_, l)) if l.split_whitespace().collect::<Vec<_>>() == ["longcert", "8"] => {}
        _ => return Err("first line is not `longcert 8`".into()),
    }
    while let Some((no, l)) = lines.next() {
        let t: Vec<&str> = l.split_whitespace().collect();
        let e = |m: String| format!("line {no}: {m}");
        for k in ["r", "flin", "fb", "ff", "vdeg", "claim", "inner", "def", "fh", "fg", "fe"] {
            if t[0] == k && !once.insert(k) {
                return Err(e(format!("`{k}` occurs twice")));
            }
        }
        let mut go = || -> R<()> {
            match t[0] {
                "r" => {
                    need(&t, 3)?;
                    c.p = int(t[1])?;
                    c.q = int(t[2])?;
                }
                "flin" | "fb" | "ff" | "fh" | "fg" | "fe" => {
                    need(&t, 2)?;
                    let v = expo(t[1])?;
                    match t[0] {
                        "flin" => c.flin = v,
                        "fb" => c.fb = v,
                        "ff" => c.ff = v,
                        "fh" => c.fh = Some(v),
                        "fg" => c.fg = Some(v),
                        _ => c.fe = Some(v),
                    }
                }
                "vdeg" => {
                    need(&t, 2)?;
                    if t[1] != "0" {
                        return Err("vdeg is not 0".into());
                    }
                }
                "claim" => {
                    need(&t, 3)?;
                    let (u, v) = (int(t[1])?, int(t[2])?);
                    if u <= BigInt::zero() || v <= BigInt::zero() {
                        return Err("claim: u, v must be positive".into());
                    }
                    c.claim = Some(BigRational::new(u, v));
                }
                "inner" => {
                    need(&t, 2)?;
                    c.inner = sites(t[1])?;
                }
                "P" => {
                    need(&t, 3)?;
                    let k = site(t[1])?;
                    if !(k[0] >= k[1] && k[1] >= k[2] && k[2] >= 0) {
                        return Err("P key not sorted".into());
                    }
                    if c.pkeys.insert(k, int(t[2])?).is_some() {
                        return Err("P key occurs twice".into());
                    }
                }
                "F" => {
                    if t.len() < 3 {
                        return Err("F line without entries".into());
                    }
                    let v = sterms(&t[2..])?;
                    match t[1] {
                        "diag" => c.fdiag.push(v),
                        "e" => c.fe_ax.push(v),
                        "d" => c.fd_ax.push(v),
                        k => return Err(format!("unknown F kind {k:.20}")),
                    }
                }
                "T" => {
                    need(&t, 4)?;
                    c.tl.push((int(t[1])?, sites(t[2])?, sites(t[3])?));
                }
                "def" => {
                    need(&t, 12)?;
                    c.def = t[1..].iter().map(|x| rational(x)).collect::<R<_>>()?;
                }
                "ctab" => {
                    need(&t, 4)?;
                    let (n, beta, h) = (expo(t[1])?, expo(t[2])?, expo(t[3])?);
                    if ![(1, 1), (1, 2), (2, 2)].contains(&(n, beta)) {
                        return Err("ctab for an unknown (n, beta)".into());
                    }
                    if c.ctabs.iter().any(|x| (x.n, x.beta) == (n, beta)) {
                        return Err("ctab occurs twice".into());
                    }
                    let (_, l) = lines.next().ok_or("ctab: no row")?;
                    let row = l.split_whitespace().map(int).collect::<R<Vec<_>>>()?;
                    if row.len() != 1024 {
                        return Err(format!("ctab row has {} entries", row.len()));
                    }
                    c.ctabs.push(Ctab { n, beta, h, row });
                }
                "plane" => {
                    need(&t, 4)?;
                    let plane = Plane::parse(t[1]).ok_or("unknown plane")?;
                    if c.blocks.iter().any(|b| b.plane == plane) {
                        return Err("plane occurs twice".into());
                    }
                    c.blocks.push(Block { plane, inner: sites(t[2])?, side: sites(t[3])?, mats: vec![] });
                }
                "B" => {
                    need(&t, 3)?;
                    let b = c.blocks.last_mut().ok_or("B before any plane")?;
                    let mut cc = sites(t[1])?;
                    cc.sort();
                    if b.mats.iter().any(|m| m.0 == cc) {
                        return Err("B: this C occurs twice".into());
                    }
                    let k = i64_(t[2])?;
                    if !(0..=1 << 20).contains(&k) || b.side.len() > 20 {
                        return Err("B: size out of range".into());
                    }
                    let mut rows = vec![];
                    for _ in 0..1usize << b.side.len() {
                        let (_, l) = lines.next().ok_or("B: rows missing")?;
                        let r = l.split_whitespace().map(i64_).collect::<R<Vec<_>>>()?;
                        if r.len() != k as usize {
                            return Err(format!("B: row of {} entries instead of {k}", r.len()));
                        }
                        rows.push(r);
                    }
                    b.mats.push((cc, k as usize, rows));
                }
                "H" => {
                    if t.len() < 3 {
                        return Err("H line without entries".into());
                    }
                    c.hl.push((Plane::parse(t[1]).ok_or("unknown plane")?, terms(&t[2..])?));
                }
                "R" => {
                    need(&t, 4)?;
                    let mut b = sites(t[2])?;
                    b.sort();
                    c.rl.push((site(t[1])?, b, i64_(t[3])?));
                }
                "E" => {
                    if t.len() < 2 {
                        return Err("E line without entries".into());
                    }
                    c.el.push(terms(&t[1..])?);
                }
                k => return Err(format!("unknown keyword {k:.20}")),
            }
            Ok(())
        };
        go().map_err(e)?;
    }
    for k in ["r", "flin", "fb", "ff", "vdeg", "claim", "inner", "def"] {
        if !once.contains(k) {
            return Err(format!("line `{k}` is missing"));
        }
    }
    Ok(c)
}
