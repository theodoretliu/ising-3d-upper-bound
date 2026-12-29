//! Parser and the combinatorial checks 1-4.
use crate::geom::*;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

pub struct Block {
    pub plane: Vec<Site>, // sorted
    pub b: Vec<Vec<BigInt>>, // 32 rows
}
pub struct Cert {
    pub p: BigInt,
    pub q: BigInt,
    pub s: BigInt,
    pub d: BigInt,
    pub flin: u32,
    pub fb: u32,
    pub u: BigInt,
    pub v: BigInt,
    pub cp: BigInt,
    pub pk: BTreeMap<[i32; 3], BigInt>,
    pub qk: BTreeMap<[i32; 3], BigInt>,
    pub t: Vec<(BigInt, Vec<Site>, Vec<Site>)>,
    pub half: Vec<Site>,
    pub y: Vec<Block>,
    pub qdeg: i32,
    pub long: Option<Long>,
}
/// the additional lines of `longcert 1`
pub struct Long {
    pub vdeg: i32,
    pub v: BTreeMap<[i32; 3], BigInt>,
    pub ff: u32,
    pub f: Vec<(Kind, Vec<(Site, BigInt)>)>,
    /// `longcert 2` only: the seven shell sites with x1 > x2, and the diagonal blocks (128 rows each)
    pub halfd: Option<Vec<Site>>,
    pub z: Vec<Block>,
    /// `longcert 3` only: chi, one value per point of Z^2 with sorted absolute values (a,b)
    pub x: Option<BTreeMap<[i32; 2], BigInt>>,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind { Site, Bond, Step, Diag }

type R<T> = Result<T, String>;

pub fn int(s: &str) -> R<BigInt> {
    let d = s.strip_prefix('-').unwrap_or(s);
    if d.is_empty() || !d.bytes().all(|c| c.is_ascii_digit()) {
        return Err(format!("bad integer {s:?}"));
    }
    s.parse().map_err(|_| format!("bad integer {s:?}"))
}
fn small(s: &str) -> R<i32> {
    int(s)?;
    s.parse().map_err(|_| format!("integer out of range {s:?}"))
}
fn triple(s: &str) -> R<[i32; 3]> {
    let f: Vec<&str> = s.split(',').collect();
    if f.len() != 3 {
        return Err(format!("bad triple {s:?}"));
    }
    Ok([small(f[0])?, small(f[1])?, small(f[2])?])
}
fn site_set(s: &str) -> R<Vec<Site>> {
    if s == "-" {
        return Ok(vec![]);
    }
    let mut v = vec![];
    for w in s.split('/') {
        let t = triple(w)?;
        v.push((t[0], t[1], t[2]));
    }
    v.sort();
    if v.windows(2).any(|w| w[0] == w[1]) {
        return Err(format!("repeated site in {s:?}"));
    }
    Ok(v)
}
fn put<T>(slot: &mut Option<T>, name: &str, v: T) -> R<()> {
    if slot.is_some() {
        return Err(format!("`{name}` occurs twice"));
    }
    *slot = Some(v);
    Ok(())
}

pub fn parse(text: &str) -> R<Cert> {
    let lines: Vec<&str> = text
        .lines()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();
    let is_long = match lines.first() {
        Some(&"flagcert 1") => false,
        Some(&"longcert 1") | Some(&"longcert 2") | Some(&"longcert 3") => true,
        _ => return Err("first line is neither `flagcert 1` nor `longcert 1`".into()),
    };
    let v3 = lines[0] == "longcert 3";
    let v2 = v3 || lines[0] == "longcert 2";
    let mut xk = BTreeMap::new();
    let mut halfd = None;
    let mut z: Vec<Block> = vec![];
    let (mut qdeg, mut vdeg, mut ff) = (None, None, None);
    let mut vk = BTreeMap::new();
    let mut fl_lines = vec![];
    let (mut r, mut sb, mut fl, mut fb, mut cl, mut cp, mut half) =
        (None, None, None, None, None, None, None);
    let mut pk = BTreeMap::new();
    let mut qk = BTreeMap::new();
    let mut t = vec![];
    let mut y: Vec<Block> = vec![];
    let mut i = 1;
    while i < lines.len() {
        let f: Vec<&str> = lines[i].split_whitespace().collect();
        i += 1;
        let need = |n: usize| {
            if f.len() == n + 1 { Ok(()) } else { Err(format!("wrong number of fields: {}", f.join(" "))) }
        };
        match f[0] {
            "r" => { need(2)?; put(&mut r, "r", (int(f[1])?, int(f[2])?))? }
            "sbar" => { need(2)?; put(&mut sb, "sbar", (int(f[1])?, int(f[2])?))? }
            "claim" => { need(2)?; put(&mut cl, "claim", (int(f[1])?, int(f[2])?))? }
            "flin" => { need(1)?; put(&mut fl, "flin", small(f[1])?)? }
            "fb" => { need(1)?; put(&mut fb, "fb", small(f[1])?)? }
            "cp" => { need(1)?; put(&mut cp, "cp", int(f[1])?)? }
            "half" => {
                need(5)?;
                let mut v = vec![];
                for w in &f[1..] {
                    let t = triple(w)?;
                    v.push((t[0], t[1], t[2]));
                }
                put(&mut half, "half", v)?
            }
            "P" | "Q" => {
                need(2)?;
                let k = triple(f[1])?;
                let m = if f[0] == "P" { &mut pk } else { &mut qk };
                if m.insert(k, int(f[2])?).is_some() {
                    return Err(format!("check 1: key {} {k:?} occurs twice", f[0]));
                }
            }
            "qdeg" if is_long => { need(1)?; put(&mut qdeg, "qdeg", small(f[1])?)? }
            "vdeg" if is_long => { need(1)?; put(&mut vdeg, "vdeg", small(f[1])?)? }
            "ff" if is_long => { need(1)?; put(&mut ff, "ff", small(f[1])?)? }
            "V" if is_long => {
                need(2)?;
                let k = triple(f[1])?;
                if vk.insert(k, int(f[2])?).is_some() { return Err(format!("check 1: key V {k:?} occurs twice")); }
            }
            "F" if is_long => {
                if f.len() < 3 { return Err("empty F line".into()); }
                let kind = match f[1] { "diag" if v2 => Kind::Diag, k if v3 => return Err(format!("F kind {k:?} is not allowed")), "site" => Kind::Site, "bond" => Kind::Bond, "step" => Kind::Step, k => return Err(format!("unknown kind {k:?}")) };
                let mut v: Vec<(Site, BigInt)> = vec![];
                for w in &f[2..] {
                    let (s, c) = w.split_once(':').ok_or("bad F entry")?;
                    let t = triple(s)?;
                    let s = (t[0], t[1], t[2]);
                    if kind == Kind::Diag {
                        if s.0 < s.1 { return Err(format!("check 7: F diag site {s:?} has y1 < y2")); }
                    } else if s.0 > 0 { return Err(format!("check 3: F site {s:?} has y1 > 0")); }
                    if v.iter().any(|x| x.0 == s) { return Err(format!("check 3: F site {s:?} repeated")); }
                    v.push((s, int(c)?));
                }
                fl_lines.push((kind, v));
            }
            "X" if v3 => {
                need(2)?;
                let k: Vec<&str> = f[1].split(',').collect();
                if k.len() != 2 { return Err(format!("bad X key {:?}", f[1])); }
                let k = [small(k[0])?, small(k[1])?];
                if xk.insert(k, int(f[2])?).is_some() { return Err(format!("check 1: key X {k:?} occurs twice")); }
            }
            "halfd" if v2 => {
                need(7)?;
                let mut v = vec![];
                for w in &f[1..] { let t = triple(w)?; v.push((t[0], t[1], t[2])); }
                put(&mut halfd, "halfd", v)?
            }
            "Z" if v2 => {
                need(2)?;
                let plane = site_set(f[1])?;
                if z.iter().any(|b| b.plane == plane) { return Err(format!("check 7: diagonal plane word {} occurs twice", f[1])); }
                let k = small(f[2])?;
                if k < 1 { return Err("a Z block needs k >= 1".into()); }
                let mut b = vec![];
                for _ in 0..128 {
                    let l = lines.get(i).ok_or("file ends inside a Z block")?;
                    i += 1;
                    let row = l.split_whitespace().map(int).collect::<R<Vec<BigInt>>>()?;
                    if row.len() != k as usize { return Err(format!("check 7: row of length {} in Z block {} with k = {k}", row.len(), f[1])); }
                    b.push(row);
                }
                z.push(Block { plane, b });
            }
            "T" => { need(3)?; t.push((int(f[1])?, site_set(f[2])?, site_set(f[3])?)) }
            "Y" => {
                need(2)?;
                let plane = site_set(f[1])?;
                if y.iter().any(|b| b.plane == plane) {
                    return Err(format!("plane word {} occurs twice", f[1]));
                }
                let k = small(f[2])?;
                if is_long && k < 1 { return Err("a Y block needs k >= 1".into()); }
                let mut b = vec![];
                for _ in 0..32 {
                    let l = lines.get(i).ok_or("file ends inside a Y block")?;
                    i += 1;
                    let row: R<Vec<BigInt>> = l.split_whitespace().map(int).collect();
                    let row = row?;
                    if row.len() as i64 != k as i64 {
                        return Err(format!("check 4: row of length {} in block {} with k = {k}", row.len(), f[1]));
                    }
                    b.push(row);
                }
                y.push(Block { plane, b });
            }
            other => return Err(format!("unknown keyword {other:?}")),
        }
    }
    let miss = |n: &str| format!("`{n}` is missing");
    let (p, q) = r.ok_or(miss("r"))?;
    let (s, d) = sb.ok_or(miss("sbar"))?;
    let (u, v) = cl.ok_or(miss("claim"))?;
    let (flin, fb) = (fl.ok_or(miss("flin"))?, fb.ok_or(miss("fb"))?);
    if !(0..=200).contains(&flin) || !(0..=100).contains(&fb) {
        return Err("flin or fb outside the supported range".into());
    }
    let long = if is_long {
        let (d, g) = (vdeg.ok_or(miss("vdeg"))?, ff.ok_or(miss("ff"))?);
        // upper ends: see numerics/genverify2.md (integer widths)
        if !(0..=24).contains(&d) || !(0..=60).contains(&g) { return Err("vdeg or ff outside the supported range".into()); }
        if !v3 && fl_lines.is_empty() && g != 0 { return Err("ff is not 0 without F lines".into()); }
        Some(Long { vdeg: d, v: vk, ff: g as u32, f: fl_lines, halfd: if v2 { Some(halfd.ok_or(miss("halfd"))?) } else { None }, z, x: v3.then_some(xk) })
    } else { None };
    let qdeg = if is_long { qdeg.ok_or(miss("qdeg"))? } else { 14 };
    if !(4..=if v3 { 24 } else { 14 }).contains(&qdeg) { return Err("qdeg outside the supported range".into()); }
    Ok(Cert {
        qdeg, long, p, q, s, d, u, v,
        flin: flin as u32,
        fb: fb as u32,
        cp: cp.ok_or(miss("cp"))?,
        half: half.ok_or(miss("half"))?,
        pk, qk, t, y,
    })
}

/// value at k = 0: sum of c_w |w|
pub fn at_zero(m: &BTreeMap<[i32; 3], BigInt>) -> BigInt {
    m.iter().map(|(k, c)| c * BigInt::from(orbit(*k).len())).sum()
}

impl Cert {
    /// chi_0 times 2^flin, and the numerator of J = c' S + q'(0) + chi_0 over 2^flin d
    pub fn chi0(&self) -> BigInt { self.long.as_ref().and_then(|l| l.x.as_ref()).and_then(|x| x.get(&[0, 0]).cloned()).unwrap_or_default() }
    pub fn j_num(&self) -> BigInt { &self.cp * &self.s + (&self.qk[&[0, 0, 0]] + self.chi0()) * &self.d }
    pub fn checks_1_to_4(&self, w: &Window) -> R<()> {
        let e = |s: &str| Err(s.to_string());
        if !self.q.is_positive() || self.p <= self.q { return e("check 1: not p > q > 0"); }
        // d > 0 is not in the list of the report; without it the sign of S-bar would hide in d
        if !self.d.is_positive() || !self.s.is_positive() { return e("check 1: not S-bar > 0 with d > 0"); }
        if self.pk.keys().copied().collect::<Vec<_>>() != keys(4).into_iter().collect::<Vec<_>>() {
            return e("check 1: the keys of P are not the 11 expected ones");
        }
        if self.qk.keys().copied().collect::<Vec<_>>() != keys(self.qdeg).into_iter().collect::<Vec<_>>() {
            return e("check 1: the keys of Q are not the expected ones");
        }
        if self.cp.is_negative() { return e("check 2: c' < 0"); }
        // dropped in `longcert 2`, where an error E/L^3 takes its place
        let v2 = self.long.as_ref().is_some_and(|l| l.halfd.is_some());
        if !v2 && at_zero(&self.qk).is_negative() { return e("check 2: Q'(0) < 0"); }
        if let Some(l) = &self.long {
            for k in l.v.keys() {
                if k[0] < 0 || k[2] < 0 || k[1] < k[2] || k[0] + k[1] + k[2] > l.vdeg {
                    return Err(format!("check 1: V key {k:?} is not allowed"));
                }
            }
        }
        if let Some(l) = &self.long { for k in l.x.iter().flat_map(|x| x.keys()) {
            if k[1] < 0 || k[0] < k[1] || k[0] + k[1] > l.vdeg { return Err(format!("check 1: X key {k:?} is not allowed")); }
        } }
        if self.long.is_none() && !at_zero(&self.pk).is_positive() { return e("check 2: P(0) <= 0"); }
        for (n, (_, a, b)) in self.t.iter().enumerate() {
            let bad = |s: &str| Err(format!("check 3: T row {}: {s}", n + 1));
            if a.is_empty() || a.len() % 2 == 1 || a.len() != b.len() { return bad("sizes"); }
            if a.iter().chain(b).any(|&x| w.idx(x).is_none()) { return bad("a site outside the window"); }
            // both lists are sorted and translations preserve the order
            let v = sub(b[0], a[0]);
            if a.iter().zip(b).any(|(&x, &y)| sub(y, x) != v) { return bad("B is not a translate of A"); }
        }
        let mut h = self.half.clone();
        h.sort();
        let left: Vec<Site> = w.sites[..NS].iter().copied().filter(|x| x.0 < 0).collect();
        if h != left { return e("check 4: half is not the set of shell sites with x1 < 0"); }
        if let Some(hd) = self.long.as_ref().and_then(|l| l.halfd.as_ref()) {
            let mut h = hd.clone();
            h.sort();
            if h != w.sites[..NS].iter().copied().filter(|x| x.0 > x.1).collect::<Vec<Site>>() {
                return e("check 7: halfd is not the set of shell sites with x1 > x2");
            }
            for b in &self.long.as_ref().unwrap().z {
                if b.plane.iter().any(|&x| x.0 != x.1 || l1(x) != 2) {
                    return Err(format!("check 7: plane word {:?} has a site off the plane x1 = x2 or off the shell", b.plane));
                }
            }
        }
        for b in &self.y {
            if b.plane.iter().any(|&x| x.0 != 0 || l1(x) != 2) {
                return Err(format!("check 4: plane word {:?} has a site off the plane or off the shell", b.plane));
            }
        }
        if !self.v.is_positive() || !self.u.is_positive() { return e("check 6: not m > 0 with v > 0"); }
        Ok(())
    }
    /// Not in the list of the report: the only bound on S_L that exists in Lean is 252751/10^6.
    pub fn sbar_usable(&self) -> bool {
        &self.s * BigInt::from(1_000_000) >= &self.d * BigInt::from(252_751)
    }
}

pub fn pow(b: &BigInt, e: u32) -> BigInt {
    let mut r = BigInt::one();
    for _ in 0..e { r *= b; }
    debug_assert!(!r.is_zero());
    r
}
