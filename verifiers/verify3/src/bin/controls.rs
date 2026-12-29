//! Negative controls: damaged copies of a certificate, made in memory from the line kinds of 11.1
//! only (nothing about the contents of the real files was known when this was written).
//! Each control names in advance the checks that must be among the failed ones (`must`) and, for
//! the structural ones, that no other check may fail (`only`). `must = []` with `accept` is a
//! positive control. controls <file> [names...]
use std::collections::BTreeSet;
use verify3::geom::*;
use verify3::parse::site;
use verify3::run::{verify, Opt};

struct Ct {
    name: &'static str,
    must: &'static [u32],
    only: bool,
    f: fn(&mut Vec<String>) -> Result<(), String>,
}
type V = Vec<String>;
type Rs = Result<(), String>;

fn first(v: &V, k: &str) -> Result<usize, String> {
    v.iter().position(|l| l.starts_with(k)).ok_or(format!("no line `{k}`"))
}
fn tok(l: &str) -> Vec<String> {
    l.split_whitespace().map(|x| x.to_string()).collect()
}
/// index of the line of a kind for which the integer in field n has the largest absolute value
fn largest(v: &V, k: &str, n: usize) -> Result<usize, String> {
    (0..v.len())
        .filter(|&i| v[i].starts_with(k))
        .max_by_key(|&i| tok(&v[i])[n].parse::<i128>().unwrap().unsigned_abs())
        .ok_or(format!("no line `{k}`"))
}
fn set_field(v: &mut V, i: usize, n: usize, s: String) {
    let mut t = tok(&v[i]);
    t[n] = s;
    v[i] = t.join(" ");
}
fn neg(s: &str) -> String {
    s.strip_prefix('-').map(|x| x.to_string()).unwrap_or(format!("-{s}"))
}
/// among all entries A:c of lines of a kind the one with the largest |c|: scale c by a/b
fn entry(v: &mut V, k: &str, from: usize, a: i64, b: i64) -> Rs {
    let mut best = (0u64, 0, 0);
    for (i, l) in v.iter().enumerate().filter(|x| x.1.starts_with(k)) {
        for (j, t) in l.split_whitespace().enumerate().skip(from) {
            let c = t.rsplit_once(':').unwrap().1.parse::<i64>().unwrap().unsigned_abs();
            if c > best.0 {
                best = (c, i, j);
            }
        }
    }
    if best.0 == 0 {
        return Err(format!("no line `{k}`"));
    }
    let t = tok(&v[best.1])[best.2].clone();
    let (s, c) = t.rsplit_once(':').unwrap();
    let c = c.parse::<i64>().unwrap() * a / b;
    set_field(v, best.1, best.2, format!("{s}:{c}"));
    Ok(())
}
fn ctab(v: &mut V, n: &str) -> Rs {
    let i = first(v, n)? + 1;
    let t = tok(&v[i]);
    let j = (0..1024).max_by_key(|&j| t[j].parse::<i128>().unwrap()).unwrap();
    let c = t[j].parse::<i128>().unwrap() / 2;
    set_field(v, i, j, c.to_string());
    Ok(())
}
fn def(v: &mut V, n: usize, num: i64, den: i64) -> Rs {
    let i = first(v, "def ")?;
    let t = tok(&v[i]);
    let (a, b) = t[n].split_once('/').unwrap_or((&t[n], "1"));
    let s = format!("{}/{}", a.parse::<num_bigint::BigInt>().unwrap() * num, b.parse::<num_bigint::BigInt>().unwrap() * den);
    set_field(v, i, n, s);
    Ok(())
}
fn push(v: &mut V, s: &str) -> Rs {
    v.push(s.to_string());
    Ok(())
}
fn kappa_limit(v: &mut V) -> Rs {
    // kappa_t just below r^4 (r^6 + 1)/(r^5 + r), relative distance 1e-9
    use num_bigint::BigInt;
    use num_rational::BigRational as Q;
    let t = tok(&v[first(v, "r ")?]);
    let r = Q::new(t[1].parse::<BigInt>().unwrap(), t[2].parse::<BigInt>().unwrap());
    let p = |k: usize| num_traits::pow(r.clone(), k);
    let one = Q::from_integer(1.into());
    let k = p(4) * (p(6) + &one) / (p(5) + p(1)) * Q::new(999_999_999.into(), 1_000_000_000.into());
    let i = first(v, "def ")?;
    set_field(v, i, 9, format!("{}/{}", k.numer(), k.denom()));
    Ok(())
}
fn isometry_all_r(v: &mut V) -> Rs {
    let gs = signed_perms();
    let mut n = 0;
    for l in v.iter_mut().filter(|l| l.starts_with("R ")) {
        let g = &gs[(n * 7 + 5) % 48];
        let t = [(n % 9) as i32 - 4, (n % 5) as i32, -((n % 7) as i32)];
        let f = |s: &str| {
            s.split('/')
                .map(|x| {
                    let y = add(g.ap(site(x).unwrap()), t);
                    format!("{},{},{}", y[0], y[1], y[2])
                })
                .collect::<Vec<_>>()
                .join("/")
        };
        let q = tok(l);
        *l = format!("R {} {} {}", f(&q[1]), f(&q[2]), q[3]);
        n += 1;
    }
    if n == 0 { Err("no line `R`".into()) } else { Ok(()) }
}
fn swap_first_two(v: &mut V) -> Rs {
    let i = first(v, "plane ")?;
    let t = tok(&v[i]);
    let mut s: Vec<&str> = t[3].split('/').collect();
    if s.len() < 2 {
        return Err("side too short".into());
    }
    s.swap(0, 1);
    let s = s.join("/");
    set_field(v, i, 3, s);
    Ok(())
}
fn mirror_side(v: &mut V) -> Rs {
    let i = first(v, "plane ")?;
    let t = tok(&v[i]);
    let p = Plane::parse(&t[1]).unwrap();
    let mut s: Vec<String> = t[3].split('/').map(|x| x.to_string()).collect();
    let y = p.theta(site(&s[0]).unwrap());
    s[0] = format!("{},{},{}", y[0], y[1], y[2]);
    set_field(v, i, 3, s.join("/"));
    Ok(())
}

const CT: &[Ct] = &[
    Ct { name: "00-unchanged", must: &[], only: true, f: |_| Ok(()) },
    Ct { name: "00-R-lines-moved-by-isometries", must: &[], only: true, f: isometry_all_r },
    // structure
    Ct { name: "01-r-line-missing", must: &[1], only: true, f: |v| { let i = first(v, "r ")?; v.remove(i); Ok(()) } },
    Ct { name: "01-p-below-q", must: &[1], only: true, f: |v| { let i = first(v, "r ")?; let t = tok(&v[i]); v[i] = format!("r {} {}", t[2], t[1]); Ok(()) } },
    Ct { name: "01-P-key-twice", must: &[1], only: true, f: |v| { let i = first(v, "P ")?; let l = v[i].clone(); push(v, &l) } },
    Ct { name: "01-P-key-not-in-W", must: &[1], only: true, f: |v| push(v, "P 9,0,0 1") },
    Ct { name: "01-P-key-unsorted", must: &[1], only: true, f: |v| push(v, "P 0,1,0 1") },
    Ct { name: "01-claim-zero", must: &[1], only: true, f: |v| { let i = first(v, "claim ")?; set_field(v, i, 1, "0".into()); Ok(()) } },
    Ct { name: "01-B-row-missing", must: &[1], only: true, f: |v| { let i = first(v, "B ")?; v.remove(i + 1); Ok(()) } },
    Ct { name: "07-V-line", must: &[1], only: true, f: |v| push(v, "V 0,0,0:1") },
    Ct { name: "07-X-line", must: &[1], only: true, f: |v| push(v, "X 0,0,0:1") },
    Ct { name: "03-T-not-isometric", must: &[3], only: true, f: |v| push(v, "T 1 0,0,0/1,0,0 0,0,0/1,1,0") },
    Ct { name: "03-T-odd", must: &[3], only: true, f: |v| push(v, "T 1 0,0,0 1,0,0") },
    Ct { name: "03-T-outside-W", must: &[3], only: true, f: |v| push(v, "T 1 0,0,0/1,0,0 7,0,0/8,0,0") },
    Ct { name: "03-T-empty", must: &[3], only: true, f: |v| push(v, "T 1 - -") },
    Ct { name: "04-F-diag-wrong-side", must: &[4], only: true, f: |v| push(v, "F diag 0,1,0:1") },
    Ct { name: "04-F-e-wrong-side", must: &[4], only: true, f: |v| push(v, "F e -1,0,0:1") },
    Ct { name: "04-F-d-site-twice", must: &[4], only: true, f: |v| push(v, "F d 1,0,0:1 1,0,0:2") },
    Ct { name: "05-side-site-mirrored", must: &[5], only: true, f: mirror_side },
    Ct { name: "05-inner-not-invariant", must: &[5], only: false, f: |v| { let i = first(v, "plane ")?; set_field(v, i, 2, "1,0,0/0,1,0/0,0,0".into()); Ok(()) } },
    Ct { name: "05-C-not-in-plane", must: &[5], only: true, f: |v| { let i = first(v, "plane ")?; let s = tok(&v[i])[3].split('/').next().unwrap().to_string(); let j = first(v, "B ")?; set_field(v, j, 1, s); Ok(()) } },
    Ct { name: "09-ctab-missing", must: &[9], only: true, f: |v| { let i = first(v, "ctab 1 2")?; v.drain(i..i + 2); Ok(()) } },
    Ct { name: "09-inner-without-a-neighbour", must: &[9], only: false, f: |v| { let i = first(v, "inner ")?; let s: Vec<String> = tok(&v[i])[1].split('/').filter(|x| *x != "0,0,-1").map(|x| x.into()).collect(); v[i] = format!("inner {}", s.join("/")); Ok(()) } },
    Ct { name: "13-fh-missing", must: &[13], only: true, f: |v| { let i = first(v, "fh ")?; v.remove(i); Ok(()) } },
    Ct { name: "13-H-set-twice", must: &[13], only: true, f: |v| push(v, "H x 1,0,0:1 1,0,0:1") },
    Ct { name: "14-H-wrong-side", must: &[14], only: true, f: |v| push(v, "H xy 0,1,0:1") },
    Ct { name: "14-H-mixed-parity", must: &[14], only: true, f: |v| push(v, "H z 0,0,1:1 0,0,1/0,0,0:1") },
    Ct { name: "16-fg-missing", must: &[16], only: true, f: |v| { let i = first(v, "fg ")?; v.remove(i); Ok(()) } },
    Ct { name: "16-lambda-zero", must: &[16], only: true, f: |v| { let i = first(v, "R ")?; set_field(v, i, 3, "0".into()); Ok(()) } },
    Ct { name: "16-B-even", must: &[16], only: true, f: |v| push(v, "R 0,0,0 1,0,0/2,0,0 1") },
    Ct { name: "16-x-in-B", must: &[16], only: true, f: |v| push(v, "R 0,0,0 0,0,0/2,0,0/3,0,0 1") },
    Ct { name: "16-coordinate-1001", must: &[1], only: true, f: |v| push(v, "R 0,0,0 1001,0,0 1") },
    Ct { name: "17-fe-missing", must: &[17], only: true, f: |v| { let i = first(v, "fe ")?; v.remove(i); Ok(()) } },
    Ct { name: "17-E-negative-layer", must: &[17], only: true, f: |v| push(v, "E -1,0,0:1") },
    Ct { name: "17-E-mixed-parity", must: &[17], only: true, f: |v| push(v, "E 0,0,0:1 0,0,0/1,0,0:1") },
    // numbers
    Ct { name: "02-P0-negative", must: &[2, 6, 8], only: false, f: |v| { let f: i64 = tok(&v[first(v, "flin ")?])[1].parse().unwrap(); let i = first(v, "P 0,0,0 ")?; let n = tok(&v[i])[2].parse::<i128>().unwrap() - (1000i128 << f); set_field(v, i, 2, n.to_string()); Ok(()) } },
    Ct { name: "06-P-lowered-by-1e-5", must: &[6], only: false, f: |v| { let f: i64 = tok(&v[first(v, "flin ")?])[1].parse().unwrap(); let i = first(v, "P 0,0,0 ")?; let n = tok(&v[i])[2].parse::<i128>().unwrap() - (1i128 << f) / 100_000; set_field(v, i, 2, n.to_string()); Ok(()) } },
    Ct { name: "08-claim-times-10", must: &[8], only: true, f: |v| { let i = first(v, "claim ")?; let t = tok(&v[i]); set_field(v, i, 1, format!("{}0", t[1])); Ok(()) } },
    Ct { name: "08-side-order-swapped", must: &[8], only: true, f: swap_first_two },
    Ct { name: "08-T-largest-sign", must: &[8], only: true, f: |v| { let i = largest(v, "T ", 1)?; let s = neg(&tok(&v[i])[1]); set_field(v, i, 1, s); Ok(()) } },
    Ct { name: "08-R-largest-sign", must: &[8], only: false, f: |v| { let i = largest(v, "R ", 3)?; let s = neg(&tok(&v[i])[3]); set_field(v, i, 3, s); Ok(()) } },
    Ct { name: "08-R-largest-dropped", must: &[8], only: false, f: |v| { let i = largest(v, "R ", 3)?; v.remove(i); Ok(()) } },
    Ct { name: "08-H-largest-3/2", must: &[8], only: false, f: |v| entry(v, "H ", 2, 3, 2) },
    Ct { name: "08-E-largest-3/2", must: &[8], only: false, f: |v| entry(v, "E ", 1, 3, 2) },
    Ct { name: "08-F-diag-largest-3/2", must: &[8], only: false, f: |v| entry(v, "F diag ", 2, 3, 2) },
    Ct { name: "08-F-e-largest-3/2", must: &[8], only: false, f: |v| entry(v, "F e ", 2, 3, 2) },
    Ct { name: "08-F-d-largest-3/2", must: &[8], only: false, f: |v| entry(v, "F d ", 2, 3, 2) },
    Ct { name: "08-P-first-pair-key-sign", must: &[8], only: false, f: |v| { let i = first(v, "P 1,1,0 ")?; let s = neg(&tok(&v[i])[2]); set_field(v, i, 2, s); Ok(()) } },
    Ct { name: "08-alpha0-times-2", must: &[8], only: false, f: |v| def(v, 4, 2, 1) },
    Ct { name: "10-kappa-t-just-below", must: &[10], only: false, f: kappa_limit },
    Ct { name: "11-kappa1-half", must: &[11], only: false, f: |v| def(v, 10, 1, 2) },
    Ct { name: "11-kappa2-half", must: &[11], only: false, f: |v| def(v, 11, 1, 2) },
    Ct { name: "12-ctab11-largest-halved", must: &[12], only: true, f: |v| ctab(v, "ctab 1 1") },
    Ct { name: "12-ctab12-largest-halved", must: &[12], only: true, f: |v| ctab(v, "ctab 1 2") },
    Ct { name: "12-ctab22-largest-halved", must: &[12], only: true, f: |v| ctab(v, "ctab 2 2") },
    Ct { name: "15-range-beyond-table", must: &[15], only: false, f: |v| push(v, "H x 0,0,0:1 90,0,0:1") },
];

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    rayon::ThreadPoolBuilder::new().num_threads(12).build_global().unwrap();
    let text = std::fs::read_to_string(&a[0]).unwrap();
    let base: V = text.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty() && !l.starts_with('#')).collect();
    drop(text);
    let want: BTreeSet<&str> = a[1..].iter().map(|x| x.as_str()).collect();
    let (mut n, mut good) = (0, 0);
    for c in CT {
        if !want.is_empty() && !want.iter().any(|w| c.name.starts_with(w)) {
            continue;
        }
        let mut v = base.clone();
        if let Err(e) = (c.f)(&mut v) {
            println!("{:34} not made: {e}", c.name);
            continue;
        }
        let r = verify(&v.join("\n"), &Opt { probe: vec![], quiet: true });
        let got: BTreeSet<u32> = r.failed.iter().map(|x| x.0).collect();
        let must: BTreeSet<u32> = c.must.iter().cloned().collect();
        let ok = if must.is_empty() { r.accept } else { !r.accept && got.is_superset(&must) && (!c.only || got == must) };
        n += 1;
        good += ok as u32;
        println!(
            "{:34} predicted {}{:?}  got {} {:?}  margin {}  {}",
            c.name,
            if c.only { "exactly " } else { "at least " },
            must,
            if r.accept { "ACCEPT" } else { "REJECT" },
            got,
            if r.margin.is_some() { &r.margin_dec } else { "-" },
            if ok { "as predicted" } else { "*** NOT AS PREDICTED ***" }
        );
        if let Some(f) = r.failed.first() {
            println!("{:34}   {}", "", f.1);
        }
    }
    println!("{good} of {n} as predicted");
}
