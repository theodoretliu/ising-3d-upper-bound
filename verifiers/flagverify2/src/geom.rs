//! Window geometry, from the text of section 2 only.
use std::collections::BTreeSet;

pub type Site = (i32, i32, i32);

pub fn l1(s: Site) -> i32 {
    s.0.abs() + s.1.abs() + s.2.abs()
}
pub fn sub(a: Site, b: Site) -> Site {
    (a.0 - b.0, a.1 - b.1, a.2 - b.2)
}
pub fn key(s: Site) -> [i32; 3] {
    let mut k = [s.0.abs(), s.1.abs(), s.2.abs()];
    k.sort_by(|x, y| y.cmp(x));
    k
}

/// The 48 signed coordinate permutations as functions on Z^3.
pub fn signed_perms() -> Vec<impl Fn(Site) -> Site> {
    let mut v = vec![];
    for pi in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        for s in 0..8u32 {
            v.push(move |x: Site| {
                let a = [x.0, x.1, x.2];
                let f = |i: usize| if s >> i & 1 == 1 { -a[pi[i]] } else { a[pi[i]] };
                (f(0), f(1), f(2))
            });
        }
    }
    v
}

pub fn orbit(k: [i32; 3]) -> BTreeSet<Site> {
    signed_perms().iter().map(|g| g((k[0], k[1], k[2]))).collect()
}

/// keys a >= b >= c >= 0 with a+b+c <= d
pub fn keys(d: i32) -> BTreeSet<[i32; 3]> {
    let mut s = BTreeSet::new();
    for a in 0..=d {
        for b in 0..=a {
            for c in 0..=b {
                if a + b + c <= d {
                    s.insert([a, b, c]);
                }
            }
        }
    }
    s
}

/// Bits 0..18 are the shell sites (lexicographic), bits 18..25 the inner sites.
pub struct Window {
    pub sites: Vec<Site>,
    pub bonds: Vec<(usize, usize)>,
}
pub const NS: usize = 18;

impl Window {
    pub fn new() -> Window {
        let mut shell = vec![];
        let mut inner = vec![];
        for x in -2..=2 {
            for y in -2..=2 {
                for z in -2..=2 {
                    match l1((x, y, z)) {
                        0 | 1 => inner.push((x, y, z)),
                        2 => shell.push((x, y, z)),
                        _ => {}
                    }
                }
            }
        }
        assert_eq!((shell.len(), inner.len()), (NS, 7));
        let mut sites = shell;
        sites.extend(inner);
        let mut bonds = vec![];
        for i in 0..25 {
            for j in i + 1..25 {
                if l1(sub(sites[i], sites[j])) == 1 {
                    assert!(j >= NS, "bond without an inner end");
                    bonds.push((i, j));
                }
            }
        }
        assert_eq!(bonds.len(), 36);
        Window { sites, bonds }
    }
    pub fn idx(&self, s: Site) -> Option<usize> {
        self.sites.iter().position(|&t| t == s)
    }
    pub fn pairs(&self, k: [i32; 3]) -> Vec<(usize, usize)> {
        let mut v = vec![];
        for i in 0..25 {
            for j in i + 1..25 {
                if key(sub(self.sites[i], self.sites[j])) == k {
                    v.push((i, j));
                }
            }
        }
        v
    }
    /// 48 permutations of the shell indices: perm[g][i] = index of g(site i)
    pub fn shell_perms(&self) -> Vec<[usize; NS]> {
        signed_perms()
            .iter()
            .map(|g| {
                let mut p = [0; NS];
                for i in 0..NS {
                    p[i] = self.idx(g(self.sites[i])).unwrap();
                    assert!(p[i] < NS);
                }
                p
            })
            .collect()
    }
}
