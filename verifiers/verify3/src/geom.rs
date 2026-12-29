//! Sites, isometries of Z^3, windows (section 2.2, 11.2), reflections (section 3).
use std::collections::{BTreeMap, BTreeSet};

pub type Site = [i32; 3];
pub const NB: [Site; 6] = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]];

pub fn add(a: Site, b: Site) -> Site {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
}
pub fn sub(a: Site, b: Site) -> Site {
    [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
}
pub fn adjacent(a: Site, b: Site) -> bool {
    let d = sub(a, b);
    d[0].abs() + d[1].abs() + d[2].abs() == 1
}

/// signed permutation: image coordinate i is s[i] * x[p[i]]
#[derive(Clone, Copy, Debug)]
pub struct Sp {
    pub p: [usize; 3],
    pub s: [i32; 3],
}
impl Sp {
    pub fn ap(&self, x: Site) -> Site {
        [self.s[0] * x[self.p[0]], self.s[1] * x[self.p[1]], self.s[2] * x[self.p[2]]]
    }
}
pub fn signed_perms() -> Vec<Sp> {
    let mut v = vec![];
    for p in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        for m in 0..8 {
            let g = |i: usize| if m >> i & 1 == 1 { -1 } else { 1 };
            v.push(Sp { p, s: [g(0), g(1), g(2)] });
        }
    }
    v
}

/// sorted absolute values, largest first
pub fn orbit_key(y: Site) -> Site {
    let mut a = [y[0].abs(), y[1].abs(), y[2].abs()];
    a.sort_by(|x, y| y.cmp(x));
    a
}
pub fn orbit(y: Site) -> Vec<Site> {
    let s: BTreeSet<Site> = signed_perms().iter().map(|g| g.ap(y)).collect();
    s.into_iter().collect()
}

/// S(I), sorted
pub fn shell(inner: &[Site]) -> Vec<Site> {
    let i: BTreeSet<Site> = inner.iter().cloned().collect();
    let mut s = BTreeSet::new();
    for &x in inner {
        for d in NB {
            let y = add(x, d);
            if !i.contains(&y) {
                s.insert(y);
            }
        }
    }
    s.into_iter().collect()
}

/// bonds with at least one end in I, each once
pub fn bonds(inner: &[Site]) -> Vec<(Site, Site)> {
    let mut b = BTreeSet::new();
    for &x in inner {
        for d in NB {
            let y = add(x, d);
            b.insert(if x < y { (x, y) } else { (y, x) });
        }
    }
    b.into_iter().collect()
}

/// isometries (without the flip) that map the set onto itself
pub fn stabilizer(inner: &[Site]) -> Vec<(Sp, Site)> {
    let base: BTreeSet<Site> = inner.iter().cloned().collect();
    let mn = |v: &BTreeSet<Site>| -> Site {
        let mut m = [i32::MAX; 3];
        for x in v {
            for i in 0..3 {
                m[i] = m[i].min(x[i]);
            }
        }
        m
    };
    let m0 = mn(&base);
    let mut out = vec![];
    for g in signed_perms() {
        let im: BTreeSet<Site> = base.iter().map(|&x| g.ap(x)).collect();
        let t = sub(m0, mn(&im));
        if im.iter().map(|&x| add(x, t)).collect::<BTreeSet<_>>() == base {
            out.push((g, t));
        }
    }
    out
}

/// The window W = I + S(I). Bit k of a mask belongs to `sites[k]`: first the shell, then the inner sites.
#[derive(Clone)]
pub struct Window {
    pub inner: Vec<Site>,
    pub shell: Vec<Site>,
    pub sites: Vec<Site>,
    pub index: BTreeMap<Site, usize>,
    pub bonds: Vec<(Site, Site)>,
    pub group: Vec<(Sp, Site)>,
}
impl Window {
    pub fn new(inner: &[Site]) -> Window {
        let mut i = inner.to_vec();
        i.sort();
        let s = shell(&i);
        let sites: Vec<Site> = s.iter().chain(i.iter()).cloned().collect();
        let index = sites.iter().enumerate().map(|(k, &x)| (x, k)).collect();
        Window { bonds: bonds(&i), group: stabilizer(&i), inner: i, shell: s, sites, index }
    }
    /// mask of a list of distinct sites, None if one is outside W
    pub fn mask(&self, a: &[Site]) -> Option<u64> {
        let mut m = 0u64;
        for x in a {
            let b = 1u64 << *self.index.get(x)?;
            assert!(m & b == 0);
            m |= b;
        }
        Some(m)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Plane {
    Ax(usize),
    Di(usize, usize),
}
impl Plane {
    pub fn parse(s: &str) -> Option<Plane> {
        Some(match s {
            "x" => Plane::Ax(0),
            "y" => Plane::Ax(1),
            "z" => Plane::Ax(2),
            "xy" => Plane::Di(0, 1),
            "yz" => Plane::Di(1, 2),
            "xz" => Plane::Di(0, 2),
            _ => return None,
        })
    }
    pub fn side(&self, x: Site) -> i32 {
        match *self {
            Plane::Ax(a) => x[a],
            Plane::Di(a, b) => x[a] - x[b],
        }
    }
    pub fn theta(&self, mut x: Site) -> Site {
        match *self {
            Plane::Ax(a) => x[a] = -x[a],
            Plane::Di(a, b) => x.swap(a, b),
        }
        x
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn windows() {
        let mut i = vec![[0, 0, 0]];
        i.extend(NB);
        let w = Window::new(&i);
        assert_eq!((w.shell.len(), w.bonds.len(), w.group.len()), (18, 36, 48));
        i.push([2, 0, 0]);
        let w = Window::new(&i);
        assert_eq!((w.shell.len(), w.bonds.len(), w.group.len()), (22, 41, 8));
        let w = Window::new(&[[0, 0, 0], [1, 0, 0]]);
        assert_eq!((w.shell.len(), w.bonds.len(), w.group.len()), (10, 11, 16));
        assert_eq!(orbit([1, 0, 0]).len(), 6);
        assert_eq!(orbit([2, 1, 0]).len(), 24);
        assert_eq!(orbit([0, 0, 0]).len(), 1);
    }
}
