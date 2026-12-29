//! Samplers for the Monte Carlo tests. A measurement must follow a number of updates that does not depend on the state:
//! stopping when the flipped volume reaches a given size favours states after large clusters, and is biased (numerics/deficit-referee.md, section 3).
pub struct Rng(pub u64);
impl Rng {
    pub fn n(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15); let mut z = self.0; z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
    pub fn u(&mut self) -> f64 { (self.n() >> 11) as f64 / (1u64 << 53) as f64 }
}
pub struct Torus { pub s: Vec<i8>, pub nb: Vec<[u32; 6]>, p: f64, st: Vec<usize>, pub per: usize }
impl Torus {
    pub fn new(l: usize, r: f64) -> Torus {
        let ix = |x: usize, y: usize, z: usize| ((x % l * l + y % l) * l + z % l) as u32;
        let nb = (0..l * l * l).map(|i| { let (x, y, z) = (i / l / l, i / l % l, i % l); [ix(x + 1, y, z), ix(x + l - 1, y, z), ix(x, y + 1, z), ix(x, y + l - 1, z), ix(x, y, z + 1), ix(x, y, z + l - 1)] }).collect();
        Torus { s: vec![1; l * l * l], nb, p: 1.0 - 1.0 / r, st: vec![], per: 1 }
    }
    /// one Wolff cluster; its size
    pub fn wolff(&mut self, g: &mut Rng) -> usize {
        let i = (g.n() % self.s.len() as u64) as usize; let c = self.s[i]; self.s[i] = -c; self.st.push(i); let mut m = 1;
        while let Some(i) = self.st.pop() { for j in self.nb[i] { let j = j as usize; if self.s[j] == c && g.u() < self.p { self.s[j] = -c; m += 1; self.st.push(j); } } }
        m
    }
    /// flips about 400 volumes and fixes the number of clusters between measurements
    pub fn warm(&mut self, g: &mut Rng) { let (mut d, mut k) = (0, 0usize); while d < 400 * self.s.len() { d += self.wolff(g); k += 1; } self.per = k.div_ceil(400); for _ in 0..20 * self.per { self.wolff(g); } }
    pub fn next(&mut self, g: &mut Rng) { for _ in 0..self.per { self.wolff(g); } }
    /// the wrong rule, for the test only
    pub fn next_biased(&mut self, g: &mut Rng) { let mut c = 0; while c < self.s.len() { c += self.wolff(g); } }
    pub fn swendsen_wang(&mut self, g: &mut Rng) {
        let n = self.s.len(); let mut seen = vec![false; n];
        for i in 0..n { if seen[i] { continue; } let (old, new) = (self.s[i], if g.n() >> 63 == 1 { 1 } else { -1 }); seen[i] = true; self.st.push(i);
            while let Some(j) = self.st.pop() { for k in self.nb[j] { let k = k as usize; if !seen[k] && self.s[k] == old && g.u() < self.p { seen[k] = true; self.st.push(k); } } self.s[j] = new; } }
    }
    pub fn energy(&self) -> f64 { let n = self.s.len(); (0..n).map(|i| [0, 2, 4].iter().map(|d| (self.s[i] * self.s[self.nb[i][*d] as usize]) as i32).sum::<i32>()).sum::<i32>() as f64 / (3 * n) as f64 }
}
