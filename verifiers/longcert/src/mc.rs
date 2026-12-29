//! Wolff cluster sampling on the torus of side l, for tests [MC].  The number of clusters between two measurements is fixed before the first measurement.
//! (Until 2026-12-27 the test programs flipped clusters until their total size reached the volume.  That stopping rule depends on the state, so the measured states were biased.)
pub struct Torus { pub l: usize, pub n: usize, pub nb: Vec<[usize; 6]>, pub sp: Vec<i32>, pa: f64, s: u64 }
impl Torus {
    pub fn new(l: usize, k: f64, seed: u64) -> Torus { let n = l * l * l; let mut t = Torus { l, n, nb: vec![], sp: vec![1; n], pa: 1.0 - (-2.0 * k).exp(), s: seed.wrapping_mul(0x9E3779B97F4A7C15) | 1 }; t.nb = (0..n).map(|i| { let x = [(i / l / l) as i32, (i / l % l) as i32, (i % l) as i32]; [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]].map(|e: [i32; 3]| t.id(x[0] + e[0], x[1] + e[1], x[2] + e[2])) }).collect(); t }
    pub fn id(&self, x: i32, y: i32, z: i32) -> usize { let m = self.l as i32; ((x.rem_euclid(m) * m + y.rem_euclid(m)) * m + z.rem_euclid(m)) as usize }
    pub fn rnd(&mut self) -> f64 { self.s ^= self.s << 13; self.s ^= self.s >> 7; self.s ^= self.s << 17; (self.s.wrapping_mul(0x2545F4914F6CDD1D) >> 11) as f64 / (1u64 << 53) as f64 }
    /// one Wolff cluster; its size
    pub fn cluster(&mut self) -> usize { let t = (self.rnd() * self.n as f64) as usize; let s0 = self.sp[t]; self.sp[t] = -s0; let mut st = vec![t]; let mut c = 0; while let Some(u) = st.pop() { c += 1; for i in 0..6 { let v = self.nb[u][i]; if self.sp[v] == s0 && self.rnd() < self.pa { self.sp[v] = -s0; st.push(v); } } } c }
    pub fn run(&mut self, clusters: usize) { for _ in 0..clusters { self.cluster(); } }
    /// warm up, choose the number of clusters per measurement as volume / mean cluster size of a pilot run, warm up again with it; the number is not changed afterwards
    pub fn prepare(&mut self) -> usize { self.run(5000); let m = 5000; let t: usize = (0..m).map(|_| self.cluster()).sum(); let nc = (self.n * m).div_ceil(t); self.run(500 * nc); nc }
    /// the former rule, kept for the test program only
    pub fn run_biased(&mut self) { let mut c = 0; while c < self.n { c += self.cluster(); } }
}
