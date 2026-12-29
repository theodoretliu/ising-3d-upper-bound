//! Intervals with big-integer end points, unit 2^-PREC, always rounded outwards.
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

pub const PREC: usize = 640;

#[derive(Clone, Debug, PartialEq)]
pub struct Iv {
    pub lo: BigInt,
    pub hi: BigInt,
}

pub fn shr_floor(x: &BigInt, n: usize) -> BigInt {
    // BigInt >> rounds towards minus infinity
    x >> n
}
pub fn shr_ceil(x: &BigInt, n: usize) -> BigInt {
    -((-x) >> n)
}
pub fn div_ceil(a: &BigInt, b: &BigInt) -> BigInt {
    -((-a).div_floor(b))
}

impl Iv {
    pub fn zero() -> Iv {
        Iv { lo: BigInt::zero(), hi: BigInt::zero() }
    }
    pub fn int(n: i64) -> Iv {
        let v = BigInt::from(n) << PREC;
        Iv { lo: v.clone(), hi: v }
    }
    pub fn ratio(n: &BigInt, d: &BigInt) -> Iv {
        assert!(!d.is_zero());
        let (n, d) = if d.is_negative() { (-n, -d) } else { (n.clone(), d.clone()) };
        let s = n << PREC;
        Iv { lo: s.div_floor(&d), hi: div_ceil(&s, &d) }
    }
    pub fn rat(q: &BigRational) -> Iv {
        Iv::ratio(q.numer(), q.denom())
    }
    pub fn frac(n: i64, d: i64) -> Iv {
        Iv::ratio(&BigInt::from(n), &BigInt::from(d))
    }
    /// [-e, e] with e = 2^-k
    pub fn ball_pow2(k: usize) -> Iv {
        let e = if k <= PREC { BigInt::one() << (PREC - k) } else { BigInt::one() };
        Iv { lo: -&e, hi: e }
    }
    pub fn add(&self, o: &Iv) -> Iv {
        Iv { lo: &self.lo + &o.lo, hi: &self.hi + &o.hi }
    }
    pub fn add_assign(&mut self, o: &Iv) {
        self.lo += &o.lo;
        self.hi += &o.hi;
    }
    pub fn neg(&self) -> Iv {
        Iv { lo: -&self.hi, hi: -&self.lo }
    }
    pub fn sub(&self, o: &Iv) -> Iv {
        Iv { lo: &self.lo - &o.hi, hi: &self.hi - &o.lo }
    }
    pub fn mul(&self, o: &Iv) -> Iv {
        if !self.lo.is_negative() && !o.lo.is_negative() {
            return Iv {
                lo: shr_floor(&(&self.lo * &o.lo), PREC),
                hi: shr_ceil(&(&self.hi * &o.hi), PREC),
            };
        }
        let c = [&self.lo * &o.lo, &self.lo * &o.hi, &self.hi * &o.lo, &self.hi * &o.hi];
        let mn = c.iter().min().unwrap();
        let mx = c.iter().max().unwrap();
        Iv { lo: shr_floor(mn, PREC), hi: shr_ceil(mx, PREC) }
    }
    pub fn mul_big(&self, n: &BigInt) -> Iv {
        let a = &self.lo * n;
        let b = &self.hi * n;
        if a <= b { Iv { lo: a, hi: b } } else { Iv { lo: b, hi: a } }
    }
    pub fn mul_i(&self, n: i64) -> Iv {
        self.mul_big(&BigInt::from(n))
    }
    pub fn div_i(&self, n: i64) -> Iv {
        assert!(n > 0);
        let d = BigInt::from(n);
        Iv { lo: self.lo.div_floor(&d), hi: div_ceil(&self.hi, &d) }
    }
    /// quotient by an interval of positive numbers
    pub fn div(&self, o: &Iv) -> Iv {
        assert!(o.lo.is_positive(), "division by an interval that is not positive");
        let l = &self.lo << PREC;
        let h = &self.hi << PREC;
        let lo = if l.is_negative() { l.div_floor(&o.lo) } else { l.div_floor(&o.hi) };
        let hi = if h.is_negative() { div_ceil(&h, &o.hi) } else { div_ceil(&h, &o.lo) };
        Iv { lo, hi }
    }
    pub fn sqrt(&self) -> Iv {
        assert!(!self.lo.is_negative());
        let l = (&self.lo << PREC).sqrt();
        let h = (&self.hi << PREC).sqrt() + BigInt::one();
        Iv { lo: l, hi: h }
    }
    /// upper bound of |x|, in units
    pub fn mag(&self) -> BigInt {
        self.lo.abs().max(self.hi.abs())
    }
    pub fn width(&self) -> BigInt {
        &self.hi - &self.lo
    }
    pub fn mid(&self) -> BigInt {
        (&self.lo + &self.hi) >> 1usize
    }
    pub fn f64(&self) -> f64 {
        big_f64(&self.mid(), PREC)
    }
    pub fn contains_zero(&self) -> bool {
        !self.lo.is_positive() && !self.hi.is_negative()
    }
    pub fn overlaps(&self, o: &Iv) -> bool {
        self.lo <= o.hi && o.lo <= self.hi
    }
}

/// x / 2^p as a float (display only)
pub fn big_f64(x: &BigInt, p: usize) -> f64 {
    let bits = x.bits() as i64;
    if bits == 0 {
        return 0.0;
    }
    let sh = (bits - 80).max(0) as usize;
    let m = (x >> sh).to_f64().unwrap();
    let e = sh as i64 - p as i64;
    if e < -1000 { 0.0 } else { m * 2f64.powi(e as i32) }
}

/// decimal string of x / 2^PREC with n digits, truncated (display only)
pub fn dec(x: &BigInt, n: u32) -> String {
    let neg = x.is_negative();
    let a = x.abs() * BigInt::from(10u8).pow(n);
    let s = (a >> PREC).to_string();
    let s = format!("{:0>w$}", s, w = n as usize + 1);
    let k = s.len() - n as usize;
    format!("{}{}.{}", if neg { "-" } else { "" }, &s[..k], &s[k..])
}

/// pi by Machin's formula 16 atan(1/5) - 4 atan(1/239); alternating series, the tail is at most
/// the first omitted term.
pub fn pi() -> Iv {
    fn atan_inv(n: i64) -> Iv {
        let mut s = Iv::zero();
        let mut pw = Iv::frac(1, n);
        let mut k = 0i64;
        loop {
            let t = pw.div_i(2 * k + 1);
            if t.hi <= BigInt::from(4) {
                s.lo -= &t.hi;
                s.hi += &t.hi;
                return s;
            }
            s = if k % 2 == 0 { s.add(&t) } else { s.sub(&t) };
            pw = pw.div_i(n * n);
            k += 1;
        }
    }
    atan_inv(5).mul_i(16).sub(&atan_inv(239).mul_i(4))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn basics() {
        let p = pi();
        assert!((p.f64() - std::f64::consts::PI).abs() < 1e-15);
        assert!(p.width() < BigInt::from(100000));
        assert!(dec(&p.lo, 30).starts_with("3.141592653589793238462643383279"));
        let a = Iv::frac(-7, 3);
        let b = Iv::frac(5, 9);
        assert!(a.mul(&b).overlaps(&Iv::frac(-35, 27)));
        assert!(a.div(&b).overlaps(&Iv::frac(-21, 5)));
        assert!(a.mul(&b).width() < BigInt::from(20));
        let s = Iv::int(2).sqrt();
        assert!(s.mul(&s).overlaps(&Iv::int(2)));
        assert!(shr_ceil(&BigInt::from(-5), 1) == BigInt::from(-2));
        assert!(shr_floor(&BigInt::from(-5), 1) == BigInt::from(-3));
    }
}
