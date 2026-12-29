#![no_std]
#![deny(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    unsafe_code
)]

//! Zero-panic `no_std` 4-prime 62-bit Residue Number System (RNS) with exact
//! `248`-bit dynamic range (`P = p0 * p1 * p2 * p3 > 2^247`) and Garner
//! mixed-radix sign/reconstruction, plus exact `U256` `L1` overflow-bound
//! tracking.
//!
//! Soundness of the CRT uniqueness guard (`|x| < P/2`) and Garner sign test is
//! formally verified in `lean/ViprRnsSoundness.lean` (`Init`-only Lean 4, zero
//! `sorry`).

/// Four largest 62-bit primes (`2^62 - {57, 87, 117, 143}`).
/// Product `P = 452_312_848_583_266_378_377_979_424_242_748_468_385_862_502_587_399_387_221_845_026_180_566_709 > 2^247.9999999`.
pub const PRIMES: [u64; 4] = [
    4_611_686_018_427_387_847, // 2^62 - 57
    4_611_686_018_427_387_817, // 2^62 - 87
    4_611_686_018_427_387_787, // 2^62 - 117
    4_611_686_018_427_387_761, // 2^62 - 143
];

/// Precomputed Garner modular inverses:
/// - `INV_P0_P1 = p0^{-1} mod p1`
/// - `INV_P01_P2 = (p0 * p1)^{-1} mod p2`
/// - `INV_P012_P3 = (p0 * p1 * p2)^{-1} mod p3`
pub const INV_P0_P1: u64 = 2_613_288_743_775_519_763;
pub const INV_P01_P2: u64 = 1_734_506_352_486_300_851;
pub const INV_P012_P3: u64 = 1_208_571_402_174_600_126;

/// Mixed-radix Garner digits of `HALF = (P - 1) / 2`:
/// `HALF = d0 + d1*p0 + d2*p0*p1 + d3*p0*p1*p2`.
/// Any `x` with `|x| <= HALF` is non-negative iff its mixed-radix digits are
/// lexicographically `<= HALF_DIGITS` (from most-significant `d3` down to `d0`).
pub const HALF_DIGITS: [u64; 4] = [
    2_305_843_009_213_693_923,
    2_305_843_009_213_693_908,
    2_305_843_009_213_693_893,
    2_305_843_009_213_693_880,
];

/// Strict safe `L1` magnitude cap (`2^246 < (P - 1) / 2`), stored in little-endian
/// 64-bit limbs `[w0, w1, w2, w3]`.
pub const SAFE_L1_CAP: U256 = U256 {
    limbs: [0, 0, 0, 1u64 << 54], // 2^(192 + 54) = 2^246
};

/// Exact unsigned 256-bit integer (little-endian 64-bit limbs) for tracking
/// certified `L1` magnitude bounds with saturating overflow detection.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct U256 {
    pub limbs: [u64; 4],
}

impl U256 {
    pub const ZERO: Self = Self {
        limbs: [0, 0, 0, 0],
    };

    #[inline]
    pub const fn from_u128(v: u128) -> Self {
        Self {
            limbs: [v as u64, (v >> 64) as u64, 0, 0],
        }
    }

    #[inline]
    pub const fn is_lt(&self, other: &Self) -> bool {
        if self.limbs[3] != other.limbs[3] {
            return self.limbs[3] < other.limbs[3];
        }
        if self.limbs[2] != other.limbs[2] {
            return self.limbs[2] < other.limbs[2];
        }
        if self.limbs[1] != other.limbs[1] {
            return self.limbs[1] < other.limbs[1];
        }
        self.limbs[0] < other.limbs[0]
    }

    #[inline]
    pub const fn is_within_safe_rns_cap(&self) -> bool {
        self.is_lt(&SAFE_L1_CAP)
    }

    /// Checked addition returning `None` on 256-bit overflow.
    #[inline]
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let (l0, c0) = self.limbs[0].overflowing_add(rhs.limbs[0]);
        let (s1, c1a) = self.limbs[1].overflowing_add(rhs.limbs[1]);
        let (l1, c1b) = s1.overflowing_add(c0 as u64);
        let c1 = c1a || c1b;
        let (s2, c2a) = self.limbs[2].overflowing_add(rhs.limbs[2]);
        let (l2, c2b) = s2.overflowing_add(c1 as u64);
        let c2 = c2a || c2b;
        let (s3, c3a) = self.limbs[3].overflowing_add(rhs.limbs[3]);
        let (l3, c3b) = s3.overflowing_add(c2 as u64);
        if c3a || c3b {
            None
        } else {
            Some(Self {
                limbs: [l0, l1, l2, l3],
            })
        }
    }

    /// Exact `u128 * u128 -> U256` product (never overflows).
    #[inline]
    pub const fn mul_u128(a: u128, b: u128) -> Self {
        let a0 = a as u64 as u128;
        let a1 = (a >> 64) as u64 as u128;
        let b0 = b as u64 as u128;
        let b1 = (b >> 64) as u64 as u128;

        let p00 = a0.wrapping_mul(b0);
        let p01 = a0.wrapping_mul(b1);
        let p10 = a1.wrapping_mul(b0);
        let p11 = a1.wrapping_mul(b1);

        let l0 = p00 as u64;
        let mid1 = (p00 >> 64)
            .wrapping_add(p01 as u64 as u128)
            .wrapping_add(p10 as u64 as u128);
        let l1 = mid1 as u64;
        let mid2 = (mid1 >> 64)
            .wrapping_add(p01 >> 64)
            .wrapping_add(p10 >> 64)
            .wrapping_add(p11 as u64 as u128);
        let l2 = mid2 as u64;
        let l3 = ((mid2 >> 64).wrapping_add(p11 >> 64)) as u64;
        Self {
            limbs: [l0, l1, l2, l3],
        }
    }
}

/// Exact modular addition `(a + b) mod p` for `a, b < p < 2^62`.
#[inline]
pub const fn add_mod(a: u64, b: u64, p: u64) -> u64 {
    let s = a.wrapping_add(b);
    if s >= p { s.wrapping_sub(p) } else { s }
}

/// Exact modular subtraction `(a - b) mod p` for `a, b < p < 2^62`.
#[inline]
pub const fn sub_mod(a: u64, b: u64, p: u64) -> u64 {
    if a >= b {
        a.wrapping_sub(b)
    } else {
        a.wrapping_add(p).wrapping_sub(b)
    }
}

/// Exact modular negation `(-a) mod p` for `a < p`.
#[inline]
pub const fn neg_mod(a: u64, p: u64) -> u64 {
    if a == 0 { 0 } else { p.wrapping_sub(a) }
}

/// Exact modular multiplication `(a * b) mod p` for `a, b < p < 2^62`.
#[inline]
pub const fn mul_mod(a: u64, b: u64, p: u64) -> u64 {
    let prod = (a as u128).wrapping_mul(b as u128);
    // `p > 0` for all 4 constants, so `checked_rem` is always `Some`.
    match prod.checked_rem(p as u128) {
        Some(r) => r as u64,
        None => 0,
    }
}

/// Exact modular reduction of `u128` modulo `p`.
#[inline]
pub const fn red_u128(v: u128, p: u64) -> u64 {
    match v.checked_rem(p as u128) {
        Some(r) => r as u64,
        None => 0,
    }
}

/// Exact modular reduction of signed `i128` modulo `p`.
#[inline]
pub const fn red_i128(v: i128, p: u64) -> u64 {
    let mag = v.unsigned_abs();
    let r = red_u128(mag, p);
    if v < 0 { neg_mod(r, p) } else { r }
}

/// 4-prime 62-bit RNS residue tuple `(r0, r1, r2, r3)` with `0 <= r_i < PRIMES[i]`.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub struct Rns4 {
    pub r: [u64; 4],
}

impl Rns4 {
    pub const ZERO: Self = Self { r: [0, 0, 0, 0] };
    pub const ONE: Self = Self { r: [1, 1, 1, 1] };

    #[inline]
    pub const fn is_zero(&self) -> bool {
        (self.r[0] | self.r[1] | self.r[2] | self.r[3]) == 0
    }

    #[inline]
    pub const fn from_i128(v: i128) -> Self {
        Self {
            r: [
                red_i128(v, PRIMES[0]),
                red_i128(v, PRIMES[1]),
                red_i128(v, PRIMES[2]),
                red_i128(v, PRIMES[3]),
            ],
        }
    }

    #[inline]
    pub const fn from_u128(v: u128) -> Self {
        Self {
            r: [
                red_u128(v, PRIMES[0]),
                red_u128(v, PRIMES[1]),
                red_u128(v, PRIMES[2]),
                red_u128(v, PRIMES[3]),
            ],
        }
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            r: [
                add_mod(self.r[0], rhs.r[0], PRIMES[0]),
                add_mod(self.r[1], rhs.r[1], PRIMES[1]),
                add_mod(self.r[2], rhs.r[2], PRIMES[2]),
                add_mod(self.r[3], rhs.r[3], PRIMES[3]),
            ],
        }
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        Self {
            r: [
                sub_mod(self.r[0], rhs.r[0], PRIMES[0]),
                sub_mod(self.r[1], rhs.r[1], PRIMES[1]),
                sub_mod(self.r[2], rhs.r[2], PRIMES[2]),
                sub_mod(self.r[3], rhs.r[3], PRIMES[3]),
            ],
        }
    }

    #[inline]
    pub const fn neg(self) -> Self {
        Self {
            r: [
                neg_mod(self.r[0], PRIMES[0]),
                neg_mod(self.r[1], PRIMES[1]),
                neg_mod(self.r[2], PRIMES[2]),
                neg_mod(self.r[3], PRIMES[3]),
            ],
        }
    }

    #[inline]
    pub const fn mul(self, rhs: Self) -> Self {
        Self {
            r: [
                mul_mod(self.r[0], rhs.r[0], PRIMES[0]),
                mul_mod(self.r[1], rhs.r[1], PRIMES[1]),
                mul_mod(self.r[2], rhs.r[2], PRIMES[2]),
                mul_mod(self.r[3], rhs.r[3], PRIMES[3]),
            ],
        }
    }

    #[inline]
    pub const fn fmadd(self, a: Self, b: Self) -> Self {
        self.add(a.mul(b))
    }

    /// Computes exact Garner mixed-radix digits `[d0, d1, d2, d3]` such that
    /// `x mod P = d0 + d1*p0 + d2*p0*p1 + d3*p0*p1*p2` with `0 <= d_i < p_i`.
    #[inline]
    pub const fn garner_digits(&self) -> [u64; 4] {
        let p0 = PRIMES[0];
        let p1 = PRIMES[1];
        let p2 = PRIMES[2];
        let p3 = PRIMES[3];

        let d0 = self.r[0];

        // d1 = ((r1 - d0 mod p1) * p0^{-1}) mod p1
        let d0_p1 = if d0 >= p1 { d0.wrapping_sub(p1) } else { d0 };
        let d1 = mul_mod(sub_mod(self.r[1], d0_p1, p1), INV_P0_P1, p1);

        // v1 = (d0 + d1 * p0) mod p2
        let d0_p2 = if d0 >= p2 { d0.wrapping_sub(p2) } else { d0 };
        let p0_p2 = p0.wrapping_sub(p2); // p0 - p2 = 60 < p2
        let v1_p2 = add_mod(d0_p2, mul_mod(d1, p0_p2, p2), p2);
        let d2 = mul_mod(sub_mod(self.r[2], v1_p2, p2), INV_P01_P2, p2);

        // v2 = (d0 + d1 * p0 + d2 * (p0 * p1)) mod p3
        let d0_p3 = if d0 >= p3 { d0.wrapping_sub(p3) } else { d0 };
        let p0_p3 = p0.wrapping_sub(p3); // 86
        let p1_p3 = p1.wrapping_sub(p3); // 56
        let p01_p3 = mul_mod(p0_p3, p1_p3, p3);
        let v1_p3 = add_mod(d0_p3, mul_mod(d1, p0_p3, p3), p3);
        let v2_p3 = add_mod(v1_p3, mul_mod(d2, p01_p3, p3), p3);
        let d3 = mul_mod(sub_mod(self.r[3], v2_p3, p3), INV_P012_P3, p3);

        [d0, d1, d2, d3]
    }

    /// Exact sign of the unique integer `x in (-P/2, P/2)` represented by `self`:
    /// returns `-1` if `x < 0`, `0` if `x == 0`, `+1` if `x > 0`.
    #[inline]
    pub const fn sign(&self) -> i8 {
        if self.is_zero() {
            return 0;
        }
        let d = self.garner_digits();
        if d[3] != HALF_DIGITS[3] {
            return if d[3] < HALF_DIGITS[3] { 1 } else { -1 };
        }
        if d[2] != HALF_DIGITS[2] {
            return if d[2] < HALF_DIGITS[2] { 1 } else { -1 };
        }
        if d[1] != HALF_DIGITS[1] {
            return if d[1] < HALF_DIGITS[1] { 1 } else { -1 };
        }
        if d[0] <= HALF_DIGITS[0] { 1 } else { -1 }
    }

    /// Reconstructs the exact magnitude `|x|` as `U256` together with `is_neg`
    /// for any `x in (-P/2, P/2)`.
    pub const fn to_signed_u256(&self) -> (bool, U256) {
        let s = self.sign();
        if s == 0 {
            return (false, U256::ZERO);
        }
        let mag_rns = if s < 0 { self.neg() } else { *self };
        let d = mag_rns.garner_digits();

        // x = d0 + p0 * (d1 + p1 * (d2 + p2 * d3))
        let acc = U256::from_u128(d[3] as u128);
        let acc = mul_u256_u64(acc, PRIMES[2]);
        let acc = add_u256_u64(acc, d[2]);
        let acc = mul_u256_u64(acc, PRIMES[1]);
        let acc = add_u256_u64(acc, d[1]);
        let acc = mul_u256_u64(acc, PRIMES[0]);
        let acc = add_u256_u64(acc, d[0]);
        (s < 0, acc)
    }
}

#[inline]
const fn mul_u256_u64(a: U256, b: u64) -> U256 {
    let b128 = b as u128;
    let p0 = (a.limbs[0] as u128).wrapping_mul(b128);
    let p1 = (a.limbs[1] as u128)
        .wrapping_mul(b128)
        .wrapping_add(p0 >> 64);
    let p2 = (a.limbs[2] as u128)
        .wrapping_mul(b128)
        .wrapping_add(p1 >> 64);
    let p3 = (a.limbs[3] as u128)
        .wrapping_mul(b128)
        .wrapping_add(p2 >> 64);
    U256 {
        limbs: [p0 as u64, p1 as u64, p2 as u64, p3 as u64],
    }
}

#[inline]
const fn add_u256_u64(a: U256, b: u64) -> U256 {
    let (l0, c0) = a.limbs[0].overflowing_add(b);
    let (l1, c1) = a.limbs[1].overflowing_add(c0 as u64);
    let (l2, c2) = a.limbs[2].overflowing_add(c1 as u64);
    let l3 = a.limbs[3].wrapping_add(c2 as u64);
    U256 {
        limbs: [l0, l1, l2, l3],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_zero_one_and_signs() {
        assert_eq!(Rns4::ZERO.sign(), 0);
        assert_eq!(Rns4::ONE.sign(), 1);
        assert_eq!(Rns4::ONE.neg().sign(), -1);
        for v in [
            0i128,
            1,
            -1,
            42,
            -42,
            i64::MAX as i128,
            i64::MIN as i128,
            i128::MAX,
            i128::MIN + 1,
            (1i128 << 120) - 7,
            -((1i128 << 120) - 7),
        ] {
            let r = Rns4::from_i128(v);
            let want_sign = if v == 0 {
                0
            } else if v > 0 {
                1
            } else {
                -1
            };
            assert_eq!(r.sign(), want_sign);
            let (neg, mag) = r.to_signed_u256();
            assert_eq!(neg, v < 0);
            assert_eq!(mag, U256::from_u128(v.unsigned_abs()));
        }
    }

    #[test]
    fn test_240bit_arithmetic_and_sign() {
        // Test (2^120 - 3) * (2^120 + 5) = 2^240 + 2*2^120 - 15 (positive, < 2^246)
        let a = Rns4::from_i128((1i128 << 120) - 3);
        let b = Rns4::from_i128((1i128 << 120) + 5);
        let p = a.mul(b);
        assert_eq!(p.sign(), 1);
        let (neg, mag) = p.to_signed_u256();
        assert!(!neg);
        let expected = U256::mul_u128((1u128 << 120) - 3, (1u128 << 120) + 5);
        assert_eq!(mag, expected);
        assert!(mag.is_within_safe_rns_cap());

        // Negated product is exact negative
        let np = p.neg();
        assert_eq!(np.sign(), -1);
        let (neg2, mag2) = np.to_signed_u256();
        assert!(neg2);
        assert_eq!(mag2, expected);
        assert!(p.add(np).is_zero());
    }
}
