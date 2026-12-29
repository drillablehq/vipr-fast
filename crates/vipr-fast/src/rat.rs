use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// 16-byte `Copy` rational slot stored in flat SoA slabs (`ZERO` drop glue).
///
/// - `den > 0`: exact canonical rational `num / den` (`num: i64, den: u64`, `gcd(|num|, den) == 1`).
/// - `den == 0`: side-table pool index `num as usize` into `Certificate::rat_pool: Vec<Rat>`,
///   holding a `Rat::Med(i128, u128)` or `Rat::Big(Box<BigRational>)`.
#[derive(Copy, Clone, Debug)]
pub struct CompactRat {
    pub num: i64,
    pub den: u64,
}

impl CompactRat {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.den != 0 && self.num == 0
    }

    #[inline(always)]
    pub fn is_pooled(self) -> bool {
        self.den == 0
    }

    #[inline(always)]
    pub fn rebase_pool(&mut self, offset: i64) {
        if self.den == 0 {
            self.num += offset;
        }
    }

    #[inline(always)]
    pub fn is_integer(self, pool: &[Rat]) -> bool {
        if self.den != 0 {
            self.den == 1
        } else {
            pool[self.num as usize].is_integer()
        }
    }

    #[inline(always)]
    pub fn signum(self, pool: &[Rat]) -> i8 {
        if self.den != 0 {
            if self.num > 0 {
                1
            } else if self.num < 0 {
                -1
            } else {
                0
            }
        } else {
            pool[self.num as usize].signum()
        }
    }

    #[inline(always)]
    pub fn as_i128_pair(self, pool: &[Rat]) -> Option<(i128, u128)> {
        if self.den != 0 {
            Some((self.num as i128, self.den as u128))
        } else {
            pool[self.num as usize].as_i128_pair()
        }
    }

    #[inline]
    pub fn to_rat(self, pool: &[Rat]) -> Rat {
        if self.den != 0 {
            Rat::Small(self.num, self.den)
        } else {
            pool[self.num as usize].clone()
        }
    }

    #[inline]
    pub fn to_big_rational(self, pool: &[Rat]) -> BigRational {
        if self.den != 0 {
            BigRational::new_raw(BigInt::from(self.num), BigInt::from(self.den))
        } else {
            pool[self.num as usize].to_big_rational()
        }
    }

    #[inline]
    pub fn intern(r: Rat, pool: &mut Vec<Rat>) -> Self {
        match r {
            Rat::Small(n, d) => Self { num: n, den: d },
            other => {
                let idx = pool.len() as i64;
                pool.push(other);
                Self { num: idx, den: 0 }
            }
        }
    }

    #[inline]
    pub fn eq_exact(self, other: Self, pool: &[Rat]) -> bool {
        if self.den != 0 && other.den != 0 {
            self.num == other.num && self.den == other.den
        } else {
            self.to_rat(pool) == other.to_rat(pool)
        }
    }

    #[inline]
    pub fn eq_neg_exact(self, other: Self, pool: &[Rat]) -> bool {
        if self.den != 0 && other.den != 0 {
            self.den == other.den
                && match other.num.checked_neg() {
                    Some(neg) => self.num == neg,
                    None => false,
                }
        } else {
            self.to_rat(pool) == other.to_rat(pool).neg()
        }
    }
}

/// Compact 3-tier exact canonical rational number (`den > 0`, `gcd(|num|, den) == 1`).
///
/// - `Small(i64, u64)`: handles integers and <= 64-bit rationals inline (16 bytes).
/// - `Med(i128, u128)`: handles 65–127-bit dyadic/rational multipliers inline (zero heap alloc).
/// - `Big(Box<BigRational>)`: exact arbitrary-precision fallback for >127-bit rationals.
#[derive(Clone, Debug)]
pub enum Rat {
    Small(i64, u64),
    Med(i128, u128),
    Big(Box<BigRational>),
}

impl Default for Rat {
    #[inline]
    fn default() -> Self {
        Self::ZERO
    }
}

#[inline]
pub fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

#[inline]
pub fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    if a == 0 {
        return b;
    }
    if b == 0 {
        return a;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    loop {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
        if b == 0 {
            return a << shift;
        }
    }
}

#[inline]
pub fn lcm_u128_checked(a: u128, b: u128) -> Option<u128> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    if a == 1 {
        return Some(b);
    }
    if b == 1 {
        return Some(a);
    }
    // Fast path for powers of two (97% of real SCIP dual multipliers).
    if a.is_power_of_two() && b.is_power_of_two() {
        return Some(a.max(b));
    }
    let g = gcd_u128(a, b);
    (a / g).checked_mul(b)
}

impl Rat {
    pub const ZERO: Self = Self::Small(0, 1);
    pub const ONE: Self = Self::Small(1, 1);

    #[inline]
    pub fn from_i64(n: i64) -> Self {
        Self::Small(n, 1)
    }

    #[inline]
    pub fn from_i64_u64(num: i64, den: u64) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Self::ZERO);
        }
        if den == 1 {
            return Some(Self::Small(num, 1));
        }
        if den.is_power_of_two() {
            let tz = num
                .unsigned_abs()
                .trailing_zeros()
                .min(den.trailing_zeros());
            return Some(Self::Small(num >> tz, den >> tz));
        }
        let g = gcd_u64(num.unsigned_abs(), den);
        let n = if num == i64::MIN && g == 1 {
            return Some(Self::Med(num as i128, den as u128));
        } else {
            (num as i128 / g as i128) as i64
        };
        Some(Self::Small(n, den / g))
    }

    #[inline]
    pub fn from_i128_u128(num: i128, den: u128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Self::ZERO);
        }
        if den == 1 {
            if let Ok(n64) = i64::try_from(num) {
                return Some(Self::Small(n64, 1));
            }
            return Some(Self::Med(num, 1));
        }
        let (n, d) = if den.is_power_of_two() {
            let tz = num
                .unsigned_abs()
                .trailing_zeros()
                .min(den.trailing_zeros());
            (num >> tz, den >> tz)
        } else {
            let g = gcd_u128(num.unsigned_abs(), den);
            let mag = num.unsigned_abs() / g;
            let n = if num < 0 { -(mag as i128) } else { mag as i128 };
            (n, den / g)
        };
        if let (Ok(n64), Ok(d64)) = (i64::try_from(n), u64::try_from(d)) {
            Some(Self::Small(n64, d64))
        } else {
            Some(Self::Med(n, d))
        }
    }

    pub fn from_big(r: BigRational) -> Self {
        if r.is_zero() {
            return Self::ZERO;
        }
        let (n, d) = r.into_raw();
        if let (Some(n64), Some(d64)) = (n.to_i64(), d.to_u64()) {
            return Self::Small(n64, d64);
        }
        if let (Some(n128), Some(d128)) = (n.to_i128(), d.to_u128()) {
            return Self::Med(n128, d128);
        }
        Self::Big(Box::new(BigRational::new_raw(n, d)))
    }

    #[inline]
    pub fn is_zero(&self) -> bool {
        match self {
            Self::Small(n, _) => *n == 0,
            Self::Med(n, _) => *n == 0,
            Self::Big(b) => b.is_zero(),
        }
    }

    #[inline]
    pub fn is_integer(&self) -> bool {
        match self {
            Self::Small(_, d) => *d == 1,
            Self::Med(_, d) => *d == 1,
            Self::Big(b) => b.is_integer(),
        }
    }

    #[inline]
    pub fn signum(&self) -> i8 {
        match self {
            Self::Small(n, _) => {
                if *n > 0 {
                    1
                } else if *n < 0 {
                    -1
                } else {
                    0
                }
            }
            Self::Med(n, _) => {
                if *n > 0 {
                    1
                } else if *n < 0 {
                    -1
                } else {
                    0
                }
            }
            Self::Big(b) => {
                if b.is_positive() {
                    1
                } else if b.is_negative() {
                    -1
                } else {
                    0
                }
            }
        }
    }

    #[inline]
    pub fn as_i128_pair(&self) -> Option<(i128, u128)> {
        match self {
            Self::Small(n, d) => Some((*n as i128, *d as u128)),
            Self::Med(n, d) => Some((*n, *d)),
            Self::Big(_) => None,
        }
    }

    pub fn to_big_rational(&self) -> BigRational {
        match self {
            Self::Small(n, d) => BigRational::new_raw(BigInt::from(*n), BigInt::from(*d)),
            Self::Med(n, d) => BigRational::new_raw(BigInt::from(*n), BigInt::from(*d)),
            Self::Big(b) => (**b).clone(),
        }
    }

    pub fn neg(&self) -> Self {
        match self {
            Self::Small(n, d) => match n.checked_neg() {
                Some(neg) => Self::Small(neg, *d),
                None => Self::Med(-(*n as i128), *d as u128),
            },
            Self::Med(n, d) => match n.checked_neg() {
                Some(neg) => Self::Med(neg, *d),
                None => Self::from_big(-self.to_big_rational()),
            },
            Self::Big(b) => Self::Big(Box::new(-(**b).clone())),
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        if let (Some((n1, d1)), Some((n2, d2))) = (self.as_i128_pair(), rhs.as_i128_pair()) {
            if d1 == d2 {
                if let Some(s) = n1.checked_add(n2)
                    && let Some(r) = Self::from_i128_u128(s, d1)
                {
                    return r;
                }
            } else if let Some(l) = lcm_u128_checked(d1, d2)
                && let (Ok(s1), Ok(s2)) = (i128::try_from(l / d1), i128::try_from(l / d2))
                && let (Some(t1), Some(t2)) = (n1.checked_mul(s1), n2.checked_mul(s2))
                && let Some(s) = t1.checked_add(t2)
                && let Some(r) = Self::from_i128_u128(s, l)
            {
                return r;
            }
        }
        Self::from_big(self.to_big_rational() + rhs.to_big_rational())
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.neg())
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        if let (Some((n1, d1)), Some((n2, d2))) = (self.as_i128_pair(), rhs.as_i128_pair()) {
            let g1 = gcd_u128(n1.unsigned_abs(), d2);
            let g2 = gcd_u128(n2.unsigned_abs(), d1);
            let a_u = n1.unsigned_abs() / g1;
            let b_u = n2.unsigned_abs() / g2;
            if let (Ok(a_i), Ok(b_i)) = (i128::try_from(a_u), i128::try_from(b_u)) {
                let a = if n1 < 0 { -a_i } else { a_i };
                let b = if n2 < 0 { -b_i } else { b_i };
                let da = d1 / g2;
                let db = d2 / g1;
                if let (Some(num), Some(den)) = (a.checked_mul(b), da.checked_mul(db))
                    && let Some(r) = Self::from_i128_u128(num, den)
                {
                    return r;
                }
            }
        }
        Self::from_big(self.to_big_rational() * rhs.to_big_rational())
    }

    pub fn div(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        if let (Some((n1, d1)), Some((n2, d2))) = (self.as_i128_pair(), rhs.as_i128_pair()) {
            let neg = (n1 < 0) ^ (n2 < 0);
            let a = n1.unsigned_abs();
            let b = n2.unsigned_abs();
            let g1 = gcd_u128(a, b);
            let g2 = gcd_u128(d1, d2);
            let num_u = (a / g1).checked_mul(d2 / g2);
            let den_u = (d1 / g2).checked_mul(b / g1);
            if let (Some(nu), Some(du)) = (num_u, den_u)
                && nu <= i128::MAX as u128
            {
                let ni = if neg { -(nu as i128) } else { nu as i128 };
                if let Some(r) = Self::from_i128_u128(ni, du) {
                    return Some(r);
                }
            }
        }
        Some(Self::from_big(
            self.to_big_rational() / rhs.to_big_rational(),
        ))
    }

    pub fn floor(&self) -> Self {
        match self {
            Self::Small(n, d) if *d == 1 => Self::Small(*n, 1),
            Self::Small(n, d) => {
                let d128 = *d as i128;
                let n128 = *n as i128;
                let q = n128.div_euclid(d128);
                Self::from_i128_u128(q, 1)
                    .unwrap_or_else(|| Self::from_big(self.to_big_rational().floor()))
            }
            Self::Med(n, d) if *d == 1 => Self::Med(*n, 1),
            Self::Med(n, d) if *d <= i128::MAX as u128 => {
                let q = n.div_euclid(*d as i128);
                Self::from_i128_u128(q, 1)
                    .unwrap_or_else(|| Self::from_big(self.to_big_rational().floor()))
            }
            _ => Self::from_big(self.to_big_rational().floor()),
        }
    }

    pub fn ceil(&self) -> Self {
        self.neg().floor().neg()
    }
}

impl PartialEq for Rat {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Rat {}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> Ordering {
        if let (Some((n1, d1)), Some((n2, d2))) = (self.as_i128_pair(), other.as_i128_pair()) {
            if d1 == d2 {
                return n1.cmp(&n2);
            }
            let s1 = n1.signum();
            let s2 = n2.signum();
            if s1 != s2 {
                return s1.cmp(&s2);
            }
            if let (Some(lhs), Some(rhs)) = (
                n1.unsigned_abs().checked_mul(d2),
                n2.unsigned_abs().checked_mul(d1),
            ) {
                return if s1 >= 0 {
                    lhs.cmp(&rhs)
                } else {
                    rhs.cmp(&lhs)
                };
            }
        }
        self.to_big_rational().cmp(&other.to_big_rational())
    }
}

#[inline]
fn parse_u64_digits(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    let mut acc: u64 = 0;
    for &b in bytes {
        let d = b.wrapping_sub(b'0');
        if d > 9 {
            return None;
        }
        acc = acc.checked_mul(10)?.checked_add(d as u64)?;
    }
    Some(acc)
}

#[inline]
fn parse_u128_digits(bytes: &[u8]) -> Option<u128> {
    if bytes.is_empty() {
        return None;
    }
    let mut acc: u128 = 0;
    for &b in bytes {
        let d = b.wrapping_sub(b'0');
        if d > 9 {
            return None;
        }
        acc = acc.checked_mul(10)?.checked_add(d as u128)?;
    }
    Some(acc)
}

fn parse_biguint_digits(bytes: &[u8]) -> Option<BigUint> {
    if bytes.is_empty() {
        return None;
    }
    for &b in bytes {
        if !b.is_ascii_digit() {
            return None;
        }
    }
    BigUint::parse_bytes(bytes, 10)
}

/// Fast, strict VIPR rational parser supporting integers (`-42`), fractions (`-3/18014398509481984`),
/// and finite decimals (`-0.5`, `12.345`), canonicalizing on parse.
pub fn parse_rat_bytes(tok: &[u8]) -> Option<Rat> {
    if tok.is_empty() {
        return None;
    }
    let (neg, body) = match tok[0] {
        b'-' => (true, &tok[1..]),
        b'+' => (false, &tok[1..]),
        _ => (false, tok),
    };
    if body.is_empty() {
        return None;
    }

    // Fast scan for `/` or `.`
    let mut slash_pos = None;
    let mut dot_pos = None;
    for (idx, &b) in body.iter().enumerate() {
        if b == b'/' {
            if slash_pos.is_some() || dot_pos.is_some() {
                return None;
            }
            slash_pos = Some(idx);
        } else if b == b'.' {
            if dot_pos.is_some() || slash_pos.is_some() {
                return None;
            }
            dot_pos = Some(idx);
        } else if !b.is_ascii_digit() {
            return None;
        }
    }

    if let Some(sp) = slash_pos {
        let num_b = &body[..sp];
        let den_b = &body[sp + 1..];
        if num_b.is_empty() || den_b.is_empty() {
            return None;
        }
        // Hot path: <= 18 digits fits in u64 (fast SWAR-friendly path)
        if num_b.len() <= 18 && den_b.len() <= 18 {
            let n = parse_u64_digits(num_b)?;
            let d = parse_u64_digits(den_b)?;
            if d == 0 {
                return None;
            }
            let ni = if neg { -(n as i64) } else { n as i64 };
            return Rat::from_i64_u64(ni, d);
        }
        if let (Some(n), Some(d)) = (parse_u128_digits(num_b), parse_u128_digits(den_b)) {
            if d == 0 {
                return None;
            }
            if n <= i128::MAX as u128 {
                let ni = if neg { -(n as i128) } else { n as i128 };
                return Rat::from_i128_u128(ni, d);
            }
        }
        let nb = parse_biguint_digits(num_b)?;
        let db = parse_biguint_digits(den_b)?;
        if db.is_zero() {
            return None;
        }
        let sign = if nb.is_zero() {
            Sign::NoSign
        } else if neg {
            Sign::Minus
        } else {
            Sign::Plus
        };
        let n_big = BigInt::from_biguint(sign, nb);
        let d_big = BigInt::from_biguint(Sign::Plus, db);
        return Some(Rat::from_big(BigRational::new(n_big, d_big)));
    }

    if let Some(dp) = dot_pos {
        let int_b = &body[..dp];
        let frac_b = &body[dp + 1..];
        if int_b.is_empty() && frac_b.is_empty() {
            return None;
        }
        // Combine integer and fractional digits
        let mut combined = Vec::with_capacity(int_b.len() + frac_b.len());
        combined.extend_from_slice(int_b);
        combined.extend_from_slice(frac_b);
        let frac_len = frac_b.len();
        if let Some(n) = parse_u128_digits(&combined)
            && frac_len <= 38
            && n <= i128::MAX as u128
            && let Some(den) = 10u128.checked_pow(frac_len as u32)
        {
            let ni = if neg { -(n as i128) } else { n as i128 };
            return Rat::from_i128_u128(ni, den);
        }
        let nb = parse_biguint_digits(&combined)?;
        let sign = if nb.is_zero() {
            Sign::NoSign
        } else if neg {
            Sign::Minus
        } else {
            Sign::Plus
        };
        let n_big = BigInt::from_biguint(sign, nb);
        let d_big = BigInt::from(10u32).pow(frac_len as u32);
        return Some(Rat::from_big(BigRational::new(n_big, d_big)));
    }

    // Plain integer
    if body.len() <= 18 {
        let n = parse_u64_digits(body)?;
        let ni = if neg { -(n as i64) } else { n as i64 };
        return Some(Rat::Small(ni, 1));
    }
    if let Some(n) = parse_u128_digits(body) {
        if !neg && n <= i128::MAX as u128 {
            return Rat::from_i128_u128(n as i128, 1);
        }
        if neg && n <= (i128::MAX as u128) {
            return Rat::from_i128_u128(-(n as i128), 1);
        }
    }
    let nb = parse_biguint_digits(body)?;
    let sign = if nb.is_zero() {
        Sign::NoSign
    } else if neg {
        Sign::Minus
    } else {
        Sign::Plus
    };
    let n_big = BigInt::from_biguint(sign, nb);
    Some(Rat::from_big(BigRational::new_raw(n_big, BigInt::one())))
}

/// Fast strict non-negative `usize` parser.
#[inline]
pub fn parse_usize_bytes(tok: &[u8]) -> Option<usize> {
    if tok.is_empty() {
        return None;
    }
    let mut acc: usize = 0;
    for &b in tok {
        let d = b.wrapping_sub(b'0');
        if d > 9 {
            return None;
        }
        acc = acc.checked_mul(10)?.checked_add(d as usize)?;
    }
    Some(acc)
}

/// Fast strict signed `i64` parser (for `max_ref_idx` which may be `-1`).
#[inline]
pub fn parse_i64_bytes(tok: &[u8]) -> Option<i64> {
    if tok.is_empty() {
        return None;
    }
    let (neg, body) = if tok[0] == b'-' {
        (true, &tok[1..])
    } else {
        (false, tok)
    };
    let v = parse_u64_digits(body)?;
    if neg {
        if v == (i64::MAX as u64) + 1 {
            Some(i64::MIN)
        } else if v <= i64::MAX as u64 {
            Some(-(v as i64))
        } else {
            None
        }
    } else if v <= i64::MAX as u64 {
        Some(v as i64)
    } else {
        None
    }
}

/// Fast, strict VIPR rational parser directly producing a 16-byte `CompactRat`.
#[inline]
pub fn parse_compact_rat_bytes(tok: &[u8], pool: &mut Vec<Rat>) -> Option<CompactRat> {
    if tok.is_empty() {
        return None;
    }
    let (neg, body) = match tok[0] {
        b'-' => (true, &tok[1..]),
        b'+' => (false, &tok[1..]),
        _ => (false, tok),
    };
    if body.is_empty() {
        return None;
    }
    // Ultra-fast integer path (<= 18 digits, no `/` or `.`)
    if body.len() <= 18 {
        let mut acc: u64 = 0;
        let mut simple_int = true;
        for &b in body {
            let d = b.wrapping_sub(b'0');
            if d > 9 {
                simple_int = false;
                break;
            }
            acc = acc * 10 + d as u64;
        }
        if simple_int {
            let ni = if neg { -(acc as i64) } else { acc as i64 };
            return Some(CompactRat { num: ni, den: 1 });
        }
    }
    let r = parse_rat_bytes(tok)?;
    Some(CompactRat::intern(r, pool))
}

/// Exact zero-allocation `U256 * u128` checked multiplication (returns `None` on overflow past 256 bits).
#[inline]
pub fn mul_u256_u128_checked(a: vipr_rns::U256, b: u128) -> Option<vipr_rns::U256> {
    if b == 1 {
        return Some(a);
    }
    if b == 0 || a == vipr_rns::U256::ZERO {
        return Some(vipr_rns::U256::ZERO);
    }
    let b_lo = b as u64 as u128;
    let b_hi = (b >> 64) as u64 as u128;
    let mut out = [0u64; 4];

    // Multiply by b_lo
    let mut carry: u128 = 0;
    for (slot, &limb) in out.iter_mut().zip(a.limbs.iter()) {
        let prod = (limb as u128) * b_lo + carry;
        *slot = prod as u64;
        carry = prod >> 64;
    }
    if carry != 0 {
        return None;
    }

    // Multiply by b_hi << 64
    if b_hi != 0 {
        if a.limbs[3] != 0 {
            return None;
        }
        let mut carry2: u128 = 0;
        for (slot, &limb) in out[1..4].iter_mut().zip(a.limbs[0..3].iter()) {
            let prod = (limb as u128) * b_hi + (*slot as u128) + carry2;
            *slot = prod as u64;
            carry2 = prod >> 64;
        }
        if carry2 != 0 {
            return None;
        }
    }

    Some(vipr_rns::U256 { limbs: out })
}

/// Exact integer floor/ceil of `(-1)^neg * mag / den` where `mag: U256` and `den: u128 > 0`.
pub fn div_floor_u256_u128(neg: bool, mag: vipr_rns::U256, den: u128) -> BigInt {
    let mut bytes = [0u8; 32];
    for i in 0..4 {
        bytes[i * 8..(i + 1) * 8].copy_from_slice(&mag.limbs[i].to_le_bytes());
    }
    let n = BigInt::from_bytes_le(if neg { Sign::Minus } else { Sign::Plus }, &bytes);
    let d = BigInt::from(den);
    n.div_floor(&d)
}

#[cfg(test)]
mod tests {
    use super::*;
    use vipr_rns::U256;

    #[test]
    fn test_compact_rat_size_and_roundtrip() {
        assert_eq!(std::mem::size_of::<CompactRat>(), 16);
        let mut pool = Vec::new();
        let a = parse_compact_rat_bytes(b"-42", &mut pool).unwrap();
        assert!(!a.is_pooled());
        assert_eq!(a.as_i128_pair(&pool), Some((-42, 1)));
        let b = parse_compact_rat_bytes(b"12345678901234567890123456789/1024", &mut pool).unwrap();
        assert!(b.is_pooled());
        assert_eq!(pool.len(), 1);
        assert_eq!(
            b.as_i128_pair(&pool),
            Some((12345678901234567890123456789i128, 1024))
        );
    }

    #[test]
    fn test_mul_u256_u128_checked_matches_biguint() {
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next_u64 = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..2000 {
            let limbs = [next_u64(), next_u64(), next_u64() & 0xffff, 0];
            let a = U256 { limbs };
            let b = ((next_u64() as u128) << 32) ^ (next_u64() as u128);
            let mut bytes = [0u8; 32];
            for i in 0..4 {
                bytes[i * 8..(i + 1) * 8].copy_from_slice(&limbs[i].to_le_bytes());
            }
            let expected = BigUint::from_bytes_le(&bytes) * BigUint::from(b);
            let got = mul_u256_u128_checked(a, b);
            if expected.bits() > 256 {
                assert!(got.is_none());
            } else {
                let g = got.expect("should fit in 256 bits");
                let mut gbytes = [0u8; 32];
                for i in 0..4 {
                    gbytes[i * 8..(i + 1) * 8].copy_from_slice(&g.limbs[i].to_le_bytes());
                }
                assert_eq!(BigUint::from_bytes_le(&gbytes), expected);
            }
        }
        // Explicit overflow checks
        assert!(
            mul_u256_u128_checked(
                U256 {
                    limbs: [0, 0, 0, 1]
                },
                1u128 << 64
            )
            .is_none()
        );
        assert!(
            mul_u256_u128_checked(
                U256 {
                    limbs: [u64::MAX; 4]
                },
                2
            )
            .is_none()
        );
    }
}
