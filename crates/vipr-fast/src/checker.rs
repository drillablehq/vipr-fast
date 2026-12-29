use std::sync::atomic::{AtomicU64, Ordering};

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::Zero;
use rayon::prelude::*;
use smallvec::SmallVec;
use vipr_rns::{Rns4, U256};

use crate::parser::{Certificate, Reason, Rtp, Sense, WeakBounds};
use crate::rat::{CompactRat, Rat, div_floor_u256_u128, lcm_u128_checked, mul_u256_u128_checked};

pub type AsmSet = SmallVec<[u32; 4]>;

#[derive(Clone, Debug, Default)]
pub struct CheckStats {
    pub num_cons: usize,
    pub num_ders: usize,
    pub tier0_i128: u64,
    pub tier1_rns4: u64,
    pub tier2_big: u64,
    pub weak_completed: u64,
    pub uns_checked: u64,
    pub asm_count: u64,
    pub sol_cuts: u64,
}

#[inline]
fn is_absurdity_terms(vars: &[u32], sense: Sense, rhs: &Rat) -> bool {
    if !vars.is_empty() {
        return false;
    }
    match sense {
        Sense::Ge => rhs.signum() > 0,
        Sense::Le => rhs.signum() < 0,
        Sense::Eq => rhs.signum() != 0,
    }
}

#[inline]
fn is_absurdity_compact(vars: &[u32], sense: Sense, rhs: CompactRat, pool: &[Rat]) -> bool {
    if !vars.is_empty() {
        return false;
    }
    let s = rhs.signum(pool);
    match sense {
        Sense::Ge => s > 0,
        Sense::Le => s < 0,
        Sense::Eq => s != 0,
    }
}

fn terms_equal_compact(
    va: &[u32],
    ca: &[CompactRat],
    vb: &[u32],
    cb: &[CompactRat],
    pool: &[Rat],
) -> bool {
    if va.len() != vb.len() {
        return false;
    }
    for i in 0..va.len() {
        if va[i] != vb[i] || !ca[i].eq_exact(cb[i], pool) {
            return false;
        }
    }
    true
}

fn terms_negated_equal_compact(
    va: &[u32],
    ca: &[CompactRat],
    vb: &[u32],
    cb: &[CompactRat],
    pool: &[Rat],
) -> bool {
    if va.len() != vb.len() {
        return false;
    }
    for i in 0..va.len() {
        if va[i] != vb[i] || !ca[i].eq_neg_exact(cb[i], pool) {
            return false;
        }
    }
    true
}

#[derive(Copy, Clone)]
struct CompactRow<'a> {
    vars: &'a [u32],
    coeffs: &'a [CompactRat],
    sense: Sense,
    rhs: CompactRat,
}

fn dominates_compact_to_rat(
    derived: CompactRow<'_>,
    t_vars: &[u32],
    t_coeffs: &[CompactRat],
    t_sense: Sense,
    t_rhs: &Rat,
    pool: &[Rat],
) -> bool {
    if is_absurdity_compact(derived.vars, derived.sense, derived.rhs, pool) {
        return true;
    }
    if !terms_equal_compact(derived.vars, derived.coeffs, t_vars, t_coeffs, pool) {
        return false;
    }
    let dr = derived.rhs.to_rat(pool);
    match t_sense {
        Sense::Ge => matches!(derived.sense, Sense::Ge | Sense::Eq) && dr >= *t_rhs,
        Sense::Le => matches!(derived.sense, Sense::Le | Sense::Eq) && dr <= *t_rhs,
        Sense::Eq => derived.sense == Sense::Eq && dr == *t_rhs,
    }
}

fn dominates_compact(derived: CompactRow<'_>, target: CompactRow<'_>, pool: &[Rat]) -> bool {
    if is_absurdity_compact(derived.vars, derived.sense, derived.rhs, pool) {
        return true;
    }
    if !terms_equal_compact(
        derived.vars,
        derived.coeffs,
        target.vars,
        target.coeffs,
        pool,
    ) {
        return false;
    }
    let dr = derived.rhs.to_rat(pool);
    let tr = target.rhs.to_rat(pool);
    match target.sense {
        Sense::Ge => matches!(derived.sense, Sense::Ge | Sense::Eq) && dr >= tr,
        Sense::Le => matches!(derived.sense, Sense::Le | Sense::Eq) && dr <= tr,
        Sense::Eq => derived.sense == Sense::Eq && dr == tr,
    }
}

fn dominates_rat_to_compact(
    d_vars: &[u32],
    d_coeffs: &[Rat],
    d_sense: Sense,
    d_rhs: &Rat,
    target: CompactRow<'_>,
    pool: &[Rat],
) -> bool {
    if is_absurdity_terms(d_vars, d_sense, d_rhs) {
        return true;
    }
    if d_vars.len() != target.vars.len() {
        return false;
    }
    for i in 0..d_vars.len() {
        if d_vars[i] != target.vars[i] || d_coeffs[i] != target.coeffs[i].to_rat(pool) {
            return false;
        }
    }
    let tr = target.rhs.to_rat(pool);
    match target.sense {
        Sense::Ge => matches!(d_sense, Sense::Ge | Sense::Eq) && *d_rhs >= tr,
        Sense::Le => matches!(d_sense, Sense::Le | Sense::Eq) && *d_rhs <= tr,
        Sense::Eq => d_sense == Sense::Eq && *d_rhs == tr,
    }
}

fn is_integral_form_compact(
    vars: &[u32],
    coeffs: &[CompactRat],
    is_int: &[bool],
    pool: &[Rat],
) -> bool {
    for i in 0..vars.len() {
        let c = coeffs[i];
        if !c.is_zero() {
            let v = vars[i] as usize;
            if v >= is_int.len() || !is_int[v] || !c.is_integer(pool) {
                return false;
            }
        }
    }
    true
}

fn is_integral_form_rat(vars: &[u32], coeffs: &[Rat], is_int: &[bool]) -> bool {
    for i in 0..vars.len() {
        if !coeffs[i].is_zero() {
            let v = vars[i] as usize;
            if v >= is_int.len() || !is_int[v] || !coeffs[i].is_integer() {
                return false;
            }
        }
    }
    true
}

/// Enforce VIPR spec final-use hint (`max_ref_idx >= 0` forbids later rows from referencing it).
#[inline]
fn check_max_ref_hint(
    cert: &Certificate,
    ref_row: usize,
    cur_row_idx: usize,
) -> Result<(), String> {
    if ref_row >= cert.num_cons {
        let hint = cert.ders[ref_row - cert.num_cons].max_ref_idx;
        if hint >= 0 && (cur_row_idx as i64) > hint {
            return Err(format!(
                "DER {cur_row_idx}: references row {ref_row} past its final-use hint {hint}"
            ));
        }
    }
    Ok(())
}

fn verify_solutions(cert: &Certificate) -> Result<Option<Rat>, String> {
    if cert.solutions.is_empty() {
        return Ok(None);
    }
    let pool = &cert.rat_pool;
    let mut vals = vec![Rat::ZERO; cert.num_vars];
    let mut touched = Vec::new();
    let mut best_obj: Option<Rat> = None;

    for (si, sol) in cert.solutions.iter().enumerate() {
        let (sv, sc) = cert.sol_slice(sol);
        for i in 0..sv.len() {
            let v = sv[i] as usize;
            if cert.is_int[v] && !sc[i].is_integer(pool) {
                return Err(format!(
                    "SOL {si}: non-integer value for integer variable {v}"
                ));
            }
            vals[v] = sc[i].to_rat(pool);
            touched.push(v);
        }

        // Check all original constraints `0..num_cons`
        for ci in 0..cert.num_cons {
            let row = &cert.rows[ci];
            let (tv, tc) = cert.row_terms(ci);
            let mut lhs = Rat::ZERO;
            for i in 0..tv.len() {
                let x = &vals[tv[i] as usize];
                if !x.is_zero() {
                    lhs = lhs.add(&tc[i].to_rat(pool).mul(x));
                }
            }
            let rhs = row.rhs.to_rat(pool);
            let ok = match row.sense {
                Sense::Le => lhs <= rhs,
                Sense::Ge => lhs >= rhs,
                Sense::Eq => lhs == rhs,
            };
            if !ok {
                return Err(format!("SOL {si}: violates original constraint {ci}"));
            }
        }

        // Evaluate objective
        let mut obj = Rat::ZERO;
        for i in 0..cert.obj_vars.len() {
            let x = &vals[cert.obj_vars[i] as usize];
            if !x.is_zero() {
                obj = obj.add(&cert.obj_coeffs[i].to_rat(pool).mul(x));
            }
        }
        best_obj = Some(match best_obj {
            None => obj,
            Some(prev) => {
                if (cert.is_min && obj < prev) || (!cert.is_min && obj > prev) {
                    obj
                } else {
                    prev
                }
            }
        });

        for &v in &touched {
            vals[v] = Rat::ZERO;
        }
        touched.clear();
    }

    Ok(best_obj)
}

fn verify_disjunction(cert: &Certificate, asm1: usize, asm2: usize) -> Result<(), String> {
    if asm1 < cert.num_cons || asm2 < cert.num_cons {
        return Err("uns references non-derived constraint as assumption".to_string());
    }
    if !matches!(cert.ders[asm1 - cert.num_cons].reason, Reason::Asm)
        || !matches!(cert.ders[asm2 - cert.num_cons].reason, Reason::Asm)
    {
        return Err("uns references non-asm derivation as assumption".to_string());
    }
    let pool = &cert.rat_pool;
    let r1 = &cert.rows[asm1];
    let r2 = &cert.rows[asm2];
    let (v1, c1) = cert.row_terms(asm1);
    let (v2, c2) = cert.row_terms(asm2);

    if !is_integral_form_compact(v1, c1, &cert.is_int, pool)
        || !is_integral_form_compact(v2, c2, &cert.is_int, pool)
    {
        return Err(
            "uns assumption has non-integer coefficient or continuous variable".to_string(),
        );
    }
    if !r1.rhs.is_integer(pool) || !r2.rhs.is_integer(pool) {
        return Err("uns assumption has non-integer RHS".to_string());
    }

    let rhs1 = r1.rhs.to_rat(pool);
    let rhs2 = r2.rhs.to_rat(pool);

    // Standard form: same LHS, one L (<= b) and one G (>= b + 1)
    if terms_equal_compact(v1, c1, v2, c2, pool) {
        let valid = match (r1.sense, r2.sense) {
            (Sense::Le, Sense::Ge) => rhs2 == rhs1.add(&Rat::ONE),
            (Sense::Ge, Sense::Le) => rhs1 == rhs2.add(&Rat::ONE),
            _ => false,
        };
        if valid {
            return Ok(());
        }
    }
    // Negated form: a1 = -a2, both L (b1 + b2 == -1) or both G (b1 + b2 == 1)
    if terms_negated_equal_compact(v1, c1, v2, c2, pool) {
        let sum = rhs1.add(&rhs2);
        let valid = match (r1.sense, r2.sense) {
            (Sense::Le, Sense::Le) => sum == Rat::from_i64(-1),
            (Sense::Ge, Sense::Ge) => sum == Rat::ONE,
            _ => false,
        };
        if valid {
            return Ok(());
        }
    }
    Err(format!(
        "uns assumptions ({asm1}, {asm2}) do not form a valid integer disjunction"
    ))
}

fn union_asm_into(dst: &mut AsmSet, src: &[u32], exclude: Option<u32>) {
    for &a in src {
        if Some(a) == exclude {
            continue;
        }
        if let Err(pos) = dst.binary_search(&a) {
            dst.insert(pos, a);
        }
    }
}

fn is_bound_kind(sense: Sense, coeff_sign: i8, is_upper: bool) -> bool {
    if !is_upper {
        (sense == Sense::Ge && coeff_sign > 0) || (sense == Sense::Le && coeff_sign < 0)
    } else {
        (sense == Sense::Le && coeff_sign > 0) || (sense == Sense::Ge && coeff_sign < 0)
    }
}

/// Global single-variable bound index for VIPR v1.1 `lin weak` completion.
struct GlobalBoundTable {
    by_var: Vec<Vec<(u32, CompactRat)>>,
}

impl GlobalBoundTable {
    fn build(cert: &Certificate) -> Self {
        let mut by_var = vec![Vec::new(); cert.num_vars];
        for (row_idx, row) in cert.rows.iter().enumerate() {
            if !row.is_global_scope {
                continue;
            }
            let (tv, tc) = cert.row_terms(row_idx);
            if tv.len() == 1 && !tc[0].is_zero() {
                by_var[tv[0] as usize].push((row_idx as u32, tc[0]));
            }
        }
        Self { by_var }
    }

    fn find_global(
        &self,
        cert: &Certificate,
        cur_row_idx: usize,
        var: usize,
        is_upper: bool,
    ) -> Option<usize> {
        let pool = &cert.rat_pool;
        let mut best: Option<(usize, Rat)> = None;
        for &(r_idx, coeff_c) in &self.by_var[var] {
            let ri = r_idx as usize;
            if ri >= cur_row_idx {
                break;
            }
            let row = &cert.rows[ri];
            if is_bound_kind(row.sense, coeff_c.signum(pool), is_upper)
                && let Some(val) = row.rhs.to_rat(pool).div(&coeff_c.to_rat(pool))
            {
                let better = match &best {
                    None => true,
                    Some((_, cur_val)) => {
                        if !is_upper {
                            val > *cur_val
                        } else {
                            val < *cur_val
                        }
                    }
                };
                if better {
                    best = Some((ri, val));
                }
            }
        }
        best.map(|(ri, _)| ri)
    }

    fn find_weak_bound(
        &self,
        cert: &Certificate,
        cur_row_idx: usize,
        bounds: &WeakBounds,
        var: usize,
        is_upper: bool,
    ) -> Option<usize> {
        let pool = &cert.rat_pool;
        if let WeakBounds::Local(bs) = bounds {
            for b in bs {
                if b.is_upper == is_upper && b.var as usize == var {
                    let ri = b.row as usize;
                    if ri >= cur_row_idx {
                        return None;
                    }
                    let row = &cert.rows[ri];
                    let (tv, tc) = cert.row_terms(ri);
                    if tv.len() == 1
                        && tv[0] as usize == var
                        && is_bound_kind(row.sense, tc[0].signum(pool), is_upper)
                        && row.rhs.to_rat(pool) == tc[0].to_rat(pool).mul(&b.value)
                    {
                        return Some(ri);
                    } else {
                        return None;
                    }
                }
            }
        }
        self.find_global(cert, cur_row_idx, var, is_upper)
    }
}

struct CompletedWeak {
    rows: Vec<u32>,
    coeffs: Vec<Rat>,
}

/// Complete a VIPR v1.1 `lin weak` combination into explicit `(rows, coeffs)`.
fn complete_lin_weak(
    cert: &Certificate,
    gbounds: &GlobalBoundTable,
    cur_row_idx: usize,
    bounds: &WeakBounds,
    base_rows: &[u32],
    base_coeffs: &[CompactRat],
) -> CompletedWeak {
    let pool = &cert.rat_pool;
    let target = &cert.rows[cur_row_idx];
    let (tv, tc) = cert.row_terms(cur_row_idx);

    let mut acc: std::collections::BTreeMap<u32, Rat> = std::collections::BTreeMap::new();
    for i in 0..base_rows.len() {
        let mc = base_coeffs[i].to_rat(pool);
        let (rv, rc) = cert.row_terms(base_rows[i] as usize);
        for j in 0..rv.len() {
            let prod = mc.mul(&rc[j].to_rat(pool));
            let entry = acc.entry(rv[j]).or_insert(Rat::ZERO);
            *entry = entry.add(&prod);
        }
    }
    let mut deltas: std::collections::BTreeMap<u32, Rat> = std::collections::BTreeMap::new();
    for i in 0..tv.len() {
        deltas.insert(tv[i], tc[i].to_rat(pool));
    }
    for (v, c) in acc {
        let entry = deltas.entry(v).or_insert(Rat::ZERO);
        *entry = entry.sub(&c);
    }

    let mut out_rows = base_rows.to_vec();
    let mut out_coeffs: Vec<Rat> = base_coeffs.iter().map(|c| c.to_rat(pool)).collect();

    for (v, delta) in deltas {
        if delta.is_zero() {
            continue;
        }
        let is_upper = match target.sense {
            Sense::Le => delta.signum() > 0,
            Sense::Ge => delta.signum() < 0,
            Sense::Eq => continue,
        };
        if let Some(row_idx) =
            gbounds.find_weak_bound(cert, cur_row_idx, bounds, v as usize, is_upper)
        {
            let (_, rc) = cert.row_terms(row_idx);
            if let Some(&coeff) = rc.first()
                && let Some(mult) = delta.div(&coeff.to_rat(pool))
                && !mult.is_zero()
            {
                out_rows.push(row_idx as u32);
                out_coeffs.push(mult);
            }
        }
    }
    CompletedWeak {
        rows: out_rows,
        coeffs: out_coeffs,
    }
}

/// Reusable per-thread dense scratchpad (zero heap allocations per derivation).
struct Scratch {
    acc_i128: Vec<i128>,
    acc_rns: Vec<Rns4>,
    l1_bound: Vec<U256>,
    mark: Vec<u32>,
    epoch: u32,
    touched: Vec<u32>,
}

impl Scratch {
    fn new(num_vars: usize) -> Self {
        Self {
            acc_i128: vec![0; num_vars],
            acc_rns: vec![Rns4::ZERO; num_vars],
            l1_bound: vec![U256::ZERO; num_vars],
            mark: vec![0; num_vars],
            epoch: 0,
            touched: Vec::with_capacity(64),
        }
    }

    #[inline]
    fn next_epoch(&mut self) {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.mark.fill(0);
            self.epoch = 1;
        }
        self.touched.clear();
    }
}

/// Multiplier view abstracting over SoA `CompactRat` slices and completed `lin weak` `Rat` slices.
#[derive(Copy, Clone)]
enum MultSource<'a> {
    Compact(&'a [u32], &'a [CompactRat]),
    Owned(&'a [u32], &'a [Rat]),
}

impl<'a> MultSource<'a> {
    #[inline(always)]
    fn len(self) -> usize {
        match self {
            Self::Compact(r, _) => r.len(),
            Self::Owned(r, _) => r.len(),
        }
    }

    #[inline(always)]
    fn row(self, i: usize) -> u32 {
        match self {
            Self::Compact(r, _) | Self::Owned(r, _) => r[i],
        }
    }

    #[inline(always)]
    fn signum(self, i: usize, pool: &[Rat]) -> i8 {
        match self {
            Self::Compact(_, c) => c[i].signum(pool),
            Self::Owned(_, c) => c[i].signum(),
        }
    }

    #[inline(always)]
    fn as_i128_pair(self, i: usize, pool: &[Rat]) -> Option<(i128, u128)> {
        match self {
            Self::Compact(_, c) => c[i].as_i128_pair(pool),
            Self::Owned(_, c) => c[i].as_i128_pair(),
        }
    }

    #[inline]
    fn to_big_rational(self, i: usize, pool: &[Rat]) -> BigRational {
        match self {
            Self::Compact(_, c) => c[i].to_big_rational(pool),
            Self::Owned(_, c) => c[i].to_big_rational(),
        }
    }
}

/// Determine combined sense for a linear combination, rejecting unsuitable sign mixes.
#[inline]
fn check_suitable_sense(cert: &Certificate, mults: MultSource<'_>) -> Result<Sense, String> {
    let pool = &cert.rat_pool;
    let mut comb_sign: i8 = 0;
    for i in 0..mults.len() {
        let ms = mults.signum(i, pool);
        if ms == 0 {
            continue;
        }
        let rs = cert.rows[mults.row(i) as usize].sense.sign();
        let prod = ms * rs;
        if prod != 0 {
            if comb_sign == 0 {
                comb_sign = prod;
            } else if comb_sign != prod {
                return Err("unsuitable linear combination signs".to_string());
            }
        }
    }
    Ok(if comb_sign > 0 {
        Sense::Ge
    } else if comb_sign < 0 {
        Sense::Le
    } else {
        Sense::Eq
    })
}

/// Tier 0: Exact checked `i128` integer fast path (all denominators == 1).
fn try_verify_tier0_i128(
    cert: &Certificate,
    cur_row_idx: usize,
    mults: MultSource<'_>,
    comb_sense: Sense,
    is_rnd: bool,
    scratch: &mut Scratch,
) -> Option<Result<(), String>> {
    let pool = &cert.rat_pool;
    let target = &cert.rows[cur_row_idx];
    let (t_rhs_n, t_rhs_d) = target.rhs.as_i128_pair(pool)?;
    if t_rhs_d != 1 {
        return None;
    }

    scratch.next_epoch();
    let epoch = scratch.epoch;
    let mut rhs_acc: i128 = 0;

    for i in 0..mults.len() {
        let (mn, md) = mults.as_i128_pair(i, pool)?;
        if md != 1 {
            return None;
        }
        let m_row = mults.row(i) as usize;
        let row = &cert.rows[m_row];
        let (rn, rd) = row.rhs.as_i128_pair(pool)?;
        if rd != 1 {
            return None;
        }
        rhs_acc = rhs_acc.checked_add(mn.checked_mul(rn)?)?;
        let (tv, tc) = cert.row_terms(m_row);
        for j in 0..tv.len() {
            let (cn, cd) = tc[j].as_i128_pair(pool)?;
            if cd != 1 {
                return None;
            }
            let v = tv[j] as usize;
            let prod = mn.checked_mul(cn)?;
            if scratch.mark[v] != epoch {
                scratch.mark[v] = epoch;
                scratch.acc_i128[v] = prod;
                scratch.touched.push(tv[j]);
            } else {
                scratch.acc_i128[v] = scratch.acc_i128[v].checked_add(prod)?;
            }
        }
    }

    if is_rnd {
        for &v in &scratch.touched {
            if scratch.acc_i128[v as usize] != 0 && !cert.is_int[v as usize] {
                return Some(Err(format!(
                    "DER {cur_row_idx}: rnd over continuous variable {v}"
                )));
            }
        }
    }

    let mut all_zero = true;
    for &v in &scratch.touched {
        if scratch.acc_i128[v as usize] != 0 {
            all_zero = false;
            break;
        }
    }
    if all_zero {
        let absurd = match comb_sense {
            Sense::Ge => rhs_acc > 0,
            Sense::Le => rhs_acc < 0,
            Sense::Eq => rhs_acc != 0,
        };
        if absurd {
            return Some(Ok(()));
        }
    }

    let (tv, tc) = cert.row_terms(cur_row_idx);
    for j in 0..tv.len() {
        let (cn, cd) = tc[j].as_i128_pair(pool)?;
        if cd != 1 {
            return None;
        }
        let v = tv[j] as usize;
        if scratch.mark[v] != epoch {
            if cn != 0 {
                return Some(Err(format!("DER {cur_row_idx}: LHS mismatch on var {v}")));
            }
        } else {
            let diff = scratch.acc_i128[v].checked_sub(cn)?;
            if diff != 0 {
                return Some(Err(format!("DER {cur_row_idx}: LHS mismatch on var {v}")));
            }
            scratch.acc_i128[v] = 0;
        }
    }
    for &v in &scratch.touched {
        if scratch.acc_i128[v as usize] != 0 {
            return Some(Err(format!(
                "DER {cur_row_idx}: residual nonzero LHS on var {v}"
            )));
        }
    }

    let ok = match target.sense {
        Sense::Ge => matches!(comb_sense, Sense::Ge | Sense::Eq) && rhs_acc >= t_rhs_n,
        Sense::Le => matches!(comb_sense, Sense::Le | Sense::Eq) && rhs_acc <= t_rhs_n,
        Sense::Eq => comb_sense == Sense::Eq && rhs_acc == t_rhs_n,
    };
    if ok {
        Some(Ok(()))
    } else {
        Some(Err(format!(
            "DER {cur_row_idx}: RHS dominance failed (derived={rhs_acc}, target={t_rhs_n})"
        )))
    }
}

/// Tier 1: Lean-4-certified 4-prime 62-bit RNS (`248`-bit exact dynamic range)
/// with exact `U256` `L1` overflow-bound guard (`< 2^246`).
fn try_verify_tier1_rns4(
    cert: &Certificate,
    cur_row_idx: usize,
    mults: MultSource<'_>,
    comb_sense: Sense,
    is_rnd: bool,
    scratch: &mut Scratch,
) -> Option<Result<(), String>> {
    let pool = &cert.rat_pool;
    let target = &cert.rows[cur_row_idx];
    let (t_rhs_n, t_rhs_d) = target.rhs.as_i128_pair(pool)?;

    // 1. Exact common denominator for multipliers (`d_mult`) and referenced rows (`d_con`).
    let mut d_mult: u128 = 1;
    let mut d_con: u128 = 1;
    for i in 0..mults.len() {
        let (_, md) = mults.as_i128_pair(i, pool)?;
        d_mult = lcm_u128_checked(d_mult, md)?;
        let m_row = mults.row(i) as usize;
        let row = &cert.rows[m_row];
        let (_, rd) = row.rhs.as_i128_pair(pool)?;
        d_con = lcm_u128_checked(d_con, rd)?;
        let (_, tc) = cert.row_terms(m_row);
        for &c in tc {
            let (_, cd) = c.as_i128_pair(pool)?;
            d_con = lcm_u128_checked(d_con, cd)?;
        }
    }
    let d_comb = d_mult.checked_mul(d_con)?;
    let (t_vars, t_coeffs) = cert.row_terms(cur_row_idx);
    let d_tot = if is_rnd {
        d_comb
    } else {
        let mut dt = lcm_u128_checked(d_comb, t_rhs_d)?;
        for &c in t_coeffs {
            let (_, cd) = c.as_i128_pair(pool)?;
            dt = lcm_u128_checked(dt, cd)?;
        }
        dt
    };
    let comb_scale = d_tot / d_comb;
    let comb_scale_rns = Rns4::from_u128(comb_scale);

    scratch.next_epoch();
    let epoch = scratch.epoch;
    let mut rhs_rns = Rns4::ZERO;
    let mut rhs_l1 = U256::ZERO;

    // 2. Accumulate cleared-denominator linear combination in 4-prime 62-bit RNS + exact U256 L1 bound.
    for i in 0..mults.len() {
        let (mn, md) = mults.as_i128_pair(i, pool)?;
        let m_scaled = mn.checked_mul(i128::try_from(d_mult / md).ok()?)?;
        let m_abs = m_scaled.unsigned_abs();
        let m_rns = Rns4::from_i128(m_scaled);

        let m_row = mults.row(i) as usize;
        let row = &cert.rows[m_row];
        let (rn, rd) = row.rhs.as_i128_pair(pool)?;
        let r_scaled = rn.checked_mul(i128::try_from(d_con / rd).ok()?)?;
        rhs_rns = rhs_rns.fmadd(m_rns, Rns4::from_i128(r_scaled));
        rhs_l1 = rhs_l1.checked_add(U256::mul_u128(m_abs, r_scaled.unsigned_abs()))?;
        if !rhs_l1.is_within_safe_rns_cap() {
            return None;
        }

        let (rv, rc) = cert.row_terms(m_row);
        for j in 0..rv.len() {
            let (cn, cd) = rc[j].as_i128_pair(pool)?;
            let c_scaled = cn.checked_mul(i128::try_from(d_con / cd).ok()?)?;
            let term_l1 = U256::mul_u128(m_abs, c_scaled.unsigned_abs());
            let term_rns = m_rns.mul(Rns4::from_i128(c_scaled));
            let v = rv[j] as usize;
            if scratch.mark[v] != epoch {
                scratch.mark[v] = epoch;
                scratch.acc_rns[v] = term_rns;
                scratch.l1_bound[v] = term_l1;
                scratch.touched.push(rv[j]);
            } else {
                scratch.acc_rns[v] = scratch.acc_rns[v].add(term_rns);
                scratch.l1_bound[v] = scratch.l1_bound[v].checked_add(term_l1)?;
            }
            if !scratch.l1_bound[v].is_within_safe_rns_cap() {
                return None;
            }
        }
    }

    // 3. Handle `rnd`
    if is_rnd {
        let mut all_zero = true;
        for &v in &scratch.touched {
            let vi = v as usize;
            let r = scratch.acc_rns[vi];
            if !r.is_zero() {
                all_zero = false;
                if !cert.is_int[vi] {
                    return Some(Err(format!(
                        "DER {cur_row_idx}: rnd over continuous variable {v}"
                    )));
                }
                let (neg, mag) = r.to_signed_u256();
                let mut bytes = [0u8; 32];
                for k in 0..4 {
                    bytes[k * 8..(k + 1) * 8].copy_from_slice(&mag.limbs[k].to_le_bytes());
                }
                let val_big = BigInt::from_bytes_le(
                    if neg {
                        num_bigint::Sign::Minus
                    } else {
                        num_bigint::Sign::Plus
                    },
                    &bytes,
                );
                let den_big = BigInt::from(d_comb);
                let (_, rem) = val_big.div_rem(&den_big);
                if !rem.is_zero() {
                    return Some(Err(format!(
                        "DER {cur_row_idx}: rnd non-integer coefficient on var {v}"
                    )));
                }
            }
        }

        let (rneg, rmag) = rhs_rns.to_signed_u256();
        let rounded_rhs: Rat = match comb_sense {
            Sense::Le => Rat::from_big(BigRational::from_integer(div_floor_u256_u128(
                rneg, rmag, d_comb,
            ))),
            Sense::Ge => {
                let neg_floor = div_floor_u256_u128(!rneg && rmag != U256::ZERO, rmag, d_comb);
                Rat::from_big(BigRational::from_integer(-neg_floor))
            }
            Sense::Eq => {
                let mut bytes = [0u8; 32];
                for k in 0..4 {
                    bytes[k * 8..(k + 1) * 8].copy_from_slice(&rmag.limbs[k].to_le_bytes());
                }
                let n = BigInt::from_bytes_le(
                    if rneg {
                        num_bigint::Sign::Minus
                    } else {
                        num_bigint::Sign::Plus
                    },
                    &bytes,
                );
                Rat::from_big(BigRational::new(n, BigInt::from(d_comb)))
            }
        };

        if all_zero {
            let absurd = match comb_sense {
                Sense::Ge => rounded_rhs.signum() > 0,
                Sense::Le => rounded_rhs.signum() < 0,
                Sense::Eq => rounded_rhs.signum() != 0,
            };
            if absurd {
                return Some(Ok(()));
            }
        }

        for j in 0..t_vars.len() {
            let (cn, cd) = t_coeffs[j].as_i128_pair(pool)?;
            if d_comb % cd != 0 {
                return Some(Err(format!(
                    "DER {cur_row_idx}: rnd target coeff denominator mismatch on var {}",
                    t_vars[j]
                )));
            }
            let c_scaled = cn.checked_mul(i128::try_from(d_comb / cd).ok()?)?;
            let v = t_vars[j] as usize;
            if scratch.mark[v] != epoch {
                if c_scaled != 0 {
                    return Some(Err(format!(
                        "DER {cur_row_idx}: rnd LHS mismatch on var {v}"
                    )));
                }
            } else {
                let bound =
                    scratch.l1_bound[v].checked_add(U256::from_u128(c_scaled.unsigned_abs()))?;
                if !bound.is_within_safe_rns_cap() {
                    return None;
                }
                let diff = scratch.acc_rns[v].sub(Rns4::from_i128(c_scaled));
                if !diff.is_zero() {
                    return Some(Err(format!(
                        "DER {cur_row_idx}: rnd LHS mismatch on var {v}"
                    )));
                }
                scratch.acc_rns[v] = Rns4::ZERO;
            }
        }
        for &v in &scratch.touched {
            if !scratch.acc_rns[v as usize].is_zero() {
                return Some(Err(format!(
                    "DER {cur_row_idx}: rnd residual nonzero LHS on var {v}"
                )));
            }
        }

        let target_rhs = target.rhs.to_rat(pool);
        let ok = match target.sense {
            Sense::Ge => matches!(comb_sense, Sense::Ge | Sense::Eq) && rounded_rhs >= target_rhs,
            Sense::Le => matches!(comb_sense, Sense::Le | Sense::Eq) && rounded_rhs <= target_rhs,
            Sense::Eq => comb_sense == Sense::Eq && rounded_rhs == target_rhs,
        };
        return if ok {
            Some(Ok(()))
        } else {
            Some(Err(format!("DER {cur_row_idx}: rnd RHS dominance failed")))
        };
    }

    // 4. `lin` check: absurdity check (exact since L1 < P/2).
    let mut all_zero = true;
    for &v in &scratch.touched {
        if !scratch.acc_rns[v as usize].is_zero() {
            all_zero = false;
            break;
        }
    }
    if all_zero {
        let s = rhs_rns.sign();
        let absurd = match comb_sense {
            Sense::Ge => s > 0,
            Sense::Le => s < 0,
            Sense::Eq => s != 0,
        };
        if absurd {
            return Some(Ok(()));
        }
    }

    // 5. Compare LHS against target scaled to common denominator `d_tot`.
    for j in 0..t_vars.len() {
        let (cn, cd) = t_coeffs[j].as_i128_pair(pool)?;
        let t_scaled = cn.checked_mul(i128::try_from(d_tot / cd).ok()?)?;
        let v = t_vars[j] as usize;
        if scratch.mark[v] != epoch {
            if t_scaled != 0 {
                return Some(Err(format!(
                    "DER {cur_row_idx}: lin LHS mismatch on var {v}"
                )));
            }
        } else {
            let lhs_scaled = scratch.acc_rns[v].mul(comb_scale_rns);
            let lhs_b = mul_u256_u128_checked(scratch.l1_bound[v], comb_scale)?;
            let tot_b = lhs_b.checked_add(U256::from_u128(t_scaled.unsigned_abs()))?;
            if !tot_b.is_within_safe_rns_cap() {
                return None;
            }
            let diff = lhs_scaled.sub(Rns4::from_i128(t_scaled));
            if !diff.is_zero() {
                return Some(Err(format!(
                    "DER {cur_row_idx}: lin LHS mismatch on var {v}"
                )));
            }
            scratch.acc_rns[v] = Rns4::ZERO;
        }
    }
    for &v in &scratch.touched {
        if !scratch.acc_rns[v as usize].is_zero() {
            return Some(Err(format!(
                "DER {cur_row_idx}: lin residual nonzero LHS on var {v}"
            )));
        }
    }

    // 6. Compare RHS dominance via exact Garner sign.
    let t_rhs_scaled = t_rhs_n.checked_mul(i128::try_from(d_tot / t_rhs_d).ok()?)?;
    let rhs_b = mul_u256_u128_checked(rhs_l1, comb_scale)?;
    let diff_b = rhs_b.checked_add(U256::from_u128(t_rhs_scaled.unsigned_abs()))?;
    if !diff_b.is_within_safe_rns_cap() {
        return None;
    }
    let rhs_diff = rhs_rns
        .mul(comb_scale_rns)
        .sub(Rns4::from_i128(t_rhs_scaled));
    let s = rhs_diff.sign();
    let ok = match target.sense {
        Sense::Ge => matches!(comb_sense, Sense::Ge | Sense::Eq) && s >= 0,
        Sense::Le => matches!(comb_sense, Sense::Le | Sense::Eq) && s <= 0,
        Sense::Eq => comb_sense == Sense::Eq && s == 0,
    };
    if ok {
        Some(Ok(()))
    } else {
        Some(Err(format!("DER {cur_row_idx}: lin RHS dominance failed")))
    }
}

/// Tier 2: Unbounded exact `BigRational` fallback (100% exact on arbitrary bit-widths).
fn verify_tier2_big(
    cert: &Certificate,
    cur_row_idx: usize,
    mults: MultSource<'_>,
    comb_sense: Sense,
    is_rnd: bool,
) -> Result<(), String> {
    let pool = &cert.rat_pool;
    let mut acc: std::collections::BTreeMap<u32, BigRational> = std::collections::BTreeMap::new();
    let mut rhs = BigRational::zero();

    for i in 0..mults.len() {
        let mb = mults.to_big_rational(i, pool);
        let m_row = mults.row(i) as usize;
        let row = &cert.rows[m_row];
        rhs += &mb * row.rhs.to_big_rational(pool);
        let (rv, rc) = cert.row_terms(m_row);
        for j in 0..rv.len() {
            let prod = &mb * rc[j].to_big_rational(pool);
            let e = acc.entry(rv[j]).or_insert_with(BigRational::zero);
            *e += prod;
        }
    }

    let mut comb_vars = Vec::with_capacity(acc.len());
    let mut comb_coeffs = Vec::with_capacity(acc.len());
    for (v, c) in acc {
        if !c.is_zero() {
            comb_vars.push(v);
            comb_coeffs.push(Rat::from_big(c));
        }
    }

    if is_rnd {
        if !is_integral_form_rat(&comb_vars, &comb_coeffs, &cert.is_int) {
            return Err(format!(
                "DER {cur_row_idx}: rnd non-integer or continuous variable"
            ));
        }
        rhs = match comb_sense {
            Sense::Le => rhs.floor(),
            Sense::Ge => rhs.ceil(),
            Sense::Eq => rhs,
        };
    }

    let comb_rhs = Rat::from_big(rhs);
    let target = &cert.rows[cur_row_idx];
    let (tv, tc) = cert.row_terms(cur_row_idx);
    if dominates_rat_to_compact(
        &comb_vars,
        &comb_coeffs,
        comb_sense,
        &comb_rhs,
        CompactRow {
            vars: tv,
            coeffs: tc,
            sense: target.sense,
            rhs: target.rhs,
        },
        pool,
    ) {
        Ok(())
    } else {
        Err(format!(
            "DER {cur_row_idx}: Tier-2 exact dominance check failed"
        ))
    }
}

struct TierCounters {
    t0: AtomicU64,
    t1: AtomicU64,
    t2: AtomicU64,
}

fn verify_lin_or_rnd(
    cert: &Certificate,
    cur_row_idx: usize,
    mults: MultSource<'_>,
    is_rnd: bool,
    scratch: &mut Scratch,
    counters: &TierCounters,
) -> Result<(), String> {
    let comb_sense = check_suitable_sense(cert, mults)?;
    if let Some(res) = try_verify_tier0_i128(cert, cur_row_idx, mults, comb_sense, is_rnd, scratch)
    {
        counters.t0.fetch_add(1, Ordering::Relaxed);
        return res;
    }
    if let Some(res) = try_verify_tier1_rns4(cert, cur_row_idx, mults, comb_sense, is_rnd, scratch)
    {
        counters.t1.fetch_add(1, Ordering::Relaxed);
        return res;
    }
    counters.t2.fetch_add(1, Ordering::Relaxed);
    verify_tier2_big(cert, cur_row_idx, mults, comb_sense, is_rnd)
}

pub fn verify_certificate(cert: &Certificate, num_threads: usize) -> Result<CheckStats, String> {
    if num_threads <= 1 || cert.ders.len() < 256 {
        verify_certificate_with_pool(cert, None)
    } else {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(num_threads)
            .build()
            .map_err(|e| format!("failed to build thread pool: {e}"))?;
        verify_certificate_with_pool(cert, Some(&pool))
    }
}

/// Verify a parsed VIPR 1.0/1.1 certificate using 3-tier exact arithmetic (`i128` -> `Rns4` -> `BigRational`).
pub fn verify_certificate_with_pool(
    cert: &Certificate,
    pool: Option<&rayon::ThreadPool>,
) -> Result<CheckStats, String> {
    let rat_pool = &cert.rat_pool;

    // 1. Verify all solutions in `SOL`
    let best_obj = verify_solutions(cert)?;
    let obj_is_integral =
        is_integral_form_compact(&cert.obj_vars, &cert.obj_coeffs, &cert.is_int, rat_pool);

    match &cert.rtp {
        Rtp::Infeas => {
            if best_obj.is_some() {
                return Err("RTP infeas with feasible solution in SOL".to_string());
            }
        }
        Rtp::Range { lb, ub } => {
            if cert.is_min {
                if let Some(u) = ub {
                    let b = best_obj
                        .as_ref()
                        .ok_or("RTP range requires feasible solution for ub")?;
                    if b > u {
                        return Err("best feasible solution exceeds RTP upper bound".to_string());
                    }
                }
            } else if let Some(l) = lb {
                let b = best_obj
                    .as_ref()
                    .ok_or("RTP range requires feasible solution for lb")?;
                if b < l {
                    return Err("best feasible solution below RTP lower bound".to_string());
                }
            }
        }
    }

    // 2. Build global bound table only if any derivation uses `lin weak`
    let gbounds = if !cert.weak_bounds.is_empty() {
        Some(GlobalBoundTable::build(cert))
    } else {
        None
    };

    // 3. Complete `lin weak` reasons, validate `asm`/`sol`/`uns` + `max_ref_idx` hints + assumption DAG
    let total_rows = cert.rows.len();
    let mut assumptions: Vec<AsmSet> = vec![AsmSet::new(); total_rows];
    let mut uses_sol: Vec<bool> = vec![false; total_rows];
    let mut completed_weak: Vec<Option<CompletedWeak>> = if !cert.weak_bounds.is_empty() {
        (0..cert.ders.len()).map(|_| None).collect()
    } else {
        Vec::new()
    };

    let mut asm_count = 0u64;
    let mut sol_cuts = 0u64;
    let mut uns_checked = 0u64;
    let mut weak_completed = 0u64;

    for (di, der) in cert.ders.iter().enumerate() {
        let cur_row_idx = cert.num_cons + di;
        let row = &cert.rows[cur_row_idx];
        match der.reason {
            Reason::Asm => {
                asm_count += 1;
                assumptions[cur_row_idx].push(cur_row_idx as u32);
            }
            Reason::Sol => {
                sol_cuts += 1;
                uses_sol[cur_row_idx] = true;
                let best = best_obj.as_ref().ok_or_else(|| {
                    format!("DER {di}: {{ sol }} cutoff without feasible solution")
                })?;
                let (rv, rc) = cert.row_terms(cur_row_idx);
                if !terms_equal_compact(rv, rc, &cert.obj_vars, &cert.obj_coeffs, rat_pool) {
                    return Err(format!("DER {di}: {{ sol }} LHS does not match objective"));
                }
                let row_rhs = row.rhs.to_rat(rat_pool);
                let ok = if cert.is_min {
                    let cutoff = if obj_is_integral {
                        best.sub(&Rat::ONE)
                    } else {
                        best.clone()
                    };
                    row.sense == Sense::Le && row_rhs >= cutoff
                } else {
                    let cutoff = if obj_is_integral {
                        best.add(&Rat::ONE)
                    } else {
                        best.clone()
                    };
                    row.sense == Sense::Ge && row_rhs <= cutoff
                };
                if !ok {
                    return Err(format!("DER {di}: invalid {{ sol }} cutoff bound"));
                }
            }
            Reason::Uns {
                con1,
                asm1,
                con2,
                asm2,
            } => {
                uns_checked += 1;
                let (c1, a1, c2, a2) = (con1 as usize, asm1 as usize, con2 as usize, asm2 as usize);
                check_max_ref_hint(cert, c1, cur_row_idx)?;
                check_max_ref_hint(cert, a1, cur_row_idx)?;
                check_max_ref_hint(cert, c2, cur_row_idx)?;
                check_max_ref_hint(cert, a2, cur_row_idx)?;
                verify_disjunction(cert, a1, a2)?;
                let r1 = &cert.rows[c1];
                let r2 = &cert.rows[c2];
                let (v1, tc1) = cert.row_terms(c1);
                let (v2, tc2) = cert.row_terms(c2);
                let (vt, tct) = cert.row_terms(cur_row_idx);
                let target_row = CompactRow {
                    vars: vt,
                    coeffs: tct,
                    sense: row.sense,
                    rhs: row.rhs,
                };
                if !dominates_compact(
                    CompactRow {
                        vars: v1,
                        coeffs: tc1,
                        sense: r1.sense,
                        rhs: r1.rhs,
                    },
                    target_row,
                    rat_pool,
                ) || !dominates_compact(
                    CompactRow {
                        vars: v2,
                        coeffs: tc2,
                        sense: r2.sense,
                        rhs: r2.rhs,
                    },
                    target_row,
                    rat_pool,
                ) {
                    return Err(format!("DER {di}: uns premises do not dominate target"));
                }
                let mut set = AsmSet::new();
                union_asm_into(&mut set, &assumptions[c1], Some(asm1));
                union_asm_into(&mut set, &assumptions[c2], Some(asm2));
                assumptions[cur_row_idx] = set;
                uses_sol[cur_row_idx] = uses_sol[c1] || uses_sol[c2];
            }
            Reason::Lin {
                mult_start,
                mult_len,
            }
            | Reason::Rnd {
                mult_start,
                mult_len,
            } => {
                let (m_rows, _) = cert.mult_slice(mult_start, mult_len);
                let mut set = AsmSet::new();
                let mut sol_dep = false;
                for &r in m_rows {
                    let ri = r as usize;
                    check_max_ref_hint(cert, ri, cur_row_idx)?;
                    if uses_sol[ri] {
                        sol_dep = true;
                    }
                    let src = &assumptions[ri];
                    if !src.is_empty() {
                        union_asm_into(&mut set, src, None);
                    }
                }
                assumptions[cur_row_idx] = set;
                uses_sol[cur_row_idx] = sol_dep;
            }
            Reason::LinWeak {
                weak_idx,
                mult_start,
                mult_len,
            } => {
                weak_completed += 1;
                let (base_rows, base_coeffs) = cert.mult_slice(mult_start, mult_len);
                let bounds = &cert.weak_bounds[weak_idx as usize];
                let full_ms = complete_lin_weak(
                    cert,
                    gbounds.as_ref().unwrap(),
                    cur_row_idx,
                    bounds,
                    base_rows,
                    base_coeffs,
                );
                let mut set = AsmSet::new();
                let mut sol_dep = false;
                for &r in &full_ms.rows {
                    let ri = r as usize;
                    check_max_ref_hint(cert, ri, cur_row_idx)?;
                    if uses_sol[ri] {
                        sol_dep = true;
                    }
                    let src = &assumptions[ri];
                    if !src.is_empty() {
                        union_asm_into(&mut set, src, None);
                    }
                }
                assumptions[cur_row_idx] = set;
                uses_sol[cur_row_idx] = sol_dep;
                completed_weak[di] = Some(full_ms);
            }
        }
    }

    // 4. Verify RTP dual / infeasibility claim is proved by some zero-assumption row.
    let rtp_proved = match &cert.rtp {
        Rtp::Infeas => cert.ders.iter().enumerate().any(|(di, _)| {
            let ri = cert.num_cons + di;
            let (tv, _) = cert.row_terms(ri);
            assumptions[ri].is_empty()
                && !uses_sol[ri]
                && is_absurdity_compact(tv, cert.rows[ri].sense, cert.rows[ri].rhs, rat_pool)
        }),
        Rtp::Range { lb, ub } => {
            let need_dual = if cert.is_min {
                lb.as_ref().map(|b| (Sense::Ge, b))
            } else {
                ub.as_ref().map(|b| (Sense::Le, b))
            };
            match need_dual {
                None => true,
                Some((want_sense, want_rhs)) => {
                    let taut = cert.obj_vars.is_empty()
                        && match want_sense {
                            Sense::Ge => want_rhs.signum() <= 0,
                            Sense::Le => want_rhs.signum() >= 0,
                            Sense::Eq => want_rhs.is_zero(),
                        };
                    if taut {
                        true
                    } else {
                        (0..cert.rows.len()).any(|ri| {
                            if !assumptions[ri].is_empty() {
                                return false;
                            }
                            if uses_sol[ri] {
                                let Some(best) = best_obj.as_ref() else {
                                    return false;
                                };
                                let valid_sol_bound = if cert.is_min {
                                    want_rhs <= best
                                } else {
                                    want_rhs >= best
                                };
                                if !valid_sol_bound {
                                    return false;
                                }
                            }
                            let (tv, tc) = cert.row_terms(ri);
                            dominates_compact_to_rat(
                                CompactRow {
                                    vars: tv,
                                    coeffs: tc,
                                    sense: cert.rows[ri].sense,
                                    rhs: cert.rows[ri].rhs,
                                },
                                &cert.obj_vars,
                                &cert.obj_coeffs,
                                want_sense,
                                want_rhs,
                                rat_pool,
                            )
                        })
                    }
                }
            }
        }
    };
    if !rtp_proved {
        return Err("RTP claim is not proved by any assumption-free constraint".to_string());
    }

    drop(assumptions);
    drop(uses_sol);

    // 5. Parallel or sequential exact 3-tier arithmetic verification
    let counters = TierCounters {
        t0: AtomicU64::new(0),
        t1: AtomicU64::new(0),
        t2: AtomicU64::new(0),
    };

    let check_one = |di: usize, scratch: &mut Scratch| -> Result<(), String> {
        let cur_row_idx = cert.num_cons + di;
        match cert.ders[di].reason {
            Reason::Lin {
                mult_start,
                mult_len,
            } => {
                let (mr, mc) = cert.mult_slice(mult_start, mult_len);
                verify_lin_or_rnd(
                    cert,
                    cur_row_idx,
                    MultSource::Compact(mr, mc),
                    false,
                    scratch,
                    &counters,
                )
            }
            Reason::Rnd {
                mult_start,
                mult_len,
            } => {
                let (mr, mc) = cert.mult_slice(mult_start, mult_len);
                verify_lin_or_rnd(
                    cert,
                    cur_row_idx,
                    MultSource::Compact(mr, mc),
                    true,
                    scratch,
                    &counters,
                )
            }
            Reason::LinWeak { .. } => {
                let cw = completed_weak[di].as_ref().unwrap();
                verify_lin_or_rnd(
                    cert,
                    cur_row_idx,
                    MultSource::Owned(&cw.rows, &cw.coeffs),
                    false,
                    scratch,
                    &counters,
                )
            }
            Reason::Asm | Reason::Sol | Reason::Uns { .. } => Ok(()),
        }
    };

    if let Some(tp) = pool
        && cert.ders.len() >= 256
    {
        tp.install(|| {
            (0..cert.ders.len()).into_par_iter().try_for_each_init(
                || Scratch::new(cert.num_vars),
                |scratch, di| check_one(di, scratch),
            )
        })?;
    } else {
        let mut scratch = Scratch::new(cert.num_vars);
        for di in 0..cert.ders.len() {
            check_one(di, &mut scratch)?;
        }
    }

    Ok(CheckStats {
        num_cons: cert.num_cons,
        num_ders: cert.ders.len(),
        tier0_i128: counters.t0.load(Ordering::Relaxed),
        tier1_rns4: counters.t1.load(Ordering::Relaxed),
        tier2_big: counters.t2.load(Ordering::Relaxed),
        weak_completed,
        uns_checked,
        asm_count,
        sol_cuts,
    })
}
