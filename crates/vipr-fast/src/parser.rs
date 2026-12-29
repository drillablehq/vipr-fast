use smallvec::SmallVec;

use crate::rat::{
    CompactRat, Rat, parse_compact_rat_bytes, parse_i64_bytes, parse_rat_bytes, parse_usize_bytes,
};

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
#[repr(u8)]
pub enum Sense {
    Le = 0, // L (<=)
    Eq = 1, // E (=)
    Ge = 2, // G (>=)
}

impl Sense {
    #[inline]
    pub fn sign(self) -> i8 {
        match self {
            Sense::Le => -1,
            Sense::Eq => 0,
            Sense::Ge => 1,
        }
    }
}

#[derive(Clone, Debug)]
pub struct WeakBound {
    pub is_upper: bool, // false = 'L', true = 'U'
    pub var: u32,
    pub row: u32,
    pub value: Rat,
}

#[derive(Clone, Debug)]
pub enum WeakBounds {
    Global,
    Local(Vec<WeakBound>),
}

/// Compact `Copy` derivation reason (`20 bytes`, zero heap Drop glue).
#[derive(Copy, Clone, Debug)]
pub enum Reason {
    Asm,
    Sol,
    Lin {
        mult_start: u32,
        mult_len: u32,
    },
    LinWeak {
        weak_idx: u32,
        mult_start: u32,
        mult_len: u32,
    },
    Rnd {
        mult_start: u32,
        mult_len: u32,
    },
    Uns {
        con1: u32,
        asm1: u32,
        con2: u32,
        asm2: u32,
    },
}

/// Compact `Copy` row metadata (`32 bytes` vs previous `56 bytes`).
#[derive(Copy, Clone, Debug)]
pub struct RowMeta {
    pub rhs: CompactRat,
    /// `u32::MAX` denotes `OBJ` shorthand (alias to objective coefficients).
    pub term_start: u32,
    pub term_len: u32,
    pub sense: Sense,
    pub is_global_scope: bool,
}

impl RowMeta {
    #[inline]
    pub fn uses_obj(&self) -> bool {
        self.term_start == u32::MAX
    }
}

/// Compact `Copy` derivation metadata (`32 bytes`, zero Drop glue).
#[derive(Copy, Clone, Debug)]
pub struct DerMeta {
    pub reason: Reason,
    pub max_ref_idx: i64,
}

#[derive(Clone, Debug)]
pub enum Rtp {
    Infeas,
    Range { lb: Option<Rat>, ub: Option<Rat> },
}

#[derive(Copy, Clone, Debug)]
pub struct Solution {
    pub term_start: u32,
    pub term_len: u32,
}

/// Flat Structure-of-Arrays (SoA) CSR representation of a parsed VIPR 1.0/1.1 certificate.
///
/// Storing `u32` indices and 16-byte `Copy` `CompactRat` values in parallel arrays yields
/// `20 bytes/entry` with zero padding and `O(1)` drop (2.4x smaller than 48-byte AoS `Rat` structs).
pub struct Certificate {
    pub version_major: u32,
    pub version_minor: u32,
    pub num_vars: usize,
    pub is_int: Vec<bool>,
    pub is_min: bool,
    pub obj_vars: Vec<u32>,
    pub obj_coeffs: Vec<CompactRat>,
    pub num_cons: usize,
    pub num_bounds: usize,
    pub rtp: Rtp,
    pub solutions: Vec<Solution>,
    pub sol_vars: Vec<u32>,
    pub sol_coeffs: Vec<CompactRat>,
    /// Flat SoA CSR pool for all constraint LHS terms (original `CON` + derived `DER`).
    pub term_vars: Vec<u32>,
    pub term_coeffs: Vec<CompactRat>,
    /// Flat SoA CSR pool for all `lin`/`rnd`/`lin weak` multipliers.
    pub mult_rows: Vec<u32>,
    pub mult_coeffs: Vec<CompactRat>,
    /// All constraints (`0..num_cons` are original, `num_cons..` are derived).
    pub rows: Vec<RowMeta>,
    /// Derivation metadata aligned with `rows[num_cons + i]`.
    pub ders: Vec<DerMeta>,
    /// Side-table for VIPR v1.1 `lin weak` local bound annotations.
    pub weak_bounds: Vec<WeakBounds>,
    /// Side-table for >64-bit exact rationals referenced by `CompactRat { den: 0 }`.
    pub rat_pool: Vec<Rat>,
}

impl Certificate {
    #[inline(always)]
    pub fn row_terms(&self, row_idx: usize) -> (&[u32], &[CompactRat]) {
        let meta = &self.rows[row_idx];
        if meta.uses_obj() {
            (&self.obj_vars, &self.obj_coeffs)
        } else {
            let s = meta.term_start as usize;
            let e = s + meta.term_len as usize;
            (&self.term_vars[s..e], &self.term_coeffs[s..e])
        }
    }

    #[inline(always)]
    pub fn mult_slice(&self, start: u32, len: u32) -> (&[u32], &[CompactRat]) {
        let s = start as usize;
        let e = s + len as usize;
        (&self.mult_rows[s..e], &self.mult_coeffs[s..e])
    }

    #[inline(always)]
    pub fn sol_slice(&self, sol: &Solution) -> (&[u32], &[CompactRat]) {
        let s = sol.term_start as usize;
        let e = s + sol.term_len as usize;
        (&self.sol_vars[s..e], &self.sol_coeffs[s..e])
    }
}

struct Lexer<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Lexer<'a> {
    #[inline]
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    /// Skip ASCII whitespace and `% ... \n` comment lines cleanly.
    #[inline]
    fn skip_ws_and_comments(&mut self) {
        let d = self.data;
        let n = d.len();
        let mut i = self.pos;
        loop {
            while i < n && d[i].is_ascii_whitespace() {
                i += 1;
            }
            if i < n && d[i] == b'%' {
                while i < n && d[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            break;
        }
        self.pos = i;
    }

    #[inline]
    fn next_tok(&mut self) -> Option<&'a [u8]> {
        self.skip_ws_and_comments();
        let d = self.data;
        let n = d.len();
        if self.pos >= n {
            return None;
        }
        let start = self.pos;
        let mut i = start;
        while i < n && !d[i].is_ascii_whitespace() && d[i] != b'%' {
            i += 1;
        }
        self.pos = i;
        Some(&d[start..i])
    }

    #[inline]
    fn peek_tok(&mut self) -> Option<&'a [u8]> {
        self.skip_ws_and_comments();
        let saved = self.pos;
        let t = self.next_tok();
        self.pos = saved;
        t
    }

    #[inline]
    fn expect_tok(&mut self, expected: &[u8]) -> Result<(), String> {
        let got = self.next_tok().ok_or_else(|| {
            format!(
                "unexpected EOF expecting {:?}",
                std::str::from_utf8(expected)
            )
        })?;
        if got != expected {
            return Err(format!(
                "expected {:?}, got {:?}",
                String::from_utf8_lossy(expected),
                String::from_utf8_lossy(got)
            ));
        }
        Ok(())
    }

    #[inline]
    fn next_usize(&mut self, ctx: &str) -> Result<usize, String> {
        let t = self
            .next_tok()
            .ok_or_else(|| format!("unexpected EOF reading {ctx}"))?;
        parse_usize_bytes(t).ok_or_else(|| {
            format!(
                "invalid non-negative integer for {ctx}: {:?}",
                String::from_utf8_lossy(t)
            )
        })
    }

    #[inline]
    fn next_rat(&mut self, ctx: &str) -> Result<Rat, String> {
        let t = self
            .next_tok()
            .ok_or_else(|| format!("unexpected EOF reading {ctx}"))?;
        parse_rat_bytes(t).ok_or_else(|| {
            format!(
                "invalid rational for {ctx}: {:?}",
                String::from_utf8_lossy(t)
            )
        })
    }

    #[inline]
    fn next_compact_rat(&mut self, pool: &mut Vec<Rat>, ctx: &str) -> Result<CompactRat, String> {
        let t = self
            .next_tok()
            .ok_or_else(|| format!("unexpected EOF reading {ctx}"))?;
        parse_compact_rat_bytes(t, pool).ok_or_else(|| {
            format!(
                "invalid rational for {ctx}: {:?}",
                String::from_utf8_lossy(t)
            )
        })
    }
}

/// Strictly canonicalize a parsed SoA term slice in-place:
/// - Rejects duplicate variable indices per the VIPR specification.
/// - Sorts ascending by variable index and drops explicit zero coefficients.
#[inline]
fn normalize_terms_strict(
    vars: &mut Vec<u32>,
    coeffs: &mut Vec<CompactRat>,
    start: usize,
) -> Result<(), String> {
    let len = vars.len() - start;
    if len == 0 {
        return Ok(());
    }
    if len == 1 {
        if coeffs[start].is_zero() {
            vars.truncate(start);
            coeffs.truncate(start);
        }
        return Ok(());
    }

    // Fast path (99.9% of SCIP rows): strictly ascending and all nonzero.
    let v_sub = &vars[start..];
    let c_sub = &coeffs[start..];
    let mut clean = !c_sub[0].is_zero();
    if clean {
        for i in 1..len {
            if v_sub[i] <= v_sub[i - 1] || c_sub[i].is_zero() {
                clean = false;
                break;
            }
        }
    }
    if clean {
        return Ok(());
    }

    // Slow path: sort pairs, reject any duplicate var index, then strip zeros.
    let mut pairs: SmallVec<[(u32, CompactRat); 16]> = SmallVec::with_capacity(len);
    for i in 0..len {
        pairs.push((vars[start + i], coeffs[start + i]));
    }
    pairs.sort_unstable_by_key(|&(v, _)| v);
    for i in 1..pairs.len() {
        if pairs[i].0 == pairs[i - 1].0 {
            return Err(format!("duplicate variable index {} in row", pairs[i].0));
        }
    }
    let mut write = start;
    for (v, c) in pairs {
        if !c.is_zero() {
            vars[write] = v;
            coeffs[write] = c;
            write += 1;
        }
    }
    vars.truncate(write);
    coeffs.truncate(write);
    Ok(())
}

/// Strictly enforce distinct constraint indices inside a `lin` / `rnd` / `lin weak` reason.
#[inline]
fn check_distinct_rows(rows: &[u32]) -> Result<(), String> {
    let n = rows.len();
    if n <= 1 {
        return Ok(());
    }
    if n <= 12 {
        for i in 0..n {
            let ri = rows[i];
            for &rj in &rows[i + 1..] {
                if ri == rj {
                    return Err(format!("duplicate constraint index {ri} in reason"));
                }
            }
        }
        return Ok(());
    }
    let mut tmp: SmallVec<[u32; 64]> = SmallVec::from_slice(rows);
    tmp.sort_unstable();
    for i in 1..tmp.len() {
        if tmp[i] == tmp[i - 1] {
            return Err(format!("duplicate constraint index {} in reason", tmp[i]));
        }
    }
    Ok(())
}

fn parse_sense(tok: &[u8]) -> Result<Sense, String> {
    match tok {
        b"L" => Ok(Sense::Le),
        b"E" => Ok(Sense::Eq),
        b"G" => Ok(Sense::Ge),
        _ => Err(format!(
            "invalid constraint sense {:?}",
            String::from_utf8_lossy(tok)
        )),
    }
}

struct DerSlab {
    term_vars: Vec<u32>,
    term_coeffs: Vec<CompactRat>,
    mult_rows: Vec<u32>,
    mult_coeffs: Vec<CompactRat>,
    rows: Vec<RowMeta>,
    ders: Vec<DerMeta>,
    weak_bounds: Vec<WeakBounds>,
    rat_pool: Vec<Rat>,
}

/// Parse one DER row from `lex` into `slab`.
#[inline]
fn parse_one_der_row(
    lex: &mut Lexer<'_>,
    num_vars: usize,
    cur_row_idx: usize,
    check_row_upper_bound: bool,
    slab: &mut DerSlab,
    seen_rows: &mut SmallVec<[u32; 32]>,
) -> Result<(), String> {
    let _name = lex
        .next_tok()
        .ok_or_else(|| format!("unexpected EOF reading DER row {cur_row_idx}"))?;
    let sense_tok = lex
        .next_tok()
        .ok_or_else(|| format!("unexpected EOF reading DER row {cur_row_idx} sense"))?;
    let sense = parse_sense(sense_tok)?;
    let rhs = lex.next_compact_rat(&mut slab.rat_pool, "DER rhs")?;
    let body_tok = lex
        .next_tok()
        .ok_or_else(|| format!("unexpected EOF reading DER row {cur_row_idx} body"))?;
    let (term_start, term_len) = if body_tok == b"OBJ" {
        (u32::MAX, 0)
    } else {
        let p = parse_usize_bytes(body_tok).ok_or_else(|| {
            format!(
                "DER row {cur_row_idx}: expected coefficient count or OBJ, got {:?}",
                String::from_utf8_lossy(body_tok)
            )
        })?;
        let start = slab.term_vars.len();
        for _ in 0..p {
            let v = lex.next_usize("DER var index")?;
            if v >= num_vars {
                return Err(format!(
                    "DER row {cur_row_idx}: variable index {v} out of range"
                ));
            }
            let c = lex.next_compact_rat(&mut slab.rat_pool, "DER coeff")?;
            slab.term_vars.push(v as u32);
            slab.term_coeffs.push(c);
        }
        normalize_terms_strict(&mut slab.term_vars, &mut slab.term_coeffs, start)
            .map_err(|e| format!("DER row {cur_row_idx}: {e}"))?;
        (start as u32, (slab.term_vars.len() - start) as u32)
    };

    lex.expect_tok(b"{")?;
    let kw = lex
        .next_tok()
        .ok_or_else(|| format!("DER row {cur_row_idx}: unexpected EOF in reason"))?;
    let reason = match kw {
        b"asm" => {
            lex.expect_tok(b"}")?;
            Reason::Asm
        }
        b"sol" => {
            lex.expect_tok(b"}")?;
            Reason::Sol
        }
        b"lin" => {
            let next = lex
                .next_tok()
                .ok_or_else(|| format!("DER row {cur_row_idx}: unexpected EOF after lin"))?;
            if next == b"weak" {
                lex.expect_tok(b"{")?;
                let nb = lex.next_usize("lin weak bound count")?;
                let bounds = if nb == 0 {
                    lex.expect_tok(b"}")?;
                    WeakBounds::Global
                } else {
                    let mut bs = Vec::with_capacity(nb);
                    for _ in 0..nb {
                        let kind_tok = lex.next_tok().ok_or("EOF in weak bound")?;
                        let is_upper = match kind_tok {
                            b"L" => false,
                            b"U" => true,
                            _ => {
                                return Err(format!(
                                    "DER row {cur_row_idx}: expected L or U, got {:?}",
                                    String::from_utf8_lossy(kind_tok)
                                ));
                            }
                        };
                        let var = lex.next_usize("weak bound var")?;
                        let row = lex.next_usize("weak bound row")?;
                        let value = lex.next_rat("weak bound value")?;
                        if var >= num_vars {
                            return Err(format!(
                                "DER row {cur_row_idx}: weak bound var out of range"
                            ));
                        }
                        if check_row_upper_bound && row >= cur_row_idx {
                            return Err(format!(
                                "DER row {cur_row_idx}: weak bound row {row} >= {cur_row_idx}"
                            ));
                        }
                        bs.push(WeakBound {
                            is_upper,
                            var: var as u32,
                            row: row as u32,
                            value,
                        });
                    }
                    lex.expect_tok(b"}")?;
                    WeakBounds::Local(bs)
                };
                let weak_idx = slab.weak_bounds.len() as u32;
                slab.weak_bounds.push(bounds);

                let p = lex.next_usize("lin weak multiplier count")?;
                let mult_start = slab.mult_rows.len() as u32;
                seen_rows.clear();
                for _ in 0..p {
                    let r = lex.next_usize("lin weak row idx")?;
                    if check_row_upper_bound && r >= cur_row_idx {
                        return Err(format!(
                            "DER row {cur_row_idx}: multiplier row index {r} >= {cur_row_idx}"
                        ));
                    }
                    seen_rows.push(r as u32);
                    let m = lex.next_compact_rat(&mut slab.rat_pool, "lin weak multiplier")?;
                    if !m.is_zero() {
                        slab.mult_rows.push(r as u32);
                        slab.mult_coeffs.push(m);
                    }
                }
                check_distinct_rows(seen_rows)
                    .map_err(|e| format!("DER row {cur_row_idx}: {e}"))?;
                lex.expect_tok(b"}")?;
                Reason::LinWeak {
                    weak_idx,
                    mult_start,
                    mult_len: slab.mult_rows.len() as u32 - mult_start,
                }
            } else {
                let p = parse_usize_bytes(next).ok_or_else(|| {
                    format!(
                        "DER row {cur_row_idx}: expected lin count or 'weak', got {:?}",
                        String::from_utf8_lossy(next)
                    )
                })?;
                let mult_start = slab.mult_rows.len() as u32;
                seen_rows.clear();
                for _ in 0..p {
                    let r = lex.next_usize("lin row idx")?;
                    if check_row_upper_bound && r >= cur_row_idx {
                        return Err(format!(
                            "DER row {cur_row_idx}: multiplier row index {r} >= {cur_row_idx}"
                        ));
                    }
                    seen_rows.push(r as u32);
                    let m = lex.next_compact_rat(&mut slab.rat_pool, "lin multiplier")?;
                    if !m.is_zero() {
                        slab.mult_rows.push(r as u32);
                        slab.mult_coeffs.push(m);
                    }
                }
                check_distinct_rows(seen_rows)
                    .map_err(|e| format!("DER row {cur_row_idx}: {e}"))?;
                lex.expect_tok(b"}")?;
                Reason::Lin {
                    mult_start,
                    mult_len: slab.mult_rows.len() as u32 - mult_start,
                }
            }
        }
        b"rnd" => {
            let p = lex.next_usize("rnd multiplier count")?;
            let mult_start = slab.mult_rows.len() as u32;
            seen_rows.clear();
            for _ in 0..p {
                let r = lex.next_usize("rnd row idx")?;
                if check_row_upper_bound && r >= cur_row_idx {
                    return Err(format!(
                        "DER row {cur_row_idx}: rnd row index {r} >= {cur_row_idx}"
                    ));
                }
                seen_rows.push(r as u32);
                let m = lex.next_compact_rat(&mut slab.rat_pool, "rnd multiplier")?;
                if !m.is_zero() {
                    slab.mult_rows.push(r as u32);
                    slab.mult_coeffs.push(m);
                }
            }
            check_distinct_rows(seen_rows).map_err(|e| format!("DER row {cur_row_idx}: {e}"))?;
            lex.expect_tok(b"}")?;
            Reason::Rnd {
                mult_start,
                mult_len: slab.mult_rows.len() as u32 - mult_start,
            }
        }
        b"uns" => {
            let con1 = lex.next_usize("uns con1")?;
            let asm1 = lex.next_usize("uns asm1")?;
            let con2 = lex.next_usize("uns con2")?;
            let asm2 = lex.next_usize("uns asm2")?;
            if check_row_upper_bound
                && (con1 >= cur_row_idx
                    || asm1 >= cur_row_idx
                    || con2 >= cur_row_idx
                    || asm2 >= cur_row_idx)
            {
                return Err(format!(
                    "DER row {cur_row_idx}: uns index out of range ({con1},{asm1},{con2},{asm2}) >= {cur_row_idx}"
                ));
            }
            lex.expect_tok(b"}")?;
            Reason::Uns {
                con1: con1 as u32,
                asm1: asm1 as u32,
                con2: con2 as u32,
                asm2: asm2 as u32,
            }
        }
        _ => {
            return Err(format!(
                "DER row {cur_row_idx}: unknown reason {:?}",
                String::from_utf8_lossy(kw)
            ));
        }
    };

    let ref_tok = lex
        .next_tok()
        .ok_or_else(|| format!("DER row {cur_row_idx}: unexpected EOF reading max_ref_idx"))?;
    let max_ref_idx = parse_i64_bytes(ref_tok).ok_or_else(|| {
        format!(
            "DER row {cur_row_idx}: invalid max_ref_idx {:?}",
            String::from_utf8_lossy(ref_tok)
        )
    })?;

    let mut is_global_scope = false;
    if let Some(peek) = lex.peek_tok() {
        if peek == b"global" {
            let _ = lex.next_tok();
            is_global_scope = true;
        } else if peek == b"local" {
            let _ = lex.next_tok();
        }
    }

    slab.rows.push(RowMeta {
        rhs,
        term_start,
        term_len,
        sense,
        is_global_scope,
    });
    slab.ders.push(DerMeta {
        reason,
        max_ref_idx,
    });
    Ok(())
}

/// Parse a single DER line chunk in parallel, returning local SoA slabs to concatenate.
fn parse_der_chunk(chunk: &[u8], num_vars: usize, base_row_idx: usize) -> Result<DerSlab, String> {
    let mut lex = Lexer::new(chunk);
    let mut slab = DerSlab {
        term_vars: Vec::with_capacity(chunk.len() / 64),
        term_coeffs: Vec::with_capacity(chunk.len() / 64),
        mult_rows: Vec::with_capacity(chunk.len() / 48),
        mult_coeffs: Vec::with_capacity(chunk.len() / 48),
        rows: Vec::with_capacity(chunk.len() / 256),
        ders: Vec::with_capacity(chunk.len() / 256),
        weak_bounds: Vec::new(),
        rat_pool: Vec::new(),
    };
    let mut seen_rows: SmallVec<[u32; 32]> = SmallVec::new();

    while lex.peek_tok().is_some() {
        let cur_row_idx = base_row_idx + slab.ders.len();
        parse_one_der_row(
            &mut lex,
            num_vars,
            cur_row_idx,
            false,
            &mut slab,
            &mut seen_rows,
        )?;
    }

    Ok(slab)
}

pub fn parse_certificate(data: &[u8]) -> Result<Certificate, String> {
    parse_certificate_with_pool(data, None)
}

pub fn parse_certificate_with_threads(
    data: &[u8],
    num_threads: usize,
) -> Result<Certificate, String> {
    if num_threads <= 1 {
        parse_certificate_with_pool(data, None)
    } else {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(num_threads)
            .build()
            .map_err(|e| format!("failed to build parse thread pool: {e}"))?;
        parse_certificate_with_pool(data, Some(&pool))
    }
}

pub fn parse_certificate_with_pool(
    data: &[u8],
    pool: Option<&rayon::ThreadPool>,
) -> Result<Certificate, String> {
    let mut lex = Lexer::new(data);
    let mut rat_pool: Vec<Rat> = Vec::new();

    // 1. VER
    lex.expect_tok(b"VER")?;
    let ver_tok = lex.next_tok().ok_or("unexpected EOF after VER")?;
    let dot = ver_tok
        .iter()
        .position(|&b| b == b'.')
        .ok_or_else(|| format!("malformed VER token {:?}", String::from_utf8_lossy(ver_tok)))?;
    let version_major = parse_usize_bytes(&ver_tok[..dot]).ok_or("bad VER major")? as u32;
    let version_minor = parse_usize_bytes(&ver_tok[dot + 1..]).ok_or("bad VER minor")? as u32;
    if version_major != 1 || version_minor > 1 {
        return Err(format!(
            "unsupported VIPR version {version_major}.{version_minor}"
        ));
    }

    // 2. VAR
    lex.expect_tok(b"VAR")?;
    let num_vars = lex.next_usize("VAR count")?;
    for _ in 0..num_vars {
        lex.next_tok().ok_or("unexpected EOF inside VAR names")?;
    }

    // 3. INT
    lex.expect_tok(b"INT")?;
    let num_int = lex.next_usize("INT count")?;
    let mut is_int = vec![false; num_vars];
    for _ in 0..num_int {
        let idx = lex.next_usize("INT variable index")?;
        if idx >= num_vars {
            return Err(format!(
                "INT variable index {idx} out of range (num_vars={num_vars})"
            ));
        }
        is_int[idx] = true;
    }

    // 4. OBJ
    lex.expect_tok(b"OBJ")?;
    let dir_tok = lex.next_tok().ok_or("unexpected EOF after OBJ")?;
    let is_min = match dir_tok {
        b"min" => true,
        b"max" => false,
        _ => {
            return Err(format!(
                "expected 'min' or 'max' after OBJ, got {:?}",
                String::from_utf8_lossy(dir_tok)
            ));
        }
    };
    let obj_count = lex.next_usize("OBJ coefficient count")?;
    let mut obj_vars = Vec::with_capacity(obj_count);
    let mut obj_coeffs = Vec::with_capacity(obj_count);
    for _ in 0..obj_count {
        let v = lex.next_usize("OBJ var index")?;
        if v >= num_vars {
            return Err(format!("OBJ variable index {v} out of range"));
        }
        let c = lex.next_compact_rat(&mut rat_pool, "OBJ coeff")?;
        obj_vars.push(v as u32);
        obj_coeffs.push(c);
    }
    normalize_terms_strict(&mut obj_vars, &mut obj_coeffs, 0).map_err(|e| format!("OBJ: {e}"))?;

    // 5. CON
    lex.expect_tok(b"CON")?;
    let num_cons = lex.next_usize("CON count")?;
    let num_bounds = lex.next_usize("CON bound count")?;
    if num_bounds > num_cons {
        return Err(format!(
            "CON bound count {num_bounds} exceeds total constraints {num_cons}"
        ));
    }

    let mut term_vars = Vec::with_capacity(num_cons.saturating_mul(4));
    let mut term_coeffs = Vec::with_capacity(num_cons.saturating_mul(4));
    let mut rows = Vec::with_capacity(num_cons);

    for ci in 0..num_cons {
        let _name = lex
            .next_tok()
            .ok_or_else(|| format!("unexpected EOF reading CON {ci} name"))?;
        let sense_tok = lex
            .next_tok()
            .ok_or_else(|| format!("unexpected EOF reading CON {ci} sense"))?;
        let sense = parse_sense(sense_tok)?;
        let rhs = lex.next_compact_rat(&mut rat_pool, "CON rhs")?;
        let body_tok = lex
            .next_tok()
            .ok_or_else(|| format!("unexpected EOF reading CON {ci} body"))?;
        let (term_start, term_len) = if body_tok == b"OBJ" {
            (u32::MAX, 0)
        } else {
            let p = parse_usize_bytes(body_tok).ok_or_else(|| {
                format!(
                    "CON {ci}: expected coefficient count or OBJ, got {:?}",
                    String::from_utf8_lossy(body_tok)
                )
            })?;
            let start = term_vars.len();
            for _ in 0..p {
                let v = lex.next_usize("CON var index")?;
                if v >= num_vars {
                    return Err(format!("CON {ci}: variable index {v} out of range"));
                }
                let c = lex.next_compact_rat(&mut rat_pool, "CON coeff")?;
                term_vars.push(v as u32);
                term_coeffs.push(c);
            }
            normalize_terms_strict(&mut term_vars, &mut term_coeffs, start)
                .map_err(|e| format!("CON {ci}: {e}"))?;
            (start as u32, (term_vars.len() - start) as u32)
        };
        rows.push(RowMeta {
            rhs,
            term_start,
            term_len,
            sense,
            is_global_scope: true,
        });
    }

    // 6. RTP
    lex.expect_tok(b"RTP")?;
    let rtp_tok = lex.next_tok().ok_or("unexpected EOF after RTP")?;
    let rtp = match rtp_tok {
        b"infeas" => Rtp::Infeas,
        b"range" => {
            let lb_tok = lex.next_tok().ok_or("unexpected EOF reading RTP lb")?;
            let lb = if lb_tok == b"-inf" {
                None
            } else {
                Some(parse_rat_bytes(lb_tok).ok_or_else(|| {
                    format!("invalid RTP lb {:?}", String::from_utf8_lossy(lb_tok))
                })?)
            };
            let ub_tok = lex.next_tok().ok_or("unexpected EOF reading RTP ub")?;
            let ub = if ub_tok == b"inf" {
                None
            } else {
                Some(parse_rat_bytes(ub_tok).ok_or_else(|| {
                    format!("invalid RTP ub {:?}", String::from_utf8_lossy(ub_tok))
                })?)
            };
            Rtp::Range { lb, ub }
        }
        _ => {
            return Err(format!(
                "expected 'infeas' or 'range' after RTP, got {:?}",
                String::from_utf8_lossy(rtp_tok)
            ));
        }
    };

    // 7. SOL
    lex.expect_tok(b"SOL")?;
    let num_sols = lex.next_usize("SOL count")?;
    let mut solutions = Vec::with_capacity(num_sols);
    let mut sol_vars = Vec::new();
    let mut sol_coeffs = Vec::new();
    for si in 0..num_sols {
        let _name = lex
            .next_tok()
            .ok_or_else(|| format!("unexpected EOF reading SOL {si} name"))?;
        let p = lex.next_usize("SOL entry count")?;
        let start = sol_vars.len();
        for _ in 0..p {
            let v = lex.next_usize("SOL var index")?;
            if v >= num_vars {
                return Err(format!("SOL {si}: variable index {v} out of range"));
            }
            let c = lex.next_compact_rat(&mut rat_pool, "SOL val")?;
            sol_vars.push(v as u32);
            sol_coeffs.push(c);
        }
        normalize_terms_strict(&mut sol_vars, &mut sol_coeffs, start)
            .map_err(|e| format!("SOL {si}: {e}"))?;
        solutions.push(Solution {
            term_start: start as u32,
            term_len: (sol_vars.len() - start) as u32,
        });
    }

    // 8. DER
    lex.expect_tok(b"DER")?;
    let num_ders = lex.next_usize("DER count")?;
    rows.reserve(num_ders);

    lex.skip_ws_and_comments();
    let der_bytes = &data[lex.pos..];

    // Parallel line-chunked DER parse for large certificates (>= 1 MB, >= 1024 derivations).
    if let Some(tp) = pool
        && num_ders >= 1024
        && der_bytes.len() >= 1_048_576
    {
        use rayon::prelude::*;
        let n_chunks = (tp.current_num_threads() * 4)
            .min(der_bytes.len() / 65536)
            .max(1);
        let mut bounds = Vec::with_capacity(n_chunks + 1);
        bounds.push(0usize);
        for k in 1..n_chunks {
            let approx = (der_bytes.len() * k) / n_chunks;
            if let Some(rel) = der_bytes[approx..].iter().position(|&b| b == b'\n') {
                let pos = approx + rel + 1;
                if pos > *bounds.last().unwrap() && pos < der_bytes.len() {
                    bounds.push(pos);
                }
            }
        }
        bounds.push(der_bytes.len());

        let slices: Vec<&[u8]> = bounds.windows(2).map(|w| &der_bytes[w[0]..w[1]]).collect();

        let parsed: Result<Vec<DerSlab>, String> = tp.install(|| {
            slices
                .into_par_iter()
                .map(|sl| parse_der_chunk(sl, num_vars, num_cons))
                .collect()
        });

        if let Ok(chunks) = parsed {
            let total_parsed_ders: usize = chunks.iter().map(|c| c.ders.len()).sum();
            if total_parsed_ders != num_ders {
                return Err(format!(
                    "DER count mismatch: declared {num_ders}, parsed {total_parsed_ders}"
                ));
            }

            let extra_terms: usize = chunks.iter().map(|c| c.term_vars.len()).sum();
            let extra_mults: usize = chunks.iter().map(|c| c.mult_rows.len()).sum();
            let extra_weak: usize = chunks.iter().map(|c| c.weak_bounds.len()).sum();
            let extra_rats: usize = chunks.iter().map(|c| c.rat_pool.len()).sum();

            term_vars.reserve(extra_terms);
            term_coeffs.reserve(extra_terms);
            let mut mult_rows = Vec::with_capacity(extra_mults);
            let mut mult_coeffs = Vec::with_capacity(extra_mults);
            let mut ders = Vec::with_capacity(num_ders);
            let mut weak_bounds = Vec::with_capacity(extra_weak);
            rat_pool.reserve(extra_rats);

            for mut chunk in chunks {
                let term_base = term_vars.len() as u32;
                let mult_base = mult_rows.len() as u32;
                let weak_base = weak_bounds.len() as u32;
                let rat_base = rat_pool.len() as i64;
                let need_rat_rebase = !chunk.rat_pool.is_empty() && rat_base != 0;

                if need_rat_rebase {
                    for c in &mut chunk.term_coeffs {
                        c.rebase_pool(rat_base);
                    }
                    for c in &mut chunk.mult_coeffs {
                        c.rebase_pool(rat_base);
                    }
                    for r in &mut chunk.rows {
                        r.rhs.rebase_pool(rat_base);
                    }
                }
                rat_pool.extend(chunk.rat_pool);
                weak_bounds.extend(chunk.weak_bounds);
                term_vars.extend_from_slice(&chunk.term_vars);
                term_coeffs.extend_from_slice(&chunk.term_coeffs);
                mult_rows.extend_from_slice(&chunk.mult_rows);
                mult_coeffs.extend_from_slice(&chunk.mult_coeffs);

                for mut r in chunk.rows {
                    if !r.uses_obj() {
                        r.term_start += term_base;
                    }
                    rows.push(r);
                }
                for mut d in chunk.ders {
                    let cur_row_idx = num_cons + ders.len();
                    match &mut d.reason {
                        Reason::Lin {
                            mult_start,
                            mult_len,
                        }
                        | Reason::Rnd {
                            mult_start,
                            mult_len,
                        } => {
                            *mult_start += mult_base;
                            let s = *mult_start as usize;
                            let e = s + *mult_len as usize;
                            for &r in &mult_rows[s..e] {
                                if r as usize >= cur_row_idx {
                                    return Err(format!(
                                        "DER {}: multiplier row index {r} >= {cur_row_idx}",
                                        ders.len()
                                    ));
                                }
                            }
                        }
                        Reason::LinWeak {
                            weak_idx,
                            mult_start,
                            mult_len,
                        } => {
                            *weak_idx += weak_base;
                            *mult_start += mult_base;
                            if let WeakBounds::Local(bs) = &weak_bounds[*weak_idx as usize] {
                                for b in bs {
                                    if b.row as usize >= cur_row_idx {
                                        return Err(format!(
                                            "DER {}: weak bound row {} >= {cur_row_idx}",
                                            ders.len(),
                                            b.row
                                        ));
                                    }
                                }
                            }
                            let s = *mult_start as usize;
                            let e = s + *mult_len as usize;
                            for &r in &mult_rows[s..e] {
                                if r as usize >= cur_row_idx {
                                    return Err(format!(
                                        "DER {}: multiplier row index {r} >= {cur_row_idx}",
                                        ders.len()
                                    ));
                                }
                            }
                        }
                        Reason::Uns {
                            con1,
                            asm1,
                            con2,
                            asm2,
                        } => {
                            if (*con1 as usize) >= cur_row_idx
                                || (*asm1 as usize) >= cur_row_idx
                                || (*con2 as usize) >= cur_row_idx
                                || (*asm2 as usize) >= cur_row_idx
                            {
                                return Err(format!(
                                    "DER {}: uns index out of range >= {cur_row_idx}",
                                    ders.len()
                                ));
                            }
                        }
                        Reason::Asm | Reason::Sol => {}
                    }
                    ders.push(d);
                }
            }

            return Ok(Certificate {
                version_major,
                version_minor,
                num_vars,
                is_int,
                is_min,
                obj_vars,
                obj_coeffs,
                num_cons,
                num_bounds,
                rtp,
                solutions,
                sol_vars,
                sol_coeffs,
                term_vars,
                term_coeffs,
                mult_rows,
                mult_coeffs,
                rows,
                ders,
                weak_bounds,
                rat_pool,
            });
        }
        // Fallback to sequential token lexer if a file wraps derivations across newlines.
    }

    // Sequential DER parse (also serves as exact fallback for multi-line DER rows).
    let mut slab = DerSlab {
        term_vars,
        term_coeffs,
        mult_rows: Vec::with_capacity(num_ders.saturating_mul(2)),
        mult_coeffs: Vec::with_capacity(num_ders.saturating_mul(2)),
        rows,
        ders: Vec::with_capacity(num_ders),
        weak_bounds: Vec::new(),
        rat_pool,
    };
    let mut seen_rows: SmallVec<[u32; 32]> = SmallVec::new();
    for di in 0..num_ders {
        let cur_row_idx = num_cons + di;
        parse_one_der_row(
            &mut lex,
            num_vars,
            cur_row_idx,
            true,
            &mut slab,
            &mut seen_rows,
        )?;
    }

    if let Some(extra) = lex.next_tok() {
        return Err(format!(
            "unexpected trailing token after DER section: {:?}",
            String::from_utf8_lossy(extra)
        ));
    }

    Ok(Certificate {
        version_major,
        version_minor,
        num_vars,
        is_int,
        is_min,
        obj_vars,
        obj_coeffs,
        num_cons,
        num_bounds,
        rtp,
        solutions,
        sol_vars,
        sol_coeffs,
        term_vars: slab.term_vars,
        term_coeffs: slab.term_coeffs,
        mult_rows: slab.mult_rows,
        mult_coeffs: slab.mult_coeffs,
        rows: slab.rows,
        ders: slab.ders,
        weak_bounds: slab.weak_bounds,
        rat_pool: slab.rat_pool,
    })
}
