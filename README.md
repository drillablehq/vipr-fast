# `vipr-fast`

Parallel Rust verifier for `VIPR` 1.0 and 1.1 mixed-integer programming proof certificates, with zero C or `GMP` dependencies.

**Attribution:** Drillable (AI-Assisted Research)
- **Lean 4 Arithmetic Model:** [`lean/ViprRnsSoundness.lean`](lean/ViprRnsSoundness.lean) (`Init`-only Lean `4.34.0`, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only)
- **Zero-Panic Modular Crate:** [`crates/vipr-rns/src/lib.rs`](crates/vipr-rns/src/lib.rs) (`#![no_std]`, zero `unsafe`, zero panic symbols in `libvipr_rns.rlib`)
- **Offline Verifier:** [`verify.py`](verify.py) | **Audit Summary:** [`AUDIT.md`](AUDIT.md) | **Manifest:** [`MANIFEST.sha256`](MANIFEST.sha256)

## Quick Start

```bash
cargo build --release
./target/release/vipr-fast -j 16 --stats /path/to/proof.vipr
```

Exit codes: `0` (`VERIFIED`), `2` (`REJECTED`), `1` (CLI or I/O error).

## Architecture

`vipr-fast` replaces `std::istream` parsing, `std::map` trees, and per-operation `GMP` canonicalization with four design choices:
- **Zero-copy `mmap` and parallel `DER` parsing:** Splits large derivation sections on line boundaries across worker threads, with automatic sequential fallback for multi-line entries.
- **Structure-of-Arrays (SoA) slabs:** Stores terms and multipliers as parallel `u32` indices and 16-byte `Copy` rationals (`CompactRat`, `20 B/entry`). A side-table pool holds wide fractions.
- **Three-tier exact arithmetic:** Integer steps run in checked `i128` (Tier 0). Fractional steps run in 4-prime 62-bit `RNS` under `|x| < 2^246` (Tier 1), with `BigRational` fallback (Tier 2).
- **Direct `VIPR` 1.1 support:** Completes `lin weak` variable-bound hints in-memory and verifies every completed combination through the exact same certified path.

## Benchmarks

Measured on Zen 4 (3-rep medians) against official C++ `viprchk`. The test file is the published `457.93 MB` `exact-SCIP` 10.0.3 Chvatal $n=8$ proof (`605,503` derivations, Zenodo `21603128`):

| Checker | Wall Time | Throughput | Speedup | Peak Memory |
|---|---:|---:|---:|---:|
| Official C++ `viprchk` (`g++ -O3 -march=znver4 -DNDEBUG`, `GMP` 6.3.0) | `15.01 s` | `30.5 MB/s` | `1.00x` | `528 MB` |
| `vipr-fast -j 1` (single thread) | `3.24 s` | `141.2 MB/s` | `4.63x` | `800 MB` |
| `vipr-fast -j 16` (parallel `DER` parse and verify) | `0.506 s` | `905.0 MB/s` | `29.66x` | `805 MB` |

- **Zero BigInt fallbacks on the `458 MB` proof:** `503,025` Tier-0 `i128` + `58,456` Tier-1 `RNS` + `0` Tier-2 `BigRational`.
- **Exact `LeanVIPR` v1.1 benchmarks:** `26/26` verified directly in `0.810 s` (`-j 16`) or `2.531 s` (`-j 1`), with `98.36%` fast-path hits. Official `viprchk` verifies `0/26` directly without running `viprcomp` first.
- **Adversarial & Mutation Testing:** `23/23` (`100%`) exact match on `LeanVIPR/examples/audit/README.md` (including all `11/11` upstream soundness traps) and `100/100` strict invalid-direction mutations rejected.

## Formal Model & Trust Boundary

We formally proved the 4-prime 62-bit modular arithmetic model and abstract scalar inference lemmas in [`lean/ViprRnsSoundness.lean`](lean/ViprRnsSoundness.lean):
- **Constants & Dynamic Range:** `safe_cap_lt_half_P`, `two_safe_cap_lt_P`, `coprime_p0_p1`, `coprime_p01_p2`, `coprime_p012_p3`, `garner_inv_p0_p1`, `garner_inv_p01_p2`, `garner_inv_p012_p3`, `half_digits_exact`, `half_digits_lt`.
- **CRT Uniqueness under `L1` Guard (`|x| < 2^246`):** `rns_eq_of_mod_eq_and_diff_bound`, `rns_eq_of_safe_cap`, `rns_zero_of_safe_cap`.
- **End-to-End Garner Sign Recovery:** `mixedRadixVal_lt_P`, `sign_iff_mod_le_half`, `lexLe4_iff_val_le`, `garner_reconstruct_eq`, `garner_sign_sound`.
- **Abstract Scalar Inference Lemmas:** `vipr_lin_ge_sound`, `vipr_rnd_le_sound`, `vipr_rnd_ge_sound`, `vipr_uns_sound`, `vipr_dom_ge_sound`, `vipr_absurdity_ge_sound`.

**Scope & Caveats:**
- **Prior Art:** `VIPR` 1.0/1.1 format and `viprchk` / `viprchk_parallel` (`scipopt/vipr`; Cheung, Gleixner, and Steffy, 2017). Published Chvatal $n=8$ archive (Zenodo `21603128`) and `LeanVIPR` audit suite (`cruisesong7/LeanVIPR`).
- **Outside Lean 4:** Rust `vipr-rns` (`#![no_std]`, zero panic symbols), the `mmap` parser, and Tier-0/Tier-2 arithmetic are not extracted from Lean. Assumption tracking, `{ sol }` cutoff guards, and `lin weak` completion also sit in Rust. Instead, `verify.py` verifies Lean-to-Rust constant parity, compiler lints, zero-panic binary hygiene, 10 offline fixtures, and 50 randomized cases.
- **Baseline Note:** Official `viprchk_parallel.cpp` requires Intel oneTBB headers (`libtbb-dev`), which were not installed on the Zen 4 benchmark host. Its parser also remains single-threaded `std::istream`.

## Verification

Run all offline verification gates (manifest digests, Lean-to-Rust parity, Lean 4 compile, Rust checks, `nm` zero-panic audit, 10 fixtures, and 50 randomized differential cases):

```bash
python3 -I -O verify.py
```

See [`AUDIT.md`](AUDIT.md) for the full audit trail and proactive defect fixes.
