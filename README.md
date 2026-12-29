# `vipr-fast`: Parallel Rust `VIPR` 1.0/1.1 Proof Checker with Lean 4 Certified Core

**Attribution:** Drillable (AI-Assisted Research)
- **Domain:** Exact Mixed-Integer Programming Certificate Verification
- **Lean 4 Kernel Proof:** [`lean/ViprRnsSoundness.lean`](lean/ViprRnsSoundness.lean) (`Init`-only Lean `4.34.0`, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only)
- **Zero-Panic Modular Crate:** [`crates/vipr-rns/src/lib.rs`](crates/vipr-rns/src/lib.rs) (`#![no_std]`, zero `unsafe`, zero panic symbols in `libvipr_rns.rlib`)
- **Standalone Verifier:** [`verify.py`](verify.py) (zero-flag exact parity, Lean 4 compile, Rust checks, 10 offline fixtures, 50 randomized cases)
- **Audit Summary:** [`AUDIT.md`](AUDIT.md) | **Manifest:** [`MANIFEST.sha256`](MANIFEST.sha256)

## Layer 0: Plain English

### 1. The Problem
Exact mixed-integer programming solvers emit `.vipr` certificates to prove optimality or infeasibility. Real `exact-SCIP` certificates reach hundreds of megabytes. The reference C++ checker `viprchk` parses text sequentially with `std::istream` and builds `std::map` trees over `GMP` rationals. On a real `457.93 MB` `exact-SCIP` proof, `viprchk` takes `15.01 s` (`30.5 MB/s`). In addition, differential testing in `LeanVIPR` exposed `11` soundness bugs accepted by upstream `viprchk` or `viprchk_parallel`.

### 2. What We Built and Proved
We built `vipr-fast`, a standalone memory-safe Rust verifier for `VIPR` 1.0 and 1.1 certificates with zero C or `GMP` dependencies. It uses zero-copy `mmap` and flat Structure-of-Arrays (SoA) slabs built on 16-byte `Copy` rationals (`CompactRat`). It parses and checks derivations in parallel across three exact arithmetic tiers (`i128` -> 4-prime 62-bit `RNS` -> `BigRational`).

We formally proved the mathematical soundness of the 4-prime 62-bit modular arithmetic model and abstract scalar inference lemmas in [`lean/ViprRnsSoundness.lean`](lean/ViprRnsSoundness.lean):
- **Constants & Dynamic Range:** `safe_cap_lt_half_P`, `two_safe_cap_lt_P`, `coprime_p0_p1`, `coprime_p01_p2`, `coprime_p012_p3`, `garner_inv_p0_p1`, `garner_inv_p01_p2`, `garner_inv_p012_p3`, `half_digits_exact`, `half_digits_lt`.
- **CRT Uniqueness under `L1` Guard (`|x| < 2^246`):** `rns_eq_of_mod_eq_and_diff_bound`, `rns_eq_of_safe_cap`, `rns_zero_of_safe_cap`.
- **End-to-End Garner Sign Recovery:** `mixedRadixVal_lt_P`, `sign_iff_mod_le_half`, `lexLe4_iff_val_le`, `garner_reconstruct_eq`, `garner_sign_sound`.
- **Proof-Rule Soundness:** `vipr_lin_ge_sound`, `vipr_rnd_le_sound`, `vipr_rnd_ge_sound`, `vipr_uns_sound`, `vipr_dom_ge_sound`, `vipr_absurdity_ge_sound`.

### 3. Benchmark & Verification Summary (Zen 4, 3-Rep Medians)

| Checker (`457.93 MB` Chvatal $n=8$ proof, `605,503` derivations) | Wall Time | Throughput | Speedup | Peak Memory |
|---|---:|---:|---:|---:|
| Official C++ `viprchk` (`g++ -O3 -march=znver4 -DNDEBUG`, `GMP` 6.3.0) | `15.01 s` | `30.5 MB/s` | `1.00x` | `528 MB` |
| `vipr-fast -j 1` (single thread, zero C or `GMP` deps) | `3.24 s` | `141.2 MB/s` | `4.63x` | `800 MB` |
| `vipr-fast -j 16` (parallel `DER` parse and verify) | `0.506 s` | `905.0 MB/s` | `29.66x` | `805 MB` |

- **Zero BigInt fallbacks on the `458 MB` proof:** `503,025` Tier-0 `i128` + `58,456` Tier-1 `RNS` + `0` Tier-2 `BigRational`.
- **Exact `LeanVIPR` v1.1 benchmarks:** `26/26` verified directly in `0.810 s` (`-j 16`) or `2.531 s` (`-j 1`), with `98.36%` fast-path hits. Official `viprchk` verifies `0/26` directly without running `viprcomp` first.
- **Adversarial & Mutation Testing:** `23/23` (`100%`) exact match on `LeanVIPR/examples/audit/README.md` (including all `11/11` upstream soundness traps) and `100/100` strict invalid-direction mutations rejected.

### 4. Real-World Use
- **Exact solver teams (`exact-SCIP`, `SoPlex`, `PaPILO`):** Verify multi-hundred-megabyte `VIPR` 1.0 and 1.1 proofs in sub-second wall time during CI and benchmarking.
- **Formal combinatorics and computer-assisted math researchers:** Check large Chvatal, Ramsey, or polyhedral infeasibility certificates without `GMP` build dependencies.
- **Verification auditors:** Cross-check solver proofs against an independent memory-safe Rust verifier that rejects known `viprchk` and `viprchk_parallel` soundness bugs.

## Layer 1: Prior Art Split & Exact Scope Caveats
- **Credited Prior Art:** `VIPR` 1.0/1.1 format and reference C++ checkers `viprchk` and `viprchk_parallel` (`scipopt/vipr`; Cheung, Gleixner, and Steffy, 2017). Published Chvatal $n=8$ `exact-SCIP` 10.0.3 proof archive (Zenodo record `21603128`). Formal audit suite and v1.1 benchmarks (`cruisesong7/LeanVIPR`).
- **New Results:** We deliver a memory-safe Rust `VIPR` 1.0/1.1 checker with 16-byte `CompactRat` SoA slabs and parallel line-chunked `DER` parsing. Its Rust 4-prime 62-bit `RNS` engine (backed by our Lean 4 arithmetic model) reaches `905 MB/s` (`29.66x` over `viprchk` at 16 threads, `4.63x` single-threaded). It also achieves `23/23` exact compliance on the `LeanVIPR` audit suite.
- **Proved in Lean 4:** Pairwise coprimality of `p0..p3`, Garner inverses, `HALF_DIGITS`, and CRT uniqueness under `|x| < 2^246`. Lean also certifies end-to-end Garner sign recovery (`garner_sign_sound`) and abstract `lin`, `rnd`, `uns`, `dom`, and absurdity soundness.
- **Verified Outside Lean 4 (Rust + `verify.py`):** Rust `vipr-rns` (`#![no_std]`, zero panic symbols), the `mmap` parser, and Tier-0/Tier-2 arithmetic are not extracted from Lean. The assumption dependency graph, `{ sol }` cutoff tracking, and `lin weak` completion also sit in Rust. Instead, `verify.py` checks Lean-to-Rust constant parity, Rust compiler lints, binary hygiene, 10 offline fixtures, and 50 randomized cases.
- **Baseline Note:** Official `viprchk_parallel.cpp` requires Intel oneTBB headers (`libtbb-dev`), which were not installed on the Zen 4 benchmark host. Its parser also remains single-threaded `std::istream`.

## Layer 2: Independent Audit Summary
See [`AUDIT.md`](AUDIT.md).

## Layer 3: How to Verify Every Claim
```bash
python3 -I -O verify.py
```
To check any `.vipr` certificate directly:
```bash
cargo build --release
./target/release/vipr-fast -j 16 --stats /path/to/proof.vipr
```
