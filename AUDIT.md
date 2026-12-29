# Independent Verification and Audit Summary (`vipr-fast`)

**Attribution:** Drillable (AI-Assisted Research)
**Verdict:** Zero blocking soundness or hygiene defects remain. Proactive adversarial auditing caught six defect classes during development. Every class was fixed, regression-tested, and verified against both real `exact-SCIP` proofs and adversarial traps.

## 1. Proactive Audit Findings & Fixes

- **A1 (128-bit denominator cast wrap):** Casting `u128` scaling factors to `i128` via `as` wrapped silently on three `LeanVIPR` benchmarks (`egout`, `vpm1`, `alu7_2`). Replacing raw casts with checked `i128::try_from(...).ok()?` triggered clean Tier-2 fallback and verified `26/26` benchmarks.
- **A2 (`{ sol }` cutoff soundness guard):** Upstream `viprchk` and `viprchk_parallel` accept proofs where an integral `{ sol }` cutoff derives a false lower bound above `best_obj`. Tracking `uses_sol` propagation across every derivation closed both `viprchk_cutoff_false_lb` and `viprchkpar_cutoff_absurd_lb`. Rows depending on `{ sol }` cannot certify `lb > best_obj` for minimization or `ub < best_obj` for maximization.
- **A3 (Strict `VIPR` spec parser rules):** We added fail-closed rejection of duplicate variable indices (`dup_index`) and duplicate constraint indices (`dup_multiplier`). We also reject trailing garbage tokens (`trailing`) and references past `max_ref_idx` (`spec_final_use_hint`). This achieved `23/23` (`100%`) exact match on `LeanVIPR/examples/audit/README.md`.
- **A4 (End-to-end Garner reconstruction proof in Lean 4):** Initial Lean 4 formalization proved CRT uniqueness and `lexLe4` equivalence separately. Adding `garner_reconstruct_eq` and `garner_sign_sound` closed the full chain from 4-prime residues `(x mod p0..p3)` through Garner mixed-radix digits to exact sign `0 <= x`.
- **A5 (Allocation-free Tier-1 `RNS` bound scaling):** Early `mul_u256_u128_checked` allocated temporary `BigUint` values when `comb_scale > 1`. Replacing it with pure 4x2 `u128` limb arithmetic eliminated heap allocations inside Tier-1 `RNS` and passed 2,000 randomized `BigUint` differential tests.
- **A6 (Memory footprint & drop-glue elimination):** We replaced 40-byte `enum Rat` AoS slabs (`48 B/term`) with 16-byte `Copy` `CompactRat` SoA slabs (`20 B/term`). We also unmapped `mmap` before checking. Peak memory on the `458 MB` proof dropped from `1,555 MB` to `800 MB`, and 16-thread wall time fell from `0.94 s` to `0.506 s`.

## 2. Pure-Kernel Lean 4 Axiom Trace (`lean/ViprRnsSoundness.lean`)

- **Compiler:** Lean `4.34.0`, `Init`-only (zero Mathlib, zero external packages).
- **Build:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `ofReduceBool`, `0` custom axioms.
- **Transitive `#print axioms` check:**
  - `[propext, Quot.sound]` on `rns_eq_of_safe_cap`, `rns_zero_of_safe_cap`, `sign_iff_mod_le_half`, `garner_reconstruct_eq`, `vipr_lin_ge_sound`, `vipr_rnd_le_sound`, `vipr_rnd_ge_sound`, and `vipr_uns_sound`.
  - `[propext, Classical.choice, Quot.sound]` on `lexLe4_iff_val_le` and `garner_sign_sound`.

## 3. Verification Scope & Trust Boundary

1. **Machine-checked in Lean 4:** Lean certifies pairwise coprimality of the four 62-bit primes, modular inverses, `HALF_DIGITS` reconstruction, and `2 * 2^246 < P`. It also proves CRT uniqueness under `|x| < 2^246`, end-to-end Garner sign soundness (`garner_sign_sound`), and abstract `lin`, `rnd`, `uns`, `dom`, and absurdity soundness.
2. **Checked offline by [`verify.py`](verify.py) (`python3 -I -O` safe):**
   - `MANIFEST.sha256` SHA-256 verification across every packaged file.
   - Exact Lean-to-Rust constant parity (`PRIMES`, `INV_*`, `HALF_DIGITS`, `SAFE_L1_CAP`) plus deterministic 64-bit Miller-Rabin primality checks.
   - Live Lean 4 compilation and transitive axiom trace inspection.
   - Rust quality gates: formatting check, strict workspace clippy with warnings denied, release unit tests, release build, and `nm` zero-panic audit on `libvipr_rns.rlib`.
   - End-to-end CLI verification of 10 bundled fixtures (3 valid `VIPR` 1.0/1.1 certificates + 7 adversarial negative controls) at both `-j 1` and `-j 4`.
   - 50-case randomized differential fuzz check (25 valid dyadic certificates hitting Tier-1 `RNS` + 25 strictly invalid mutated controls).
3. **External large-corpus verification (Hetzner Zen 4, Ryzen 9 7950X3D):**
   - `457.93 MB` published Chvatal $n=8$ `exact-SCIP` 10.0.3 proof (Zenodo `21603128`, `605,503` derivations) verified with `0` Tier-2 fallbacks. Median wall time was `0.506 s` at `-j 16` (`905.0 MB/s`, `29.66x` vs official `viprchk` at `15.01 s`) and `3.242 s` at `-j 1` (`4.63x`), with `800 MB` peak memory.
   - `26/26` `LeanVIPR` `exact-SCIP` v1.1 benchmarks verified (`0.810 s` at `-j 16`, `2.531 s` at `-j 1`, `98.36%` fast-path hits).
   - `23/23` exact match on `LeanVIPR/examples/audit/README.md` and `100/100` strict invalid-direction mutations rejected.
4. **Explicit trust boundary:** Rust code is not formally verified or extracted from Lean 4. Soundness of parsing, assumption tracking, `lin weak` completion, and `num-rational` Tier-2 arithmetic relies on Rust memory safety, compiler lints, unit tests, and differential testing.

## 4. Artifact Inventory (SHA-256)

See [`MANIFEST.sha256`](MANIFEST.sha256) for the exact cryptographic digest of every file in this package.
