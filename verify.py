#!/usr/bin/env python3
"""Zero-trust standalone verifier for `vipr-fast` and `ViprRnsSoundness.lean`.

Runs all checks by default with zero CLI flags (`python3 -I -O` safe via `require`):
  1. Verifies `MANIFEST.sha256` SHA-256 digests across every packaged file.
  2. Verifies exact Lean-to-Rust constant parity (`p0..p3`, Garner inverses, `HALF_DIGITS`, `SAFE_L1_CAP`)
     plus independent Python primality and modular-inverse proofs.
  3. Audits `lean/ViprRnsSoundness.lean` (static hygiene + live Lean 4 compile + `#print axioms` check).
  4. Runs Rust release checks (`cargo fmt --check`, `cargo clippy --workspace --all-targets -- -D warnings`,
     `cargo test --release`, `cargo build --release`, and `nm -u` zero-panic audit on `libvipr_rns.rlib`).
  5. Runs the compiled `vipr-fast` binary on all 10 bundled `fixtures/*.vipr` (3 valid + 7 adversarial
     negative controls) under both `-j 1` and `-j 4`, confirming Tier-1 RNS execution on dyadic input.
  6. Runs a randomized 50-case differential test (25 valid exact certificates + 25 strictly invalid
     mutated controls) in a temporary directory.
"""
from __future__ import annotations

import hashlib
import os
import random
import re
import shutil
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "lean" / "ViprRnsSoundness.lean"
RNS_RS = ROOT / "crates" / "vipr-rns" / "src" / "lib.rs"
MANIFEST = ROOT / "MANIFEST.sha256"
FIXTURES_DIR = ROOT / "fixtures"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(cond: bool, msg: str) -> None:
    """Fail-closed check retained under `python3 -I -O`."""
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd: list[str], cwd: Path = ROOT) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)


def find_lean_bin() -> str:
    for cand in (shutil.which("lean"), str(Path.home() / ".elan" / "bin" / "lean")):
        if cand and Path(cand).is_file():
            return cand
    raise RuntimeError("Lean 4 binary not found in PATH or ~/.elan/bin/lean")


def find_cargo_bin() -> str:
    for cand in (shutil.which("cargo"), str(Path.home() / ".cargo" / "bin" / "cargo")):
        if cand and Path(cand).is_file():
            return cand
    raise RuntimeError("Cargo binary not found in PATH or ~/.cargo/bin/cargo")


def is_prime_deterministic_64(n: int) -> bool:
    """Deterministic Miller-Rabin primality test exact for all n < 2^64."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def check_manifest() -> int:
    require(MANIFEST.is_file(), f"Missing {MANIFEST}")
    lines = [ln.strip() for ln in MANIFEST.read_text(encoding="utf-8").splitlines() if ln.strip()]
    require(len(lines) >= 10, f"MANIFEST.sha256 has too few entries ({len(lines)})")
    for ln in lines:
        parts = ln.split(None, 1)
        require(len(parts) == 2, f"Malformed manifest line: {ln!r}")
        expected_sha, rel_path = parts[0], parts[1].strip()
        target = ROOT / rel_path
        require(target.is_file(), f"Manifest target missing: {rel_path}")
        actual_sha = sha256_file(target)
        require(
            actual_sha == expected_sha,
            f"SHA-256 mismatch for {rel_path}: expected {expected_sha}, got {actual_sha}",
        )
    return len(lines)


def parse_lean_nat_def(src: str, name: str) -> int:
    m = re.search(rf"^def\s+{re.escape(name)}\s*:\s*Nat\s*:=\s*([0-9_]+)\s*$", src, re.M)
    require(m is not None, f"Missing Lean constant {name}")
    assert m is not None
    return int(m.group(1).replace("_", ""))


def parse_rust_u64_const(src: str, name: str) -> int:
    m = re.search(rf"pub\s+const\s+{re.escape(name)}\s*:\s*u64\s*=\s*([0-9_]+)\s*;", src)
    require(m is not None, f"Missing Rust constant {name}")
    assert m is not None
    return int(m.group(1).replace("_", ""))


def parse_rust_u64_array4(src: str, name: str) -> list[int]:
    m = re.search(
        rf"pub\s+const\s+{re.escape(name)}\s*:\s*\[u64;\s*4\]\s*=\s*\[(.*?)\];",
        src,
        re.S,
    )
    require(m is not None, f"Missing Rust array constant {name}")
    assert m is not None
    body = re.sub(r"//.*", "", m.group(1))
    nums = [int(tok.strip().replace("_", "")) for tok in body.split(",") if tok.strip()]
    require(len(nums) == 4, f"Expected 4 entries in {name}, got {len(nums)}")
    return nums


def check_lean_rust_constant_parity() -> None:
    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    rust_src = RNS_RS.read_text(encoding="utf-8")

    lean_primes = [parse_lean_nat_def(lean_src, f"p{i}") for i in range(4)]
    rust_primes = parse_rust_u64_array4(rust_src, "PRIMES")
    require(lean_primes == rust_primes, f"PRIMES mismatch: lean={lean_primes}, rust={rust_primes}")

    for p in lean_primes:
        require(p < (1 << 62), f"Prime {p} exceeds 62 bits")
        require(is_prime_deterministic_64(p), f"Modulus {p} is not prime")

    lean_invs = [
        parse_lean_nat_def(lean_src, "inv_p0_p1"),
        parse_lean_nat_def(lean_src, "inv_p01_p2"),
        parse_lean_nat_def(lean_src, "inv_p012_p3"),
    ]
    rust_invs = [
        parse_rust_u64_const(rust_src, "INV_P0_P1"),
        parse_rust_u64_const(rust_src, "INV_P01_P2"),
        parse_rust_u64_const(rust_src, "INV_P012_P3"),
    ]
    require(lean_invs == rust_invs, f"Garner inverses mismatch: lean={lean_invs}, rust={rust_invs}")

    p0, p1, p2, p3 = lean_primes
    require((p0 * lean_invs[0]) % p1 == 1, "INV_P0_P1 invalid")
    require(((p0 * p1) * lean_invs[1]) % p2 == 1, "INV_P01_P2 invalid")
    require(((p0 * p1 * p2) * lean_invs[2]) % p3 == 1, "INV_P012_P3 invalid")

    lean_half = [parse_lean_nat_def(lean_src, f"half_d{i}") for i in range(4)]
    rust_half = parse_rust_u64_array4(rust_src, "HALF_DIGITS")
    require(lean_half == rust_half, f"HALF_DIGITS mismatch: lean={lean_half}, rust={rust_half}")

    big_p = p0 * p1 * p2 * p3
    half_p = (big_p - 1) // 2
    reconstructed = (
        lean_half[0]
        + lean_half[1] * p0
        + lean_half[2] * (p0 * p1)
        + lean_half[3] * (p0 * p1 * p2)
    )
    require(reconstructed == half_p, "HALF_DIGITS mixed-radix reconstruction mismatch")
    require(2 * (1 << 246) < big_p, "2 * SAFE_L1_CAP must be strictly below P")

    require("def SAFE_L1_CAP : Nat := 2 ^ 246" in lean_src, "Lean SAFE_L1_CAP mismatch")
    require("limbs: [0, 0, 0, 1u64 << 54]" in rust_src, "Rust SAFE_L1_CAP limb mismatch")


def check_lean_proof() -> int:
    src = LEAN_FILE.read_text(encoding="utf-8")
    stripped = re.sub(r"/-.*?-/", "", src, flags=re.S)
    for banned in ("sorry", "admit", "native_decide", "ofReduceBool", "axiom "):
        for idx, line in enumerate(stripped.splitlines(), start=1):
            code = line.split("--", 1)[0]
            if re.search(rf"\b{re.escape(banned.strip())}\b", code):
                raise RuntimeError(f"Banned token {banned!r} found in {LEAN_FILE.name} (line {idx} post-strip)")
    require("import " not in stripped, "ViprRnsSoundness.lean must remain Init-only (zero imports)")

    lean_bin = find_lean_bin()
    res = run_cmd([lean_bin, str(LEAN_FILE)])
    require(res.returncode == 0, f"Lean compile failed:\n{res.stdout}\n{res.stderr}")
    require("warning:" not in (res.stdout + res.stderr), f"Lean emitted warnings:\n{res.stderr}")

    axiom_lines = [ln for ln in res.stdout.splitlines() if "depends on axioms:" in ln]
    require(len(axiom_lines) >= 8, f"Expected >= 8 #print axioms lines, got {len(axiom_lines)}")
    for ln in axiom_lines:
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
        require(m is not None, f"Could not parse axiom line: {ln}")
        assert m is not None
        used = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
        extra = used - ALLOWED_AXIOMS
        require(not extra, f"Disallowed axioms {extra} in: {ln}")
    return len(axiom_lines)


def check_rust_workspace(target_dir: Path) -> Path:
    cargo = find_cargo_bin()
    env = os.environ.copy()
    cargo_dir = str(Path(cargo).parent)
    if cargo_dir not in env.get("PATH", ""):
        env["PATH"] = f"{cargo_dir}:{env.get('PATH', '')}"
    env["CARGO_TARGET_DIR"] = str(target_dir)

    def run_cargo(args: list[str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run([cargo] + args, cwd=str(ROOT), env=env, capture_output=True, text=True)

    for label, args in (
        ("cargo fmt --check", ["fmt", "--check"]),
        ("cargo clippy", ["clippy", "--workspace", "--all-targets", "--", "-D", "warnings"]),
        ("cargo test --release", ["test", "--release"]),
        ("cargo build --release", ["build", "--release"]),
        ("cargo build --release -p vipr-rns", ["build", "--release", "-p", "vipr-rns"]),
    ):
        r = run_cargo(args)
        require(r.returncode == 0, f"{label} failed:\n{r.stdout}\n{r.stderr}")

    rlibs = sorted((target_dir / "release").rglob("libvipr_rns*.rlib"))
    require(bool(rlibs), "Could not locate built libvipr_rns*.rlib")
    nm = shutil.which("nm")
    require(nm is not None, "nm binary required for zero-panic rlib audit")
    assert nm is not None
    nm_res = run_cmd([nm, "-u", str(rlibs[0])])
    banned_re = re.compile(r"(panic|slice_index|unwrap|expect|overflow|libm|__muloti4|__udivti3)")
    bad_syms = [ln for ln in nm_res.stdout.splitlines() if banned_re.search(ln)]
    require(not bad_syms, f"Panic or libm symbols found in {rlibs[0]}:\n" + "\n".join(bad_syms))

    bin_path = target_dir / "release" / "vipr-fast"
    require(bin_path.is_file(), f"Missing release binary {bin_path}")
    return bin_path


def check_bundled_fixtures(bin_path: Path) -> None:
    valid_files = [
        "valid_infeas_uns.vipr",
        "valid_min_range_sol.vipr",
        "valid_lin_weak_v11.vipr",
    ]
    invalid_files = [
        "invalid_cont_rnd.vipr",
        "invalid_cutoff_false_lb.vipr",
        "invalid_dup_index.vipr",
        "invalid_dup_multiplier.vipr",
        "invalid_final_use_hint.vipr",
        "invalid_trailing_garbage.vipr",
        "invalid_rhs_strengthened.vipr",
    ]

    for threads in ("1", "4"):
        for fname in valid_files:
            fpath = FIXTURES_DIR / fname
            require(fpath.is_file(), f"Missing fixture {fpath}")
            r = run_cmd([str(bin_path), "-j", threads, "--stats", str(fpath)])
            require(
                r.returncode == 0 and "VERIFIED" in r.stdout,
                f"Expected VERIFIED on {fname} (-j {threads}): rc={r.returncode}\n{r.stdout}\n{r.stderr}",
            )
            if fname == "valid_min_range_sol.vipr":
                require(
                    "tier1_rns4=1" in r.stdout and "tier2_big=0" in r.stdout,
                    f"Expected Tier-1 RNS hit on {fname}, got:\n{r.stdout}",
                )
        for fname in invalid_files:
            fpath = FIXTURES_DIR / fname
            require(fpath.is_file(), f"Missing fixture {fpath}")
            r = run_cmd([str(bin_path), "-j", threads, str(fpath)])
            require(
                r.returncode == 2 and "REJECTED:" in r.stderr,
                f"Expected REJECTED (exit 2) on {fname} (-j {threads}): rc={r.returncode}\n{r.stdout}\n{r.stderr}",
            )


def fmt_frac(f: Fraction) -> str:
    return f"{f.numerator}" if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def check_randomized_differential(bin_path: Path) -> None:
    """Verify 25 freshly synthesized valid dyadic certificates and 25 strictly invalid mutations."""
    rng = random.Random(20261229)
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        for case_id in range(25):
            # Build 2x2 dyadic exact linear combination with 48-bit power-of-2 multipliers (Tier-1 RNS).
            shift = rng.randint(40, 52)
            den = 1 << shift
            a00, a01 = rng.randint(1, 20), rng.randint(-15, 15)
            a10, a11 = rng.randint(-15, 15), rng.randint(1, 20)
            m0 = Fraction(rng.randint(1, 50000), den)
            m1 = Fraction(rng.randint(1, 50000), den)
            x_sol = rng.randint(1, 10)
            y_sol = rng.randint(1, 10)
            b0 = a00 * x_sol + a01 * y_sol - rng.randint(0, 5)
            b1 = a10 * x_sol + a11 * y_sol - rng.randint(0, 5)

            c0 = m0 * a00 + m1 * a10
            c1 = m0 * a01 + m1 * a11
            rhs_comb = m0 * b0 + m1 * b1
            obj_val = c0 * x_sol + c1 * y_sol
            require(obj_val >= rhs_comb, "Internal generator invariant failed")

            obj_terms = []
            if c0 != 0:
                obj_terms.append(f"0 {fmt_frac(c0)}")
            if c1 != 0:
                obj_terms.append(f"1 {fmt_frac(c1)}")

            def render(rhs_delta: Fraction) -> str:
                claimed = rhs_comb + rhs_delta
                lines = [
                    "VER 1.0",
                    "VAR 2",
                    "x0 x1",
                    "INT 2",
                    "0 1",
                    "OBJ min",
                    f"{len(obj_terms)} " + " ".join(obj_terms),
                    "CON 2 0",
                    f"c0 G {b0} 2 0 {a00} 1 {a01}",
                    f"c1 G {b1} 2 0 {a10} 1 {a11}",
                    f"RTP range {fmt_frac(claimed)} {fmt_frac(obj_val)}",
                    "SOL 1",
                    f"s0 2 0 {x_sol} 1 {y_sol}",
                    "DER 1",
                    f"d0 G {fmt_frac(claimed)} OBJ {{ lin 2 0 {fmt_frac(m0)} 1 {fmt_frac(m1)} }} -1",
                ]
                return "\n".join(lines) + "\n"

            valid_path = td_path / f"rand_valid_{case_id}.vipr"
            valid_path.write_text(render(Fraction(0)), encoding="utf-8")
            rv = run_cmd([str(bin_path), "-j", "1", "--stats", str(valid_path)])
            require(
                rv.returncode == 0 and "tier1_rns4=1" in rv.stdout,
                f"Random valid case {case_id} failed:\n{rv.stdout}\n{rv.stderr}",
            )

            # Mutate claimed lower bound strictly above exact derived RHS by +1/den.
            bad_path = td_path / f"rand_bad_{case_id}.vipr"
            bad_path.write_text(render(Fraction(1, den)), encoding="utf-8")
            rb = run_cmd([str(bin_path), "-j", "1", str(bad_path)])
            require(
                rb.returncode == 2,
                f"Random invalid case {case_id} was not rejected (rc={rb.returncode})",
            )


def main() -> None:
    t0 = time.perf_counter()
    n_manifest = check_manifest()
    check_lean_rust_constant_parity()
    n_axioms = check_lean_proof()
    with tempfile.TemporaryDirectory(prefix="vipr_fast_verify_") as td:
        bin_path = check_rust_workspace(Path(td))
        check_bundled_fixtures(bin_path)
        check_randomized_differential(bin_path)
    dt = time.perf_counter() - t0
    print(
        f"ALL VERIFICATION GATES PASSED ({dt:.2f}s): "
        f"manifest={n_manifest} files, lean_axioms={n_axioms} clean, "
        f"vipr-rns zero-panic clean, fixtures=10/10, randomized_diff=50/50"
    )


if __name__ == "__main__":
    main()
