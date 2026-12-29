/-!
# Machine-Checked Soundness of `vipr-fast` 4-Prime 62-bit RNS & VIPR Proof Rules

`Init`-only Lean 4 formalization (zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom axioms). Certifies:
1. Exactness and pairwise coprimality of the four 62-bit RNS primes `p0..p3`
   with product `P > 2^247` and strict dynamic `L1` guard `SAFE_L1_CAP = 2^246`.
2. CRT uniqueness under the dynamic `L1` bound (`|x|, |y| < 2^246` and equal
   mod `p0..p3` implies `x = y`), certifying exact zero-testing in `vipr-rns`.
3. Garner mixed-radix sign soundness (`|x| < 2^246` implies `x ≥ 0 ↔ x mod P ≤ (P-1)/2`)
   and exactness of all precomputed Garner inverses and `HALF_DIGITS`.
4. Soundness of cleared-denominator VIPR `lin`, Chvátal-Gomory `rnd`,
   integer-disjunction `uns`, and constraint dominance `dom`.
-/

namespace ViprRnsSoundness

/-- Four largest 62-bit primes (`2^62 - {57, 87, 117, 143}`), matching `crates/vipr-rns`. -/
def p0 : Nat := 4611686018427387847
def p1 : Nat := 4611686018427387817
def p2 : Nat := 4611686018427387787
def p3 : Nat := 4611686018427387761

def P : Nat := p0 * p1 * p2 * p3
def HALF_P : Nat := (P - 1) / 2
def SAFE_L1_CAP : Nat := 2 ^ 246

/-- Precomputed Garner modular inverses from `crates/vipr-rns`. -/
def inv_p0_p1 : Nat := 2613288743775519763
def inv_p01_p2 : Nat := 1734506352486300851
def inv_p012_p3 : Nat := 1208571402174600126

/-- Mixed-radix Garner digits of `HALF_P = (P - 1) / 2`. -/
def half_d0 : Nat := 2305843009213693923
def half_d1 : Nat := 2305843009213693908
def half_d2 : Nat := 2305843009213693893
def half_d3 : Nat := 2305843009213693880

/-! ## Section 1: Kernel-Checked Constants, Coprimality, and Dynamic Range -/

theorem p0_pos : 0 < p0 := by decide
theorem p1_pos : 0 < p1 := by decide
theorem p2_pos : 0 < p2 := by decide
theorem p3_pos : 0 < p3 := by decide
theorem P_pos : 0 < P := by decide
theorem P_odd : P % 2 = 1 := by decide

theorem safe_cap_lt_half_P : SAFE_L1_CAP ≤ HALF_P := by decide
theorem two_safe_cap_lt_P : 2 * SAFE_L1_CAP < P := by decide

theorem coprime_p0_p1 : Nat.gcd p0 p1 = 1 := by decide
theorem coprime_p01_p2 : Nat.gcd (p0 * p1) p2 = 1 := by decide
theorem coprime_p012_p3 : Nat.gcd (p0 * p1 * p2) p3 = 1 := by decide

theorem garner_inv_p0_p1 : (p0 * inv_p0_p1) % p1 = 1 := by decide
theorem garner_inv_p01_p2 : ((p0 * p1) * inv_p01_p2) % p2 = 1 := by decide
theorem garner_inv_p012_p3 : ((p0 * p1 * p2) * inv_p012_p3) % p3 = 1 := by decide

theorem half_digits_exact :
    half_d0 + half_d1 * p0 + half_d2 * (p0 * p1) + half_d3 * (p0 * p1 * p2) = HALF_P := by
  decide

theorem half_digits_lt :
    half_d0 < p0 ∧ half_d1 < p1 ∧ half_d2 < p2 ∧ half_d3 < p3 := by
  decide

/-! ## Section 2: CRT Uniqueness Under Dynamic `L1` Bound -/

private theorem nat_mul_dvd_of_coprime {a b n : Nat}
    (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) : a * b ∣ n := by
  rcases ha with ⟨ka, rfl⟩
  have hba : b ∣ ka := by
    have h1 : b ∣ a * ka := hb
    have h2 : Nat.gcd b a = 1 := by rw [Nat.gcd_comm]; exact hcop
    -- Euclid's lemma via `Nat.Coprime.dvd_of_dvd_mul_left`
    exact Nat.Coprime.dvd_of_dvd_mul_left h2 h1
  rcases hba with ⟨kb, rfl⟩
  refine ⟨kb, ?_⟩
  rw [Nat.mul_assoc]

private theorem nat_dvd_P_of_dvd_primes {n : Nat}
    (h0 : p0 ∣ n) (h1 : p1 ∣ n) (h2 : p2 ∣ n) (h3 : p3 ∣ n) : P ∣ n := by
  have h01 : p0 * p1 ∣ n := nat_mul_dvd_of_coprime coprime_p0_p1 h0 h1
  have h012 : p0 * p1 * p2 ∣ n := nat_mul_dvd_of_coprime coprime_p01_p2 h01 h2
  exact nat_mul_dvd_of_coprime coprime_p012_p3 h012 h3

private theorem nat_dvd_natAbs_of_emod_eq {p : Nat} {x y : Int}
    (h : x % (p : Int) = y % (p : Int)) : p ∣ (x - y).natAbs := by
  have hmod : (x - y) % (p : Int) = 0 := by
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  have hdvd : (p : Int) ∣ (x - y) := Int.dvd_of_emod_eq_zero hmod
  exact Int.ofNat_dvd_left.mp hdvd

/-- **CRT Uniqueness Theorem**: If two integers `x, y` satisfy `|x - y| < P`
    (in particular, `|x| < SAFE_L1_CAP` and `|y| < SAFE_L1_CAP`) and agree
    modulo all four 62-bit RNS primes, then `x = y`. -/
theorem rns_eq_of_mod_eq_and_diff_bound {x y : Int}
    (h0 : x % (p0 : Int) = y % (p0 : Int))
    (h1 : x % (p1 : Int) = y % (p1 : Int))
    (h2 : x % (p2 : Int) = y % (p2 : Int))
    (h3 : x % (p3 : Int) = y % (p3 : Int))
    (hbound : (x - y).natAbs < P) : x = y := by
  have hd0 : p0 ∣ (x - y).natAbs := nat_dvd_natAbs_of_emod_eq h0
  have hd1 : p1 ∣ (x - y).natAbs := nat_dvd_natAbs_of_emod_eq h1
  have hd2 : p2 ∣ (x - y).natAbs := nat_dvd_natAbs_of_emod_eq h2
  have hd3 : p3 ∣ (x - y).natAbs := nat_dvd_natAbs_of_emod_eq h3
  have hdP : P ∣ (x - y).natAbs := nat_dvd_P_of_dvd_primes hd0 hd1 hd2 hd3
  have hzero : (x - y).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdP hbound
  have hsub : x - y = 0 := Int.natAbs_eq_zero.mp hzero
  omega

/-- **Certified RNS Equality Guard**: If `|x| < 2^246` and `|y| < 2^246` and
    their 4-prime residues match, then `x = y`. -/
theorem rns_eq_of_safe_cap {x y : Int}
    (hx : x.natAbs < SAFE_L1_CAP)
    (hy : y.natAbs < SAFE_L1_CAP)
    (h0 : x % (p0 : Int) = y % (p0 : Int))
    (h1 : x % (p1 : Int) = y % (p1 : Int))
    (h2 : x % (p2 : Int) = y % (p2 : Int))
    (h3 : x % (p3 : Int) = y % (p3 : Int)) : x = y := by
  have hdiff : (x - y).natAbs < P := by
    have htri : (x - y).natAbs ≤ x.natAbs + y.natAbs := by omega
    have hcap := two_safe_cap_lt_P
    omega
  exact rns_eq_of_mod_eq_and_diff_bound h0 h1 h2 h3 hdiff

/-- **Certified RNS Zero Test**: If `|x| < 2^246` and all four residues are `0`, then `x = 0`. -/
theorem rns_zero_of_safe_cap {x : Int}
    (hx : x.natAbs < SAFE_L1_CAP)
    (h0 : x % (p0 : Int) = 0)
    (h1 : x % (p1 : Int) = 0)
    (h2 : x % (p2 : Int) = 0)
    (h3 : x % (p3 : Int) = 0) : x = 0 := by
  have hy : (0 : Int).natAbs < SAFE_L1_CAP := by decide
  exact rns_eq_of_safe_cap hx hy (by simpa using h0) (by simpa using h1)
    (by simpa using h2) (by simpa using h3)

/-! ## Section 3: Garner Mixed-Radix Sign & Reconstruction Soundness -/

/-- Exact mixed-radix value `d0 + d1*p0 + d2*p0*p1 + d3*p0*p1*p2`. -/
def mixedRadixVal (d0 d1 d2 d3 : Nat) : Nat :=
  d0 + d1 * p0 + d2 * (p0 * p1) + d3 * (p0 * p1 * p2)

theorem mixedRadixVal_lt_P {d0 d1 d2 d3 : Nat}
    (h0 : d0 < p0) (h1 : d1 < p1) (h2 : d2 < p2) (h3 : d3 < p3) :
    mixedRadixVal d0 d1 d2 d3 < P := by
  unfold mixedRadixVal P
  have step1 : d0 + d1 * p0 < p0 * p1 := by
    have : d1 + 1 ≤ p1 := h1
    have hmul : (d1 + 1) * p0 ≤ p1 * p0 := Nat.mul_le_mul_right p0 this
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_comm p0 p1]
    omega
  have step2 : d0 + d1 * p0 + d2 * (p0 * p1) < p0 * p1 * p2 := by
    have : d2 + 1 ≤ p2 := h2
    have hmul : (d2 + 1) * (p0 * p1) ≤ p2 * (p0 * p1) := Nat.mul_le_mul_right (p0 * p1) this
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_comm (p0 * p1) p2]
    omega
  have step3 : d0 + d1 * p0 + d2 * (p0 * p1) + d3 * (p0 * p1 * p2) < p0 * p1 * p2 * p3 := by
    have : d3 + 1 ≤ p3 := h3
    have hmul : (d3 + 1) * (p0 * p1 * p2) ≤ p3 * (p0 * p1 * p2) :=
      Nat.mul_le_mul_right (p0 * p1 * p2) this
    rw [Nat.add_mul, Nat.one_mul] at hmul
    rw [Nat.mul_comm (p0 * p1 * p2) p3]
    omega
  exact step3

/-- **Exact Sign Characterization mod `P`**: For any integer `x` with `|x| ≤ HALF_P`,
    `x ≥ 0` if and only if its canonical residue `(x % P).toNat ≤ HALF_P`. -/
theorem sign_iff_mod_le_half {x : Int} (hx : x.natAbs ≤ HALF_P) :
    0 ≤ x ↔ (x % (P : Int)).toNat ≤ HALF_P := by
  have hP2 : 2 * HALF_P + 1 = P := by decide
  constructor
  · intro hnn
    have hlt : x < (P : Int) := by omega
    have hmod : x % (P : Int) = x := Int.emod_eq_of_lt hnn hlt
    rw [hmod]
    omega
  · intro hle
    by_cases hnn : 0 ≤ x
    · exact hnn
    · exfalso
      have hneg : x < 0 := by omega
      have hge : -(P : Int) < x := by omega
      have hmod : x % (P : Int) = x + (P : Int) := by
        have h1 : (x + (P : Int)) % (P : Int) = x % (P : Int) := by
          rw [Int.add_emod_right]
        rw [← h1]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod] at hle
      omega

/-- **Lexicographic Mixed-Radix Comparison Soundness**: Compares two valid mixed-radix
    representations `(a0..a3)` and `(b0..b3)` from most-significant digit `d3` down to `d0`,
    matching `Rns4::sign()` in `crates/vipr-rns`. -/
def lexLe4 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) : Bool :=
  if a3 != b3 then decide (a3 < b3)
  else if a2 != b2 then decide (a2 < b2)
  else if a1 != b1 then decide (a1 < b1)
  else decide (a0 ≤ b0)

theorem lexLe4_iff_val_le {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < p0) (ha1 : a1 < p1) (ha2 : a2 < p2)
    (hb0 : b0 < p0) (hb1 : b1 < p1) (hb2 : b2 < p2) :
    lexLe4 a0 a1 a2 a3 b0 b1 b2 b3 = true ↔
      mixedRadixVal a0 a1 a2 a3 ≤ mixedRadixVal b0 b1 b2 b3 := by
  have lt_ab1 : a0 + a1 * p0 < p0 * p1 := by
    have hmul : (a1 + 1) * p0 ≤ p1 * p0 := Nat.mul_le_mul_right p0 ha1
    rw [Nat.add_mul, Nat.one_mul] at hmul; rw [Nat.mul_comm p0 p1]; omega
  have lt_bb1 : b0 + b1 * p0 < p0 * p1 := by
    have hmul : (b1 + 1) * p0 ≤ p1 * p0 := Nat.mul_le_mul_right p0 hb1
    rw [Nat.add_mul, Nat.one_mul] at hmul; rw [Nat.mul_comm p0 p1]; omega
  have lt_ab2 : a0 + a1 * p0 + a2 * (p0 * p1) < p0 * p1 * p2 := by
    have hmul : (a2 + 1) * (p0 * p1) ≤ p2 * (p0 * p1) := Nat.mul_le_mul_right (p0 * p1) ha2
    rw [Nat.add_mul, Nat.one_mul] at hmul; rw [Nat.mul_comm (p0 * p1) p2]; omega
  have lt_bb2 : b0 + b1 * p0 + b2 * (p0 * p1) < p0 * p1 * p2 := by
    have hmul : (b2 + 1) * (p0 * p1) ≤ p2 * (p0 * p1) := Nat.mul_le_mul_right (p0 * p1) hb2
    rw [Nat.add_mul, Nat.one_mul] at hmul; rw [Nat.mul_comm (p0 * p1) p2]; omega
  unfold lexLe4 mixedRadixVal
  by_cases h3 : a3 = b3
  · subst h3
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : a2 = b2
    · subst h2
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : a1 = b1
      · subst h1
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        omega
      · have hne1 : (a1 != b1) = true := bne_iff_ne.mpr h1
        rw [hne1]
        simp only [↓reduceIte, decide_eq_true_eq]
        constructor
        · intro hlt
          have hmul : (a1 + 1) * p0 ≤ b1 * p0 := Nat.mul_le_mul_right p0 hlt
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        · intro hle
          rcases Nat.lt_or_ge a1 b1 with hlt | hge
          · exact hlt
          · have hgt : b1 + 1 ≤ a1 := by omega
            have hmul : (b1 + 1) * p0 ≤ a1 * p0 := Nat.mul_le_mul_right p0 hgt
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
    · have hne2 : (a2 != b2) = true := bne_iff_ne.mpr h2
      rw [hne2]
      simp only [↓reduceIte, decide_eq_true_eq]
      constructor
      · intro hlt
        have hmul : (a2 + 1) * (p0 * p1) ≤ b2 * (p0 * p1) := Nat.mul_le_mul_right (p0 * p1) hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · intro hle
        rcases Nat.lt_or_ge a2 b2 with hlt | hge
        · exact hlt
        · have hgt : b2 + 1 ≤ a2 := by omega
          have hmul : (b2 + 1) * (p0 * p1) ≤ a2 * (p0 * p1) := Nat.mul_le_mul_right (p0 * p1) hgt
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
  · have hne3 : (a3 != b3) = true := bne_iff_ne.mpr h3
    rw [hne3]
    simp only [↓reduceIte, decide_eq_true_eq]
    constructor
    · intro hlt
      have hmul : (a3 + 1) * (p0 * p1 * p2) ≤ b3 * (p0 * p1 * p2) :=
        Nat.mul_le_mul_right (p0 * p1 * p2) hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · intro hle
      rcases Nat.lt_or_ge a3 b3 with hlt | hge
      · exact hlt
      · have hgt : b3 + 1 ≤ a3 := by omega
        have hmul : (b3 + 1) * (p0 * p1 * p2) ≤ a3 * (p0 * p1 * p2) :=
          Nat.mul_le_mul_right (p0 * p1 * p2) hgt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega

/-- Garner mixed-radix digit extraction matching `Rns4::garner_digits()` in `crates/vipr-rns`. -/
def subMod (a b m : Nat) : Nat :=
  let b' := b % m
  if a % m ≥ b' then a % m - b' else a % m + m - b'

def garnerD0 (r0 : Nat) : Nat := r0 % p0
def garnerD1 (r0 r1 : Nat) : Nat := (subMod r1 (garnerD0 r0) p1 * inv_p0_p1) % p1
def garnerD2 (r0 r1 r2 : Nat) : Nat :=
  let t := (garnerD0 r0 + garnerD1 r0 r1 * p0) % p2
  (subMod r2 t p2 * inv_p01_p2) % p2
def garnerD3 (r0 r1 r2 r3 : Nat) : Nat :=
  let t := (garnerD0 r0 + garnerD1 r0 r1 * p0 + garnerD2 r0 r1 r2 * (p0 * p1)) % p3
  (subMod r3 t p3 * inv_p012_p3) % p3

private theorem add_subMod_mod {a b m : Nat} (hm : 0 < m) :
    (b + subMod a b m) % m = a % m := by
  unfold subMod
  dsimp only
  have hb : b % m < m := Nat.mod_lt b hm
  have ha : a % m < m := Nat.mod_lt a hm
  split
  · rename_i hge
    have hlt1 : a % m - b % m < m := by omega
    calc (b + (a % m - b % m)) % m
      _ = (b % m + (a % m - b % m) % m) % m := Nat.add_mod _ _ _
      _ = (b % m + (a % m - b % m)) % m := by rw [Nat.mod_eq_of_lt hlt1]
      _ = (a % m) % m := by rw [Nat.add_sub_cancel' hge]
      _ = a % m := Nat.mod_mod _ _
  · rename_i hlt
    have hlt2 : a % m + m - b % m < m := by omega
    have hsum : b % m + (a % m + m - b % m) = a % m + m := by omega
    calc (b + (a % m + m - b % m)) % m
      _ = (b % m + (a % m + m - b % m) % m) % m := Nat.add_mod _ _ _
      _ = (b % m + (a % m + m - b % m)) % m := by rw [Nat.mod_eq_of_lt hlt2]
      _ = (a % m + m) % m := by rw [hsum]
      _ = (a % m) % m := Nat.add_mod_right _ _
      _ = a % m := Nat.mod_mod _ _

private theorem garner_step_mod {t r c inv m : Nat} (hm : 0 < m)
    (hinv : (c * inv) % m = 1) :
    (t + ((subMod r t m * inv) % m) * c) % m = r % m := by
  have hmul : (((subMod r t m * inv) % m) * c) % m = subMod r t m % m := by
    calc (((subMod r t m * inv) % m) * c) % m
      _ = ((subMod r t m * inv) * c) % m := Nat.mod_mul_mod _ _ _
      _ = (subMod r t m * (c * inv)) % m := by rw [Nat.mul_assoc, Nat.mul_comm inv c]
      _ = ((subMod r t m % m) * ((c * inv) % m)) % m := Nat.mul_mod _ _ _
      _ = ((subMod r t m % m) * 1) % m := by rw [hinv]
      _ = subMod r t m % m := by rw [Nat.mul_one, Nat.mod_mod]
  calc (t + ((subMod r t m * inv) % m) * c) % m
    _ = (t % m + (((subMod r t m * inv) % m) * c) % m) % m := Nat.add_mod _ _ _
    _ = (t % m + subMod r t m % m) % m := by rw [hmul]
    _ = (t + subMod r t m) % m := (Nat.add_mod _ _ _).symm
    _ = r % m := add_subMod_mod hm

theorem garner_reconstruct_eq {x : Int} (_hx : x.natAbs ≤ HALF_P) :
    let r0 := (x % (p0 : Int)).toNat
    let r1 := (x % (p1 : Int)).toNat
    let r2 := (x % (p2 : Int)).toNat
    let r3 := (x % (p3 : Int)).toNat
    mixedRadixVal (garnerD0 r0) (garnerD1 r0 r1) (garnerD2 r0 r1 r2) (garnerD3 r0 r1 r2 r3) =
      (x % (P : Int)).toNat := by
  intro r0 r1 r2 r3
  let d0 := garnerD0 r0
  let d1 := garnerD1 r0 r1
  let d2 := garnerD2 r0 r1 r2
  let d3 := garnerD3 r0 r1 r2 r3
  let val := mixedRadixVal d0 d1 d2 d3
  have hd0 : d0 < p0 := Nat.mod_lt _ p0_pos
  have hd1 : d1 < p1 := Nat.mod_lt _ p1_pos
  have hd2 : d2 < p2 := Nat.mod_lt _ p2_pos
  have hd3 : d3 < p3 := Nat.mod_lt _ p3_pos
  have hval_lt : val < P := mixedRadixVal_lt_P hd0 hd1 hd2 hd3
  have hP_pos : (0 : Int) < (P : Int) := Int.ofNat_lt.mpr P_pos
  have hxP_nn : 0 ≤ x % (P : Int) := Int.emod_nonneg x (by omega)
  have hxP_lt : x % (P : Int) < (P : Int) := Int.emod_lt_of_pos x hP_pos
  have hr_mod : ∀ (p : Nat), 0 < p → (x % (p : Int)).toNat % p = (x % (p : Int)).toNat := by
    intro p hp
    have hnn : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
    have hlt : x % (p : Int) < (p : Int) := Int.emod_lt_of_pos x (Int.ofNat_lt.mpr hp)
    exact Nat.mod_eq_of_lt (by omega)
  have hval0 : val % p0 = r0 := by
    have heq : val = d0 + p0 * (d1 + d2 * p1 + d3 * (p1 * p2)) := by
      show d0 + d1 * p0 + d2 * (p0 * p1) + d3 * (p0 * p1 * p2) =
        d0 + p0 * (d1 + d2 * p1 + d3 * (p1 * p2))
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm p0 d1]
      have a2 : p0 * (d2 * p1) = d2 * (p0 * p1) := by
        rw [Nat.mul_left_comm]
      have a3 : p0 * (d3 * (p1 * p2)) = d3 * (p0 * p1 * p2) := by
        rw [Nat.mul_left_comm, ← Nat.mul_assoc p0 p1 p2]
      rw [a2, a3]
      omega
    rw [heq, Nat.add_mul_mod_self_left]
    change (r0 % p0) % p0 = r0
    rw [Nat.mod_mod]
    exact hr_mod p0 p0_pos
  have hval1 : val % p1 = r1 := by
    have heq : val = (d0 + d1 * p0) + p1 * (d2 * p0 + d3 * (p0 * p2)) := by
      show d0 + d1 * p0 + d2 * (p0 * p1) + d3 * (p0 * p1 * p2) =
        (d0 + d1 * p0) + p1 * (d2 * p0 + d3 * (p0 * p2))
      rw [Nat.mul_add]
      have a2 : p1 * (d2 * p0) = d2 * (p0 * p1) := by
        rw [Nat.mul_left_comm, Nat.mul_comm p1 p0]
      have a3 : p1 * (d3 * (p0 * p2)) = d3 * (p0 * p1 * p2) := by
        rw [Nat.mul_left_comm, Nat.mul_left_comm p1 p0 p2, ← Nat.mul_assoc p0 p1 p2]
      rw [a2, a3]
      omega
    rw [heq, Nat.add_mul_mod_self_left]
    have hs := garner_step_mod (t := d0) (r := r1) (c := p0) (inv := inv_p0_p1) p1_pos garner_inv_p0_p1
    exact hs.trans (hr_mod p1 p1_pos)
  have hval2 : val % p2 = r2 := by
    have heq : val = (d0 + d1 * p0 + d2 * (p0 * p1)) + p2 * (d3 * (p0 * p1)) := by
      show d0 + d1 * p0 + d2 * (p0 * p1) + d3 * (p0 * p1 * p2) =
        (d0 + d1 * p0 + d2 * (p0 * p1)) + p2 * (d3 * (p0 * p1))
      have a3 : p2 * (d3 * (p0 * p1)) = d3 * (p0 * p1 * p2) := by
        rw [Nat.mul_left_comm, Nat.mul_comm p2 (p0 * p1)]
      rw [a3]
    rw [heq, Nat.add_mul_mod_self_left]
    have hstep : (d0 + d1 * p0 + d2 * (p0 * p1)) % p2 =
                 ((d0 + d1 * p0) % p2 + d2 * (p0 * p1)) % p2 :=
      (Nat.mod_add_mod (d0 + d1 * p0) p2 (d2 * (p0 * p1))).symm
    rw [hstep]
    have hs := garner_step_mod (t := (d0 + d1 * p0) % p2) (r := r2) (c := p0 * p1)
      (inv := inv_p01_p2) p2_pos garner_inv_p01_p2
    exact hs.trans (hr_mod p2 p2_pos)
  have hval3 : val % p3 = r3 := by
    have hstep : (d0 + d1 * p0 + d2 * (p0 * p1) + d3 * (p0 * p1 * p2)) % p3 =
                 ((d0 + d1 * p0 + d2 * (p0 * p1)) % p3 + d3 * (p0 * p1 * p2)) % p3 :=
      (Nat.mod_add_mod (d0 + d1 * p0 + d2 * (p0 * p1)) p3 (d3 * (p0 * p1 * p2))).symm
    change (d0 + d1 * p0 + d2 * (p0 * p1) + d3 * (p0 * p1 * p2)) % p3 = r3
    rw [hstep]
    have hs := garner_step_mod (t := (d0 + d1 * p0 + d2 * (p0 * p1)) % p3) (r := r3)
      (c := p0 * p1 * p2) (inv := inv_p012_p3) p3_pos garner_inv_p012_p3
    exact hs.trans (hr_mod p3 p3_pos)
  have to_int_mod : ∀ (p : Nat), 0 < p → (p : Int) ∣ (P : Int) → val % p = (x % (p : Int)).toNat →
      (val : Int) % (p : Int) = (x % (P : Int)) % (p : Int) := by
    intro p hp hdvd hv
    have hnn : 0 ≤ x % (p : Int) := Int.emod_nonneg x (by omega)
    have h1 : (val : Int) % (p : Int) = ((val % p : Nat) : Int) := by omega
    rw [h1, hv, Int.toNat_of_nonneg hnn]
    exact (Int.emod_emod_of_dvd x hdvd).symm
  have hdvd0 : (p0 : Int) ∣ (P : Int) := by decide
  have hdvd1 : (p1 : Int) ∣ (P : Int) := by decide
  have hdvd2 : (p2 : Int) ∣ (P : Int) := by decide
  have hdvd3 : (p3 : Int) ∣ (P : Int) := by decide
  have hm0 := to_int_mod p0 p0_pos hdvd0 hval0
  have hm1 := to_int_mod p1 p1_pos hdvd1 hval1
  have hm2 := to_int_mod p2 p2_pos hdvd2 hval2
  have hm3 := to_int_mod p3 p3_pos hdvd3 hval3
  have hdiff : ((val : Int) - x % (P : Int)).natAbs < P := by omega
  have heq : (val : Int) = x % (P : Int) :=
    rns_eq_of_mod_eq_and_diff_bound hm0 hm1 hm2 hm3 hdiff
  exact Int.ofNat.inj (heq.trans (Int.toNat_of_nonneg hxP_nn).symm)

/-- **End-to-End Garner Sign Soundness Theorem**:
    For any integer `x` with `|x| ≤ HALF_P` (in particular `|x| < SAFE_L1_CAP = 2^246`),
    extracting Garner mixed-radix digits `(d0, d1, d2, d3)` from the four 62-bit residues
    `(x mod p0, x mod p1, x mod p2, x mod p3)` and comparing lexicographically against
    `HALF_DIGITS` decides `0 ≤ x` with zero false positives and zero false negatives. -/
theorem garner_sign_sound {x : Int} (hx : x.natAbs ≤ HALF_P) :
    let r0 := (x % (p0 : Int)).toNat
    let r1 := (x % (p1 : Int)).toNat
    let r2 := (x % (p2 : Int)).toNat
    let r3 := (x % (p3 : Int)).toNat
    0 ≤ x ↔
      lexLe4 (garnerD0 r0) (garnerD1 r0 r1) (garnerD2 r0 r1 r2) (garnerD3 r0 r1 r2 r3)
        half_d0 half_d1 half_d2 half_d3 = true := by
  intro r0 r1 r2 r3
  have hrec := garner_reconstruct_eq hx
  dsimp only at hrec
  have hhd := half_digits_lt
  have hlex := @lexLe4_iff_val_le
    (garnerD0 r0) (garnerD1 r0 r1) (garnerD2 r0 r1 r2) (garnerD3 r0 r1 r2 r3)
    half_d0 half_d1 half_d2 half_d3
    (Nat.mod_lt _ p0_pos) (Nat.mod_lt _ p1_pos) (Nat.mod_lt _ p2_pos)
    hhd.1 hhd.2.1 hhd.2.2.1
  have hhalf : mixedRadixVal half_d0 half_d1 half_d2 half_d3 = HALF_P := half_digits_exact
  rw [hlex, hrec, hhalf]
  exact sign_iff_mod_le_half hx

/-! ## Section 4: VIPR Proof-Rule Soundness (`lin`, `rnd`, `uns`, `dom`) -/

/-- **VIPR `lin` Soundness (Cleared Common Positive Denominator)**:
    Nonnegative scaled linear combinations preserve `≥` inequalities. -/
theorem vipr_lin_ge_sound {m1 m2 a1 a2 b1 b2 : Int}
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2)
    (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    m1 * b1 + m2 * b2 ≤ m1 * a1 + m2 * a2 := by
  have t1 : m1 * b1 ≤ m1 * a1 := Int.mul_le_mul_of_nonneg_left h1 hm1
  have t2 : m2 * b2 ≤ m2 * a2 := Int.mul_le_mul_of_nonneg_left h2 hm2
  omega

/-- **VIPR `rnd` (Chvátal-Gomory) Rounding Soundness (`≤` / `floor`)**:
    If `v` is an integer (e.g., integer linear combination of integer variables) and
    `v * D ≤ num` with `D > 0`, then `v ≤ Int.fdiv num D` (`⌊num / D⌋`). -/
theorem vipr_rnd_le_sound {v num D : Int} (hD : 0 < D) (h : v * D ≤ num) :
    v ≤ Int.fdiv num D := by
  have hdiv : v * D / D ≤ num / D := by
    -- Use `Int.ediv` (floor division for `D > 0` matches `Int.fdiv`)
    exact Int.ediv_le_ediv hD h
  have hfe : Int.fdiv num D = num / D := Int.fdiv_eq_ediv_of_nonneg num (by omega)
  rw [hfe]
  have hmul : (v * D) / D = v := Int.mul_ediv_cancel v (by omega)
  rw [hmul] at hdiv
  exact hdiv

/-- **VIPR `rnd` (Chvátal-Gomory) Rounding Soundness (`≥` / `ceil`)**:
    If `v` is an integer and `num ≤ v * D` with `D > 0`, then `-⌊-num / D⌋ ≤ v`. -/
theorem vipr_rnd_ge_sound {v num D : Int} (hD : 0 < D) (h : num ≤ v * D) :
    -Int.fdiv (-num) D ≤ v := by
  have hneg : (-v) * D ≤ -num := by
    rw [Int.neg_mul]
    omega
  have hle : -v ≤ Int.fdiv (-num) D := vipr_rnd_le_sound hD hneg
  omega

/-- **VIPR `uns` (Integer Branch Closure) Soundness**:
    Every integer value `v` satisfies either `v ≤ β` or `v ≥ β + 1` for any integer `β`.
    Hence a proposition `Q` derived under both branches holds unconditionally. -/
theorem vipr_uns_sound {v β : Int} {Q : Prop}
    (h_le : v ≤ β → Q) (h_ge : β + 1 ≤ v → Q) : Q := by
  by_cases h : v ≤ β
  · exact h_le h
  · exact h_ge (by omega)

/-- **VIPR Dominance Soundness (`≥`)**:
    If `a ≥ b` and `b ≥ b'`, then `a ≥ b'`; and any absurdity (`0 ≥ b` with `b > 0`)
    implies any proposition `Q`. -/
theorem vipr_dom_ge_sound {a b b' : Int} (h : b ≤ a) (hdom : b' ≤ b) : b' ≤ a := by
  omega

theorem vipr_absurdity_ge_sound {b : Int} {Q : Prop} (h : b ≤ 0) (hpos : 0 < b) : Q := by
  omega

#print axioms rns_eq_of_safe_cap
#print axioms rns_zero_of_safe_cap
#print axioms sign_iff_mod_le_half
#print axioms lexLe4_iff_val_le
#print axioms garner_reconstruct_eq
#print axioms garner_sign_sound
#print axioms vipr_lin_ge_sound
#print axioms vipr_rnd_le_sound
#print axioms vipr_rnd_ge_sound
#print axioms vipr_uns_sound

end ViprRnsSoundness
