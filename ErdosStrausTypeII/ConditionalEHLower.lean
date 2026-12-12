/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosStrausTypeII.RankinAndMain
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Tactic

/-!
# Proposition 4: Conditional Lower Bound at `K = 7` under the Elliott–Halberstam Conjecture

Formalizes Section 3.4 of *Erdős–Straus: A Sieve Bound on the Type II Branch for Fixed Shifts*,
following the Max Lean principle (formalize every original algebraic, combinatorial, arithmetic,
and Mertens/Euler-product step in pure-kernel Lean 4; parameterize ONLY by the two irreducible
textbook sieve citations `LinearSieveUnderEHHyp` and `SelbergDim52Hyp`):

1. **Step 1 (100% unconditional pure-kernel Lean 4)**:
   - Bad primes for `m_3` (`q ≡ 2 (mod 3)`) and `m_7` (`q ≡ 3, 5, 6 (mod 7)`), with multiplicity
     counts `badCountM3`, `badCountM7`.
   - Exact parity laws `even_badCountM3_iff`, `even_badCountM7_iff`: for all primes
     `p ≡ 1, 25, 121 (mod 168)`, BOTH `badCountM3 ((p+3)/4)` and `badCountM7 ((p+7)/4)` are even
     (`even_badCounts_of_mod_168`), while for the negative-control plant `p ≡ 1 (mod 24)` with
     `(p/7) = -1`, `badCountM7 ((p+7)/4)` is odd (`odd_badCountM7_of_nonresidue`).
   - Exact characterization `leastShift_gt_seven_iff_badCount_zero`.
2. **Step 2 (local sifting geometry, parameter arithmetic, Mertens product `V(z) ≫ (log z)⁻¹`,
   + atomic `LinearSieveUnderEHHyp`)**:
   - Local removed-class count `ehRemovedCount ℓ ∈ {0, 1, 2}`, distinctness at `ℓ = 5` and `ℓ > 7`.
   - Unconditional Mertens product lower bound `ehSieveProduct z ≥ c_V / log z` proved directly
     from our unconditional `MertensAP`.
   - Exact parameter arithmetic `s(δ) = (1 - δ)/(1/2 - δ) = 2 + 2δ/(1 - 2δ) ∈ (2, 4)` and
     `linearSieveF (s δ) ≥ (exp γ / 2) * δ` for `δ ∈ (0, 1/10)`.
   - Atomic external hypothesis `LinearSieveUnderEHHyp` (linear sieve lower bound motivated by
     Iwaniec 1980 and Friedlander–Iwaniec, *Opera de Cribro*, under EH).
3. **Step 3 (combinatorial parity decomposition, singular-series Mertens/Euler-product sums,
   + atomic `SelbergDim52Hyp`)**:
   - Unconditional `0`-or-`2` bad-factor theorem (`survivor_badCount_zero_or_two`) and survivor
     decomposition (`survivors_card_le_k7_add_twoBad`).
   - `(r, q₁, q₂)` factorization followed by one-sided double-sum covering bounds for
     `ehTwoBadM3` and `ehTwoBadM7` (`ehTwoBadM3_card_le_double_sum`, `ehTwoBadM7_card_le_double_sum`).
   - Unconditional singular-series submultiplicativity `singularSeries (r * q₁) ≤ singularSeries r * 2^(5/2)`.
   - Unconditional interval Mertens sum `∑_{z ≤ q₁ ≤ √N} 1/q₁ ≤ 5 δ` (from `mertens_second_interval_primes`).
   - Unconditional Euler product bound `∑_{r ≤ N^(2δ), good} S(r)/r ≤ C_r (δ log N)^(1/2)`
     (from `mertens_second_ap`).
   - Atomic external hypothesis `SelbergDim52Hyp` (Selberg's dim-5/2 upper-bound sieve on `q₂ ≤ Y`).
4. **Step 4 (`δ`-optimization introducing no additional assumptions; conditional lower bound & Two-Sided Order)**:
   - **Proposition 4 (`proposition_eh_lower_bound_k7`)**: assuming both `LinearSieveUnderEHHyp`
     and `SelbergDim52Hyp`, choosing `δ = min(1/20, (c₁/(2c₂))^2)` introduces no further
     assumptions and yields `#{p ≤ N prime : k(p) > 7} ≥ c₀ N (log N)^(-2)` for all large `N`.
   - **Two-Sided Corollary (`eh_two_sided_k7`)**: combining this conditional lower bound (which
     still requires both `LinearSieveUnderEHHyp` and `SelbergDim52Hyp`) with the unconditional
     upper bound `corollary_k_gt_7` gives `#{p ≤ N prime : k(p) > 7} ≍ N (log N)^(-2)`.
-/

@[expose] public section

namespace ErdosStrausTypeII

open Finset Real

/-! ### 1. Step 1: Parity of Bad-Factor Counts (100% Unconditional) -/

theorem badCountM3_eq_zero_iff {n : ℕ} (hn : 0 < n) :
    badCountM3 n = 0 ↔ ∀ q, IsBadForM3 q → ¬ q ∣ n := by
  unfold badCountM3 IsBadForM3
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h q ⟨hqp, hq3⟩ hqd
    have hmem : q ∈ n.primeFactors.filter (fun q => q % 3 = 2) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, Nat.ne_of_gt hn⟩, hq3⟩
    have h0 := h q hmem
    exact (Nat.Prime.factorization_pos_of_dvd hqp (Nat.ne_of_gt hn) hqd).ne' h0
  · intro h q hq
    rw [Finset.mem_filter] at hq
    exact absurd (Nat.dvd_of_mem_primeFactors hq.1) (h q ⟨Nat.prime_of_mem_primeFactors hq.1, hq.2⟩)

theorem badCountM7_eq_zero_iff {n : ℕ} (hn : 0 < n) :
    badCountM7 n = 0 ↔ ∀ q, IsBadForM7 q → ¬ q ∣ n := by
  unfold badCountM7 IsBadForM7
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h q ⟨hqp, hq7⟩ hqd
    have hmem : q ∈ n.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, Nat.ne_of_gt hn⟩, hq7⟩
    have h0 := h q hmem
    exact (Nat.Prime.factorization_pos_of_dvd hqp (Nat.ne_of_gt hn) hqd).ne' h0
  · intro h q hq
    rw [Finset.mem_filter] at hq
    exact absurd (Nat.dvd_of_mem_primeFactors hq.1) (h q ⟨Nat.prime_of_mem_primeFactors hq.1, hq.2⟩)

/-- Exact parity characterization for `badCountM3`: for `n > 0` with `¬ 3 ∣ n`,
`Even (badCountM3 n) ↔ n % 3 = 1`. -/
theorem even_badCountM3_iff {n : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n) :
    Even (badCountM3 n) ↔ n % 3 = 1 := by
  have hz : (n : ZMod 3) = (-1 : ZMod 3) ^ (badCountM3 n) := by
    have hprod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
    conv_lhs => rw [← hprod, Finsupp.prod, Nat.support_factorization]
    push_cast
    unfold badCountM3
    rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun q => q % 3 = 2)]
    have hpart1 : ∏ q ∈ n.primeFactors.filter (fun q => q % 3 = 2), (q : ZMod 3) ^ n.factorization q =
        ∏ q ∈ n.primeFactors.filter (fun q => q % 3 = 2), (-1 : ZMod 3) ^ n.factorization q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [Finset.mem_filter] at hq
      have hq2 : (q : ZMod 3) = -1 := by
        rw [← ZMod.natCast_mod q 3, hq.2]; decide
      rw [hq2]
    have hpart2 : ∏ q ∈ n.primeFactors.filter (fun q => ¬ q % 3 = 2), (q : ZMod 3) ^ n.factorization q = 1 := by
      refine Finset.prod_eq_one fun q hq => ?_
      rw [Finset.mem_filter] at hq
      have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq.1
      have hq3 : q % 3 ≠ 0 := fun h0 => h3 (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqd)
      have hq1 : q % 3 = 1 := by omega
      have hqz : (q : ZMod 3) = 1 := by rw [← ZMod.natCast_mod q 3, hq1]; rfl
      rw [hqz, one_pow]
    rw [hpart1, hpart2, mul_one]
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast] at hval
  rcases Nat.even_or_odd (badCountM3 n) with hev | hodd
  · rw [hev.neg_one_pow] at hval
    have : n % 3 = 1 := hval
    exact ⟨fun _ => this, fun _ => hev⟩
  · rw [hodd.neg_one_pow] at hval
    have : n % 3 = 2 := hval
    exact ⟨fun hev => absurd hev (Nat.not_even_iff_odd.mpr hodd), fun h1 => by omega⟩

/-- Multiplicative quadratic character mod 7 on natural numbers coprime to 7. -/
private def chi7 (n : ℕ) : ℤ :=
  if n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 then 1
  else if n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 then -1
  else 0

private theorem chi7_mul (a b : ℕ) : chi7 (a * b) = chi7 a * chi7 b := by
  unfold chi7
  rw [Nat.mul_mod]
  have ha : a % 7 < 7 := Nat.mod_lt a (by norm_num)
  have hb : b % 7 < 7 := Nat.mod_lt b (by norm_num)
  interval_cases (a % 7) <;> interval_cases (b % 7) <;> decide

private theorem chi7_pow (a k : ℕ) : chi7 (a ^ k) = (chi7 a) ^ k := by
  induction k with
  | zero => simp [chi7]
  | succ k ih => rw [pow_succ, chi7_mul, ih, pow_succ]

private theorem chi7_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    chi7 (∏ i ∈ s, f i) = ∏ i ∈ s, chi7 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi7]
  | @insert a t ha ih => rw [Finset.prod_insert ha, chi7_mul, ih, Finset.prod_insert ha]

/-- Exact parity characterization for `badCountM7`: for `n > 0` with `¬ 7 ∣ n`,
`Even (badCountM7 n) ↔ n % 7 ∈ {1, 2, 4}` and `Odd (badCountM7 n) ↔ n % 7 ∈ {3, 5, 6}`. -/
theorem even_badCountM7_iff {n : ℕ} (hn : 0 < n) (h7 : ¬ 7 ∣ n) :
    (Even (badCountM7 n) ↔ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) ∧
    (Odd (badCountM7 n) ↔ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) := by
  have hchi : chi7 n = (-1 : ℤ) ^ (badCountM7 n) := by
    have hprod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
    conv_lhs => rw [← hprod, Finsupp.prod, Nat.support_factorization]
    rw [chi7_finset_prod]
    simp_rw [chi7_pow]
    unfold badCountM7
    rw [← Finset.prod_pow_eq_pow_sum]
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors
      (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)]
    have hpart1 : ∏ q ∈ n.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6),
          (chi7 q) ^ n.factorization q =
        ∏ q ∈ n.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6),
          (-1 : ℤ) ^ n.factorization q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [Finset.mem_filter] at hq
      have hqval : chi7 q = -1 := by
        unfold chi7; rcases hq.2 with h | h | h <;> simp [h]
      rw [hqval]
    have hpart2 : ∏ q ∈ n.primeFactors.filter (fun q => ¬ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)),
          (chi7 q) ^ n.factorization q = 1 := by
      refine Finset.prod_eq_one fun q hq => ?_
      rw [Finset.mem_filter] at hq
      have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq.1
      have hq7 : q % 7 ≠ 0 := fun h0 => h7 (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqd)
      have hqqr : q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4 := by omega
      have hqval : chi7 q = 1 := by unfold chi7; simp [hqqr]
      rw [hqval, one_pow]
    rw [hpart1, hpart2, mul_one]
  have hn7 : n % 7 ≠ 0 := fun h0 => h7 (Nat.dvd_of_mod_eq_zero h0)
  rcases Nat.even_or_odd (badCountM7 n) with hev | hodd
  · rw [hev.neg_one_pow] at hchi
    have hqr : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by
      by_contra hnot
      have h2 : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
      simp [chi7, hnot, h2] at hchi
    exact ⟨⟨fun _ => hqr, fun _ => hev⟩,
      ⟨fun ho => absurd ho (Nat.not_odd_iff_even.mpr hev), fun hnr => by omega⟩⟩
  · rw [hodd.neg_one_pow] at hchi
    have hnr : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
      by_contra hnot
      have h1 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by omega
      simp [chi7, h1] at hchi
    exact ⟨⟨fun he => absurd he (Nat.not_even_iff_odd.mpr hodd), fun hqr => by omega⟩,
      ⟨fun _ => hnr, fun _ => hodd⟩⟩

/-- **Step 1 of Proposition 4 (100% unconditional)**: For every prime `p ≡ 1, 25, 121 (mod 168)`,
`m_3 = (p + 3)/4 ≡ 1 (mod 6)`, `m_7 = (p + 7)/4` is a QR mod 7 with `2 ∣ m_7` and `¬ 3 ∣ m_7`,
and both `badCountM3 m_3` and `badCountM7 m_7` are EVEN. -/
theorem even_badCounts_of_mod_168 {p : ℕ} (hp : p.Prime)
    (hp168 : p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) :
    shiftDenom p 3 % 6 = 1 ∧
    (shiftDenom p 7 % 7 = 1 ∨ shiftDenom p 7 % 7 = 2 ∨ shiftDenom p 7 % 7 = 4) ∧
    2 ∣ shiftDenom p 7 ∧ ¬ 3 ∣ shiftDenom p 7 ∧
    Even (badCountM3 (shiftDenom p 3)) ∧
    Even (badCountM7 (shiftDenom p 7)) := by
  have h4_3 : 4 * shiftDenom p 3 = p + 3 := shiftDenom_mul_four (by omega)
  have h4_7 : 4 * shiftDenom p 7 = p + 7 := shiftDenom_mul_four (by omega)
  have hm3_pos : 0 < shiftDenom p 3 := by omega
  have hm7_pos : 0 < shiftDenom p 7 := by omega
  have hm3_6 : shiftDenom p 3 % 6 = 1 := by rcases hp168 with h | h | h <;> omega
  have hm7_7 : shiftDenom p 7 % 7 = 1 ∨ shiftDenom p 7 % 7 = 2 ∨ shiftDenom p 7 % 7 = 4 := by
    rcases hp168 with h | h | h <;> omega
  have h2_m7 : 2 ∣ shiftDenom p 7 := by rcases hp168 with h | h | h <;> omega
  have h3_m7 : ¬ 3 ∣ shiftDenom p 7 := by rcases hp168 with h | h | h <;> omega
  have hev3 : Even (badCountM3 (shiftDenom p 3)) :=
    (even_badCountM3_iff hm3_pos (by omega)).mpr (by omega)
  have hev7 : Even (badCountM7 (shiftDenom p 7)) :=
    (even_badCountM7_iff hm7_pos (by omega)).1.mpr hm7_7
  exact ⟨hm3_6, hm7_7, h2_m7, h3_m7, hev3, hev7⟩

/-- Negative-control plant (Check F4): for every prime `p ≡ 1 (mod 24)` with `(p/7) = -1`
(`p % 7 ∈ {3, 5, 6}`), `badCountM7 ((p + 7)/4)` is ODD. -/
theorem odd_badCountM7_of_nonresidue {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 = 1) (hnr : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    Odd (badCountM7 (shiftDenom p 7)) := by
  have h4_7 : 4 * shiftDenom p 7 = p + 7 := shiftDenom_mul_four (by omega)
  have hm7_pos : 0 < shiftDenom p 7 := by omega
  have hm7_nr : shiftDenom p 7 % 7 = 3 ∨ shiftDenom p 7 % 7 = 5 ∨ shiftDenom p 7 % 7 = 6 := by
    rcases hnr with h | h | h <;> omega
  exact (even_badCountM7_iff hm7_pos (by omega)).2.mpr hm7_nr

/-- For prime `p ≡ 1, 25, 121 (mod 168)`, `k(p) > 7` iff both bad counts vanish. -/
theorem leastShift_gt_seven_iff_badCount_zero {p : ℕ} (hp : p.Prime)
    (hp168 : p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) :
    (7 : ℕ∞) < leastShift p ↔
      badCountM3 (shiftDenom p 3) = 0 ∧ badCountM7 (shiftDenom p 7) = 0 := by
  have h4_3 : 4 * shiftDenom p 3 = p + 3 := shiftDenom_mul_four (by omega)
  have h4_7 : 4 * shiftDenom p 7 = p + 7 := shiftDenom_mul_four (by omega)
  have hm3_pos : 0 < shiftDenom p 3 := by omega
  have hm7_pos : 0 < shiftDenom p 7 := by omega
  have h3_ndvd : ¬ 3 ∣ shiftDenom p 3 := by rcases hp168 with h | h | h <;> omega
  have h7_ndvd : ¬ 7 ∣ shiftDenom p 7 := by rcases hp168 with h | h | h <;> omega
  rw [leastShift_gt_seven_iff hp, badCountM3_eq_zero_iff hm3_pos, badCountM7_eq_zero_iff hm7_pos]
  constructor
  · rintro ⟨_, hall3, hall7⟩
    refine ⟨?_, ?_⟩
    · intro q ⟨hqp, hq3⟩ hqd; have := hall3 q hqp hqd; omega
    · intro q ⟨hqp, hq7⟩ hqd; have := hall7 q hqp hqd; omega
  · rintro ⟨hno3, hno7⟩
    refine ⟨hp168, ?_, ?_⟩
    · intro q hqp hqd
      have hq0 : q % 3 ≠ 0 := fun h0 => h3_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqd)
      have hq2 : q % 3 ≠ 2 := fun h2 => hno3 q ⟨hqp, h2⟩ hqd
      omega
    · intro q hqp hqd
      have hq0 : q % 7 ≠ 0 := fun h0 => h7_ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqd)
      have hqnr : ¬ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) := fun hnr => hno7 q ⟨hqp, hnr⟩ hqd
      omega

/-! ### 2. Step 2: Sifting Geometry, Parameter Arithmetic, and Unconditional `V(z)` Bound -/

/-- Local sifting geometry at `ℓ = 5` and all primes `ℓ > 7`: the classes `-3` and `-7 mod ℓ`
are distinct and coprime to `ℓ`, `ρ(ℓ) ≤ 2`, and `g(ℓ) < 1`. -/
theorem eh_local_sieve_geometry {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (ℓ = 5 → ehRemovedCount 5 = 2 ∧ ehSieveDensity 5 = 1 / 2 ∧ (-3 : ZMod 5) ≠ (-7 : ZMod 5)) ∧
    (7 < ℓ → (-3 : ZMod ℓ) ≠ (-7 : ZMod ℓ) ∧ (-3 : ZMod ℓ) ≠ 0 ∧ (-7 : ZMod ℓ) ≠ 0 ∧
      ehRemovedCount ℓ ≤ 2 ∧ ehSieveDensity ℓ ≤ 2 / ((ℓ : ℝ) - 1) ∧ ehSieveDensity ℓ < 1) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨by decide, ?_, by decide⟩
    unfold ehSieveDensity ehRemovedCount; norm_num
  · intro hgt7
    have h4ne : (4 : ZMod ℓ) ≠ 0 := by
      intro h0
      have hℓ4 : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp h0
      have := Nat.le_of_dvd (by norm_num) hℓ4; omega
    have h3ne : (-3 : ZMod ℓ) ≠ 0 := by
      intro h0
      have : (3 : ZMod ℓ) = 0 := neg_eq_zero.mp h0
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 ℓ).mp this); omega
    have h7ne : (-7 : ZMod ℓ) ≠ 0 := by
      intro h0
      have : (7 : ZMod ℓ) = 0 := neg_eq_zero.mp h0
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 7 ℓ).mp this); omega
    have hneq : (-3 : ZMod ℓ) ≠ (-7 : ZMod ℓ) := by
      intro heq
      apply h4ne
      have : (-3 : ZMod ℓ) - (-7 : ZMod ℓ) = (4 : ZMod ℓ) := by ring
      rw [← this, heq, sub_self]
    have hρ2 : ehRemovedCount ℓ ≤ 2 := by unfold ehRemovedCount; split_ifs <;> omega
    have hℓ_sub_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (7 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hgt7
      linarith
    have hg_le : ehSieveDensity ℓ ≤ 2 / ((ℓ : ℝ) - 1) := by
      unfold ehSieveDensity
      exact div_le_div_of_nonneg_right (by exact_mod_cast hρ2) hℓ_sub_pos.le
    have hg_lt1 : ehSieveDensity ℓ < 1 := by
      have h2lt : (2 : ℝ) < (ℓ : ℝ) - 1 := by
        have : (7 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hgt7
        linarith
      exact lt_of_le_of_lt hg_le ((div_lt_one hℓ_sub_pos).mpr h2lt)
    exact ⟨hneq, h3ne, h7ne, hρ2, hg_le, hg_lt1⟩

/-- Elementary inequality: for `u ∈ [0, 1/2]`, `-u - u^2 ≤ log(1 - u)`. -/
theorem neg_sub_sq_le_log_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - u ^ 2 ≤ Real.log (1 - u) := by
  let g : ℝ → ℝ := fun x => Real.log (1 - x) + x + x ^ 2
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (x * (1 - 2 * x) / (1 - x)) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x := by
      have h := (Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      convert h using 1
      · ext t; rfl
      · ring
    have hpoly : HasDerivAt (fun t : ℝ => t + t ^ 2) (1 + 2 * x) x := by
      have h1 := hasDerivAt_id x
      have h2 := (hasDerivAt_id x).pow 2
      convert h1.add h2 using 1
      · ext t; rfl
      · dsimp only [id]; ring
    have hadd := hlog.add hpoly
    convert hadd using 1
    · ext t; simp only [g, Pi.add_apply]; ring
    · field_simp [h1x.ne']; ring
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      have h1 : 0 ≤ x := hx'.1
      have h2 : 0 ≤ 1 - 2 * x := by linarith [hx'.2]
      have h3 : 0 < 1 - x := by linarith [hx'.2]
      positivity
  have h0 : g 0 ≤ g u := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [g, sub_zero, Real.log_one, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
  linarith

/-- **Unconditional Mertens Product Lower Bound (`V(z) ≥ c_V / log z`)**: proved directly
from our unconditional `mertens_second_ap`! -/
theorem exists_ehSieveProduct_lower_bound :
    ∃ c_V : ℝ, 0 < c_V ∧ ∀ z : ℝ, 8 ≤ z → c_V / Real.log z ≤ ehSieveProduct z := by
  haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  haveI : NeZero (7 : ℕ) := ⟨by norm_num⟩
  have hu3 : IsUnit (2 : ZMod 3) := (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)
  have hu7_3 : IsUnit (3 : ZMod 7) := (ZMod.isUnit_iff_coprime 3 7).mpr (by decide)
  have hu7_5 : IsUnit (5 : ZMod 7) := (ZMod.isUnit_iff_coprime 5 7).mpr (by decide)
  have hu7_6 : IsUnit (6 : ZMod 7) := (ZMod.isUnit_iff_coprime 6 7).mpr (by decide)
  rcases mertens_second_ap hu3 with ⟨C3, hC3_0, hM3⟩
  rcases mertens_second_ap hu7_3 with ⟨C7_3, hC73_0, hM73⟩
  rcases mertens_second_ap hu7_5 with ⟨C7_5, hC75_0, hM75⟩
  rcases mertens_second_ap hu7_6 with ⟨C7_6, hC76_0, hM76⟩
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let S2 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  have hS2_nn : 0 ≤ S2 := tsum_nonneg (fun _ => by positivity)
  let K : ℝ := C3 + C7_3 + C7_5 + C7_6 + 20 * S2
  refine ⟨(1 / 2) * Real.exp (-K), by positivity, ?_⟩
  intro z hz8
  have hz2 : 2 ≤ z := by linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  let Pz := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  let Pgt7 := (Finset.Ioc 7 ⌊z⌋₊).filter Nat.Prime
  let Ple7 := (Finset.Icc 1 7).filter Nat.Prime
  have h8le : 8 ≤ ⌊z⌋₊ := Nat.le_floor hz8
  have hpart : Pz = Ple7 ∪ Pgt7 := by
    ext ℓ; simp only [Pz, Ple7, Pgt7, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    by_cases hp : ℓ.Prime <;> simp only [hp, and_true, and_false, or_self] <;> omega
  have hdisj : Disjoint Ple7 Pgt7 := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    simp only [Ple7, Pgt7, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hle7_val : ∏ ℓ ∈ Ple7, (1 - ehSieveDensity ℓ) = 1 / 2 := by
    have hPle7 : Ple7 = {2, 3, 5, 7} := by decide
    rw [hPle7]
    norm_num [ehSieveDensity, ehRemovedCount]
  -- Bound ∑_{ℓ ∈ Pgt7} (g(ℓ) + g(ℓ)^2) ≤ log (log z) + K
  have hterm_le : ∀ ℓ ∈ Pgt7,
      ehSieveDensity ℓ + (ehSieveDensity ℓ) ^ 2 ≤
      (ehRemovedCount ℓ : ℝ) / (ℓ : ℝ) + 20 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹ := by
    intro ℓ hℓ
    have hgt7 : 7 < ℓ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ).1).1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hℓ_sub : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (7 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hgt7
      linarith
    have hℓ_half : (ℓ : ℝ) / 2 ≤ (ℓ : ℝ) - 1 := by
      have : (7 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hgt7
      linarith
    have hρ2 : (ehRemovedCount ℓ : ℝ) ≤ 2 := by
      exact_mod_cast (eh_local_sieve_geometry (Finset.mem_filter.mp hℓ).2).2 hgt7 |>.2.2.2.1
    have hdiff : ehSieveDensity ℓ - (ehRemovedCount ℓ : ℝ) / (ℓ : ℝ) ≤ 4 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹ := by
      unfold ehSieveDensity
      have heq : (ehRemovedCount ℓ : ℝ) / ((ℓ : ℝ) - 1) - (ehRemovedCount ℓ : ℝ) / (ℓ : ℝ) =
          (ehRemovedCount ℓ : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
        field_simp [hℓ_pos.ne', hℓ_sub.ne']; ring
      rw [heq, Real.rpow_two]
      have hden : (ℓ : ℝ) ^ 2 / 2 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
      calc (ehRemovedCount ℓ : ℝ) / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))
          ≤ 2 / ((ℓ : ℝ) ^ 2 / 2) := div_le_div₀ (by positivity) hρ2 (by positivity) hden
        _ = 4 * ((ℓ : ℝ) ^ 2)⁻¹ := by field_simp [hℓ_pos.ne']; ring
    have hsq : (ehSieveDensity ℓ) ^ 2 ≤ 16 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹ := by
      unfold ehSieveDensity
      rw [Real.rpow_two]
      have hle : (ehRemovedCount ℓ : ℝ) / ((ℓ : ℝ) - 1) ≤ 4 / (ℓ : ℝ) := by
        calc (ehRemovedCount ℓ : ℝ) / ((ℓ : ℝ) - 1) ≤ 2 / ((ℓ : ℝ) / 2) :=
              div_le_div₀ (by positivity) hρ2 (by positivity) hℓ_half
          _ = 4 / (ℓ : ℝ) := by field_simp [hℓ_pos.ne']; ring
      have hnn : 0 ≤ (ehRemovedCount ℓ : ℝ) / ((ℓ : ℝ) - 1) := by positivity
      calc ((ehRemovedCount ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 ≤ (4 / (ℓ : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hnn hle 2
        _ = 16 * ((ℓ : ℝ) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
    linarith
  have hsum_rho : ∑ ℓ ∈ Pgt7, (ehRemovedCount ℓ : ℝ) / (ℓ : ℝ) ≤
      Real.log (Real.log z) + (C3 + C7_3 + C7_5 + C7_6) := by
    have hsplit_rho : ∀ ℓ ∈ Pgt7, (ehRemovedCount ℓ : ℝ) / (ℓ : ℝ) =
        (if (ℓ : ZMod 3) = 2 then (1 : ℝ) / (ℓ : ℝ) else 0) +
        (if (ℓ : ZMod 7) = 3 then (1 : ℝ) / (ℓ : ℝ) else 0) +
        (if (ℓ : ZMod 7) = 5 then (1 : ℝ) / (ℓ : ℝ) else 0) +
        (if (ℓ : ZMod 7) = 6 then (1 : ℝ) / (ℓ : ℝ) else 0) := by
      intro ℓ hℓ
      have hgt7 : 7 < ℓ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ).1).1
      have hne : ¬ (ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 7) := by omega
      have hmod3 : ℓ % 3 = 2 ↔ (ℓ : ZMod 3) = 2 := by
        constructor
        · intro h; rw [← ZMod.natCast_mod ℓ 3, h]; rfl
        · intro h; have hval := congrArg ZMod.val h; rw [ZMod.val_natCast] at hval; exact hval
      have hmod7 : ∀ r : ℕ, r < 7 → (ℓ % 7 = r ↔ (ℓ : ZMod 7) = (r : ZMod 7)) := by
        intro r hr; constructor
        · intro h; rw [← ZMod.natCast_mod ℓ 7, h]
        · intro h; have := congrArg ZMod.val h; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr] at this
      have h3 : ℓ % 7 = 3 ↔ (ℓ : ZMod 7) = 3 := by simpa using hmod7 3 (by norm_num)
      have h5 : ℓ % 7 = 5 ↔ (ℓ : ZMod 7) = 5 := by simpa using hmod7 5 (by norm_num)
      have h6 : ℓ % 7 = 6 ↔ (ℓ : ZMod 7) = 6 := by simpa using hmod7 6 (by norm_num)
      unfold ehRemovedCount
      rw [if_neg hne]
      simp only [← hmod3, ← h3, ← h5, ← h6]
      have hlt7 : ℓ % 7 < 7 := Nat.mod_lt ℓ (by norm_num)
      have hlt3 : ℓ % 3 < 3 := Nat.mod_lt ℓ (by norm_num)
      interval_cases ℓ % 7 <;> interval_cases ℓ % 3 <;> norm_num <;> ring
    rw [Finset.sum_congr rfl hsplit_rho, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have hsub_sum : ∀ {q : ℕ} (a : ZMod q),
        ∑ ℓ ∈ Pgt7, (if (ℓ : ZMod q) = a then (1 : ℝ) / (ℓ : ℝ) else 0) ≤
        ∑ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod q) = a), (1 : ℝ) / (ℓ : ℝ) := by
      intro q a
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro ℓ hℓ
      simp only [Pgt7, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hℓ ⊢
      exact ⟨⟨by omega, hℓ.1.1.2⟩, hℓ.1.2, hℓ.2⟩
    have hb3 := (abs_le.mp (hM3 z hz2)).2
    have hb73 := (abs_le.mp (hM73 z hz2)).2
    have hb75 := (abs_le.mp (hM75 z hz2)).2
    have hb76 := (abs_le.mp (hM76 z hz2)).2
    have hφ3 : (Nat.totient 3 : ℝ) = 2 := by rw [show Nat.totient 3 = 2 by decide]; norm_num
    have hφ7 : (Nat.totient 7 : ℝ) = 6 := by rw [show Nat.totient 7 = 6 by decide]; norm_num
    rw [hφ3] at hb3
    rw [hφ7] at hb73 hb75 hb76
    linarith [hsub_sum (2 : ZMod 3), hsub_sum (3 : ZMod 7), hsub_sum (5 : ZMod 7), hsub_sum (6 : ZMod 7)]
  have hprod_gt7 : Real.exp (-K) / Real.log z ≤ ∏ ℓ ∈ Pgt7, (1 - ehSieveDensity ℓ) := by
    have hpt : ∀ ℓ ∈ Pgt7,
        Real.exp (-(ehSieveDensity ℓ + (ehSieveDensity ℓ) ^ 2)) ≤ 1 - ehSieveDensity ℓ := by
      intro ℓ hℓ
      have hgt7 : 7 < ℓ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ).1).1
      have hℓ_sub : (7 : ℝ) ≤ (ℓ : ℝ) - 1 := by
        have : (8 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hgt7
        linarith
      have hgeom := (eh_local_sieve_geometry (Finset.mem_filter.mp hℓ).2).2 hgt7
      have hg0 : 0 ≤ ehSieveDensity ℓ := by unfold ehSieveDensity; positivity
      have hg_half : ehSieveDensity ℓ ≤ 1 / 2 := by
        calc ehSieveDensity ℓ ≤ 2 / ((ℓ : ℝ) - 1) := hgeom.2.2.2.2.1
          _ ≤ 2 / 7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hℓ_sub
          _ ≤ 1 / 2 := by norm_num
      have hlog := neg_sub_sq_le_log_one_sub hg0 hg_half
      calc Real.exp (-(ehSieveDensity ℓ + (ehSieveDensity ℓ) ^ 2))
          = Real.exp (-ehSieveDensity ℓ - (ehSieveDensity ℓ) ^ 2) := by congr 1; ring
        _ ≤ Real.exp (Real.log (1 - ehSieveDensity ℓ)) := Real.exp_le_exp.mpr hlog
        _ = 1 - ehSieveDensity ℓ := Real.exp_log (by linarith)
    have hsum_all : ∑ ℓ ∈ Pgt7, (ehSieveDensity ℓ + (ehSieveDensity ℓ) ^ 2) ≤
        Real.log (Real.log z) + K := by
      calc ∑ ℓ ∈ Pgt7, (ehSieveDensity ℓ + (ehSieveDensity ℓ) ^ 2)
          ≤ ∑ ℓ ∈ Pgt7, ((ehRemovedCount ℓ : ℝ) / (ℓ : ℝ) + 20 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ ℓ ∈ Pgt7, (ehRemovedCount ℓ : ℝ) / (ℓ : ℝ)) +
            20 * ∑ ℓ ∈ Pgt7, ((ℓ : ℝ) ^ (2 : ℝ))⁻¹ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (Real.log (Real.log z) + (C3 + C7_3 + C7_5 + C7_6)) + 20 * S2 :=
            add_le_add hsum_rho (mul_le_mul_of_nonneg_left (hsum2.sum_le_tsum Pgt7 (fun _ _ => by positivity)) (by norm_num))
        _ = Real.log (Real.log z) + K := by simp only [K]; ring
    calc Real.exp (-K) / Real.log z
        = Real.exp (-(Real.log (Real.log z) + K)) := by
          conv_rhs => rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hlogz_pos, inv_mul_eq_div]
      _ ≤ Real.exp (-(∑ ℓ ∈ Pgt7, (ehSieveDensity ℓ + (ehSieveDensity ℓ) ^ 2))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ∏ ℓ ∈ Pgt7, Real.exp (-(ehSieveDensity ℓ + (ehSieveDensity ℓ) ^ 2)) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ ℓ ∈ Pgt7, (1 - ehSieveDensity ℓ) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hpt
  unfold ehSieveProduct
  change _ ≤ ∏ ℓ ∈ Pz, (1 - ehSieveDensity ℓ)
  rw [hpart, Finset.prod_union hdisj, hle7_val]
  calc (1 / 2) * Real.exp (-K) / Real.log z
      = (1 / 2) * (Real.exp (-K) / Real.log z) := by ring
    _ ≤ (1 / 2) * ∏ ℓ ∈ Pgt7, (1 - ehSieveDensity ℓ) :=
      mul_le_mul_of_nonneg_left hprod_gt7 (by norm_num)

/-- Exact sifting parameter arithmetic for `δ ∈ (0, 1/10)`:
`s = (1 - δ) / (1/2 - δ) = 2 + 2δ / (1 - 2δ) ∈ (2, 4)` and `f(s) ≥ (exp γ / 2) * δ`. -/
theorem linearSieve_param_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    let s : ℝ := (1 - δ) / (1 / 2 - δ)
    s = 2 + 2 * δ / (1 - 2 * δ) ∧
    2 < s ∧ s < 4 ∧
    (Real.exp Real.eulerMascheroniConstant / 2) * δ ≤ linearSieveF s := by
  intro s
  have hden1 : 0 < 1 / 2 - δ := by linarith
  have hden2 : 0 < 1 - 2 * δ := by linarith
  have hs_eq : s = 2 + 2 * δ / (1 - 2 * δ) := by
    have hden2' : 1 - δ * 2 ≠ 0 := by linarith
    simp only [s]; field_simp [hden1.ne', hden2.ne', hden2']; ring
  have hs_gt2 : 2 < s := by
    rw [hs_eq]; linarith [div_pos (by linarith : 0 < 2 * δ) hden2]
  have hs_lt4 : s < 4 := by
    rw [hs_eq]
    have : 2 * δ / (1 - 2 * δ) < 2 := by rw [div_lt_iff₀ hden2]; linarith
    linarith
  have hs1_ge : 1 + 2 * δ ≤ s - 1 := by
    rw [hs_eq]
    have h1 : 2 * δ ≤ 2 * δ / (1 - 2 * δ) := by
      rw [le_div_iff₀ hden2]; nlinarith
    linarith
  have hlog_ge : δ ≤ Real.log (s - 1) := by
    have h1 : Real.log (1 + 2 * δ) ≤ Real.log (s - 1) :=
      Real.log_le_log (by linarith) hs1_ge
    have h2 : 2 * δ - (2 * δ) ^ 2 / 2 ≤ Real.log (1 + 2 * δ) :=
      sub_half_sq_le_log_one_add (by linarith)
    nlinarith
  refine ⟨hs_eq, hs_gt2, hs_lt4, ?_⟩
  unfold linearSieveF
  have hs_pos : 0 < s := by linarith
  have heγ : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hlog_nn : 0 ≤ Real.log (s - 1) := by linarith
  calc (Real.exp Real.eulerMascheroniConstant / 2) * δ
      = (2 * Real.exp Real.eulerMascheroniConstant * δ) / 4 := by ring
    _ ≤ (2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1)) / 4 := by
        gcongr
    _ ≤ (2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1)) / s := by
        exact div_le_div_of_nonneg_left (by positivity) hs_pos hs_lt4.le

/-- Derived Step 2 lower bound: `|ehSurvivors N (N^(1/2 - δ))| ≥ c₁ * δ * N / (log N)^2`. -/
theorem exists_ehSurvivors_lower_bound (hLin : LinearSieveUnderEHHyp) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        c₁ * δ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
          ((ehSurvivors N ((N : ℝ) ^ (1 / 2 - δ))).card : ℝ) := by
  rcases exists_ehSieveProduct_lower_bound with ⟨c_V, hcV_pos, hV⟩
  let c₁ : ℝ := (1 / 32 : ℝ) * (2 * c_V) * (Real.exp Real.eulerMascheroniConstant / 2)
  have hc₁_pos : 0 < c₁ := by
    have := Real.exp_pos Real.eulerMascheroniConstant
    positivity
  refine ⟨c₁, hc₁_pos, ?_⟩
  intro δ hδ0 hδ1
  rcases hLin δ hδ0 hδ1 with ⟨N₁, hN₁⟩
  -- Ensure z = N^(1/2 - δ) ≥ 8 (since 1/2 - δ > 2/5, N ≥ 8^3 = 512 suffices)
  let N₀ : ℕ := max N₁ 512
  refine ⟨N₀, ?_⟩
  intro N hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN512 : 512 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let z : ℝ := (N : ℝ) ^ (1 / 2 - δ)
  have hz8 : 8 ≤ z := by
    have hexp : (1 / 3 : ℝ) ≤ 1 / 2 - δ := by linarith
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have h512 : (8 : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) := by
      norm_num
      exact hN512
    calc (8 : ℝ) = ((8 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h512 (by norm_num)
      _ ≤ (N : ℝ) ^ (1 / 2 - δ) := Real.rpow_le_rpow_of_exponent_le hN1R hexp
  have hlogz_eq : Real.log z = (1 / 2 - δ) * Real.log (N : ℝ) := by
    simp only [z, Real.log_rpow hN_pos]
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogz_le : Real.log z ≤ (1 / 2) * Real.log (N : ℝ) := by
    rw [hlogz_eq]; nlinarith
  have hV_lb : 2 * c_V / Real.log (N : ℝ) ≤ ehSieveProduct z := by
    calc 2 * c_V / Real.log (N : ℝ) = c_V / ((1 / 2) * Real.log (N : ℝ)) := by ring
      _ ≤ c_V / Real.log z := div_le_div_of_nonneg_left hcV_pos.le hlogz_pos hlogz_le
      _ ≤ ehSieveProduct z := hV z hz8
  have hf_lb := (linearSieve_param_lower hδ0 hδ1).2.2.2
  have hlin_N := hN₁ N hN1
  have hcomb : c₁ * δ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      (1 / 32 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * ehSieveProduct z *
        linearSieveF ((1 - δ) / (1 / 2 - δ)) := by
    have hmul1 : (1 / 32 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * (2 * c_V / Real.log (N : ℝ)) *
        ((Real.exp Real.eulerMascheroniConstant / 2) * δ) =
        c₁ * δ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      simp only [c₁]; ring
    rw [← hmul1]
    have hstep1 : (1 / 32 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * (2 * c_V / Real.log (N : ℝ)) ≤
        (1 / 32 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * ehSieveProduct z :=
      mul_le_mul_of_nonneg_left hV_lb (by positivity)
    exact mul_le_mul hstep1 hf_lb (by positivity) (le_trans (by positivity) hstep1)
  exact le_trans hcomb hlin_N

/-! ### 3. Step 3: Eliminating Survivors with Two Large Bad Factors -/

/-- Power bound: for any `n > 0`, if every bad prime factor `q ∣ n` satisfies `q ≥ z ≥ 1`,
then `z ^ (badCount n) ≤ n`. -/
theorem pow_badCountM3_le {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 1 ≤ z)
    (hrough : ∀ q, IsBadForM3 q → (q : ℝ) < z → ¬ q ∣ n) :
    z ^ (badCountM3 n) ≤ (n : ℝ) := by
  have hprod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
  have hdiv : (∏ q ∈ n.primeFactors.filter (fun q => q % 3 = 2), q ^ n.factorization q) ∣ n := by
    conv_rhs => rw [← hprod, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hle_nat : (∏ q ∈ n.primeFactors.filter (fun q => q % 3 = 2), q ^ n.factorization q) ≤ n :=
    Nat.le_of_dvd hn hdiv
  have hle_real : ((∏ q ∈ n.primeFactors.filter (fun q => q % 3 = 2), q ^ n.factorization q : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hle_nat
  unfold badCountM3
  rw [← Finset.prod_pow_eq_pow_sum]
  calc ∏ q ∈ n.primeFactors.filter (fun q => q % 3 = 2), z ^ n.factorization q
      ≤ ∏ q ∈ n.primeFactors.filter (fun q => q % 3 = 2), (q : ℝ) ^ n.factorization q := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq => ?_
        rw [Finset.mem_filter] at hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
        have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq.1
        have hqz : z ≤ (q : ℝ) := by
          by_contra hlt; push_neg at hlt
          exact hrough q ⟨hqp, hq.2⟩ hlt hqd
        exact pow_le_pow_left₀ (by linarith) hqz _
    _ = ((∏ q ∈ n.primeFactors.filter (fun q => q % 3 = 2), q ^ n.factorization q : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ (n : ℝ) := hle_real

theorem pow_badCountM7_le {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 1 ≤ z)
    (hrough : ∀ q, IsBadForM7 q → (q : ℝ) < z → ¬ q ∣ n) :
    z ^ (badCountM7 n) ≤ (n : ℝ) := by
  have hprod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
  have hdiv : (∏ q ∈ n.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6),
      q ^ n.factorization q) ∣ n := by
    conv_rhs => rw [← hprod, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hle_real : ((∏ q ∈ n.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6),
      q ^ n.factorization q : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hn hdiv
  unfold badCountM7
  rw [← Finset.prod_pow_eq_pow_sum]
  calc ∏ q ∈ n.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6), z ^ n.factorization q
      ≤ ∏ q ∈ n.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6), (q : ℝ) ^ n.factorization q := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq => ?_
        rw [Finset.mem_filter] at hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
        have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq.1
        have hqz : z ≤ (q : ℝ) := by
          by_contra hlt; push_neg at hlt
          exact hrough q ⟨hqp, hq.2⟩ hlt hqd
        exact pow_le_pow_left₀ (by linarith) hqz _
    _ = ((∏ q ∈ n.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6),
          q ^ n.factorization q : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (n : ℝ) := hle_real

/-- **Unconditional 0-or-2 Parity Decomposition**: when `3 ≤ N`, `1 < z`, and `N < z^3`,
every survivor has `badCountM3 ∈ {0, 2}` and `badCountM7 ∈ {0, 2}`, hence
`|ehSurvivors N z| ≤ leastShiftGtCount 7 N + |ehTwoBadM3 N z| + |ehTwoBadM7 N z|`. -/
theorem survivors_card_le_k7_add_twoBad {N : ℕ} (hN : 3 ≤ N) {z : ℝ} (hz : 1 < z)
    (hNz3 : (N : ℝ) < z ^ 3) :
    (ehSurvivors N z).card ≤
      leastShiftGtCount 7 N + (ehTwoBadM3 N z).card + (ehTwoBadM7 N z).card := by
  classical
  let K7 := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ (7 : ℕ∞) < leastShift p)
  have hsub : ehSurvivors N z ⊆ K7 ∪ ehTwoBadM3 N z ∪ ehTwoBadM7 N z := by
    intro p hp
    have hp_raw := hp
    simp only [ehSurvivors, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hprime, hp168, hno3, hno7⟩
    have h4_3 : 4 * shiftDenom p 3 = p + 3 := shiftDenom_mul_four (by omega)
    have h4_7 : 4 * shiftDenom p 7 = p + 7 := shiftDenom_mul_four (by omega)
    have hm3_pos : 0 < shiftDenom p 3 := by omega
    have hm7_pos : 0 < shiftDenom p 7 := by omega
    have hm3_lt : (shiftDenom p 3 : ℝ) < z ^ 3 := by
      have : shiftDenom p 3 ≤ N := by omega
      exact lt_of_le_of_lt (by exact_mod_cast this) hNz3
    have hm7_lt : (shiftDenom p 7 : ℝ) < z ^ 3 := by
      have : shiftDenom p 7 ≤ N := by omega
      exact lt_of_le_of_lt (by exact_mod_cast this) hNz3
    have hpow3 := pow_badCountM3_le hm3_pos hz.le hno3
    have hpow7 := pow_badCountM7_le hm7_pos hz.le hno7
    have hb3_lt3 : badCountM3 (shiftDenom p 3) < 3 := by
      by_contra hge; push_neg at hge
      have hge_pow : z ^ 3 ≤ z ^ (badCountM3 (shiftDenom p 3)) :=
        pow_le_pow_right₀ hz.le hge
      linarith
    have hb7_lt3 : badCountM7 (shiftDenom p 7) < 3 := by
      by_contra hge; push_neg at hge
      have hge_pow : z ^ 3 ≤ z ^ (badCountM7 (shiftDenom p 7)) :=
        pow_le_pow_right₀ hz.le hge
      linarith
    have ⟨_, _, _, _, hev3, hev7⟩ := even_badCounts_of_mod_168 hprime hp168
    have hb3_02 : badCountM3 (shiftDenom p 3) = 0 ∨ badCountM3 (shiftDenom p 3) = 2 := by
      rcases hev3 with ⟨k, hk⟩; omega
    have hb7_02 : badCountM7 (shiftDenom p 7) = 0 ∨ badCountM7 (shiftDenom p 7) = 2 := by
      rcases hev7 with ⟨k, hk⟩; omega
    simp only [Finset.mem_union]
    rcases hb3_02 with h30 | h32
    · rcases hb7_02 with h70 | h72
      · left; left
        simp only [K7, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp1, hpN⟩, hprime, (leastShift_gt_seven_iff_badCount_zero hprime hp168).mpr ⟨h30, h70⟩⟩
      · right
        exact Finset.mem_filter.mpr ⟨hp_raw, h72⟩
    · left; right
      exact Finset.mem_filter.mpr ⟨hp_raw, h32⟩
  calc (ehSurvivors N z).card
      ≤ (K7 ∪ ehTwoBadM3 N z ∪ ehTwoBadM7 N z).card := Finset.card_le_card hsub
    _ ≤ (K7 ∪ ehTwoBadM3 N z).card + (ehTwoBadM7 N z).card := Finset.card_union_le _ _
    _ ≤ K7.card + (ehTwoBadM3 N z).card + (ehTwoBadM7 N z).card := by
        linarith [Finset.card_union_le K7 (ehTwoBadM3 N z)]

/-- Factorization lemma: any `m > 0` with `badCountM3 m = 2` and `¬ 3 ∣ m` factors as
`m = q₁ * q₂ * r` with bad primes `q₁ ≤ q₂` and `r ≥ 1` whose prime factors are all `≡ 1 (mod 3)`. -/
theorem factor_of_badCountM3_eq_two {m : ℕ} (hm : 0 < m) (h3 : ¬ 3 ∣ m) (hb : badCountM3 m = 2) :
    ∃ q₁ q₂ r : ℕ, IsBadForM3 q₁ ∧ IsBadForM3 q₂ ∧ q₁ ≤ q₂ ∧ 1 ≤ r ∧
      m = q₁ * q₂ * r ∧ (∀ ℓ, ℓ.Prime → ℓ ∣ r → ℓ % 3 = 1) := by
  let B := m.primeFactors.filter (fun q => q % 3 = 2)
  have hsum2 : ∑ q ∈ B, m.factorization q = 2 := hb
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum2; omega
  have hpos_B : ∀ q ∈ B, 1 ≤ m.factorization q := fun q hq => by
    rw [Finset.mem_filter] at hq
    exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq.1)
      (Nat.ne_of_gt hm) (Nat.dvd_of_mem_primeFactors hq.1)
  have hcard_le : B.card ≤ 2 := by
    have h1 : B.card = ∑ _q ∈ B, 1 := by simp
    have h2 : ∑ _q ∈ B, 1 ≤ ∑ q ∈ B, m.factorization q := Finset.sum_le_sum hpos_B
    omega
  have hprod_bad : ∃ q₁ q₂ : ℕ, IsBadForM3 q₁ ∧ IsBadForM3 q₂ ∧ q₁ ≤ q₂ ∧
      q₁ * q₂ = ∏ q ∈ B, q ^ m.factorization q := by
    have hcard12 : B.card = 1 ∨ B.card = 2 := by
      have := Finset.Nonempty.card_pos hB_ne; omega
    rcases hcard12 with hc1 | hc2
    · rcases Finset.card_eq_one.mp hc1 with ⟨q, hBq⟩
      have hqB : q ∈ B := by rw [hBq]; exact Finset.mem_singleton_self q
      have hfac : m.factorization q = 2 := by simpa [hBq] using hsum2
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqB).1
      have hq3 : q % 3 = 2 := (Finset.mem_filter.mp hqB).2
      refine ⟨q, q, ⟨hqp, hq3⟩, ⟨hqp, hq3⟩, le_rfl, ?_⟩
      rw [hBq, Finset.prod_singleton, hfac, sq]
    · rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hBab⟩
      have haB : a ∈ B := by rw [hBab]; simp
      have hbB : b ∈ B := by rw [hBab]; simp
      have ha_pos := hpos_B a haB
      have hb_pos := hpos_B b hbB
      have hsum_ab : m.factorization a + m.factorization b = 2 := by
        simpa [hBab, Finset.sum_pair hab] using hsum2
      have ha1 : m.factorization a = 1 := by omega
      have hb1 : m.factorization b = 1 := by omega
      have hap : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp haB).1
      have ha3 : a % 3 = 2 := (Finset.mem_filter.mp haB).2
      have hbp : b.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hbB).1
      have hb3 : b % 3 = 2 := (Finset.mem_filter.mp hbB).2
      have hprod_ab : ∏ q ∈ B, q ^ m.factorization q = a * b := by
        rw [hBab, Finset.prod_pair hab, ha1, hb1, pow_one, pow_one]
      rcases le_total a b with hle | hle
      · exact ⟨a, b, ⟨hap, ha3⟩, ⟨hbp, hb3⟩, hle, hprod_ab.symm⟩
      · exact ⟨b, a, ⟨hbp, hb3⟩, ⟨hap, ha3⟩, hle, by rw [mul_comm]; exact hprod_ab.symm⟩
  rcases hprod_bad with ⟨q₁, q₂, hq₁, hq₂, hle, hprod_eq⟩
  let r := ∏ q ∈ m.primeFactors.filter (fun q => ¬ q % 3 = 2), q ^ m.factorization q
  have hr_pos : 1 ≤ r := Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
  have hm_eq : m = q₁ * q₂ * r := by
    rw [hprod_eq]
    have hfull := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hm)
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun q => q % 3 = 2)] at hfull
    exact hfull.symm
  refine ⟨q₁, q₂, r, hq₁, hq₂, hle, hr_pos, hm_eq, ?_⟩
  intro ℓ hℓp hℓr
  have hℓ_dvd_m : ℓ ∣ m := dvd_trans hℓr ⟨q₁ * q₂, by linarith⟩
  have hℓ3 : ℓ % 3 ≠ 0 := fun h0 => h3 (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hℓ_dvd_m)
  rcases hℓp.prime.exists_mem_finset_dvd hℓr with ⟨q, hq, hℓq⟩
  rw [Finset.mem_filter] at hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
  have hℓ_eq : ℓ = q := (hqp.eq_one_or_self_of_dvd ℓ (hℓp.dvd_of_dvd_pow hℓq)).resolve_left hℓp.ne_one
  subst hℓ_eq
  omega

/-- Symmetric factorization lemma for `m > 0` with `badCountM7 m = 2` and `¬ 7 ∣ m`. -/
theorem factor_of_badCountM7_eq_two {m : ℕ} (hm : 0 < m) (h7 : ¬ 7 ∣ m) (hb : badCountM7 m = 2) :
    ∃ q₁ q₂ r : ℕ, IsBadForM7 q₁ ∧ IsBadForM7 q₂ ∧ q₁ ≤ q₂ ∧ 1 ≤ r ∧
      m = q₁ * q₂ * r ∧ (∀ ℓ, ℓ.Prime → ℓ ∣ r → ℓ % 7 = 1 ∨ ℓ % 7 = 2 ∨ ℓ % 7 = 4) := by
  let B := m.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)
  have hsum2 : ∑ q ∈ B, m.factorization q = 2 := hb
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum2; omega
  have hpos_B : ∀ q ∈ B, 1 ≤ m.factorization q := fun q hq => by
    rw [Finset.mem_filter] at hq
    exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq.1)
      (Nat.ne_of_gt hm) (Nat.dvd_of_mem_primeFactors hq.1)
  have hcard_le : B.card ≤ 2 := by
    have h1 : B.card = ∑ _q ∈ B, 1 := by simp
    have h2 : ∑ _q ∈ B, 1 ≤ ∑ q ∈ B, m.factorization q := Finset.sum_le_sum hpos_B
    omega
  have hprod_bad : ∃ q₁ q₂ : ℕ, IsBadForM7 q₁ ∧ IsBadForM7 q₂ ∧ q₁ ≤ q₂ ∧
      q₁ * q₂ = ∏ q ∈ B, q ^ m.factorization q := by
    have hcard12 : B.card = 1 ∨ B.card = 2 := by
      have := Finset.Nonempty.card_pos hB_ne; omega
    rcases hcard12 with hc1 | hc2
    · rcases Finset.card_eq_one.mp hc1 with ⟨q, hBq⟩
      have hqB : q ∈ B := by rw [hBq]; exact Finset.mem_singleton_self q
      have hfac : m.factorization q = 2 := by simpa [hBq] using hsum2
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqB).1
      have hq7 := (Finset.mem_filter.mp hqB).2
      refine ⟨q, q, ⟨hqp, hq7⟩, ⟨hqp, hq7⟩, le_rfl, ?_⟩
      rw [hBq, Finset.prod_singleton, hfac, sq]
    · rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hBab⟩
      have haB : a ∈ B := by rw [hBab]; simp
      have hbB : b ∈ B := by rw [hBab]; simp
      have ha_pos := hpos_B a haB
      have hb_pos := hpos_B b hbB
      have hsum_ab : m.factorization a + m.factorization b = 2 := by
        simpa [hBab, Finset.sum_pair hab] using hsum2
      have ha1 : m.factorization a = 1 := by omega
      have hb1 : m.factorization b = 1 := by omega
      have hap : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp haB).1
      have ha7 := (Finset.mem_filter.mp haB).2
      have hbp : b.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hbB).1
      have hb7 := (Finset.mem_filter.mp hbB).2
      have hprod_ab : ∏ q ∈ B, q ^ m.factorization q = a * b := by
        rw [hBab, Finset.prod_pair hab, ha1, hb1, pow_one, pow_one]
      rcases le_total a b with hle | hle
      · exact ⟨a, b, ⟨hap, ha7⟩, ⟨hbp, hb7⟩, hle, hprod_ab.symm⟩
      · exact ⟨b, a, ⟨hbp, hb7⟩, ⟨hap, ha7⟩, hle, by rw [mul_comm]; exact hprod_ab.symm⟩
  rcases hprod_bad with ⟨q₁, q₂, hq₁, hq₂, hle, hprod_eq⟩
  let r := ∏ q ∈ m.primeFactors.filter (fun q => ¬ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)),
    q ^ m.factorization q
  have hr_pos : 1 ≤ r := Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
  have hm_eq : m = q₁ * q₂ * r := by
    rw [hprod_eq]
    have hfull := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hm)
    rw [Finsupp.prod, Nat.support_factorization,
      ← Finset.prod_filter_mul_prod_filter_not m.primeFactors
        (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)] at hfull
    exact hfull.symm
  refine ⟨q₁, q₂, r, hq₁, hq₂, hle, hr_pos, hm_eq, ?_⟩
  intro ℓ hℓp hℓr
  have hℓ_dvd_m : ℓ ∣ m := dvd_trans hℓr ⟨q₁ * q₂, by linarith⟩
  have hℓ7 : ℓ % 7 ≠ 0 := fun h0 => h7 (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hℓ_dvd_m)
  rcases hℓp.prime.exists_mem_finset_dvd hℓr with ⟨q, hq, hℓq⟩
  rw [Finset.mem_filter] at hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
  have hℓ_eq : ℓ = q := (hqp.eq_one_or_self_of_dvd ℓ (hℓp.dvd_of_dvd_pow hℓq)).resolve_left hℓp.ne_one
  subst hℓ_eq
  omega

theorem singularSeries_factor_ge_one {ℓ : ℕ} (hℓ : ℓ.Prime) :
    1 ≤ (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) := by
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
  have hpos : 0 < 1 - (1 : ℝ) / (ℓ : ℝ) := by
    have : (1 : ℝ) / (ℓ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hℓ2
    linarith
  have hle1 : 1 - (1 : ℝ) / (ℓ : ℝ) ≤ 1 := by
    have : 0 < (1 : ℝ) / (ℓ : ℝ) := by positivity
    linarith
  rw [Real.rpow_neg hpos.le, one_le_inv₀ (Real.rpow_pos_of_pos hpos _)]
  exact Real.rpow_le_one hpos.le hle1 (by norm_num)

theorem singularSeries_pos (n : ℕ) : 0 < singularSeries n := by
  unfold singularSeries
  refine Finset.prod_pos fun ℓ hℓ => ?_
  have hℓp := Nat.prime_of_mem_primeFactors hℓ
  exact lt_of_lt_of_le zero_lt_one (singularSeries_factor_ge_one hℓp)

/-- Submultiplicativity: `𝔖(a * b) ≤ 𝔖(a) * 𝔖(b)` for positive `a, b`. -/
theorem singularSeries_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    singularSeries (a * b) ≤ singularSeries a * singularSeries b := by
  unfold singularSeries
  rw [Nat.primeFactors_mul ha hb]
  have hge1 : ∀ ℓ ∈ a.primeFactors ∩ b.primeFactors,
      1 ≤ (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) := fun ℓ hℓ =>
    singularSeries_factor_ge_one (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hℓ).1)
  have hprod_inter : 1 ≤ ∏ ℓ ∈ a.primeFactors ∩ b.primeFactors,
      (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) :=
    Finset.one_le_prod₀ hge1
  have hmul := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors)
    (f := fun ℓ => (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)))
  have hunion_nn : 0 ≤ ∏ ℓ ∈ a.primeFactors ∪ b.primeFactors,
      (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) :=
    Finset.prod_nonneg fun ℓ hℓ => by
      rcases Finset.mem_union.mp hℓ with h | h <;>
        exact le_trans zero_le_one (singularSeries_factor_ge_one (Nat.prime_of_mem_primeFactors h))
  rw [← hmul]
  calc _ = (∏ ℓ ∈ a.primeFactors ∪ b.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ))) * 1 :=
        (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod_inter hunion_nn

/-- For any prime `q`, `𝔖(q) ≤ 2^(5/2)`. -/
theorem singularSeries_prime_le {q : ℕ} (hq : q.Prime) :
    singularSeries q ≤ (2 : ℝ) ^ (5 / 2 : ℝ) := by
  unfold singularSeries
  rw [hq.primeFactors, Finset.prod_singleton]
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hlb : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / (q : ℝ) := by
    have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  rw [Real.rpow_neg (lt_of_lt_of_le hpos hlb).le]
  calc ((1 - (1 : ℝ) / (q : ℝ)) ^ (5 / 2 : ℝ))⁻¹
      ≤ ((1 / 2 : ℝ) ^ (5 / 2 : ℝ))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hpos _) (Real.rpow_le_rpow hpos.le hlb (by norm_num))
    _ = (2 : ℝ) ^ (5 / 2 : ℝ) := by
        rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), inv_inv]

/-- Finite Euler product upper bound: for any finite set `P` of primes,
`∑_{r ≤ X, primeFactors r ⊆ P} 𝔖(r) / r ≤ ∏_{ℓ ∈ P} (1 + (1 - 1/ℓ)^(-5/2) / (ℓ - 1))`. -/
theorem sum_singularSeries_div_le_euler_prod (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (X : ℕ) :
    ∑ r ∈ (Finset.Icc 1 X).filter (fun r => r.primeFactors ⊆ P), singularSeries r / (r : ℝ) ≤
      ∏ ℓ ∈ P, (1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1)) := by
  classical
  let M : ℕ := X + 1
  -- Term per prime ℓ and exponent k ∈ Fin (M + 1)
  let term : ℕ → ℕ → ℝ := fun ℓ k =>
    if k = 0 then 1 else (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) ^ k)
  have hterm_nn : ∀ ℓ k, ℓ ∈ P → 0 ≤ term ℓ k := by
    intro ℓ k hℓ
    simp only [term]
    split_ifs
    · exact zero_le_one
    · have h1 := singularSeries_factor_ge_one (hP ℓ hℓ)
      positivity
  -- Step 1: Bound each single-prime geometric sum by 1 + (1 - 1/ℓ)^(-5/2) / (ℓ - 1)
  have hsingle : ∀ ℓ ∈ P,
      ∑ k ∈ Finset.range (M + 1), term ℓ k ≤
        1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1) := by
    intro ℓ hℓ
    have hℓp := hP ℓ hℓ
    have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓp.two_le
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
    have hsplit : ∑ k ∈ Finset.range (M + 1), term ℓ k =
        1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) *
          ∑ j ∈ Finset.range M, ((ℓ : ℝ)⁻¹) ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp only [term, ↓reduceIte, Nat.succ_ne_zero, add_comm (1 : ℝ)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [div_eq_mul_inv, inv_pow]
    rw [hsplit]
    gcongr
    have hgeom : ∑ j ∈ Finset.range M, ((ℓ : ℝ)⁻¹) ^ (j + 1) ≤ 1 / ((ℓ : ℝ) - 1) := by
      have hfactor : ∑ j ∈ Finset.range M, ((ℓ : ℝ)⁻¹) ^ (j + 1) =
          (ℓ : ℝ)⁻¹ * ∑ j ∈ Finset.range M, ((ℓ : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      rw [hfactor]
      have hne : (ℓ : ℝ)⁻¹ ≠ 1 := by
        have : (ℓ : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hℓ2
        linarith
      rw [geom_sum_eq hne M]
      have h1sub : 0 < 1 - (ℓ : ℝ)⁻¹ := by
        have : (ℓ : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hℓ2
        linarith
      have hswap : ((ℓ : ℝ)⁻¹ ^ M - 1) / ((ℓ : ℝ)⁻¹ - 1) = (1 - (ℓ : ℝ)⁻¹ ^ M) / (1 - (ℓ : ℝ)⁻¹) := by
        rw [← neg_div_neg_eq]
        congr 1 <;> ring
      rw [hswap]
      have hnum : 1 - (ℓ : ℝ)⁻¹ ^ M ≤ 1 := by linarith [pow_nonneg (inv_nonneg.mpr hℓ_pos.le) M]
      have hfrac : (1 - (ℓ : ℝ)⁻¹ ^ M) / (1 - (ℓ : ℝ)⁻¹) ≤ 1 / (1 - (ℓ : ℝ)⁻¹) :=
        div_le_div_of_nonneg_right hnum h1sub.le
      calc (ℓ : ℝ)⁻¹ * ((1 - (ℓ : ℝ)⁻¹ ^ M) / (1 - (ℓ : ℝ)⁻¹))
          ≤ (ℓ : ℝ)⁻¹ * (1 / (1 - (ℓ : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr hℓ_pos.le)
        _ = 1 / ((ℓ : ℝ) - 1) := by field_simp [hℓ_pos.ne', (by linarith : (ℓ : ℝ) - 1 ≠ 0)]
    calc (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) * ∑ j ∈ Finset.range M, ((ℓ : ℝ)⁻¹) ^ (j + 1)
        ≤ (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) * (1 / ((ℓ : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hgeom (le_trans zero_le_one (singularSeries_factor_ge_one hℓp))
      _ = (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1) := by ring
  -- Step 2: Expand ∏_{ℓ ∈ P} ∑_{k ∈ range(M+1)} term ℓ k and inject R into exponent functions
  have hprod_le : ∏ ℓ ∈ P, ∑ k ∈ Finset.range (M + 1), term ℓ k ≤
      ∏ ℓ ∈ P, (1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1)) :=
    Finset.prod_le_prod₀ (fun ℓ hℓ => Finset.sum_nonneg fun k _ => hterm_nn ℓ k hℓ) hsingle
  refine le_trans ?_ hprod_le
  rw [Finset.prod_sum]
  -- Map each r ∈ R to its factorization tuple f_r : (ℓ : ℕ) → ℓ ∈ P → ℕ
  let R := (Finset.Icc 1 X).filter (fun r => r.primeFactors ⊆ P)
  let φ : ℕ → (ℓ : ℕ) → ℓ ∈ P → ℕ := fun r ℓ _ => r.factorization ℓ
  have hmaps : ∀ r ∈ R, φ r ∈ P.pi (fun _ => Finset.range (M + 1)) := by
    intro r hr
    rw [Finset.mem_pi]
    intro ℓ hℓ
    rw [Finset.mem_range]
    simp only [R, Finset.mem_filter, Finset.mem_Icc] at hr
    have hle : r.factorization ℓ ≤ r := by
      by_cases hmem : ℓ ∈ r.primeFactors
      · have hℓp := Nat.prime_of_mem_primeFactors hmem
        have hdvd : ℓ ^ r.factorization ℓ ∣ r := Nat.ordProj_dvd r ℓ
        have h1 : r.factorization ℓ < 2 ^ r.factorization ℓ := Nat.lt_two_pow_self
        have h2 : 2 ^ r.factorization ℓ ≤ ℓ ^ r.factorization ℓ := Nat.pow_le_pow_left hℓp.two_le _
        have h3 : ℓ ^ r.factorization ℓ ≤ r := Nat.le_of_dvd (by omega) hdvd
        omega
      · have h0 : r.factorization ℓ = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        omega
    dsimp only [φ, M]
    omega
  have hinj : Set.InjOn φ (R : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [R, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : r₁ ≠ 0)
    have h2 := Nat.prod_factorization_pow_eq_self (by omega : r₂ ≠ 0)
    rw [← h1, ← h2, Finsupp.prod, Finsupp.prod, Nat.support_factorization, Nat.support_factorization]
    have hexp_eq : ∀ ℓ, r₁.factorization ℓ = r₂.factorization ℓ := by
      intro ℓ
      by_cases hℓ : ℓ ∈ P
      · exact congrFun (congrFun heq ℓ) hℓ
      · have h10 : r₁.factorization ℓ = 0 := Finsupp.notMem_support_iff.mp (by
          rw [Nat.support_factorization]; exact fun hm => hℓ (hr₁.2 hm))
        have h20 : r₂.factorization ℓ = 0 := Finsupp.notMem_support_iff.mp (by
          rw [Nat.support_factorization]; exact fun hm => hℓ (hr₂.2 hm))
        rw [h10, h20]
    have hpf_eq : r₁.primeFactors = r₂.primeFactors := by
      ext ℓ; simp only [← Nat.support_factorization, Finsupp.mem_support_iff, hexp_eq]
    rw [hpf_eq]
    exact Finset.prod_congr rfl fun ℓ _ => by rw [hexp_eq ℓ]
  let F : ((ℓ : ℕ) → ℓ ∈ P → ℕ) → ℝ := fun f => ∏ ℓ ∈ P.attach, term ℓ.1 (f ℓ.1 ℓ.2)
  have hterm_eq : ∀ r ∈ R, singularSeries r / (r : ℝ) = F (φ r) := by
    intro r hr
    simp only [R, Finset.mem_filter, Finset.mem_Icc] at hr
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : r ≠ 0)
    have hr_cast : (r : ℝ) = ∏ ℓ ∈ r.primeFactors, (ℓ : ℝ) ^ r.factorization ℓ := by
      conv_lhs => rw [← hfac, Finsupp.prod, Nat.support_factorization]
      push_cast; rfl
    unfold singularSeries
    rw [hr_cast, ← Finset.prod_div_distrib]
    have hprod_attach : F (φ r) = ∏ ℓ ∈ P, term ℓ (r.factorization ℓ) :=
      Finset.prod_attach P (fun ℓ => term ℓ (r.factorization ℓ))
    rw [hprod_attach]
    symm
    rw [← Finset.prod_subset hr.2]
    · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
      have hpos : r.factorization ℓ ≠ 0 := by
        exact (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      simp [term, hpos]
    · intro ℓ _ hnot
      have h0 : r.factorization ℓ = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [term, h0]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image hinj]
  change ∑ f ∈ R.image φ, F f ≤ ∑ f ∈ P.pi (fun _ => Finset.range (M + 1)), F f
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) ?_
  intro f _ _
  exact Finset.prod_nonneg fun ℓ _ => hterm_nn ℓ.1 (f ℓ.1 ℓ.2) ℓ.2

/-- Elementary comparison `(1 - 1/ℓ)^(-5/2) / (ℓ - 1) ≤ 1/ℓ + 50 / ℓ^2` for primes `ℓ ≥ 2`. -/
theorem euler_term_le_50 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1) ≤
      (1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹ := by
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hℓ_sub : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have h1u_pos : 0 < 1 - (1 : ℝ) / (ℓ : ℝ) := by
    have : (1 : ℝ) / (ℓ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hℓ2
    linarith
  have h1u_le1 : 1 - (1 : ℝ) / (ℓ : ℝ) ≤ 1 := by
    have : 0 < (1 : ℝ) / (ℓ : ℝ) := by positivity
    linarith
  have hrpow_le_cube : (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) ≤
      ((1 - (1 : ℝ) / (ℓ : ℝ)) ^ (3 : ℕ))⁻¹ := by
    rw [Real.rpow_neg h1u_pos.le]
    refine inv_anti₀ (pow_pos h1u_pos 3) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h1u_pos h1u_le1 (by norm_num)
  have hcube_bound : ((1 - (1 : ℝ) / (ℓ : ℝ)) ^ (3 : ℕ))⁻¹ ≤ 1 + 24 / (ℓ : ℝ) := by
    set u := (1 : ℝ) / (ℓ : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu_half : u ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hℓ2
    rw [inv_le_iff_one_le_mul₀ (pow_pos h1u_pos 3)]
    have hpoly : 0 ≤ 21 - 69 * u + 71 * u ^ 2 - 24 * u ^ 3 := by
      have hcu : 24 * u ^ 3 ≤ 12 * u ^ 2 := by nlinarith
      nlinarith [sq_nonneg (u - 69 / 118)]
    have hmul_eq : 1 + 24 / (ℓ : ℝ) = 1 + 24 * u := by simp only [u]; ring
    rw [hmul_eq]
    have hident : (1 - u) ^ 3 * (1 + 24 * u) - 1 = u * (21 - 69 * u + 71 * u ^ 2 - 24 * u ^ 3) := by ring
    nlinarith
  have hS_le : (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) ≤ 1 + 24 / (ℓ : ℝ) :=
    le_trans hrpow_le_cube hcube_bound
  have h1 : (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1) ≤
      (1 + 24 / (ℓ : ℝ)) / ((ℓ : ℝ) - 1) :=
    div_le_div_of_nonneg_right hS_le hℓ_sub.le
  have h2 : (1 + 24 / (ℓ : ℝ)) / ((ℓ : ℝ) - 1) - 1 / (ℓ : ℝ) =
      25 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := by
    field_simp [hℓ_pos.ne', hℓ_sub.ne']; ring
  have hden : (ℓ : ℝ) ^ 2 / 2 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
  have h3 : 25 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) ≤ 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹ := by
    rw [Real.rpow_two]
    calc 25 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))
        ≤ 25 / ((ℓ : ℝ) ^ 2 / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 50 * ((ℓ : ℝ) ^ 2)⁻¹ := by field_simp [hℓ_pos.ne']; ring
  linarith

/-- Unconditional Euler-product bound for `r ≤ N^(2δ)` with prime factors `≡ 1 (mod 3)`:
`∑ 𝔖(r) / r ≤ C_r3 * (δ * log N)^(1/2)`. -/
theorem exists_euler_sum_r3_bound :
    ∃ C_r3 : ℝ, 0 < C_r3 ∧ ∀ (δ : ℝ), 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
            (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 3 = 1),
          singularSeries r / (r : ℝ) ≤
        C_r3 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
  haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
  have hu3 : IsUnit (1 : ZMod 3) := isUnit_one
  rcases mertens_second_ap hu3 with ⟨C1, hC1_0, hM1⟩
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let S2 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  let C_r3 : ℝ := Real.exp (C1 + 50 * S2) * (2 : ℝ) ^ (1 / 2 : ℝ)
  refine ⟨C_r3, by positivity, ?_⟩
  intro δ hδ0 hδ1
  let N₀ : ℕ := max 3 (Nat.ceil (Real.exp (Real.log 2 / (2 * δ))) + 1)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let X : ℝ := (N : ℝ) ^ (2 * δ)
  have hX2 : 2 ≤ X := by
    have h1 : Real.exp (Real.log 2 / (2 * δ)) < (N : ℝ) := by
      have ha : Nat.ceil (Real.exp (Real.log 2 / (2 * δ))) + 1 ≤ N := le_trans (le_max_right _ _) hN
      have hb : (Nat.ceil (Real.exp (Real.log 2 / (2 * δ))) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast ha
      linarith [Nat.le_ceil (Real.exp (Real.log 2 / (2 * δ)))]
    have h2 : Real.log 2 / (2 * δ) < Real.log (N : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h3 : Real.log 2 < Real.log X := by
      simp only [X, Real.log_rpow hN_pos]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp h2
      linarith
    exact le_of_lt ((Real.log_lt_log_iff zero_lt_two (Real.rpow_pos_of_pos hN_pos _)).mp h3)
  let P := (Finset.Icc 1 ⌊X⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod 3) = 1)
  have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 3 = 1) ⊆
      (Finset.Icc 1 ⌊X⌋₊).filter (fun r => r.primeFactors ⊆ P) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    refine ⟨hr.1, fun ℓ hℓ => ?_⟩
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓd := Nat.dvd_of_mem_primeFactors hℓ
    have hℓle : ℓ ≤ ⌊X⌋₊ := le_trans (Nat.le_of_dvd (by omega) hℓd) hr.1.2
    have hℓ1 : ℓ % 3 = 1 := hr.2 ℓ hℓ
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hℓp.pos, hℓle⟩, hℓp, by rw [← ZMod.natCast_mod ℓ 3, hℓ1]; rfl⟩
  have hP_prime : ∀ ℓ ∈ P, ℓ.Prime := fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2.1
  have heuler := sum_singularSeries_div_le_euler_prod P hP_prime ⌊X⌋₊
  have hprod_exp : ∏ ℓ ∈ P, (1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1)) ≤
      Real.exp (Real.log (Real.log X) / 2 + C1 + 50 * S2) := by
    calc ∏ ℓ ∈ P, (1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1))
        ≤ ∏ ℓ ∈ P, Real.exp ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹) := by
          refine Finset.prod_le_prod₀ (fun ℓ hℓ => by
            have h1 := singularSeries_factor_ge_one (hP_prime ℓ hℓ)
            have h2 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hP_prime ℓ hℓ).one_lt
            have h3 : 0 < (ℓ : ℝ) - 1 := by linarith
            positivity) fun ℓ hℓ => ?_
          calc 1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1)
              ≤ 1 + ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹) := by
                linarith [euler_term_le_50 (hP_prime ℓ hℓ)]
            _ ≤ Real.exp ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹) := by
                linarith [Real.add_one_le_exp ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹)]
      _ = Real.exp (∑ ℓ ∈ P, ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.log (Real.log X) / 2 + C1 + 50 * S2) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hM := (abs_le.mp (hM1 X hX2)).2
          have hφ3 : (Nat.totient 3 : ℝ) = 2 := by rw [show Nat.totient 3 = 2 by decide]; norm_num
          rw [hφ3] at hM
          have hS := hsum2.sum_le_tsum P (fun _ _ => by positivity)
          linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_eq : Real.log X = 2 * (δ * Real.log (N : ℝ)) := by
    simp only [X, Real.log_rpow hN_pos]; ring
  have hexp_eq : Real.exp (Real.log (Real.log X) / 2 + C1 + 50 * S2) =
      C_r3 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [show Real.log (Real.log X) / 2 + C1 + 50 * S2 =
        (C1 + 50 * S2) + Real.log (Real.log X) * (1 / 2 : ℝ) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hlogX_pos, hlogX_eq,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by
        have : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        positivity)]
    simp only [C_r3]; ring
  calc ∑ r ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 3 = 1),
        singularSeries r / (r : ℝ)
      ≤ ∑ r ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun r => r.primeFactors ⊆ P), singularSeries r / (r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => div_nonneg (singularSeries_pos r).le (Nat.cast_nonneg _))
    _ ≤ ∏ ℓ ∈ P, (1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1)) := heuler
    _ ≤ Real.exp (Real.log (Real.log X) / 2 + C1 + 50 * S2) := hprod_exp
    _ = C_r3 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := hexp_eq

/-- Symmetric unconditional Euler-product bound for `r ≤ N^(2δ)` with prime factors `≡ 1, 2, 4 (mod 7)`:
`∑ 𝔖(r) / r ≤ C_r7 * (δ * log N)^(1/2)`. -/
theorem exists_euler_sum_r7_bound :
    ∃ C_r7 : ℝ, 0 < C_r7 ∧ ∀ (δ : ℝ), 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
            (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 7 = 1 ∨ ℓ % 7 = 2 ∨ ℓ % 7 = 4),
          singularSeries r / (r : ℝ) ≤
        C_r7 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
  haveI : NeZero (7 : ℕ) := ⟨by norm_num⟩
  have hu1 : IsUnit (1 : ZMod 7) := isUnit_one
  have hu2 : IsUnit (2 : ZMod 7) := (ZMod.isUnit_iff_coprime 2 7).mpr (by decide)
  have hu4 : IsUnit (4 : ZMod 7) := (ZMod.isUnit_iff_coprime 4 7).mpr (by decide)
  rcases mertens_second_ap hu1 with ⟨C1, hC1_0, hM1⟩
  rcases mertens_second_ap hu2 with ⟨C2, hC2_0, hM2⟩
  rcases mertens_second_ap hu4 with ⟨C4, hC4_0, hM4⟩
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let S2 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  let C_r7 : ℝ := Real.exp (C1 + C2 + C4 + 50 * S2) * (2 : ℝ) ^ (1 / 2 : ℝ)
  refine ⟨C_r7, by positivity, ?_⟩
  intro δ hδ0 hδ1
  let N₀ : ℕ := max 3 (Nat.ceil (Real.exp (Real.log 2 / (2 * δ))) + 1)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let X : ℝ := (N : ℝ) ^ (2 * δ)
  have hX2 : 2 ≤ X := by
    have h1 : Real.exp (Real.log 2 / (2 * δ)) < (N : ℝ) := by
      have ha : Nat.ceil (Real.exp (Real.log 2 / (2 * δ))) + 1 ≤ N := le_trans (le_max_right _ _) hN
      have hb : (Nat.ceil (Real.exp (Real.log 2 / (2 * δ))) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast ha
      linarith [Nat.le_ceil (Real.exp (Real.log 2 / (2 * δ)))]
    have h2 : Real.log 2 / (2 * δ) < Real.log (N : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h3 : Real.log 2 < Real.log X := by
      simp only [X, Real.log_rpow hN_pos]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp h2
      linarith
    exact le_of_lt ((Real.log_lt_log_iff zero_lt_two (Real.rpow_pos_of_pos hN_pos _)).mp h3)
  let P1 := (Finset.Icc 1 ⌊X⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod 7) = 1)
  let P2 := (Finset.Icc 1 ⌊X⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod 7) = 2)
  let P4 := (Finset.Icc 1 ⌊X⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod 7) = 4)
  let P := P1 ∪ P2 ∪ P4
  have hsub : (Finset.Icc 1 ⌊X⌋₊).filter
        (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 7 = 1 ∨ ℓ % 7 = 2 ∨ ℓ % 7 = 4) ⊆
      (Finset.Icc 1 ⌊X⌋₊).filter (fun r => r.primeFactors ⊆ P) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    refine ⟨hr.1, fun ℓ hℓ => ?_⟩
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓd := Nat.dvd_of_mem_primeFactors hℓ
    have hℓle : ℓ ≤ ⌊X⌋₊ := le_trans (Nat.le_of_dvd (by omega) hℓd) hr.1.2
    simp only [P, P1, P2, P4, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    rcases hr.2 ℓ hℓ with h1 | h2 | h4
    · left; left; exact ⟨⟨hℓp.pos, hℓle⟩, hℓp, by rw [← ZMod.natCast_mod ℓ 7, h1]; rfl⟩
    · left; right; exact ⟨⟨hℓp.pos, hℓle⟩, hℓp, by rw [← ZMod.natCast_mod ℓ 7, h2]; rfl⟩
    · right; exact ⟨⟨hℓp.pos, hℓle⟩, hℓp, by rw [← ZMod.natCast_mod ℓ 7, h4]; rfl⟩
  have hP_prime : ∀ ℓ ∈ P, ℓ.Prime := by
    intro ℓ hℓ
    simp only [P, P1, P2, P4, Finset.mem_union, Finset.mem_filter] at hℓ
    rcases hℓ with (h | h) | h <;> exact h.2.1
  have heuler := sum_singularSeries_div_le_euler_prod P hP_prime ⌊X⌋₊
  have hsum_P_le : ∑ ℓ ∈ P, (1 : ℝ) / (ℓ : ℝ) ≤ Real.log (Real.log X) / 2 + (C1 + C2 + C4) := by
    have hsum_union : ∀ s₁ s₂ : Finset ℕ,
        ∑ ℓ ∈ s₁ ∪ s₂, (1 : ℝ) / (ℓ : ℝ) ≤
          (∑ ℓ ∈ s₁, (1 : ℝ) / (ℓ : ℝ)) + (∑ ℓ ∈ s₂, (1 : ℝ) / (ℓ : ℝ)) := by
      intro s₁ s₂
      have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun ℓ => (1 : ℝ) / (ℓ : ℝ))
      have hnn : 0 ≤ ∑ ℓ ∈ s₁ ∩ s₂, (1 : ℝ) / (ℓ : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have h1 : ∑ ℓ ∈ P, (1 : ℝ) / (ℓ : ℝ) ≤
        (∑ ℓ ∈ P1, (1 : ℝ) / (ℓ : ℝ)) + (∑ ℓ ∈ P2, (1 : ℝ) / (ℓ : ℝ)) +
        (∑ ℓ ∈ P4, (1 : ℝ) / (ℓ : ℝ)) := by
      have hu1 := hsum_union (P1 ∪ P2) P4
      have hu2 := hsum_union P1 P2
      linarith
    have hb1 := (abs_le.mp (hM1 X hX2)).2
    have hb2 := (abs_le.mp (hM2 X hX2)).2
    have hb4 := (abs_le.mp (hM4 X hX2)).2
    have hφ7 : (Nat.totient 7 : ℝ) = 6 := by rw [show Nat.totient 7 = 6 by decide]; norm_num
    rw [hφ7] at hb1 hb2 hb4
    linarith
  have hprod_exp : ∏ ℓ ∈ P, (1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1)) ≤
      Real.exp (Real.log (Real.log X) / 2 + C1 + C2 + C4 + 50 * S2) := by
    calc ∏ ℓ ∈ P, (1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1))
        ≤ ∏ ℓ ∈ P, Real.exp ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹) := by
          refine Finset.prod_le_prod₀ (fun ℓ hℓ => by
            have h1 := singularSeries_factor_ge_one (hP_prime ℓ hℓ)
            have h2 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hP_prime ℓ hℓ).one_lt
            have h3 : 0 < (ℓ : ℝ) - 1 := by linarith
            positivity) fun ℓ hℓ => ?_
          calc 1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1)
              ≤ 1 + ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹) := by
                linarith [euler_term_le_50 (hP_prime ℓ hℓ)]
            _ ≤ Real.exp ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹) := by
                linarith [Real.add_one_le_exp ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹)]
      _ = Real.exp (∑ ℓ ∈ P, ((1 : ℝ) / (ℓ : ℝ) + 50 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (Real.log (Real.log X) / 2 + C1 + C2 + C4 + 50 * S2) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hS := hsum2.sum_le_tsum P (fun _ _ => by positivity)
          linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_eq : Real.log X = 2 * (δ * Real.log (N : ℝ)) := by
    simp only [X, Real.log_rpow hN_pos]; ring
  have hexp_eq : Real.exp (Real.log (Real.log X) / 2 + C1 + C2 + C4 + 50 * S2) =
      C_r7 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [show Real.log (Real.log X) / 2 + C1 + C2 + C4 + 50 * S2 =
        (C1 + C2 + C4 + 50 * S2) + Real.log (Real.log X) * (1 / 2 : ℝ) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hlogX_pos, hlogX_eq,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by
        have : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        positivity)]
    simp only [C_r7]; ring
  calc _ ≤ ∑ r ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun r => r.primeFactors ⊆ P), singularSeries r / (r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => div_nonneg (singularSeries_pos r).le (Nat.cast_nonneg _))
    _ ≤ ∏ ℓ ∈ P, (1 + (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ)) / ((ℓ : ℝ) - 1)) := heuler
    _ ≤ Real.exp (Real.log (Real.log X) / 2 + C1 + C2 + C4 + 50 * S2) := hprod_exp
    _ = C_r7 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := hexp_eq

/-- Unconditional Mertens interval bound for `q₁ ∈ [N^(1/2 - δ), N^(1/2)]`:
`∑_{z ≤ q₁ ≤ √N prime} 1 / q₁ ≤ 5 δ` for all sufficiently large `N ≥ N₀(δ)`. -/
theorem exists_badQ1_sum_bound :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ q₁ ∈ (Finset.Icc ⌈(N : ℝ) ^ (1 / 2 - δ)⌉₊ ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (q₁ : ℝ) ≤ 5 * δ := by
  rcases mertens_second_interval_primes with ⟨C_int, hC_nn, hInt⟩
  intro δ hδ0 hδ1
  -- Pick N₀ large enough so z = N^(1/2 - δ) ≥ 2, 1/z ≤ δ, and C_int / log z ≤ δ
  let L_req : ℝ := max (Real.log 2) (max (Real.log (1 / δ)) (C_int / δ))
  let N₀ : ℕ := max 16 (Nat.ceil (Real.exp (3 * L_req)) + 1)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let z : ℝ := (N : ℝ) ^ (1 / 2 - δ)
  let sN : ℝ := Real.sqrt (N : ℝ)
  have hlogN_gt : 3 * L_req < Real.log (N : ℝ) := by
    have h1 : Real.exp (3 * L_req) < (N : ℝ) := by
      have ha : Nat.ceil (Real.exp (3 * L_req)) + 1 ≤ N := le_trans (le_max_right _ _) hN
      have hb : (Nat.ceil (Real.exp (3 * L_req)) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast ha
      linarith [Nat.le_ceil (Real.exp (3 * L_req))]
    have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlogz_eq : Real.log z = (1 / 2 - δ) * Real.log (N : ℝ) := by simp only [z, Real.log_rpow hN_pos]
  have hlogz_gt : L_req < Real.log z := by
    rw [hlogz_eq]
    have hL_nn : 0 ≤ L_req := le_trans (Real.log_nonneg (by norm_num)) (le_max_left _ _)
    nlinarith
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hN_pos _
  have hz2 : 2 ≤ z := by
    have h1 : Real.log 2 < Real.log z := lt_of_le_of_lt (le_max_left _ _) hlogz_gt
    exact le_of_lt ((Real.log_lt_log_iff zero_lt_two hz_pos).mp h1)
  have hz_le_sN : z ≤ sN := by
    dsimp only [z, sN]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  -- Split Icc ⌈z⌉₊ ⌊√N⌋₊ into {⌈z⌉₊} ∪ Ioc ⌊z⌋₊ ⌊√N⌋₊
  have hsub : (Finset.Icc ⌈z⌉₊ ⌊sN⌋₊).filter Nat.Prime ⊆
      insert ⌈z⌉₊ ((Finset.Ioc ⌊z⌋₊ ⌊sN⌋₊).filter Nat.Prime) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc] at hq ⊢
    by_cases hqeq : q = ⌈z⌉₊
    · exact Or.inl hqeq
    · right
      have hfloor_le_ceil : ⌊z⌋₊ ≤ ⌈z⌉₊ := Nat.floor_le_ceil z
      exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
  have h1_z : (1 : ℝ) / (⌈z⌉₊ : ℝ) ≤ δ := by
    have hlog_inv : Real.log (1 / δ) < Real.log z :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlogz_gt
    have hinv_lt : 1 / δ < z := (Real.log_lt_log_iff (by positivity) hz_pos).mp hlog_inv
    have hinv_le : 1 / z ≤ δ := by
      rw [div_le_iff₀ hz_pos]
      have := (div_lt_iff₀ hδ0).mp hinv_lt; linarith
    calc (1 : ℝ) / (⌈z⌉₊ : ℝ) ≤ 1 / z := one_div_le_one_div_of_le hz_pos (Nat.le_ceil z)
      _ ≤ δ := hinv_le
  have hC_logz : C_int / Real.log z ≤ δ := by
    have h1 : C_int / δ < Real.log z :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlogz_gt
    rw [div_le_iff₀ hlogz_pos]
    have := (div_lt_iff₀ hδ0).mp h1; linarith
  have hlog_ratio : Real.log (Real.log sN / Real.log z) ≤ 3 * δ := by
    have hlogsN : Real.log sN = (1 / 2) * Real.log (N : ℝ) := by
      simp only [sN, Real.sqrt_eq_rpow, Real.log_rpow hN_pos]
    have hratio : Real.log sN / Real.log z = (1 / 2) / (1 / 2 - δ) := by
      rw [hlogsN, hlogz_eq]; field_simp [hlogN_pos.ne']
    rw [hratio]
    have h1 : Real.log ((1 / 2) / (1 / 2 - δ)) ≤ (1 / 2) / (1 / 2 - δ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by linarith))
    have h2 : (1 / 2) / (1 / 2 - δ) - 1 = δ / (1 / 2 - δ) := by
      have hd : (1 / 2 : ℝ) - δ ≠ 0 := by linarith
      rw [div_sub_one hd]; ring
    have h3 : δ / (1 / 2 - δ) ≤ 3 * δ := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 / 2 - δ)]; nlinarith
    linarith
  have hinterval := (abs_le.mp (hInt z sN hz2 hz_le_sN)).2
  calc ∑ q₁ ∈ (Finset.Icc ⌈z⌉₊ ⌊sN⌋₊).filter Nat.Prime, (1 : ℝ) / (q₁ : ℝ)
      ≤ ∑ q₁ ∈ insert ⌈z⌉₊ ((Finset.Ioc ⌊z⌋₊ ⌊sN⌋₊).filter Nat.Prime), (1 : ℝ) / (q₁ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (1 : ℝ) / (⌈z⌉₊ : ℝ) + ∑ q₁ ∈ (Finset.Ioc ⌊z⌋₊ ⌊sN⌋₊).filter Nat.Prime, (1 : ℝ) / (q₁ : ℝ) := by
        by_cases hmem : ⌈z⌉₊ ∈ (Finset.Ioc ⌊z⌋₊ ⌊sN⌋₊).filter Nat.Prime
        · rw [Finset.insert_eq_of_mem hmem]; linarith [show (0 : ℝ) ≤ (1 : ℝ) / (⌈z⌉₊ : ℝ) by positivity]
        · rw [Finset.sum_insert hmem]
    _ ≤ δ + (3 * δ + δ) := by linarith
    _ = 5 * δ := by ring

/-- Unconditional reduction of `|ehTwoBadM3 N z|` to the double sum over `(r, q₁)` of `|ehInnerM3|`. -/
theorem ehTwoBadM3_card_le_double_sum {N : ℕ} (hN : 16 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    let z : ℝ := (N : ℝ) ^ (1 / 2 - δ)
    let z₀ : ℝ := (N : ℝ) ^ (1 / 10 : ℝ)
    (ehTwoBadM3 N z).card ≤
      ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
          (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 3 = 1),
        ∑ q₁ ∈ (Finset.Icc ⌈z⌉₊ ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime,
          (ehInnerM3 N r q₁ z₀).card := by
  classical
  intro z z₀
  let Rset := (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
    (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 3 = 1)
  let Qset := (Finset.Icc ⌈z⌉₊ ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hz₀_le_z : z₀ ≤ z := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hN_pos _
  -- Map each p ∈ ehTwoBadM3 N z to a triple (r, q₁, q₂) in the disjoint union
  have hsub : ehTwoBadM3 N z ⊆
      Rset.biUnion fun r => Qset.biUnion fun q₁ =>
        (ehInnerM3 N r q₁ z₀).image (fun q₂ => 4 * r * q₁ * q₂ - 3) := by
    intro p hp
    simp only [ehTwoBadM3, ehSurvivors, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hp1, hpN⟩, hprime, hp168, hno3, hno7⟩, hb2⟩
    have h4_3 : 4 * shiftDenom p 3 = p + 3 := shiftDenom_mul_four (by omega)
    have h4_7 : 4 * shiftDenom p 7 = p + 7 := shiftDenom_mul_four (by omega)
    have hm3_pos : 0 < shiftDenom p 3 := by omega
    have h3_ndvd : ¬ 3 ∣ shiftDenom p 3 := by rcases hp168 with h | h | h <;> omega
    rcases factor_of_badCountM3_eq_two hm3_pos h3_ndvd hb2 with
      ⟨q₁, q₂, r, hq₁, hq₂, hq12, hr1, hm3_eq, hr_good⟩
    have hq₁_ge_z : z ≤ (q₁ : ℝ) := by
      by_contra hlt; push_neg at hlt
      exact hno3 q₁ hq₁ hlt ⟨q₂ * r, by linarith⟩
    have hq₂_ge_z : z ≤ (q₂ : ℝ) := le_trans hq₁_ge_z (by exact_mod_cast hq12)
    have hm3_le_N : (shiftDenom p 3 : ℝ) ≤ (N : ℝ) := by
      have : shiftDenom p 3 ≤ N := by omega
      exact_mod_cast this
    have hr_le : (r : ℝ) ≤ (N : ℝ) ^ (2 * δ) := by
      have h1 : z ^ 2 * (r : ℝ) ≤ (N : ℝ) := by
        have hqmul : z ^ 2 ≤ (q₁ : ℝ) * (q₂ : ℝ) := by nlinarith
        have hm_cast : (shiftDenom p 3 : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (r : ℝ) := by
          exact_mod_cast hm3_eq
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hz2_eq : z ^ 2 = (N : ℝ) ^ (1 - 2 * δ) := by
        rw [← Real.rpow_two z, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      rw [hz2_eq] at h1
      have hmul_eq : (N : ℝ) ^ (1 - 2 * δ) * (N : ℝ) ^ (2 * δ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos, show (1 - 2 * δ) + 2 * δ = 1 by ring, Real.rpow_one]
      have hz2_pos : 0 < (N : ℝ) ^ (1 - 2 * δ) := Real.rpow_pos_of_pos hN_pos _
      nlinarith
    have hq₁_le_sqrt : (q₁ : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg q₁) hN_pos.le]
      have hsq : q₁ * q₁ ≤ shiftDenom p 3 := by
        calc q₁ * q₁ ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ hq12
          _ ≤ q₁ * q₂ * r := Nat.le_mul_of_pos_right _ hr1
          _ = shiftDenom p 3 := hm3_eq.symm
      have hsqR : (q₁ : ℝ) ^ 2 ≤ (shiftDenom p 3 : ℝ) := by
        have : (q₁ : ℝ) * (q₁ : ℝ) ≤ (shiftDenom p 3 : ℝ) := by exact_mod_cast hsq
        linarith [sq (q₁ : ℝ)]
      linarith
    simp only [Finset.mem_biUnion, Finset.mem_image]
    refine ⟨r, ?_, q₁, ?_, q₂, ?_, ?_⟩
    · simp only [Rset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hr1, Nat.le_floor hr_le⟩, fun ℓ hℓ =>
        hr_good ℓ (Nat.prime_of_mem_primeFactors hℓ) (Nat.dvd_of_mem_primeFactors hℓ)⟩
    · simp only [Qset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.ceil_le.mpr hq₁_ge_z, Nat.le_floor hq₁_le_sqrt⟩, hq₁.1⟩
    · simp only [ehInnerM3, Finset.mem_filter, Finset.mem_Icc]
      have hcomm : 4 * r * q₁ * q₂ = p + 3 := by
        calc 4 * r * q₁ * q₂ = 4 * (q₁ * q₂ * r) := by ring
          _ = 4 * shiftDenom p 3 := by rw [← hm3_eq]
          _ = p + 3 := h4_3
      have hp_eq : 4 * r * q₁ * q₂ - 3 = p := by omega
      have hm7_eq : r * q₁ * q₂ + 1 = shiftDenom p 7 := by
        have : 4 * (r * q₁ * q₂ + 1) = p + 7 := by linarith
        omega
      refine ⟨⟨hq₂.1.pos, ?_⟩, hq₂.1, by rwa [hp_eq], ?_⟩
      · refine (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by norm_num) hr1) hq₁.1.pos)).mpr ?_
        have : q₂ * (4 * r * q₁) = 4 * r * q₁ * q₂ := by ring
        omega
      · intro q hq hqz₀
        rw [hm7_eq]
        exact hno7 q hq (lt_of_lt_of_le hqz₀ hz₀_le_z)
    · have hcomm : 4 * r * q₁ * q₂ = p + 3 := by
        calc 4 * r * q₁ * q₂ = 4 * (q₁ * q₂ * r) := by ring
          _ = 4 * shiftDenom p 3 := by rw [← hm3_eq]
          _ = p + 3 := h4_3
      omega
  calc (ehTwoBadM3 N z).card
      ≤ (Rset.biUnion fun r => Qset.biUnion fun q₁ =>
          (ehInnerM3 N r q₁ z₀).image (fun q₂ => 4 * r * q₁ * q₂ - 3)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Rset, (Qset.biUnion fun q₁ =>
          (ehInnerM3 N r q₁ z₀).image (fun q₂ => 4 * r * q₁ * q₂ - 3)).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Rset, ∑ q₁ ∈ Qset, ((ehInnerM3 N r q₁ z₀).image (fun q₂ => 4 * r * q₁ * q₂ - 3)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Rset, ∑ q₁ ∈ Qset, (ehInnerM3 N r q₁ z₀).card :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le

/-- Symmetric unconditional reduction of `|ehTwoBadM7 N z|` to the double sum over `(r, q₁)`. -/
theorem ehTwoBadM7_card_le_double_sum {N : ℕ} (hN : 16 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    let z : ℝ := (N : ℝ) ^ (1 / 2 - δ)
    let z₀ : ℝ := (N : ℝ) ^ (1 / 10 : ℝ)
    (ehTwoBadM7 N z).card ≤
      ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
          (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 7 = 1 ∨ ℓ % 7 = 2 ∨ ℓ % 7 = 4),
        ∑ q₁ ∈ (Finset.Icc ⌈z⌉₊ ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime,
          (ehInnerM7 N r q₁ z₀).card := by
  classical
  intro z z₀
  let Rset := (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
    (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 7 = 1 ∨ ℓ % 7 = 2 ∨ ℓ % 7 = 4)
  let Qset := (Finset.Icc ⌈z⌉₊ ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hz₀_le_z : z₀ ≤ z := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hN_pos _
  have hsub : ehTwoBadM7 N z ⊆
      Rset.biUnion fun r => Qset.biUnion fun q₁ =>
        (ehInnerM7 N r q₁ z₀).image (fun q₂ => 4 * r * q₁ * q₂ - 7) := by
    intro p hp
    simp only [ehTwoBadM7, ehSurvivors, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hp1, hpN⟩, hprime, hp168, hno3, hno7⟩, hb2⟩
    have h4_3 : 4 * shiftDenom p 3 = p + 3 := shiftDenom_mul_four (by omega)
    have h4_7 : 4 * shiftDenom p 7 = p + 7 := shiftDenom_mul_four (by omega)
    have hm7_pos : 0 < shiftDenom p 7 := by omega
    have h7_ndvd : ¬ 7 ∣ shiftDenom p 7 := by rcases hp168 with h | h | h <;> omega
    rcases factor_of_badCountM7_eq_two hm7_pos h7_ndvd hb2 with
      ⟨q₁, q₂, r, hq₁, hq₂, hq12, hr1, hm7_eq, hr_good⟩
    have hq₁_ge_z : z ≤ (q₁ : ℝ) := by
      by_contra hlt; push_neg at hlt
      exact hno7 q₁ hq₁ hlt ⟨q₂ * r, by linarith⟩
    have hq₂_ge_z : z ≤ (q₂ : ℝ) := le_trans hq₁_ge_z (by exact_mod_cast hq12)
    have hm7_le_N : (shiftDenom p 7 : ℝ) ≤ (N : ℝ) := by
      have : shiftDenom p 7 ≤ N := by omega
      exact_mod_cast this
    have hr_le : (r : ℝ) ≤ (N : ℝ) ^ (2 * δ) := by
      have h1 : z ^ 2 * (r : ℝ) ≤ (N : ℝ) := by
        have hqmul : z ^ 2 ≤ (q₁ : ℝ) * (q₂ : ℝ) := by nlinarith
        have hm_cast : (shiftDenom p 7 : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (r : ℝ) := by
          exact_mod_cast hm7_eq
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hz2_eq : z ^ 2 = (N : ℝ) ^ (1 - 2 * δ) := by
        rw [← Real.rpow_two z, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      rw [hz2_eq] at h1
      have hmul_eq : (N : ℝ) ^ (1 - 2 * δ) * (N : ℝ) ^ (2 * δ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos, show (1 - 2 * δ) + 2 * δ = 1 by ring, Real.rpow_one]
      have hz2_pos : 0 < (N : ℝ) ^ (1 - 2 * δ) := Real.rpow_pos_of_pos hN_pos _
      nlinarith
    have hq₁_le_sqrt : (q₁ : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg q₁) hN_pos.le]
      have hsq : q₁ * q₁ ≤ shiftDenom p 7 := by
        calc q₁ * q₁ ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ hq12
          _ ≤ q₁ * q₂ * r := Nat.le_mul_of_pos_right _ hr1
          _ = shiftDenom p 7 := hm7_eq.symm
      have hsqR : (q₁ : ℝ) ^ 2 ≤ (shiftDenom p 7 : ℝ) := by
        have : (q₁ : ℝ) * (q₁ : ℝ) ≤ (shiftDenom p 7 : ℝ) := by exact_mod_cast hsq
        linarith [sq (q₁ : ℝ)]
      linarith
    simp only [Finset.mem_biUnion, Finset.mem_image]
    refine ⟨r, ?_, q₁, ?_, q₂, ?_, ?_⟩
    · simp only [Rset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hr1, Nat.le_floor hr_le⟩, fun ℓ hℓ =>
        hr_good ℓ (Nat.prime_of_mem_primeFactors hℓ) (Nat.dvd_of_mem_primeFactors hℓ)⟩
    · simp only [Qset, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.ceil_le.mpr hq₁_ge_z, Nat.le_floor hq₁_le_sqrt⟩, hq₁.1⟩
    · simp only [ehInnerM7, Finset.mem_filter, Finset.mem_Icc]
      have hcomm : 4 * r * q₁ * q₂ = p + 7 := by
        calc 4 * r * q₁ * q₂ = 4 * (q₁ * q₂ * r) := by ring
          _ = 4 * shiftDenom p 7 := by rw [← hm7_eq]
          _ = p + 7 := h4_7
      have hp_eq : 4 * r * q₁ * q₂ - 7 = p := by omega
      have hm3_eq : r * q₁ * q₂ - 1 = shiftDenom p 3 := by
        have hpos_rq : 1 ≤ r * q₁ * q₂ := Nat.mul_pos (Nat.mul_pos hr1 hq₁.1.pos) hq₂.1.pos
        have : 4 * (r * q₁ * q₂) = p + 7 := by linarith
        omega
      refine ⟨⟨hq₂.1.pos, ?_⟩, hq₂.1, by rwa [hp_eq], ?_⟩
      · refine (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by norm_num) hr1) hq₁.1.pos)).mpr ?_
        have : q₂ * (4 * r * q₁) = 4 * r * q₁ * q₂ := by ring
        omega
      · intro q hq hqz₀
        rw [hm3_eq]
        exact hno3 q hq (lt_of_lt_of_le hqz₀ hz₀_le_z)
    · have hcomm : 4 * r * q₁ * q₂ = p + 7 := by
        calc 4 * r * q₁ * q₂ = 4 * (q₁ * q₂ * r) := by ring
          _ = 4 * shiftDenom p 7 := by rw [← hm7_eq]
          _ = p + 7 := h4_7
      omega
  calc (ehTwoBadM7 N z).card
      ≤ (Rset.biUnion fun r => Qset.biUnion fun q₁ =>
          (ehInnerM7 N r q₁ z₀).image (fun q₂ => 4 * r * q₁ * q₂ - 7)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Rset, (Qset.biUnion fun q₁ =>
          (ehInnerM7 N r q₁ z₀).image (fun q₂ => 4 * r * q₁ * q₂ - 7)).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Rset, ∑ q₁ ∈ Qset, ((ehInnerM7 N r q₁ z₀).image (fun q₂ => 4 * r * q₁ * q₂ - 7)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Rset, ∑ q₁ ∈ Qset, (ehInnerM7 N r q₁ z₀).card :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le

/-- Derived Step 3 upper bound: combining `SelbergDim52Hyp` with our unconditional Mertens
interval sum (`≤ 5 δ`) and Euler-product sums (`≤ C_r (δ log N)^(1/2)`),
`|ehTwoBadM3| + |ehTwoBadM7| ≤ c₂ * δ^(3/2) * N / (log N)^2`. -/
theorem exists_twoBad_upper_bound (hSel : SelbergDim52Hyp) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ((ehTwoBadM3 N ((N : ℝ) ^ (1 / 2 - δ))).card : ℝ) +
          ((ehTwoBadM7 N ((N : ℝ) ^ (1 / 2 - δ))).card : ℝ) ≤
        c₂ * δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  rcases hSel with ⟨C_Sel, hCSel_pos, hSel_bound⟩
  rcases exists_euler_sum_r3_bound with ⟨C_r3, hCr3_pos, hEr3⟩
  rcases exists_euler_sum_r7_bound with ⟨C_r7, hCr7_pos, hEr7⟩
  let c₂ : ℝ := C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * (C_r3 + C_r7)
  refine ⟨c₂, by positivity, ?_⟩
  intro δ hδ0 hδ1
  rcases hEr3 δ hδ0 hδ1 with ⟨N₁, hN₁⟩
  rcases hEr7 δ hδ0 hδ1 with ⟨N₂, hN₂⟩
  rcases exists_badQ1_sum_bound δ hδ0 hδ1 with ⟨N₃, hN₃⟩
  let N₀ : ℕ := max 16 (max N₁ (max N₂ N₃))
  refine ⟨N₀, ?_⟩
  intro N hN
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_2 : N₂ ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hN_3 : N₃ ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let z : ℝ := (N : ℝ) ^ (1 / 2 - δ)
  let z₀ : ℝ := (N : ℝ) ^ (1 / 10 : ℝ)
  let Qset := (Finset.Icc ⌈z⌉₊ ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime
  have hQ_bound := hN₃ N hN_3
  have hhalf_3 : ((N : ℝ) + 3) / 4 ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hhalf_7 : ((N : ℝ) + 7) / 4 ≤ (1 / 2 : ℝ) * (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  have hrpow_log : (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * δ / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) =
      δ ^ (3 / 2 : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [Real.mul_rpow hδ0.le hlogN_pos.le]
    have hδ32 : δ ^ (1 / 2 : ℝ) * δ = δ ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hδ0, Real.rpow_one]
    have hlog_div : (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) =
        ((Real.log (N : ℝ)) ^ 2)⁻¹ := by
      rw [← Real.rpow_sub hlogN_pos, show (1 / 2 : ℝ) - 5 / 2 = -(2 : ℝ) by norm_num,
        Real.rpow_neg hlogN_pos.le, Real.rpow_two]
    calc δ ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * δ / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)
        = (δ ^ (1 / 2 : ℝ) * δ) * ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) := by ring
      _ = δ ^ (3 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ 2)⁻¹ := by rw [hδ32, hlog_div]
      _ = δ ^ (3 / 2 : ℝ) / (Real.log (N : ℝ)) ^ 2 := (div_eq_mul_inv _ _).symm
  -- Bound ehTwoBadM3
  have hB3 : ((ehTwoBadM3 N z).card : ℝ) ≤
      C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r3 *
        δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    let R3 := (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
      (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 3 = 1)
    have hds : ((ehTwoBadM3 N z).card : ℝ) ≤
        ∑ r ∈ R3, ∑ q₁ ∈ Qset, ((ehInnerM3 N r q₁ z₀).card : ℝ) := by
      exact_mod_cast ehTwoBadM3_card_le_double_sum hN16 hδ0 hδ1
    calc ((ehTwoBadM3 N z).card : ℝ)
        ≤ ∑ r ∈ R3, ∑ q₁ ∈ Qset, ((ehInnerM3 N r q₁ z₀).card : ℝ) := hds
      _ ≤ ∑ r ∈ R3, ∑ q₁ ∈ Qset,
            (C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) *
            (singularSeries r / (r : ℝ)) * ((1 : ℝ) / (q₁ : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun q₁ hq₁ => ?_
          simp only [R3, Finset.mem_filter, Finset.mem_Icc] at hr
          simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq₁
          have hr_le : (r : ℝ) ≤ (N : ℝ) ^ (2 * δ) :=
            le_trans (by exact_mod_cast hr.1.2) (Nat.floor_le (by positivity))
          have hq₁_ge : z ≤ (q₁ : ℝ) := le_trans (Nat.le_ceil z) (by exact_mod_cast hq₁.1.1)
          have hq₁_le : (q₁ : ℝ) ≤ Real.sqrt (N : ℝ) :=
            le_trans (by exact_mod_cast hq₁.1.2) (Nat.floor_le (Real.sqrt_nonneg _))
          have hsel := (hSel_bound N δ hN16 hδ0 hδ1 r q₁ hr.1.1 hr_le hq₁_ge hq₁_le).1
          have hS_le : singularSeries (r * q₁) ≤ singularSeries r * (2 : ℝ) ^ (5 / 2 : ℝ) :=
            le_trans (singularSeries_mul_le (by omega) hq₁.2.ne_zero)
              (mul_le_mul_of_nonneg_left (singularSeries_prime_le hq₁.2) (singularSeries_pos r).le)
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.2.pos
          have hS_nn : 0 ≤ singularSeries r := (singularSeries_pos r).le
          have hSrq_nn : 0 ≤ singularSeries (r * q₁) := (singularSeries_pos (r * q₁)).le
          have hY_le : ((N : ℝ) + 3) / (4 * (r : ℝ) * (q₁ : ℝ)) ≤
              ((1 / 2 : ℝ) * (N : ℝ)) / ((r : ℝ) * (q₁ : ℝ)) := by
            have : ((N : ℝ) + 3) / (4 * (r : ℝ) * (q₁ : ℝ)) =
                (((N : ℝ) + 3) / 4) / ((r : ℝ) * (q₁ : ℝ)) := by ring
            rw [this]
            exact div_le_div_of_nonneg_right hhalf_3 (by positivity)
          calc ((ehInnerM3 N r q₁ z₀).card : ℝ)
              ≤ C_Sel * singularSeries (r * q₁) * (((N : ℝ) + 3) / (4 * (r : ℝ) * (q₁ : ℝ))) /
                  (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) := hsel
            _ ≤ C_Sel * (singularSeries r * (2 : ℝ) ^ (5 / 2 : ℝ)) *
                  (((1 / 2 : ℝ) * (N : ℝ)) / ((r : ℝ) * (q₁ : ℝ))) /
                  (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) := by
                gcongr
            _ = (C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) *
                  (singularSeries r / (r : ℝ)) * ((1 : ℝ) / (q₁ : ℝ)) := by
                field_simp [hr_pos.ne', hq₁_pos.ne']
      _ = (C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) *
            (∑ r ∈ R3, singularSeries r / (r : ℝ)) * (∑ q₁ ∈ Qset, (1 : ℝ) / (q₁ : ℝ)) := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) *
            (C_r3 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) * (5 * δ) := by
          have h1 : ∑ r ∈ R3, singularSeries r / (r : ℝ) ≤ C_r3 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
            hN₁ N hN_1
          have hQ' : ∑ q₁ ∈ Qset, (1 : ℝ) / (q₁ : ℝ) ≤ 5 * δ := hQ_bound
          have hR_nn : 0 ≤ ∑ r ∈ R3, singularSeries r / (r : ℝ) :=
            Finset.sum_nonneg fun r _ => div_nonneg (singularSeries_pos r).le (Nat.cast_nonneg _)
          have hQ_nn : 0 ≤ ∑ q₁ ∈ Qset, (1 : ℝ) / (q₁ : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          have hpref_nn : 0 ≤ C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) /
              (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) := by positivity
          gcongr
      _ = C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r3 *
            δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          calc _ = C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r3 * (N : ℝ) *
                ((δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * δ / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) := by ring
            _ = C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r3 * (N : ℝ) *
                (δ ^ (3 / 2 : ℝ) / (Real.log (N : ℝ)) ^ 2) := by rw [hrpow_log]
            _ = _ := by ring
  -- Bound ehTwoBadM7 identically
  have hB7 : ((ehTwoBadM7 N z).card : ℝ) ≤
      C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r7 *
        δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    let R7 := (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
      (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 7 = 1 ∨ ℓ % 7 = 2 ∨ ℓ % 7 = 4)
    have hds : ((ehTwoBadM7 N z).card : ℝ) ≤
        ∑ r ∈ R7, ∑ q₁ ∈ Qset, ((ehInnerM7 N r q₁ z₀).card : ℝ) := by
      exact_mod_cast ehTwoBadM7_card_le_double_sum hN16 hδ0 hδ1
    calc ((ehTwoBadM7 N z).card : ℝ)
        ≤ ∑ r ∈ R7, ∑ q₁ ∈ Qset, ((ehInnerM7 N r q₁ z₀).card : ℝ) := hds
      _ ≤ ∑ r ∈ R7, ∑ q₁ ∈ Qset,
            (C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) *
            (singularSeries r / (r : ℝ)) * ((1 : ℝ) / (q₁ : ℝ)) := by
          refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun q₁ hq₁ => ?_
          simp only [R7, Finset.mem_filter, Finset.mem_Icc] at hr
          simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq₁
          have hr_le : (r : ℝ) ≤ (N : ℝ) ^ (2 * δ) :=
            le_trans (by exact_mod_cast hr.1.2) (Nat.floor_le (by positivity))
          have hq₁_ge : z ≤ (q₁ : ℝ) := le_trans (Nat.le_ceil z) (by exact_mod_cast hq₁.1.1)
          have hq₁_le : (q₁ : ℝ) ≤ Real.sqrt (N : ℝ) :=
            le_trans (by exact_mod_cast hq₁.1.2) (Nat.floor_le (Real.sqrt_nonneg _))
          have hsel := (hSel_bound N δ hN16 hδ0 hδ1 r q₁ hr.1.1 hr_le hq₁_ge hq₁_le).2
          have hS_le : singularSeries (r * q₁) ≤ singularSeries r * (2 : ℝ) ^ (5 / 2 : ℝ) :=
            le_trans (singularSeries_mul_le (by omega) hq₁.2.ne_zero)
              (mul_le_mul_of_nonneg_left (singularSeries_prime_le hq₁.2) (singularSeries_pos r).le)
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁.2.pos
          have hS_nn : 0 ≤ singularSeries r := (singularSeries_pos r).le
          have hSrq_nn : 0 ≤ singularSeries (r * q₁) := (singularSeries_pos (r * q₁)).le
          have hY_le : ((N : ℝ) + 7) / (4 * (r : ℝ) * (q₁ : ℝ)) ≤
              ((1 / 2 : ℝ) * (N : ℝ)) / ((r : ℝ) * (q₁ : ℝ)) := by
            have : ((N : ℝ) + 7) / (4 * (r : ℝ) * (q₁ : ℝ)) =
                (((N : ℝ) + 7) / 4) / ((r : ℝ) * (q₁ : ℝ)) := by ring
            rw [this]
            exact div_le_div_of_nonneg_right hhalf_7 (by positivity)
          calc ((ehInnerM7 N r q₁ z₀).card : ℝ)
              ≤ C_Sel * singularSeries (r * q₁) * (((N : ℝ) + 7) / (4 * (r : ℝ) * (q₁ : ℝ))) /
                  (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) := hsel
            _ ≤ C_Sel * (singularSeries r * (2 : ℝ) ^ (5 / 2 : ℝ)) *
                  (((1 / 2 : ℝ) * (N : ℝ)) / ((r : ℝ) * (q₁ : ℝ))) /
                  (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) := by gcongr
            _ = (C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) *
                  (singularSeries r / (r : ℝ)) * ((1 : ℝ) / (q₁ : ℝ)) := by
                field_simp [hr_pos.ne', hq₁_pos.ne']
      _ = (C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) *
            (∑ r ∈ R7, singularSeries r / (r : ℝ)) * (∑ q₁ ∈ Qset, (1 : ℝ) / (q₁ : ℝ)) := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) *
            (C_r7 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) * (5 * δ) := by
          have h2 : ∑ r ∈ R7, singularSeries r / (r : ℝ) ≤ C_r7 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) :=
            hN₂ N hN_2
          have hQ' : ∑ q₁ ∈ Qset, (1 : ℝ) / (q₁ : ℝ) ≤ 5 * δ := hQ_bound
          have hR_nn : 0 ≤ ∑ r ∈ R7, singularSeries r / (r : ℝ) :=
            Finset.sum_nonneg fun r _ => div_nonneg (singularSeries_pos r).le (Nat.cast_nonneg _)
          have hQ_nn : 0 ≤ ∑ q₁ ∈ Qset, (1 : ℝ) / (q₁ : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          have hpref_nn : 0 ≤ C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)) /
              (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) := by positivity
          gcongr
      _ = C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r7 *
            δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          calc _ = C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r7 * (N : ℝ) *
                ((δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * δ / (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)) := by ring
            _ = C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r7 * (N : ℝ) *
                (δ ^ (3 / 2 : ℝ) / (Real.log (N : ℝ)) ^ 2) := by rw [hrpow_log]
            _ = _ := by ring
  calc ((ehTwoBadM3 N z).card : ℝ) + ((ehTwoBadM7 N z).card : ℝ)
      ≤ C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r3 *
          δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
        C_Sel * (2 : ℝ) ^ (5 / 2 : ℝ) * (1 / 2 : ℝ) * 5 * C_r7 *
          δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := add_le_add hB3 hB7
    _ = c₂ * δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by simp only [c₂]; ring

/-! ### 4. Step 4: Proposition 4 (`k(p) > 7` Conditional Lower Bound & Two-Sided Order) -/

/-- **Proposition 4 (Conditional Lower Bound at `K = 7` under Elliott–Halberstam)**:
parameterized ONLY by the two irreducible textbook sieve citations (`LinearSieveUnderEHHyp` and
`SelbergDim52Hyp`), with ALL parity, local geometry, Mertens product `V(z)`, sifting parameter
`f(s)`, 0-or-2 decomposition, Mertens interval sum, singular-series Euler products, and
`δ`-optimization proved in pure-kernel Lean 4. -/
theorem proposition_eh_lower_bound_k7
    (hLin : LinearSieveUnderEHHyp) (hSel : SelbergDim52Hyp) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (leastShiftGtCount 7 N : ℝ) := by
  rcases exists_ehSurvivors_lower_bound hLin with ⟨c₁, hc₁_pos, hSurv⟩
  rcases exists_twoBad_upper_bound hSel with ⟨c₂, hc₂_pos, hBad⟩
  let δ : ℝ := min (1 / 20 : ℝ) ((c₁ / (2 * c₂)) ^ 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_sq : δ ≤ (c₁ / (2 * c₂)) ^ 2 := min_le_right _ _
  have hsqrt_δ : δ ^ (1 / 2 : ℝ) ≤ c₁ / (2 * c₂) := by
    have h1 : δ ^ (1 / 2 : ℝ) ≤ ((c₁ / (2 * c₂)) ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hδ0.le hδ_le_sq (by norm_num)
    have h2 : ((c₁ / (2 * c₂)) ^ 2) ^ (1 / 2 : ℝ) = c₁ / (2 * c₂) := by
      rw [← Real.rpow_two (c₁ / (2 * c₂)),
        ← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    linarith
  have hδ32_eq : δ ^ (3 / 2 : ℝ) = δ * δ ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hδ0, Real.rpow_one]
  have hnet_pos : c₁ * δ / 2 ≤ c₁ * δ - c₂ * δ ^ (3 / 2 : ℝ) := by
    rw [hδ32_eq]
    have h1 : c₂ * δ ^ (1 / 2 : ℝ) ≤ c₁ / 2 := by
      have := mul_le_mul_of_nonneg_left hsqrt_δ hc₂_pos.le
      have heq : c₂ * (c₁ / (2 * c₂)) = c₁ / 2 := by field_simp [hc₂_pos.ne']
      linarith
    nlinarith
  rcases hSurv δ hδ0 hδ1 with ⟨N₁, hN₁⟩
  rcases hBad δ hδ0 hδ1 with ⟨N₂, hN₂⟩
  let N₀ : ℕ := max 3 (max N₁ N₂)
  refine ⟨c₁ * δ / 2, by positivity, N₀, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN_1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  let z : ℝ := (N : ℝ) ^ (1 / 2 - δ)
  have hz_gt1 : 1 < z := Real.one_lt_rpow hN_gt1 (by linarith)
  have hNz3 : (N : ℝ) < z ^ 3 := by
    rw [show z ^ 3 = z ^ (3 : ℝ) by rw [← Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul hN_pos.le]
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by linarith)
  have hdecomp : ((ehSurvivors N z).card : ℝ) ≤
      (leastShiftGtCount 7 N : ℝ) + ((ehTwoBadM3 N z).card : ℝ) + ((ehTwoBadM7 N z).card : ℝ) := by
    exact_mod_cast survivors_card_le_k7_add_twoBad hN3 hz_gt1 hNz3
  have hs_lb := hN₁ N hN_1
  have hb_ub := hN₂ N hN_2
  have hrpow_eq : (Real.log (N : ℝ)) ^ (-2 : ℝ) = ((Real.log (N : ℝ)) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hlogN_pos.le, Real.rpow_two]
  rw [hrpow_eq, ← div_eq_mul_inv]
  have hstep : (c₁ * δ - c₂ * δ ^ (3 / 2 : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      (leastShiftGtCount 7 N : ℝ) := by
    have : (c₁ * δ - c₂ * δ ^ (3 / 2 : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
        c₁ * δ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 -
        c₂ * δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    rw [this]
    linarith
  have hstep2 : (c₁ * δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
      (c₁ * δ - c₂ * δ ^ (3 / 2 : ℝ)) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnet_pos hN_pos.le) (sq_nonneg _)
  exact le_trans hstep2 hstep

/-- **Two-Sided Order at `K = 7` under Elliott–Halberstam**: combining our conditional
Proposition 4 with our **unconditional** Corollary 3 gives `#{p ≤ N : k(p) > 7} ≍ N (log N)^(-2)`. -/
theorem eh_two_sided_k7 (hLin : LinearSieveUnderEHHyp) (hSel : SelbergDim52Hyp) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (leastShiftGtCount 7 N : ℝ) ∧
      (leastShiftGtCount 7 N : ℝ) ≤ C₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) := by
  rcases proposition_eh_lower_bound_k7 hLin hSel with ⟨c₀, hc₀, N₁, hlow⟩
  rcases corollary_k_gt_7 with ⟨C₀, hC₀, hup⟩
  refine ⟨c₀, C₀, hc₀, hC₀, max N₁ 3, fun N hN => ?_⟩
  exact ⟨hlow N (le_trans (le_max_left _ _) hN), hup N (le_trans (le_max_right _ _) hN)⟩

end ErdosStrausTypeII
