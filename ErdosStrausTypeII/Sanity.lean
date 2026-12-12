/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

import Mathlib.Tactic

/-!
# Sanity and Definition Calibration Suite for `ErdosStrausTypeII`

Calibrates every non-exempt public definition in `Challenge.lean` affirmatively
and negatively, proves exact hypothesis-satisfiability witnesses for every unconditional
quantified theorem, and proves sorry-free conditional iff receipts for the four
theorems conditional on the open problem `LinearSieveUnderEHHyp` (with
`SelbergDim52Hyp` registered as an external literature hypothesis).
Pure-kernel Lean 4, zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace ErdosStrausTypeIISanity

open ErdosStrausTypeII Finset Real

/-! ## 1. Affirmative and Negative Definition Calibration Tests -/

theorem shiftDenom_pos : shiftDenom 5 3 = 2 := rfl
theorem shiftDenom_neg : shiftDenom 5 3 ≠ 3 := by decide

theorem ShiftWorks_pos : ShiftWorks 5 3 := by
  refine ⟨by decide, by decide, 4, 20, by decide, by decide, ?_⟩
  norm_num [shiftDenom]

theorem ShiftWorks_neg : ¬ ShiftWorks 5 0 := by
  rintro ⟨h0, _, _⟩
  exact Nat.lt_irrefl 0 h0

theorem TypeIIWorks_pos : TypeIIWorks 5 3 :=
  ⟨by decide, by decide, 1, 2, by decide, by decide, by decide, by decide, by decide⟩

theorem TypeIIWorks_neg : ¬ TypeIIWorks 5 0 := by
  rintro ⟨h0, _, _⟩
  exact Nat.lt_irrefl 0 h0

theorem TypeIWorks_pos : TypeIWorks 5 3 :=
  ⟨by decide, by decide, 1, 1, by decide, by decide, by decide, by decide, by decide⟩

theorem TypeIWorks_neg : ¬ TypeIWorks 5 0 := by
  rintro ⟨h0, _, _⟩
  exact Nat.lt_irrefl 0 h0

private theorem one_le_leastShift (p : ℕ) : (1 : ℕ∞) ≤ leastShift p := by
  unfold leastShift
  refine le_iInf fun c => le_iInf fun h => ?_
  exact_mod_cast h.1

theorem leastShift_pos : leastShift 5 ≤ (3 : ℕ∞) := by
  unfold leastShift
  exact iInf_le_of_le 3 (iInf_le_of_le ShiftWorks_pos le_rfl)

theorem leastShift_neg : leastShift 5 ≠ 0 := by
  have h1 := one_le_leastShift 5
  intro h0
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem typeIIFailSet_pos : 5 ∈ typeIIFailSet ∅ 5 := by
  unfold typeIIFailSet
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  intro c hc
  exact absurd hc (Finset.notMem_empty c)

theorem typeIIFailSet_neg : 4 ∉ typeIIFailSet ∅ 5 := by
  unfold typeIIFailSet
  simp only [Finset.mem_filter, Finset.mem_Icc]
  rintro ⟨_, hp, _, _⟩
  exact absurd hp (by decide)

theorem typeIIFailCount_pos : typeIIFailCount ∅ 5 = 1 := by
  unfold typeIIFailCount
  have hset : typeIIFailSet ∅ 5 = {5} := by
    ext p
    unfold typeIIFailSet
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp1, hp5⟩, hp, hmod, _⟩
      interval_cases p <;> first | rfl | exact absurd hp (by decide) | omega
    · rintro rfl
      refine ⟨⟨by decide, by decide⟩, by decide, by decide, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  rw [hset]
  rfl

theorem typeIIFailCount_neg : typeIIFailCount ∅ 5 ≠ 0 := by
  rw [typeIIFailCount_pos]
  decide

theorem leastShiftGtCount_pos : leastShiftGtCount 0 0 = 0 := by
  unfold leastShiftGtCount
  simp

theorem leastShiftGtCount_neg : leastShiftGtCount 0 5 ≠ 0 := by
  unfold leastShiftGtCount
  have h5 : 5 ∈ (Finset.Icc 1 5).filter (fun p => p.Prime ∧ (0 : ℕ∞) < leastShift p) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by decide, by decide⟩, by decide, ?_⟩
    exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) (one_le_leastShift 5)
  exact Finset.card_ne_zero.mpr ⟨5, h5⟩

private def hs3 : HalfSystem 3 where
  carrier := {1}
  mem_iff_neg_notMem := by
    intro a
    fin_cases a <;> decide

theorem instFintypeHalfSystem_pos : 0 < Fintype.card (HalfSystem 3) :=
  Fintype.card_pos_iff.mpr ⟨hs3⟩

theorem instFintypeHalfSystem_neg : Fintype.card (HalfSystem 3) ≠ 0 :=
  ne_of_gt instFintypeHalfSystem_pos

theorem primeFactorResidues_pos : primeFactorResidues 1 3 = ∅ := by
  unfold primeFactorResidues
  ext u
  simp [shiftDenom]

theorem primeFactorResidues_neg : primeFactorResidues 5 3 ≠ ∅ := by
  intro hemp
  have h2 : Nat.Coprime 2 3 := by decide
  have hu : ZMod.unitOfCoprime 2 h2 ∈ primeFactorResidues 5 3 := by
    unfold primeFactorResidues
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨2, ?_, rfl⟩
    rw [show shiftDenom 5 3 = 2 from rfl, Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, dvd_refl 2, by decide⟩
  rw [hemp] at hu
  exact Finset.notMem_empty _ hu

theorem eChar_pos : eChar 0 = 1 := by
  simp [eChar]

theorem eChar_neg : eChar (1 / 2) ≠ 1 := by
  unfold eChar
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑((1 : ℝ) / 2) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]
  norm_num

theorem expPoly_pos : expPoly (fun _ => 1) 1 0 = 1 := by
  simp [expPoly, eChar]

theorem expPoly_neg : expPoly (fun _ => 1) 1 0 ≠ 0 := by
  rw [expPoly_pos]
  exact one_ne_zero

theorem largeSieveDenom_pos : largeSieveDenom 1 (fun _ => 0) = 1 := by
  unfold largeSieveDenom
  have h : (Finset.Icc 1 1).filter Squarefree = {1} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩; omega
    · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one⟩
  rw [h]
  simp

theorem largeSieveDenom_neg : largeSieveDenom 1 (fun _ => 0) ≠ 0 := by
  rw [largeSieveDenom_pos]
  exact one_ne_zero

theorem shiftsUpTo_pos : shiftsUpTo 7 = {3, 7} := by decide
theorem shiftsUpTo_neg : shiftsUpTo 7 ≠ ∅ := by decide

theorem IsBadForM3_pos : IsBadForM3 2 := ⟨Nat.prime_two, by decide⟩
theorem IsBadForM3_neg : ¬ IsBadForM3 3 := by rintro ⟨_, h⟩; exact absurd h (by decide)

theorem IsBadForM7_pos : IsBadForM7 3 := ⟨by decide, Or.inl rfl⟩
theorem IsBadForM7_neg : ¬ IsBadForM7 2 := by
  rintro ⟨_, h | h | h⟩ <;> exact absurd h (by decide)

theorem badCountM3_pos : badCountM3 2 = 1 := by
  unfold badCountM3
  rw [Nat.Prime.primeFactors Nat.prime_two,
      show ({2} : Finset ℕ).filter (fun q => q % 3 = 2) = {2} by decide,
      Finset.sum_singleton, Nat.Prime.factorization_self Nat.prime_two]

theorem badCountM3_neg : badCountM3 1 ≠ 1 := by
  unfold badCountM3
  rw [Nat.primeFactors_one]
  decide

theorem badCountM7_pos : badCountM7 3 = 1 := by
  unfold badCountM7
  have hp3 : Nat.Prime 3 := by decide
  rw [hp3.primeFactors,
      show ({3} : Finset ℕ).filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) = {3} by decide,
      Finset.sum_singleton, hp3.factorization_self]

theorem badCountM7_neg : badCountM7 1 ≠ 1 := by
  unfold badCountM7
  rw [Nat.primeFactors_one]
  decide

theorem ehRemovedCount_pos : ehRemovedCount 5 = 2 := by decide
theorem ehRemovedCount_neg : ehRemovedCount 2 ≠ 2 := by decide

theorem ehSieveDensity_pos : ehSieveDensity 5 = 1 / 2 := by
  unfold ehSieveDensity
  rw [ehRemovedCount_pos]
  norm_num

theorem ehSieveDensity_neg : ehSieveDensity 5 ≠ 0 := by
  rw [ehSieveDensity_pos]
  norm_num

theorem ehSieveProduct_pos : ehSieveProduct 1 = 1 := by
  unfold ehSieveProduct
  have h : (Finset.Icc 1 ⌊(1 : ℝ)⌋₊).filter Nat.Prime = ∅ := by
    rw [show ⌊(1 : ℝ)⌋₊ = 1 from by norm_num]
    decide
  rw [h]
  simp

theorem ehSieveProduct_neg : ehSieveProduct 5 ≠ 1 := by
  unfold ehSieveProduct
  have h : (Finset.Icc 1 ⌊(5 : ℝ)⌋₊).filter Nat.Prime = {2, 3, 5} := by
    rw [show ⌊(5 : ℝ)⌋₊ = 5 from by norm_num]
    decide
  rw [h]
  simp only [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)), Finset.prod_singleton]
  have h2 : ehSieveDensity 2 = 0 := by unfold ehSieveDensity; norm_num [ehRemovedCount]
  have h3 : ehSieveDensity 3 = 0 := by unfold ehSieveDensity; norm_num [ehRemovedCount]
  rw [h2, h3, ehSieveDensity_pos]
  norm_num

theorem linearSieveF_pos : linearSieveF 2 = 0 := by
  unfold linearSieveF
  norm_num

theorem linearSieveF_neg : linearSieveF 3 ≠ 0 := by
  unfold linearSieveF
  have hlog : (0 : ℝ) < Real.log ((3 : ℝ) - 1) := by
    norm_num
    exact Real.log_pos (by norm_num)
  have hexp : (0 : ℝ) < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  positivity

private theorem mem_ehSurvivors_193 : 193 ∈ ehSurvivors 193 2 := by
  unfold ehSurvivors
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by decide, by decide⟩, by norm_num, by norm_num, ?_, ?_⟩
  · intro q hq hlt
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1.two_le
    linarith
  · intro q hq hlt
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1.two_le
    linarith

theorem HalfSystemTuple_pos : Nonempty (HalfSystemTuple ∅) :=
  ⟨fun c => (Finset.notMem_empty _ c.2).elim⟩

theorem HalfSystemTuple_neg : ¬ IsEmpty (HalfSystemTuple ∅) :=
  fun h => h.elim (fun c => (Finset.notMem_empty _ c.2).elim)

theorem ehSurvivors_pos : 193 ∈ ehSurvivors 193 2 := mem_ehSurvivors_193

theorem ehSurvivors_neg : ¬ (0 ∈ ehSurvivors 0 2) := by
  unfold ehSurvivors
  simp

private theorem badCountM3_85 : badCountM3 85 = 2 := by
  unfold badCountM3
  have hp5 : Nat.Prime 5 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have h85 : (85 : ℕ) = 5 * 17 := by norm_num
  have hpf : (85 : ℕ).primeFactors = {5, 17} := by
    rw [h85, Nat.primeFactors_mul (by decide) (by decide), hp5.primeFactors, hp17.primeFactors]
    rfl
  rw [hpf]
  have hfilt : ({5, 17} : Finset ℕ).filter (fun q => q % 3 = 2) = {5, 17} := by decide
  rw [hfilt, Finset.sum_pair (by decide : (5 : ℕ) ≠ 17)]
  have hf5 : (85 : ℕ).factorization 5 = 1 := by
    rw [h85, Nat.factorization_mul (by decide) (by decide)]
    simp [hp5.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 17)]
  have hf17 : (85 : ℕ).factorization 17 = 1 := by
    rw [h85, Nat.factorization_mul (by decide) (by decide)]
    simp [hp17.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 17 ∣ 5)]
  rw [hf5, hf17]

theorem ehTwoBadM3_pos : 337 ∈ ehTwoBadM3 337 2 := by
  unfold ehTwoBadM3
  simp only [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · unfold ehSurvivors
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by decide, by decide⟩, by norm_num, by norm_num, ?_, ?_⟩
    · intro q hq hlt
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1.two_le
      linarith
    · intro q hq hlt
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1.two_le
      linarith
  · rw [show shiftDenom 337 3 = 85 from rfl, badCountM3_85]

theorem ehTwoBadM3_neg : ¬ (0 ∈ ehTwoBadM3 0 2) := by
  unfold ehTwoBadM3 ehSurvivors
  simp

private theorem badCountM7_50 : badCountM7 50 = 2 := by
  unfold badCountM7
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp5 : Nat.Prime 5 := by decide
  have h50 : (50 : ℕ) = 2 * 5 ^ 2 := by norm_num
  have hpf : (50 : ℕ).primeFactors = {2, 5} := by
    rw [h50, Nat.primeFactors_mul (by decide) (by decide), hp2.primeFactors,
      Nat.primeFactors_pow 5 (by decide), hp5.primeFactors]
    rfl
  rw [hpf]
  have hfilt : ({2, 5} : Finset ℕ).filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) = {5} := by decide
  rw [hfilt, Finset.sum_singleton]
  rw [h50, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add, hp5.factorization_pow]
  simp

theorem ehTwoBadM7_pos : 193 ∈ ehTwoBadM7 193 2 := by
  unfold ehTwoBadM7
  simp only [Finset.mem_filter]
  refine ⟨mem_ehSurvivors_193, ?_⟩
  rw [show shiftDenom 193 7 = 50 from rfl, badCountM7_50]

theorem ehTwoBadM7_neg : ¬ (0 ∈ ehTwoBadM7 0 2) := by
  unfold ehTwoBadM7 ehSurvivors
  simp

theorem singularSeries_pos : singularSeries 1 = 1 := by
  simp [singularSeries]

theorem singularSeries_neg : singularSeries 2 ≠ 1 := by
  unfold singularSeries
  rw [Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton]
  have h : (1 - (1 : ℝ) / (2 : ℝ)) ^ (-(5 / 2 : ℝ)) > 1 := by
    rw [show (1 - (1 : ℝ) / 2) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      Real.rpow_neg (by norm_num), inv_inv]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  exact ne_of_gt h

theorem ehInnerM3_pos : 2 ∈ ehInnerM3 20 1 1 2 := by
  unfold ehInnerM3
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  intro q hq hlt
  have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1.two_le
  linarith

theorem ehInnerM3_neg : ¬ (0 ∈ ehInnerM3 0 1 1 2) := by
  unfold ehInnerM3
  simp

theorem ehInnerM7_pos : 3 ∈ ehInnerM7 20 1 1 2 := by
  unfold ehInnerM7
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  intro q hq hlt
  have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1.two_le
  linarith

theorem ehInnerM7_neg : ¬ (1 ∈ ehInnerM7 0 1 1 2) := by
  unfold ehInnerM7
  simp only [Finset.mem_filter]
  rintro ⟨_, hq, _⟩
  exact Nat.not_prime_one hq

/-! ## 2. Conditional Receipts for Open-Problem Claims -/

theorem paper_prop4_eh_lower_cond :
    (∃ (_ : LinearSieveUnderEHHyp) (_ : SelbergDim52Hyp), True) ↔ ¬ NoLinearSieveAndSelberg :=
  ⟨fun ⟨h1, h2, _⟩ hf => hf ⟨h1, h2⟩,
   fun hnn => let ⟨h1, h2⟩ := Classical.not_not.mp hnn; ⟨h1, h2, trivial⟩⟩

theorem exists_ehSurvivors_lower_bound_cond :
    (∃ (_ : LinearSieveUnderEHHyp), True) ↔ ¬ NoLinearSieveUnderEH :=
  ⟨fun ⟨h, _⟩ hf => hf h, fun hnn => ⟨Classical.not_not.mp hnn, trivial⟩⟩

theorem proposition_eh_lower_bound_k7_cond :
    (∃ (_ : LinearSieveUnderEHHyp) (_ : SelbergDim52Hyp), True) ↔ ¬ NoLinearSieveAndSelberg :=
  ⟨fun ⟨h1, h2, _⟩ hf => hf ⟨h1, h2⟩,
   fun hnn => let ⟨h1, h2⟩ := Classical.not_not.mp hnn; ⟨h1, h2, trivial⟩⟩

theorem eh_two_sided_k7_cond :
    (∃ (_ : LinearSieveUnderEHHyp) (_ : SelbergDim52Hyp), True) ↔ ¬ NoLinearSieveAndSelberg :=
  ⟨fun ⟨h1, h2, _⟩ hf => hf ⟨h1, h2⟩,
   fun hnn => let ⟨h1, h2⟩ := Classical.not_not.mp hnn; ⟨h1, h2, trivial⟩⟩

/-! ## 3. Hypothesis-Satisfiability Witnesses for All Unconditional Quantified Theorems -/

private theorem not_typeIIWorks_73_3 : ¬ TypeIIWorks 73 3 := by
  rintro ⟨_, _, d1, d2, hd1, hd2, _, hdvd, h3⟩
  rw [show shiftDenom 73 3 = 19 from rfl] at hdvd
  have hle : d1 * d2 ≤ 19 := Nat.le_of_dvd (by decide) hdvd
  have h1 : d1 ≤ 19 := le_trans (Nat.le_mul_of_pos_right d1 hd2) hle
  have h2 : d2 ≤ 19 := le_trans (Nat.le_mul_of_pos_left d2 hd1) hle
  interval_cases d1 <;> interval_cases d2 <;> revert hdvd h3 <;> decide

theorem paper_thm2_main_nonvacuous :
    ∃ (C : Finset ℕ) (_ : C.Nonempty) (_ : ∀ c ∈ C, c % 4 = 3), True :=
  ⟨{3}, ⟨3, Finset.mem_singleton_self 3⟩, fun c hc => by simp at hc; subst hc; rfl, trivial⟩

theorem shift_bounds_of_decomposition_nonvacuous :
    ∃ (p : ℕ) (x : ℕ) (y : ℕ) (z : ℕ)
      (_ : 0 < p) (_ : 0 < x) (_ : x ≤ y) (_ : y ≤ z)
      (_ : (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)), True :=
  ⟨5, 2, 4, 20, by decide, by decide, by decide, by decide, by norm_num, trivial⟩

theorem leastShift_of_mod_four_eq_three_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p % 4 = 3), True :=
  ⟨3, by decide, rfl, trivial⟩

theorem two_unit_fraction_iff_coprime_nonvacuous :
    ∃ (a : ℕ) (b : ℕ) (_ : 0 < a) (_ : 0 < b), True :=
  ⟨1, 1, by decide, by decide, trivial⟩

theorem coprime_shiftDenom_of_lt_nonvacuous :
    ∃ (p : ℕ) (c : ℕ) (_ : p.Prime) (_ : 0 < c) (_ : c < p) (_ : 4 ∣ p + c), True :=
  ⟨5, 3, by decide, by decide, by decide, by decide, trivial⟩

theorem coprime_shift_prod_of_le_two_mul_nonvacuous :
    ∃ (p : ℕ) (c : ℕ) (_ : p.Prime) (_ : 5 ≤ p) (_ : 0 < c) (_ : c ≤ 2 * p) (_ : 4 ∣ p + c), True :=
  ⟨5, 3, by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem shiftWorks_iff_typeII_or_typeI_nonvacuous :
    ∃ (p : ℕ) (c : ℕ) (_ : p.Prime) (_ : 5 ≤ p) (_ : 0 < c) (_ : c ≤ 2 * p) (_ : 4 ∣ p + c), True :=
  ⟨5, 3, by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem typeIIWorks_gives_solution_nonvacuous :
    ∃ (p : ℕ) (c : ℕ) (_ : 0 < p) (_ : TypeIIWorks p c), True :=
  ⟨5, 3, by decide, TypeIIWorks_pos, trivial⟩

theorem typeIIWorks_iff_signed_prime_powers_nonvacuous :
    ∃ (p : ℕ) (c : ℕ) (_ : NeZero c) (_ : 0 < c) (_ : 4 ∣ p + c) (_ : 0 < p)
      (_ : Nat.Coprime (shiftDenom p c) c), True :=
  ⟨5, 3, ⟨by decide⟩, by decide, by decide, by decide, by decide, trivial⟩

theorem shift3_fail_iff_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p % 4 = 1), True :=
  ⟨5, by decide, rfl, trivial⟩

theorem shift7_fail_iff_of_mod24_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p % 24 = 1), True :=
  ⟨73, by decide, rfl, trivial⟩

theorem leastShift_gt_seven_iff_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime), True :=
  ⟨2, Nat.prime_two, trivial⟩

theorem typeIIFailCount_3_7_eq_leastShiftGtCount_7_nonvacuous :
    ∃ (_N : ℕ), True :=
  ⟨0, trivial⟩

theorem neg_ne_self_units_of_odd_nonvacuous :
    ∃ (c : ℕ) (_ : NeZero c) (_ : c % 2 = 1) (_ : 3 ≤ c) (_a : (ZMod c)ˣ), True :=
  ⟨3, ⟨by decide⟩, rfl, le_rfl, 1, trivial⟩

theorem even_totient_of_odd_ge_three_nonvacuous :
    ∃ (c : ℕ) (_ : NeZero c) (_ : c % 2 = 1) (_ : 3 ≤ c), True :=
  ⟨3, ⟨by decide⟩, rfl, le_rfl, trivial⟩

theorem card_halfSystem_nonvacuous :
    ∃ (c : ℕ) (_ : NeZero c) (_ : c % 2 = 1) (_ : 3 ≤ c), True :=
  ⟨3, ⟨by decide⟩, rfl, le_rfl, trivial⟩

theorem lemma_involution_nonvacuous :
    ∃ (p : ℕ) (c : ℕ) (_ : NeZero c) (_ : p.Prime) (_ : p % 4 = 1)
      (_ : c % 4 = 3) (_ : c < p) (_ : ¬ TypeIIWorks p c), True :=
  ⟨73, 3, ⟨by decide⟩, by decide, rfl, rfl, by decide, not_typeIIWorks_73_3, trivial⟩

theorem exists_halfSystem_superset_nonvacuous :
    ∃ (c : ℕ) (_ : NeZero c) (_ : c % 2 = 1) (_ : 3 ≤ c)
      (T : Finset (ZMod c)ˣ) (_ : ∀ a ∈ T, -a ∉ T), True :=
  ⟨3, ⟨by decide⟩, rfl, le_rfl, ∅, fun _ h => absurd h (Finset.notMem_empty _), trivial⟩

theorem lemma_involution_halfSystem_nonvacuous :
    ∃ (p : ℕ) (c : ℕ) (_ : NeZero c) (_ : p.Prime) (_ : p % 4 = 1)
      (_ : c % 4 = 3) (_ : c < p) (_ : ¬ TypeIIWorks p c), True :=
  ⟨73, 3, ⟨by decide⟩, by decide, rfl, rfl, by decide, not_typeIIWorks_73_3, trivial⟩

theorem card_halfSystemTuple_nonvacuous :
    ∃ (C : Finset ℕ) (_ : ∀ c ∈ C, c % 4 = 3), True :=
  ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), trivial⟩

theorem analytic_large_sieve_gallagher_nonvacuous :
    ∃ (_a : ℕ → ℂ) (N : ℕ) (Q : ℕ) (_ : 1 ≤ N) (_ : 1 ≤ Q), True :=
  ⟨fun _ => 0, 1, 1, le_rfl, le_rfl, trivial⟩

theorem montgomery_arithmetic_large_sieve_nonvacuous :
    ∃ (N : ℕ) (Q : ℕ) (_ : 1 ≤ N) (_ : 1 ≤ Q)
      (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
      (Ω : (ℓ : ℕ) → Finset (ZMod ℓ))
      (_ : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → ∀ n ∈ A, (n : ZMod ℓ) ∉ Ω ℓ)
      (_ : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → (Ω ℓ).card < ℓ), True :=
  ⟨1, 1, le_rfl, le_rfl, ∅, Finset.empty_subset _, fun _ => ∅,
    fun _ _ _ _ hn => absurd hn (Finset.notMem_empty _),
    fun ℓ hℓ _ => by simpa using hℓ.pos, trivial⟩

theorem mertens_first_ap_nonvacuous :
    ∃ (q : ℕ) (_ : NeZero q) (a : ZMod q) (_ : IsUnit a), True :=
  ⟨1, ⟨by decide⟩, 1, isUnit_one, trivial⟩

theorem mertens_second_ap_nonvacuous :
    ∃ (q : ℕ) (_ : NeZero q) (a : ZMod q) (_ : IsUnit a), True :=
  ⟨1, ⟨by decide⟩, 1, isUnit_one, trivial⟩

theorem theorem_main_typeII_upper_bound_nonvacuous :
    ∃ (C : Finset ℕ) (_ : C.Nonempty) (_ : ∀ c ∈ C, c % 4 = 3), True :=
  ⟨{3}, ⟨3, Finset.mem_singleton_self 3⟩, fun c hc => by simp at hc; subst hc; rfl, trivial⟩

theorem card_shiftsUpTo_nonvacuous :
    ∃ (_K : ℕ), True :=
  ⟨3, trivial⟩

theorem leastShiftGtCount_le_typeIIFailCount_nonvacuous :
    ∃ (K : ℕ) (_ : 3 ≤ K) (_N : ℕ), True :=
  ⟨3, le_rfl, 0, trivial⟩

theorem corollary_leastShift_tail_upper_bound_nonvacuous :
    ∃ (K : ℕ) (_ : 3 ≤ K), True :=
  ⟨3, le_rfl, trivial⟩

theorem even_badCountM3_iff_nonvacuous :
    ∃ (n : ℕ) (_ : 0 < n) (_ : ¬ 3 ∣ n), True :=
  ⟨1, by decide, by decide, trivial⟩

theorem even_badCountM7_iff_nonvacuous :
    ∃ (n : ℕ) (_ : 0 < n) (_ : ¬ 7 ∣ n), True :=
  ⟨1, by decide, by decide, trivial⟩

theorem even_badCounts_of_mod_168_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121), True :=
  ⟨193, by norm_num, Or.inr (Or.inl rfl), trivial⟩

theorem odd_badCountM7_of_nonresidue_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p % 24 = 1) (_ : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6), True :=
  ⟨73, by norm_num, rfl, Or.inl rfl, trivial⟩

theorem leastShift_gt_seven_iff_badCount_zero_nonvacuous :
    ∃ (p : ℕ) (_ : p.Prime) (_ : p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121), True :=
  ⟨193, by norm_num, Or.inr (Or.inl rfl), trivial⟩

theorem eh_local_sieve_geometry_nonvacuous :
    ∃ (ℓ : ℕ) (_ : ℓ.Prime), True :=
  ⟨2, Nat.prime_two, trivial⟩

theorem linearSieve_param_lower_nonvacuous :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 10), True :=
  ⟨1 / 20, by norm_num, by norm_num, trivial⟩

theorem survivors_card_le_k7_add_twoBad_nonvacuous :
    ∃ (N : ℕ) (_ : 3 ≤ N) (z : ℝ) (_ : 1 < z) (_ : (N : ℝ) < z ^ 3), True :=
  ⟨3, le_rfl, 2, by norm_num, by norm_num, trivial⟩

theorem exists_badQ1_sum_bound_nonvacuous :
    ∃ (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 10), True :=
  ⟨1 / 20, by norm_num, by norm_num, trivial⟩

theorem ehTwoBadM3_card_le_double_sum_nonvacuous :
    ∃ (N : ℕ) (_ : 16 ≤ N) (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 10), True :=
  ⟨16, le_rfl, 1 / 20, by norm_num, by norm_num, trivial⟩

theorem ehTwoBadM7_card_le_double_sum_nonvacuous :
    ∃ (N : ℕ) (_ : 16 ≤ N) (δ : ℝ) (_ : 0 < δ) (_ : δ < 1 / 10), True :=
  ⟨16, le_rfl, 1 / 20, by norm_num, by norm_num, trivial⟩

end ErdosStrausTypeIISanity
