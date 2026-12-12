/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosStrausTypeII.Specs
public import ErdosStrausTypeII.DefsAndBranches
public import ErdosStrausTypeII.InvolutionLemma
public import ErdosStrausTypeII.LargeSieve
public import ErdosStrausTypeII.MertensAP
public import ErdosStrausTypeII.RankinAndMain
public import ErdosStrausTypeII.ConditionalEHLower

import Mathlib.Tactic

/-!
# Draft 2 Headline Result Bundles for `ErdosStrausTypeII`

Pure-kernel, 100% additive 1-to-1 theorem bundles aligning Lemma 1, Theorem 2,
Corollary 3, Proposition 4, and the Section 2 setup/worked-example facts with the
`ErdosStrausTypeII` library (`147` core theorems and lemmas, including `HalfSystem.ext`,
plus `5` alignment bundles = `152` explicitly listed axiom-audited pure-kernel declarations,
`0 sorry`, `0 native_decide`, standard 3 axioms only).
All six upstream library modules (`DefsAndBranches`, `InvolutionLemma`, `LargeSieve`,
`MertensAP`, `RankinAndMain`, `ConditionalEHLower`) supply the underlying proofs.
-/

@[expose] public section

namespace ErdosStrausTypeII

/-- **Draft 2 Lemma 1 (Involution Lemma):** exact 1-to-1 closed universal bundle covering
fixed-point-free negation on `(ZMod c)ˣ`, half-system cardinality `φ(c) / 2` and count
`2^(φ(c) / 2)`, coprimality `gcd(x_c, c) = 1`, inclusion of all prime factors of `x_c` in
`T_c(p)`, absence of additive inverse pairs `{a, -a}` upon Type II failure, and containment
`T_c(p) ⊆ S_c` in some half system `S_c`. -/
theorem paper_lem1_involution :
    (∀ (c : ℕ) [NeZero c], c % 4 = 3 →
      2 ∣ Nat.totient c ∧
      (∀ a : (ZMod c)ˣ, -a ≠ a) ∧
      (∀ S : HalfSystem c, S.carrier.card = Nat.totient c / 2 ∧
        S.carrierᶜ.card = Nat.totient c / 2) ∧
      Fintype.card (HalfSystem c) = 2 ^ (Nat.totient c / 2)) ∧
    (∀ (p c : ℕ) [NeZero c], p.Prime → p % 4 = 1 → c % 4 = 3 → c < p →
      Nat.Coprime (shiftDenom p c) c ∧
      (∀ q ∈ (shiftDenom p c).primeFactors,
        ∃ u ∈ primeFactorResidues p c, u.val = (q : ZMod c)) ∧
      (¬ TypeIIWorks p c →
        (∀ a ∈ primeFactorResidues p c, -a ∉ primeFactorResidues p c) ∧
        (∃ S : HalfSystem c, primeFactorResidues p c ⊆ S.carrier))) := by
  constructor
  · intro c _ hc4
    have hodd : c % 2 = 1 := by omega
    have hc3 : 3 ≤ c := by omega
    exact ⟨even_totient_of_odd_ge_three hodd hc3,
      neg_ne_self_units_of_odd hodd hc3,
      fun S => ⟨S.card_eq, S.card_compl_eq⟩,
      card_halfSystem hodd hc3⟩
  · intro p c _ hp hp4 hc4 hlt
    have hc_pos : 0 < c := by omega
    have h4 : 4 ∣ p + c := by omega
    have hcop := coprime_shiftDenom_of_lt hp hc_pos hlt h4
    refine ⟨hcop, ?_, fun hfail => ⟨(lemma_involution hp hp4 hc4 hlt hfail).2,
      lemma_involution_halfSystem hp hp4 hc4 hlt hfail⟩⟩
    intro q hq
    refine ⟨ZMod.unitOfCoprime q (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)),
      prime_factor_mem_primeFactorResidues hcop hq, ZMod.coe_unitOfCoprime q _⟩

/-- **Draft 2 Theorem 2 (Fixed-Shift Type II Sieve Upper Bound — 100% unconditional):**
For every finite nonempty set `C` of positive integers `c ≡ 3 (mod 4)`, there exists `K > 0`
such that `E_C(N) ≤ K * N * (log N)^(-(1 + |C|/2))` for all `N ≥ 3`. Proved unconditionally
from scratch via Gallagher's analytic large sieve, Montgomery's arithmetic large sieve,
Mertens' theorems in arithmetic progressions, and Rankin's trick. -/
theorem paper_thm2_main :
    (∀ C : Finset ℕ, C.Nonempty → (∀ c ∈ C, c % 4 = 3) →
      ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 3 ≤ N →
        (typeIIFailCount C N : ℝ) ≤
          K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + (C.card : ℝ) / 2))) :=
  fun _ hne hC => theorem_main_typeII_upper_bound hne hC

/-- **Draft 2 Corollary 3 (Least-Shift Tail Upper Bound — 100% unconditional):**
For every `K ≥ 3`, with `m = |C_K| = ⌊(K + 1) / 4⌋`, `#{p ≤ N prime : k(p) > K} ≤ M * N *
(log N)^(-(1 + m/2))` for all `N ≥ 3`, together with the explicit specializations at `K = 7`
(`-2`), `K = 11` (`-5/2`), `K = 19` (`-7/2`), and `K = 23` (`-4`). -/
theorem paper_cor3_leastShift_tail :
    (∀ K : ℕ, (shiftsUpTo K).card = (K + 1) / 4) ∧
    (∀ K : ℕ, 3 ≤ K →
      ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
        (leastShiftGtCount K N : ℝ) ≤
          M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + (((K + 1) / 4 : ℕ) : ℝ) / 2))) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 7 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ)) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 11 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(5 / 2 : ℝ))) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 19 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(7 / 2 : ℝ))) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 23 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-4 : ℝ)) :=
  ⟨card_shiftsUpTo, fun _ hK => corollary_leastShift_tail_upper_bound hK,
    corollary_k_gt_7, corollary_k_gt_11, corollary_k_gt_19, corollary_k_gt_23⟩

/-- **Draft 2 Proposition 4 (Conditional Lower Bound and Two-Sided Order at `K = 7`):**
Reduced inside pure-kernel Lean 4 solely to the two atomic textbook sieve hypotheses
`LinearSieveUnderEHHyp` (Iwaniec 1980 / Friedlander–Iwaniec linear-sieve lower bound under
Elliott–Halberstam) and `SelbergDim52Hyp` (Selberg's dim-`5/2` upper-bound sieve), proving
both the lower bound `#{p ≤ N : k(p) > 7} ≥ c₀ N (log N)^(-2)` and, combined with
unconditional Corollary 3, the two-sided order `≍ N (log N)^(-2)` for all sufficiently
large `N`. -/
theorem paper_prop4_eh_lower
    (hLin : LinearSieveUnderEHHyp) (hSel : SelbergDim52Hyp) :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (leastShiftGtCount 7 N : ℝ)) ∧
    (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (leastShiftGtCount 7 N : ℝ) ∧
      (leastShiftGtCount 7 N : ℝ) ≤ C₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ)) :=
  ⟨proposition_eh_lower_bound_k7 hLin hSel, eh_two_sided_k7 hLin hSel⟩

/-- **Draft 2 Setup, Remarks 6–7, Table 2 Half-System Counts, Parity Laws, and Worked Examples
(100% unconditional):** bundles the exact two-branch equivalence (for prime `p ≥ 5`,
`0 < c ≤ 2p`, and `4 ∣ p + c`), the joint cutoff characterization `k(p) > 7` (see
`shift3_fail_iff` and `shift7_fail_iff_of_mod24` for the separate shift-3 and shift-7 criteria),
`E_{3,7}(N) = #{p ≤ N prime : k(p) > 7}` for all `N`, concrete half-system
counts (`2, 8, 32, 16, 512, 2048` and `M({3,7,11}) = 512`), worked examples (`p = 3361, 73,
1129`), converse counterexample (`p = 17, c = 7`), and the universal parity laws
(`mod 168` even bad counts and `(p/7) = -1` odd-parity control lemma). -/
theorem paper_setup_and_examples :
    (∀ p c : ℕ, p.Prime → 5 ≤ p → 0 < c → c ≤ 2 * p → 4 ∣ p + c →
      (ShiftWorks p c ↔ TypeIIWorks p c ∨ TypeIWorks p c)) ∧
    (∀ p : ℕ, p.Prime → ((7 : ℕ∞) < leastShift p ↔
      (p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) ∧
      (∀ q, q.Prime → q ∣ shiftDenom p 3 → q % 3 = 1) ∧
      (∀ q, q.Prime → q ∣ shiftDenom p 7 → q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4))) ∧
    (∀ N : ℕ, typeIIFailCount ({3, 7} : Finset ℕ) N = leastShiftGtCount 7 N) ∧
    (2 ^ (Nat.totient 3 / 2) = 2 ∧
     2 ^ (Nat.totient 7 / 2) = 8 ∧
     2 ^ (Nat.totient 11 / 2) = 32 ∧
     2 ^ (Nat.totient 15 / 2) = 16 ∧
     2 ^ (Nat.totient 19 / 2) = 512 ∧
     2 ^ (Nat.totient 23 / 2) = 2048 ∧
     (∏ c ∈ ({3, 7, 11} : Finset ℕ), 2 ^ (Nat.totient c / 2)) = 512) ∧
    (Nat.Prime 3361 ∧ shiftDenom 3361 3 = 841 ∧
     (4 : ℚ) / 3361 = 1 / 841 + 1 / 974690 + 1 / 28266010 ∧
     TypeIIWorks 3361 3 ∧ leastShift 3361 = (3 : ℕ∞)) ∧
    (Nat.Prime 73 ∧ shiftDenom 73 3 = 19 ∧ shiftDenom 73 7 = 20 ∧
     (4 : ℚ) / 73 = 1 / 20 + 1 / 292 + 1 / 730 ∧
     ¬ TypeIIWorks 73 3 ∧ TypeIIWorks 73 7 ∧ leastShift 73 = (7 : ℕ∞)) ∧
    (Nat.Prime 1129 ∧ shiftDenom 1129 3 = 283 ∧ shiftDenom 1129 7 = 284 ∧
     shiftDenom 1129 11 = 285 ∧
     (4 : ℚ) / 1129 = 1 / 285 + 1 / 33870 + 1 / 214510 ∧
     (7 : ℕ∞) < leastShift 1129 ∧ TypeIIWorks 1129 11 ∧ leastShift 1129 = (11 : ℕ∞)) ∧
    (Nat.Prime 17 ∧ shiftDenom 17 7 = 6 ∧
     (4 : ℚ) / 17 = 1 / 6 + 1 / 17 + 1 / 102 ∧ TypeIIWorks 17 7 ∧
     (∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → q₁ ∣ shiftDenom 17 7 → q₂ ∣ shiftDenom 17 7 →
       ¬ 7 ∣ q₁ + q₂)) ∧
    (∀ p : ℕ, p.Prime → (p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) →
      Even (badCountM3 (shiftDenom p 3)) ∧ Even (badCountM7 (shiftDenom p 7))) ∧
    (∀ p : ℕ, p.Prime → p % 24 = 1 → (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) →
      Odd (badCountM7 (shiftDenom p 7))) :=
  ⟨fun _ _ hp hp5 hc hle h4 => shiftWorks_iff_typeII_or_typeI hp hp5 hc hle h4,
   fun _ hp => leastShift_gt_seven_iff hp,
   typeIIFailCount_3_7_eq_leastShiftGtCount_7,
   halfSystem_counts_table2,
   worked_example_3361,
   worked_example_73,
   worked_example_1129,
   converse_counterexample_17_7,
   fun _ hp hp168 => ⟨(even_badCounts_of_mod_168 hp hp168).2.2.2.2.1,
     (even_badCounts_of_mod_168 hp hp168).2.2.2.2.2⟩,
   fun _ hp hp24 hnr => odd_badCountM7_of_nonresidue hp hp24 hnr⟩

end ErdosStrausTypeII
