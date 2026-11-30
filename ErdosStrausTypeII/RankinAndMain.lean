/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosStrausTypeII.InvolutionLemma
public import ErdosStrausTypeII.LargeSieve
public import ErdosStrausTypeII.MertensAP
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.PSeries

import Mathlib.Tactic

/-!
# Rankin's Trick, Theorem 2 (Fixed-Shift Type II Sieve Upper Bound), and Corollary 3

Pure-kernel Lean 4 proofs (ZERO external hypotheses!) of:
1. Uniform weighted Mertens sums for `ω_S(ℓ)`:
   - `∑_{c* < ℓ ≤ z} ω_S(ℓ) (log ℓ) / ℓ = κ log z + O_C(1)`
   - `∑_{c* < ℓ ≤ z} ω_S(ℓ) / ℓ = κ log log z + O_C(1)`
   where `κ = 1 + |C|/2`, derived from our unconditional `MertensAP`.
2. Tail bounds `0 ≤ h(ℓ) - ω_S(ℓ)/ℓ ≪_C ℓ^{-2}` and `∑_{c* < ℓ ≤ z} h(ℓ) log ℓ ≤ κ log z + B`.
3. **Rankin's trick** (`rankin_L_lower_bound`):
   `L_S(Q) ≥ (1 - e^{-1}) ∏_{c* < ℓ ≤ z} (1 + h_S(ℓ)) ≫_C (log Q)^κ`,
   using `e^t ≤ 1 + e t` on `[0, 1]` and `log(1 + u) ≥ u - u^2 / 2` for `u ≥ 0`.
4. **Theorem 2 (`theorem_main_typeII_upper_bound`)**: for any finite nonempty `C` of positive
   integers `c ≡ 3 (mod 4)`, there exists `K > 0` such that for all `N ≥ 3`,
   `E_C(N) ≤ K * N * (log N)^(-(1 + |C|/2))`.
5. **Corollary 3 (`corollary_leastShift_tail_upper_bound`)**: for every `K ≥ 3`,
   `#{p ≤ N prime : k(p) > K} ≤ M * N * (log N)^(-(1 + ⌊(K+1)/4⌋/2))`,
   plus explicit specializations at `K = 7` (`-2`), `K = 11` (`-5/2`), `K = 19` (`-7/2`),
   and `K = 23` (`-4`).
-/

@[expose] public section

namespace ErdosStrausTypeII

open Finset Real

/-! ### 1. Elementary Real Inequalities Used in Step 4 -/

/-- Convexity inequality: for `t ∈ [0, 1]`, `exp t ≤ 1 + exp 1 * t`. -/
theorem exp_le_one_add_exp_one_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + Real.exp 1 * t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  linarith

/-- Elementary log lower bound: for all `u ≥ 0`, `u - u^2 / 2 ≤ log (1 + u)`. -/
theorem sub_half_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x ^ 2 / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      have h := (Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_id x).const_add 1)
      convert h using 1
      · ext t; rfl
      · ring
    have hpoly : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
      have h1 := hasDerivAt_id x
      have h2 := ((hasDerivAt_id x).pow 2).div_const 2
      convert h1.sub h2 using 1
      · ext t; rfl
      · dsimp only [id]; ring
    have hsub := hlog.sub hpoly
    convert hsub using 1
    field_simp [h1x.ne']
    ring
  have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hg_deriv x hx0).deriv]
      positivity
  have h0 : g 0 ≤ g u := hg_mono le_rfl hu hu
  simp only [g, add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at h0
  linarith

/-- Polynomial-vs-log bound: for any `κ > 0`, there exists `C > 0` such that
`(log x)^κ ≤ C * √x` for all `x ≥ 1`. -/
theorem exists_log_rpow_le_const_mul_sqrt {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ κ ≤ C * Real.sqrt x := by
  let ε : ℝ := 1 / (2 * κ)
  have hε : 0 < ε := by positivity
  refine ⟨(1 / ε) ^ κ, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0 hε
  have h2 : (Real.log x) ^ κ ≤ (x ^ ε / ε) ^ κ :=
    Real.rpow_le_rpow hlog_nn h1 hκ.le
  have h3 : (x ^ ε / ε) ^ κ = (1 / ε) ^ κ * Real.sqrt x := by
    rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (inv_nonneg.mpr hε.le) (Real.rpow_nonneg hx0 _),
      ← one_div, ← Real.rpow_mul hx0, Real.sqrt_eq_rpow]
    congr 2
    simp only [ε]
    field_simp [hκ.ne']
  linarith

/-! ### 2. Weighted Mertens Sums and `O_C(ℓ^{-2})` Tails for `ω_S` and `h_S` -/

/-- Prime sum over `c* < ℓ ≤ z` of `ω_S(ℓ) * (log ℓ) / ℓ = κ log z + O_C(1)` uniformly over `S`. -/
theorem exists_bound_sum_omegaS_log_div {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, c % 4 = 3) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ (S : HalfSystemTuple C) (z : ℝ), 2 ≤ z →
      |(∑ ℓ ∈ (Finset.Ioc (maxShift C) ⌊z⌋₊).filter Nat.Prime,
          (omegaS C hC S ℓ : ℝ) * Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
        (1 + (C.card : ℝ) / 2) * Real.log z| ≤ B₁ := by
  classical
  -- Unweighted Mertens first theorem
  rcases mertens_first_primes with ⟨C₀, hC₀0, hM₀⟩
  -- Mertens first theorem in AP for every c ∈ C and every unit u : (ZMod c)ˣ
  have hM_ap : ∀ (c : ℕ) (hc : c ∈ C),
      ∃ Bc : ℝ, 0 ≤ Bc ∧ ∀ (u : (ZMod c)ˣ) (z : ℝ), 2 ≤ z →
        |(∑ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod c) = u.val),
            Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
          Real.log z / (c.totient : ℝ)| ≤ Bc := by
    intro c hc
    have hc4 := hC c hc
    haveI : NeZero c := ⟨by omega⟩
    have hex : ∀ u : (ZMod c)ˣ, ∃ Bu : ℝ, 0 ≤ Bu ∧ ∀ z : ℝ, 2 ≤ z →
        |(∑ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod c) = u.val),
            Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
          Real.log z / (c.totient : ℝ)| ≤ Bu := fun u => mertens_first_ap u.isUnit
    choose Bu hBu0 hBu using hex
    refine ⟨∑ u : (ZMod c)ˣ, Bu u, Finset.sum_nonneg (fun u _ => hBu0 u), fun u z hz => ?_⟩
    exact le_trans (hBu u z hz) (Finset.single_le_sum (fun v _ => hBu0 v) (Finset.mem_univ u))
  choose Bc hBc0 hBc using fun (c : C) => hM_ap c.1 c.2
  -- Finite tail for primes ≤ maxShift C
  let T_small : ℝ := ∑ ℓ ∈ (Finset.Icc 1 (maxShift C)).filter Nat.Prime, Real.log (ℓ : ℝ) / (ℓ : ℝ)
  have hT_nn : 0 ≤ T_small := Finset.sum_nonneg fun ℓ hℓ => by
    have hp : ℓ.Prime := (Finset.mem_filter.mp hℓ).2
    have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.one_lt.le
    exact div_nonneg (Real.log_nonneg h1) (by positivity)
  let B₁ : ℝ := C₀ + T_small + ∑ c : C, ((c.1.totient : ℝ) * (Bc c + T_small))
  refine ⟨B₁, by
    refine add_nonneg (add_nonneg hC₀0 hT_nn) (Finset.sum_nonneg fun c _ => ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hBc0 c) hT_nn), ?_⟩
  intro S z hz2
  let Pz := (Finset.Ioc (maxShift C) ⌊z⌋₊).filter Nat.Prime
  -- Expand ω_S(ℓ) = 1 + ∑_{c : C} ∑_{u ∈ (S c).carrier.image (- ·)} 1_{(ℓ : ZMod c) = u.val}
  have hexpand : ∀ ℓ ∈ Pz,
      (omegaS C hC S ℓ : ℝ) =
        1 + ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a), if (ℓ : ZMod c.1) = u.val then (1 : ℝ) else 0 := by
    intro ℓ hℓ
    simp only [Pz, Finset.mem_filter, Finset.mem_Ioc] at hℓ
    rw [omegaS_eq_of_gt_maxShift C hC S hℓ.1.1]
    push_cast
    congr 1
    unfold excludedShifts
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ⟨c, hc⟩ _ => ?_
    have hc4 := hC c hc
    haveI : NeZero c := ⟨by omega⟩
    rw [← (S ⟨c, hc⟩).compl_eq_image_neg]
    have hcop : Nat.Coprime ℓ c := coprime_prime_shift_of_gt_maxShift hC hℓ.2 hℓ.1.1 hc
    let u₀ : (ZMod c)ˣ := ZMod.unitOfCoprime ℓ hcop
    have hu₀_val : u₀.val = (ℓ : ZMod c) := ZMod.coe_unitOfCoprime ℓ hcop
    by_cases hmem : u₀ ∈ (S ⟨c, hc⟩).carrier
    · rw [if_neg (by
        rintro ⟨hcop', hnot⟩
        have heq : ZMod.unitOfCoprime ℓ hcop' = u₀ := by ext; simp [u₀]
        exact hnot (heq ▸ hmem)), Nat.cast_zero]
      symm
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [if_neg]
      intro hval
      have hueq : u = u₀ := by ext; exact hval.symm.trans hu₀_val.symm
      rw [Finset.mem_compl] at hu
      exact hu (hueq ▸ hmem)
    · rw [if_pos ⟨hcop, hmem⟩, Nat.cast_one]
      symm
      rw [Finset.sum_eq_single u₀]
      · simp [hu₀_val]
      · intro u _ hune
        rw [if_neg]
        intro hval
        apply hune
        ext; exact hval.symm.trans hu₀_val.symm
      · intro hnot; exact absurd (Finset.mem_compl.mpr hmem) hnot
  have hsum_split : ∑ ℓ ∈ Pz, (omegaS C hC S ℓ : ℝ) * Real.log (ℓ : ℝ) / (ℓ : ℝ) =
      (∑ ℓ ∈ Pz, Real.log (ℓ : ℝ) / (ℓ : ℝ)) +
      ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a),
        ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), Real.log (ℓ : ℝ) / (ℓ : ℝ) := by
    calc ∑ ℓ ∈ Pz, (omegaS C hC S ℓ : ℝ) * Real.log (ℓ : ℝ) / (ℓ : ℝ)
        = ∑ ℓ ∈ Pz, (Real.log (ℓ : ℝ) / (ℓ : ℝ) +
            ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a),
              if (ℓ : ZMod c.1) = u.val then Real.log (ℓ : ℝ) / (ℓ : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          rw [hexpand ℓ hℓ, add_mul, one_mul, add_div, Finset.sum_mul, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      _ = (∑ ℓ ∈ Pz, Real.log (ℓ : ℝ) / (ℓ : ℝ)) +
          ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a),
            ∑ ℓ ∈ Pz, if (ℓ : ZMod c.1) = u.val then Real.log (ℓ : ℝ) / (ℓ : ℝ) else 0 := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter]
  -- Bound the main prime sum
  have hmain_diff : |(∑ ℓ ∈ Pz, Real.log (ℓ : ℝ) / (ℓ : ℝ)) - Real.log z| ≤ C₀ + T_small := by
    have hfull : (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime =
        Pz ∪ ((Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime) := by
      ext ℓ; simp only [Pz, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union, le_min_iff]
      by_cases hp : ℓ.Prime <;> simp only [hp, and_true, and_false, or_self] <;> omega
    have hdisj : Disjoint Pz ((Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      simp only [Pz, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, le_min_iff] at h1 h2
      omega
    have hfull_sum : ∑ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, Real.log (ℓ : ℝ) / (ℓ : ℝ) =
        (∑ ℓ ∈ Pz, Real.log (ℓ : ℝ) / (ℓ : ℝ)) +
        ∑ ℓ ∈ (Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime, Real.log (ℓ : ℝ) / (ℓ : ℝ) := by
      rw [hfull, Finset.sum_union hdisj]
    have hsmall_le : ∑ ℓ ∈ (Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime, Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤
        T_small := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ℓ hℓ _ => by
        have hp := (Finset.mem_filter.mp hℓ).2
        have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.one_lt.le
        exact div_nonneg (Real.log_nonneg h1) (by positivity))
      intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ ⊢
      exact ⟨⟨hℓ.1.1, le_trans hℓ.1.2 (min_le_left _ _)⟩, hℓ.2⟩
    have hsmall_nn : 0 ≤ ∑ ℓ ∈ (Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime, Real.log (ℓ : ℝ) / (ℓ : ℝ) :=
      Finset.sum_nonneg fun ℓ hℓ => by
        have hp := (Finset.mem_filter.mp hℓ).2
        have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.one_lt.le
        exact div_nonneg (Real.log_nonneg h1) (by positivity)
    have hM := hM₀ z hz2
    rw [hfull_sum, abs_le] at hM
    rw [abs_le]
    constructor <;> linarith
  -- Bound each shift c's sum
  have hshift_diff : ∀ c : C,
      |(∑ u ∈ (S c).carrier.image (fun a => -a),
          ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
        (1 / 2 : ℝ) * Real.log z| ≤ (c.1.totient : ℝ) * (Bc c + T_small) := by
    intro c
    have hc4 := hC c.1 c.2
    haveI : NeZero c.1 := ⟨by omega⟩
    rw [← (S c).compl_eq_image_neg]
    have hhalf_card : ((S c).carrierᶜ.card : ℝ) / (c.1.totient : ℝ) = 1 / 2 := by
      have hcard := (S c).card_compl_eq
      have heven := even_totient_of_odd_ge_three (c := c.1) (by omega) (by omega)
      have h2 : 2 * (S c).carrierᶜ.card = c.1.totient := by
        rw [hcard]; exact Nat.mul_div_cancel' heven
      have h2R : (2 : ℝ) * ((S c).carrierᶜ.card : ℝ) = (c.1.totient : ℝ) := by exact_mod_cast h2
      have hφ_pos : (0 : ℝ) < (c.1.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      field_simp [hφ_pos.ne']
      linarith
    have hmain_c : (1 / 2 : ℝ) * Real.log z =
        ∑ _u ∈ (S c).carrierᶜ, (Real.log z / (c.1.totient : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (1 / 2 : ℝ) * Real.log z
          = (((S c).carrierᶜ.card : ℝ) / (c.1.totient : ℝ)) * Real.log z := by rw [hhalf_card]
        _ = ((S c).carrierᶜ.card : ℝ) * (Real.log z / (c.1.totient : ℝ)) := by ring
    rw [hmain_c, ← Finset.sum_sub_distrib]
    calc |∑ u ∈ (S c).carrierᶜ,
          ((∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
            Real.log z / (c.1.totient : ℝ))|
        ≤ ∑ u ∈ (S c).carrierᶜ,
            |(∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
              Real.log z / (c.1.totient : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ (S c).carrierᶜ, (Bc c + T_small) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hMu := hBc c u z hz2
          let Full_u := (Finset.Icc 1 ⌊z⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod c.1) = u.val)
          let Small_u := (Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter
            (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod c.1) = u.val)
          have hpart : Full_u = Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val) ∪ Small_u := by
            ext ℓ
            simp only [Full_u, Small_u, Pz, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
              Finset.mem_union, le_min_iff]
            by_cases hp : ℓ.Prime <;> by_cases hmod : (ℓ : ZMod c.1) = u.val <;>
              simp only [hp, hmod, and_true, and_false, true_and, false_and, or_self] <;> omega
          have hdisj : Disjoint (Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val)) Small_u := by
            rw [Finset.disjoint_left]
            intro ℓ h1 h2
            simp only [Small_u, Pz, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, le_min_iff] at h1 h2
            omega
          have hsum_u : ∑ ℓ ∈ Full_u, Real.log (ℓ : ℝ) / (ℓ : ℝ) =
              (∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), Real.log (ℓ : ℝ) / (ℓ : ℝ)) +
              ∑ ℓ ∈ Small_u, Real.log (ℓ : ℝ) / (ℓ : ℝ) := by
            rw [hpart, Finset.sum_union hdisj]
          have hsmall_le : ∑ ℓ ∈ Small_u, Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤ T_small := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ℓ hℓ _ => by
              have hp := (Finset.mem_filter.mp hℓ).2
              have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.one_lt.le
              exact div_nonneg (Real.log_nonneg h1) (by positivity))
            intro ℓ hℓ
            simp only [Small_u, Finset.mem_filter, Finset.mem_Icc] at hℓ ⊢
            exact ⟨⟨hℓ.1.1, le_trans hℓ.1.2 (min_le_left _ _)⟩, hℓ.2.1⟩
          have hsmall_nn : 0 ≤ ∑ ℓ ∈ Small_u, Real.log (ℓ : ℝ) / (ℓ : ℝ) :=
            Finset.sum_nonneg fun ℓ hℓ => by
              have hp := (Finset.mem_filter.mp hℓ).2.1
              have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hp.one_lt.le
              exact div_nonneg (Real.log_nonneg h1) (by positivity)
          rw [hsum_u, abs_le] at hMu
          rw [abs_le]
          constructor <;> linarith
      _ = ((S c).carrierᶜ.card : ℝ) * (Bc c + T_small) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (c.1.totient : ℝ) * (Bc c + T_small) := by
          refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (hBc0 c) hT_nn)
          rw [(S c).card_compl_eq]
          exact_mod_cast Nat.div_le_self c.1.totient 2
  -- Combine main term and shift sums
  have htarget : (1 + (C.card : ℝ) / 2) * Real.log z =
      Real.log z + ∑ _c : C, (1 / 2 : ℝ) * Real.log z := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  rw [hsum_split, htarget]
  have hrearr : ((∑ ℓ ∈ Pz, Real.log (ℓ : ℝ) / (ℓ : ℝ)) +
        ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a),
          ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
      (Real.log z + ∑ _c : C, (1 / 2 : ℝ) * Real.log z) =
      ((∑ ℓ ∈ Pz, Real.log (ℓ : ℝ) / (ℓ : ℝ)) - Real.log z) +
      ∑ c : C, ((∑ u ∈ (S c).carrier.image (fun a => -a),
          ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
        (1 / 2 : ℝ) * Real.log z) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hrearr]
  calc |((∑ ℓ ∈ Pz, Real.log (ℓ : ℝ) / (ℓ : ℝ)) - Real.log z) +
        ∑ c : C, ((∑ u ∈ (S c).carrier.image (fun a => -a),
            ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
          (1 / 2 : ℝ) * Real.log z)|
      ≤ |(∑ ℓ ∈ Pz, Real.log (ℓ : ℝ) / (ℓ : ℝ)) - Real.log z| +
        |∑ c : C, ((∑ u ∈ (S c).carrier.image (fun a => -a),
            ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), Real.log (ℓ : ℝ) / (ℓ : ℝ)) -
          (1 / 2 : ℝ) * Real.log z)| := abs_add_le _ _
    _ ≤ (C₀ + T_small) + ∑ c : C, ((c.1.totient : ℝ) * (Bc c + T_small)) := by
        refine add_le_add hmain_diff ?_
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => hshift_diff c)

/-- Prime sum over `c* < ℓ ≤ z` of `ω_S(ℓ) / ℓ = κ log log z + O_C(1)` uniformly over `S`. -/
theorem exists_bound_sum_omegaS_div {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, c % 4 = 3) :
    ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ (S : HalfSystemTuple C) (z : ℝ), 2 ≤ z →
      |(∑ ℓ ∈ (Finset.Ioc (maxShift C) ⌊z⌋₊).filter Nat.Prime,
          (omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)) -
        (1 + (C.card : ℝ) / 2) * Real.log (Real.log z)| ≤ B₂ := by
  classical
  rcases mertens_second_primes with ⟨C₀, hC₀0, hM₀⟩
  have hM_ap : ∀ (c : ℕ) (hc : c ∈ C),
      ∃ Bc : ℝ, 0 ≤ Bc ∧ ∀ (u : (ZMod c)ˣ) (z : ℝ), 2 ≤ z →
        |(∑ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod c) = u.val),
            (1 : ℝ) / (ℓ : ℝ)) -
          Real.log (Real.log z) / (c.totient : ℝ)| ≤ Bc := by
    intro c hc
    have hc4 := hC c hc
    haveI : NeZero c := ⟨by omega⟩
    have hex : ∀ u : (ZMod c)ˣ, ∃ Bu : ℝ, 0 ≤ Bu ∧ ∀ z : ℝ, 2 ≤ z →
        |(∑ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod c) = u.val),
            (1 : ℝ) / (ℓ : ℝ)) -
          Real.log (Real.log z) / (c.totient : ℝ)| ≤ Bu := fun u => mertens_second_ap u.isUnit
    choose Bu hBu0 hBu using hex
    refine ⟨∑ u : (ZMod c)ˣ, Bu u, Finset.sum_nonneg (fun u _ => hBu0 u), fun u z hz => ?_⟩
    exact le_trans (hBu u z hz) (Finset.single_le_sum (fun v _ => hBu0 v) (Finset.mem_univ u))
  choose Bc hBc0 hBc using fun (c : C) => hM_ap c.1 c.2
  let T_small : ℝ := ∑ ℓ ∈ (Finset.Icc 1 (maxShift C)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)
  have hT_nn : 0 ≤ T_small := Finset.sum_nonneg fun ℓ _ => by positivity
  let B₂ : ℝ := C₀ + T_small + ∑ c : C, ((c.1.totient : ℝ) * (Bc c + T_small))
  refine ⟨B₂, by
    refine add_nonneg (add_nonneg hC₀0 hT_nn) (Finset.sum_nonneg fun c _ => ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hBc0 c) hT_nn), ?_⟩
  intro S z hz2
  let Pz := (Finset.Ioc (maxShift C) ⌊z⌋₊).filter Nat.Prime
  have hexpand : ∀ ℓ ∈ Pz,
      (omegaS C hC S ℓ : ℝ) =
        1 + ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a), if (ℓ : ZMod c.1) = u.val then (1 : ℝ) else 0 := by
    intro ℓ hℓ
    simp only [Pz, Finset.mem_filter, Finset.mem_Ioc] at hℓ
    rw [omegaS_eq_of_gt_maxShift C hC S hℓ.1.1]
    push_cast
    congr 1
    unfold excludedShifts
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ⟨c, hc⟩ _ => ?_
    have hc4 := hC c hc
    haveI : NeZero c := ⟨by omega⟩
    rw [← (S ⟨c, hc⟩).compl_eq_image_neg]
    have hcop : Nat.Coprime ℓ c := coprime_prime_shift_of_gt_maxShift hC hℓ.2 hℓ.1.1 hc
    let u₀ : (ZMod c)ˣ := ZMod.unitOfCoprime ℓ hcop
    have hu₀_val : u₀.val = (ℓ : ZMod c) := ZMod.coe_unitOfCoprime ℓ hcop
    by_cases hmem : u₀ ∈ (S ⟨c, hc⟩).carrier
    · rw [if_neg (by
        rintro ⟨hcop', hnot⟩
        have heq : ZMod.unitOfCoprime ℓ hcop' = u₀ := by ext; simp [u₀]
        exact hnot (heq ▸ hmem)), Nat.cast_zero]
      symm
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [if_neg]
      intro hval
      have hueq : u = u₀ := by ext; exact hval.symm.trans hu₀_val.symm
      rw [Finset.mem_compl] at hu
      exact hu (hueq ▸ hmem)
    · rw [if_pos ⟨hcop, hmem⟩, Nat.cast_one]
      symm
      rw [Finset.sum_eq_single u₀]
      · simp [hu₀_val]
      · intro u _ hune
        rw [if_neg]
        intro hval
        apply hune
        ext; exact hval.symm.trans hu₀_val.symm
      · intro hnot; exact absurd (Finset.mem_compl.mpr hmem) hnot
  have hsum_split : ∑ ℓ ∈ Pz, (omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) =
      (∑ ℓ ∈ Pz, (1 : ℝ) / (ℓ : ℝ)) +
      ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a),
        ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), (1 : ℝ) / (ℓ : ℝ) := by
    calc ∑ ℓ ∈ Pz, (omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)
        = ∑ ℓ ∈ Pz, ((1 : ℝ) / (ℓ : ℝ) +
            ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a),
              if (ℓ : ZMod c.1) = u.val then (1 : ℝ) / (ℓ : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          rw [hexpand ℓ hℓ, add_div, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      _ = (∑ ℓ ∈ Pz, (1 : ℝ) / (ℓ : ℝ)) +
          ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a),
            ∑ ℓ ∈ Pz, if (ℓ : ZMod c.1) = u.val then (1 : ℝ) / (ℓ : ℝ) else 0 := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter]
  have hmain_diff : |(∑ ℓ ∈ Pz, (1 : ℝ) / (ℓ : ℝ)) - Real.log (Real.log z)| ≤ C₀ + T_small := by
    have hfull : (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime =
        Pz ∪ ((Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime) := by
      ext ℓ; simp only [Pz, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union, le_min_iff]
      by_cases hp : ℓ.Prime <;> simp only [hp, and_true, and_false, or_self] <;> omega
    have hdisj : Disjoint Pz ((Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2
      simp only [Pz, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, le_min_iff] at h1 h2; omega
    have hfull_sum : ∑ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ) =
        (∑ ℓ ∈ Pz, (1 : ℝ) / (ℓ : ℝ)) +
        ∑ ℓ ∈ (Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ) := by
      rw [hfull, Finset.sum_union hdisj]
    have hsmall_le : ∑ ℓ ∈ (Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ) ≤
        T_small := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro ℓ hℓ; simp only [Finset.mem_filter, Finset.mem_Icc] at hℓ ⊢
      exact ⟨⟨hℓ.1.1, le_trans hℓ.1.2 (min_le_left _ _)⟩, hℓ.2⟩
    have hsmall_nn : 0 ≤ ∑ ℓ ∈ (Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hM := hM₀ z hz2
    rw [hfull_sum, abs_le] at hM
    rw [abs_le]; constructor <;> linarith
  have hshift_diff : ∀ c : C,
      |(∑ u ∈ (S c).carrier.image (fun a => -a),
          ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), (1 : ℝ) / (ℓ : ℝ)) -
        (1 / 2 : ℝ) * Real.log (Real.log z)| ≤ (c.1.totient : ℝ) * (Bc c + T_small) := by
    intro c
    have hc4 := hC c.1 c.2
    haveI : NeZero c.1 := ⟨by omega⟩
    rw [← (S c).compl_eq_image_neg]
    have hhalf_card : ((S c).carrierᶜ.card : ℝ) / (c.1.totient : ℝ) = 1 / 2 := by
      have hcard := (S c).card_compl_eq
      have heven := even_totient_of_odd_ge_three (c := c.1) (by omega) (by omega)
      have h2 : 2 * (S c).carrierᶜ.card = c.1.totient := by rw [hcard]; exact Nat.mul_div_cancel' heven
      have h2R : (2 : ℝ) * ((S c).carrierᶜ.card : ℝ) = (c.1.totient : ℝ) := by exact_mod_cast h2
      have hφ_pos : (0 : ℝ) < (c.1.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      field_simp [hφ_pos.ne']; linarith
    have hmain_c : (1 / 2 : ℝ) * Real.log (Real.log z) =
        ∑ _u ∈ (S c).carrierᶜ, (Real.log (Real.log z) / (c.1.totient : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (1 / 2 : ℝ) * Real.log (Real.log z)
          = (((S c).carrierᶜ.card : ℝ) / (c.1.totient : ℝ)) * Real.log (Real.log z) := by rw [hhalf_card]
        _ = ((S c).carrierᶜ.card : ℝ) * (Real.log (Real.log z) / (c.1.totient : ℝ)) := by ring
    rw [hmain_c, ← Finset.sum_sub_distrib]
    calc |∑ u ∈ (S c).carrierᶜ,
          ((∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), (1 : ℝ) / (ℓ : ℝ)) -
            Real.log (Real.log z) / (c.1.totient : ℝ))|
        ≤ ∑ u ∈ (S c).carrierᶜ,
            |(∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), (1 : ℝ) / (ℓ : ℝ)) -
              Real.log (Real.log z) / (c.1.totient : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ (S c).carrierᶜ, (Bc c + T_small) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hMu := hBc c u z hz2
          let Full_u := (Finset.Icc 1 ⌊z⌋₊).filter (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod c.1) = u.val)
          let Small_u := (Finset.Icc 1 (min (maxShift C) ⌊z⌋₊)).filter
            (fun (ℓ : ℕ) => ℓ.Prime ∧ (ℓ : ZMod c.1) = u.val)
          have hpart : Full_u = Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val) ∪ Small_u := by
            ext ℓ; simp only [Full_u, Small_u, Pz, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
              Finset.mem_union, le_min_iff]
            by_cases hp : ℓ.Prime <;> by_cases hmod : (ℓ : ZMod c.1) = u.val <;>
              simp only [hp, hmod, and_true, and_false, true_and, false_and, or_self] <;> omega
          have hdisj : Disjoint (Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val)) Small_u := by
            rw [Finset.disjoint_left]; intro ℓ h1 h2
            simp only [Small_u, Pz, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, le_min_iff] at h1 h2; omega
          have hsum_u : ∑ ℓ ∈ Full_u, (1 : ℝ) / (ℓ : ℝ) =
              (∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), (1 : ℝ) / (ℓ : ℝ)) +
              ∑ ℓ ∈ Small_u, (1 : ℝ) / (ℓ : ℝ) := by rw [hpart, Finset.sum_union hdisj]
          have hsmall_le : ∑ ℓ ∈ Small_u, (1 : ℝ) / (ℓ : ℝ) ≤ T_small := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro ℓ hℓ; simp only [Small_u, Finset.mem_filter, Finset.mem_Icc] at hℓ ⊢
            exact ⟨⟨hℓ.1.1, le_trans hℓ.1.2 (min_le_left _ _)⟩, hℓ.2.1⟩
          have hsmall_nn : 0 ≤ ∑ ℓ ∈ Small_u, (1 : ℝ) / (ℓ : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          rw [hsum_u, abs_le] at hMu
          rw [abs_le]; constructor <;> linarith
      _ = ((S c).carrierᶜ.card : ℝ) * (Bc c + T_small) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (c.1.totient : ℝ) * (Bc c + T_small) := by
          refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (hBc0 c) hT_nn)
          rw [(S c).card_compl_eq]
          exact_mod_cast Nat.div_le_self c.1.totient 2
  have htarget : (1 + (C.card : ℝ) / 2) * Real.log (Real.log z) =
      Real.log (Real.log z) + ∑ _c : C, (1 / 2 : ℝ) * Real.log (Real.log z) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  rw [hsum_split, htarget]
  have hrearr : ((∑ ℓ ∈ Pz, (1 : ℝ) / (ℓ : ℝ)) +
        ∑ c : C, ∑ u ∈ (S c).carrier.image (fun a => -a),
          ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), (1 : ℝ) / (ℓ : ℝ)) -
      (Real.log (Real.log z) + ∑ _c : C, (1 / 2 : ℝ) * Real.log (Real.log z)) =
      ((∑ ℓ ∈ Pz, (1 : ℝ) / (ℓ : ℝ)) - Real.log (Real.log z)) +
      ∑ c : C, ((∑ u ∈ (S c).carrier.image (fun a => -a),
          ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), (1 : ℝ) / (ℓ : ℝ)) -
        (1 / 2 : ℝ) * Real.log (Real.log z)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrearr]
  calc |((∑ ℓ ∈ Pz, (1 : ℝ) / (ℓ : ℝ)) - Real.log (Real.log z)) +
        ∑ c : C, ((∑ u ∈ (S c).carrier.image (fun a => -a),
            ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), (1 : ℝ) / (ℓ : ℝ)) -
          (1 / 2 : ℝ) * Real.log (Real.log z))|
      ≤ |(∑ ℓ ∈ Pz, (1 : ℝ) / (ℓ : ℝ)) - Real.log (Real.log z)| +
        |∑ c : C, ((∑ u ∈ (S c).carrier.image (fun a => -a),
            ∑ ℓ ∈ Pz.filter (fun (ℓ : ℕ) => (ℓ : ZMod c.1) = u.val), (1 : ℝ) / (ℓ : ℝ)) -
          (1 / 2 : ℝ) * Real.log (Real.log z))| := abs_add_le _ _
    _ ≤ (C₀ + T_small) + ∑ c : C, ((c.1.totient : ℝ) * (Bc c + T_small)) := by
        refine add_le_add hmain_diff ?_
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => hshift_diff c)

/-- Uniform upper bound on `∑_{c* < ℓ ≤ z} h_S(ℓ) * log ℓ ≤ κ log z + B` with `B ≥ 1`. -/
theorem exists_bound_sum_hS_log {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, c % 4 = 3) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (S : HalfSystemTuple C) (z : ℝ), 2 ≤ z →
      ∑ ℓ ∈ (Finset.Ioc (maxShift C) ⌊z⌋₊).filter Nat.Prime,
        ((omegaS C hC S ℓ : ℝ) / ((ℓ : ℝ) - (omegaS C hC S ℓ : ℝ))) * Real.log (ℓ : ℝ) ≤
      (1 + (C.card : ℝ) / 2) * Real.log z + B := by
  rcases exists_bound_sum_omegaS_log_div hne hC with ⟨B₁, hB₁0, hM⟩
  have hsum32 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let K_tail : ℝ := ((1 + (C.card : ℝ)) ^ 2 * ((C.card : ℝ) + 3)) *
      (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)
  have hK_nn : 0 ≤ K_tail := by
    have hts : 0 ≤ ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := tsum_nonneg (fun n => by positivity)
    positivity
  refine ⟨B₁ + K_tail + 1, by linarith, ?_⟩
  intro S z hz2
  let Pz := (Finset.Ioc (maxShift C) ⌊z⌋₊).filter Nat.Prime
  have hdiff_le : ∀ ℓ ∈ Pz,
      ((omegaS C hC S ℓ : ℝ) / ((ℓ : ℝ) - (omegaS C hC S ℓ : ℝ))) * Real.log (ℓ : ℝ) -
      (omegaS C hC S ℓ : ℝ) * Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤
      ((1 + (C.card : ℝ)) ^ 2 * ((C.card : ℝ) + 3)) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro ℓ hℓ
    simp only [Pz, Finset.mem_filter, Finset.mem_Ioc] at hℓ
    have hω_le : omegaS C hC S ℓ ≤ 1 + C.card := omegaS_le_one_add_card C hC S ℓ
    have hcstar : C.card + 2 ≤ maxShift C := card_add_two_le_maxShift hne hC
    have hℓ_ge : C.card + 3 ≤ ℓ := by omega
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hω_lt : (omegaS C hC S ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : omegaS C hC S ℓ < ℓ)
    have hden_pos : 0 < (ℓ : ℝ) - (omegaS C hC S ℓ : ℝ) := by linarith
    have hden_lb : (2 / ((C.card : ℝ) + 3)) * (ℓ : ℝ) ≤ (ℓ : ℝ) - (omegaS C hC S ℓ : ℝ) := by
      have h1 : (omegaS C hC S ℓ : ℝ) ≤ 1 + (C.card : ℝ) := by exact_mod_cast hω_le
      have h2 : (C.card : ℝ) + 3 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
      have hc3_pos : (0 : ℝ) < (C.card : ℝ) + 3 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hc3_pos]
      nlinarith
    have hsub_eq : ((omegaS C hC S ℓ : ℝ) / ((ℓ : ℝ) - (omegaS C hC S ℓ : ℝ))) * Real.log (ℓ : ℝ) -
        (omegaS C hC S ℓ : ℝ) * Real.log (ℓ : ℝ) / (ℓ : ℝ) =
        ((omegaS C hC S ℓ : ℝ) ^ 2 * Real.log (ℓ : ℝ)) /
          ((ℓ : ℝ) * ((ℓ : ℝ) - (omegaS C hC S ℓ : ℝ))) := by
      field_simp [hden_pos.ne', hℓ_pos.ne']
      ring
    rw [hsub_eq]
    have hlog_le : Real.log (ℓ : ℝ) ≤ 2 * (ℓ : ℝ) ^ (1 / 2 : ℝ) := by
      have := Real.log_le_rpow_div hℓ_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hω_sq : (omegaS C hC S ℓ : ℝ) ^ 2 ≤ (1 + (C.card : ℝ)) ^ 2 := by
      have h1 : (omegaS C hC S ℓ : ℝ) ≤ 1 + (C.card : ℝ) := by exact_mod_cast hω_le
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    have hnum_le : (omegaS C hC S ℓ : ℝ) ^ 2 * Real.log (ℓ : ℝ) ≤
        (1 + (C.card : ℝ)) ^ 2 * (2 * (ℓ : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hω_sq hlog_le (Real.log_nonneg (by exact_mod_cast hℓ.2.one_lt.le)) (by positivity)
    have hden_prod : (2 / ((C.card : ℝ) + 3)) * (ℓ : ℝ) ^ 2 ≤
        (ℓ : ℝ) * ((ℓ : ℝ) - (omegaS C hC S ℓ : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hden_lb hℓ_pos.le
      linarith
    have hden_prod_pos : 0 < (2 / ((C.card : ℝ) + 3)) * (ℓ : ℝ) ^ 2 := by positivity
    calc ((omegaS C hC S ℓ : ℝ) ^ 2 * Real.log (ℓ : ℝ)) /
          ((ℓ : ℝ) * ((ℓ : ℝ) - (omegaS C hC S ℓ : ℝ)))
        ≤ ((1 + (C.card : ℝ)) ^ 2 * (2 * (ℓ : ℝ) ^ (1 / 2 : ℝ))) /
          ((2 / ((C.card : ℝ) + 3)) * (ℓ : ℝ) ^ 2) := by
          exact div_le_div₀ (by positivity) hnum_le hden_prod_pos hden_prod
      _ = ((1 + (C.card : ℝ)) ^ 2 * ((C.card : ℝ) + 3)) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          have hc3 : (C.card : ℝ) + 3 ≠ 0 := by positivity
          have hrpow : (ℓ : ℝ) ^ (1 / 2 : ℝ) / (ℓ : ℝ) ^ 2 = ((ℓ : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← Real.rpow_two (ℓ : ℝ),
              ← Real.rpow_sub hℓ_pos, show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num,
              Real.rpow_neg hℓ_pos.le]
          calc ((1 + (C.card : ℝ)) ^ 2 * (2 * (ℓ : ℝ) ^ (1 / 2 : ℝ))) /
                ((2 / ((C.card : ℝ) + 3)) * (ℓ : ℝ) ^ 2)
              = ((1 + (C.card : ℝ)) ^ 2 * ((C.card : ℝ) + 3)) * ((ℓ : ℝ) ^ (1 / 2 : ℝ) / (ℓ : ℝ) ^ 2) := by
                field_simp [hc3, hℓ_pos.ne']
            _ = _ := by rw [hrpow]
  have hsum_diff : ∑ ℓ ∈ Pz,
        (((omegaS C hC S ℓ : ℝ) / ((ℓ : ℝ) - (omegaS C hC S ℓ : ℝ))) * Real.log (ℓ : ℝ) -
          (omegaS C hC S ℓ : ℝ) * Real.log (ℓ : ℝ) / (ℓ : ℝ)) ≤ K_tail := by
    calc _ ≤ ∑ ℓ ∈ Pz, ((1 + (C.card : ℝ)) ^ 2 * ((C.card : ℝ) + 3)) * ((ℓ : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          Finset.sum_le_sum hdiff_le
      _ = ((1 + (C.card : ℝ)) ^ 2 * ((C.card : ℝ) + 3)) * ∑ ℓ ∈ Pz, ((ℓ : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ K_tail := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsum32.sum_le_tsum Pz (fun _ _ => by positivity)
  rw [Finset.sum_sub_distrib] at hsum_diff
  have hM' := (abs_le.mp (hM S z hz2)).2
  linarith

/-! ### 3. Rankin's Trick Lower Bound on `L_S(Q)` -/

/-- **Rankin's Trick Core Inequality**: for any finite set `T` of primes, nonnegative weights `h`,
and real `Q ≥ 1`, `σ > 0`,
`L(Q) ≥ ∏_{ℓ ∈ T} (1 + h ℓ) - Q^(-σ) * ∏_{ℓ ∈ T} (1 + h ℓ * ℓ^σ)`. -/
theorem rankin_trick_core {Q : ℕ} (hQ : 1 ≤ Q) (T : Finset ℕ)
    (hT : ∀ ℓ ∈ T, ℓ.Prime) (ω : ℕ → ℕ)
    (hsmall : ∀ ℓ ∈ T, ω ℓ < ℓ)
    (hnonneg_all : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → ω ℓ < ℓ)
    {σ : ℝ} (hσ : 0 < σ) :
    let h : ℕ → ℝ := fun ℓ => (ω ℓ : ℝ) / ((ℓ : ℝ) - (ω ℓ : ℝ))
    (∏ ℓ ∈ T, (1 + h ℓ)) - (Q : ℝ) ^ (-σ) * (∏ ℓ ∈ T, (1 + h ℓ * (ℓ : ℝ) ^ σ)) ≤
      largeSieveDenom Q ω := by
  intro h
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_nn : ∀ ℓ ∈ T, 0 ≤ h ℓ := fun ℓ hℓ => by
    have hlt : (ω ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast hsmall ℓ hℓ
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  -- Product over distinct primes in U ⊆ T is squarefree and has primeFactors = U
  have hprod_pf : ∀ U ∈ T.powerset, (∏ ℓ ∈ U, ℓ).primeFactors = U ∧ Squarefree (∏ ℓ ∈ U, ℓ) ∧
      1 ≤ ∏ ℓ ∈ U, ℓ := by
    intro U hU
    have hU_sub : U ⊆ T := Finset.mem_powerset.mp hU
    induction U using Finset.induction_on with
    | empty => simp [Nat.primeFactors_one, squarefree_one]
    | @insert p s hp ih =>
      have hpT : p ∈ T := hU_sub (Finset.mem_insert_self p s)
      have hs_sub : s ⊆ T := fun q hq => hU_sub (Finset.mem_insert_of_mem hq)
      have ⟨hpf_s, hsq_s, hpos_s⟩ := ih (Finset.mem_powerset.mpr hs_sub) hs_sub
      have hp_prime : p.Prime := hT p hpT
      have hprod_s_ne : ∏ ℓ ∈ s, ℓ ≠ 0 := by omega
      have hcop : Nat.Coprime p (∏ ℓ ∈ s, ℓ) := by
        refine hp_prime.coprime_iff_not_dvd.mpr fun hdvd => ?_
        have hmem : p ∈ (∏ ℓ ∈ s, ℓ).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hprod_s_ne⟩
        rw [hpf_s] at hmem
        exact hp hmem
      rw [Finset.prod_insert hp]
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.primeFactors_mul hp_prime.ne_zero hprod_s_ne, hp_prime.primeFactors, hpf_s]
        simp
      · exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hsq_s⟩
      · exact Nat.mul_pos hp_prime.pos hpos_s
  -- Step 1: L(Q) ≥ ∑_{U ∈ T.powerset, ∏ U ≤ Q} ∏_{ℓ ∈ U} h ℓ
  have hL_ge : ∑ U ∈ T.powerset.filter (fun U => ∏ ℓ ∈ U, ℓ ≤ Q), ∏ ℓ ∈ U, h ℓ ≤
      largeSieveDenom Q ω := by
    let φ : Finset ℕ → ℕ := fun U => ∏ ℓ ∈ U, ℓ
    have hmaps : ∀ U ∈ T.powerset.filter (fun U => ∏ ℓ ∈ U, ℓ ≤ Q),
        φ U ∈ (Finset.Icc 1 Q).filter Squarefree := by
      intro U hU
      rw [Finset.mem_filter] at hU
      have ⟨_, hsq, hpos⟩ := hprod_pf U hU.1
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hpos, hU.2⟩, hsq⟩
    have hinj : Set.InjOn φ ((T.powerset.filter (fun U => ∏ ℓ ∈ U, ℓ ≤ Q) : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hU₁ hU₂
      have h1 := (hprod_pf U₁ hU₁.1).1
      have h2 := (hprod_pf U₂ hU₂.1).1
      rw [← h1, ← h2]
      exact congrArg Nat.primeFactors heq
    let g : ℕ → ℝ := fun m => ∏ ℓ ∈ m.primeFactors, ((ω ℓ : ℝ) / ((ℓ : ℝ) - (ω ℓ : ℝ)))
    have hterm : ∀ U ∈ T.powerset.filter (fun U => ∏ ℓ ∈ U, ℓ ≤ Q),
        ∏ ℓ ∈ U, h ℓ = g (φ U) := by
      intro U hU
      rw [Finset.mem_filter] at hU
      simp only [g, φ, (hprod_pf U hU.1).1, h]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) ?_
    intro m hm _
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    refine Finset.prod_nonneg fun ℓ hℓ => ?_
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓQ : ℓ ≤ Q := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hℓ)) hm.1.2
    have hlt : (ω ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast hnonneg_all ℓ hℓp hℓQ
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  -- Step 2: Expand products via Finset.prod_one_add
  have hexp1 : ∏ ℓ ∈ T, (1 + h ℓ) = ∑ U ∈ T.powerset, ∏ ℓ ∈ U, h ℓ := Finset.prod_one_add T
  have hexp2 : ∏ ℓ ∈ T, (1 + h ℓ * (ℓ : ℝ) ^ σ) =
      ∑ U ∈ T.powerset, ∏ ℓ ∈ U, (h ℓ * (ℓ : ℝ) ^ σ) :=
    Finset.prod_one_add T
  rw [hexp1, hexp2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans ?_ hL_ge
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun U hU => ?_
  have hU_sub : U ⊆ T := Finset.mem_powerset.mp hU
  have hprod_nn : 0 ≤ ∏ ℓ ∈ U, h ℓ := Finset.prod_nonneg fun ℓ hℓ => hh_nn ℓ (hU_sub hℓ)
  have hprod_split : ∏ ℓ ∈ U, (h ℓ * (ℓ : ℝ) ^ σ) =
      (∏ ℓ ∈ U, h ℓ) * ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ^ σ := by
    rw [Finset.prod_mul_distrib, Nat.cast_prod,
      Real.finsetProd_rpow _ _ (fun ℓ _ => Nat.cast_nonneg ℓ)]
  split_ifs with hle
  · rw [hprod_split]
    have hnn : 0 ≤ (Q : ℝ) ^ (-σ) * ((∏ ℓ ∈ U, h ℓ) * ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ^ σ) := by positivity
    linarith
  · push_neg at hle
    rw [hprod_split]
    have hgtR : (Q : ℝ) ≤ ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) := by exact_mod_cast hle.le
    have hpow_ge : (Q : ℝ) ^ σ ≤ ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ^ σ :=
      Real.rpow_le_rpow hQpos.le hgtR hσ.le
    have hQmul : (Q : ℝ) ^ (-σ) * (Q : ℝ) ^ σ = 1 := by
      rw [← Real.rpow_add hQpos, neg_add_cancel, Real.rpow_zero]
    have hge1 : 1 ≤ (Q : ℝ) ^ (-σ) * ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ^ σ := by
      calc (1 : ℝ) = (Q : ℝ) ^ (-σ) * (Q : ℝ) ^ σ := hQmul.symm
        _ ≤ (Q : ℝ) ^ (-σ) * ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg hQpos.le _)
    have hmul : ∏ ℓ ∈ U, h ℓ ≤ (Q : ℝ) ^ (-σ) * ((∏ ℓ ∈ U, h ℓ) * ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ^ σ) := by
      calc ∏ ℓ ∈ U, h ℓ = (∏ ℓ ∈ U, h ℓ) * 1 := (mul_one _).symm
        _ ≤ (∏ ℓ ∈ U, h ℓ) * ((Q : ℝ) ^ (-σ) * ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ^ σ) :=
          mul_le_mul_of_nonneg_left hge1 hprod_nn
        _ = (Q : ℝ) ^ (-σ) * ((∏ ℓ ∈ U, h ℓ) * ((∏ ℓ ∈ U, ℓ : ℕ) : ℝ) ^ σ) := by ring
    linarith

/-- **Step 4 of Theorem 2**: Uniform lower bound `L_S(Q) ≥ c_L * (log Q)^κ` for all sufficiently
large `Q` and all half-system tuples `S`. -/
theorem exists_largeSieveDenom_lower_bound {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, c % 4 = 3) :
    ∃ c_L : ℝ, 0 < c_L ∧ ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧
      ∀ (Q : ℕ), Q₀ ≤ Q → ∀ (S : HalfSystemTuple C),
        c_L * (Real.log (Q : ℝ)) ^ (1 + (C.card : ℝ) / 2) ≤
          largeSieveDenom Q (omegaS C hC S) := by
  let κ : ℝ := 1 + (C.card : ℝ) / 2
  have hκ_pos : 0 < κ := by positivity
  rcases exists_bound_sum_hS_log hne hC with ⟨B, hB1, hB⟩
  rcases exists_bound_sum_omegaS_div hne hC with ⟨B₂, hB₂0, hM2⟩
  let s : ℝ := Real.exp 1 * κ + 2
  have hs_gt2 : 2 < s := by
    have : 0 < Real.exp 1 * κ := mul_pos (Real.exp_pos 1) hκ_pos
    linarith
  have hs_pos : 0 < s := by linarith
  -- Bound ∑_{ℓ > c*} (ω_S(ℓ)/ℓ)^2 ≤ B_sq uniformly
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let B_sq : ℝ := (1 + (C.card : ℝ)) ^ 2 * (∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹)
  have hB_sq_nn : 0 ≤ B_sq := by
    have : 0 ≤ ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹ := tsum_nonneg (fun n => by positivity)
    positivity
  -- Choose Q₀ large enough so that z = Q^(1/s) satisfies z ≥ max 2 (maxShift C + 1) and log z ≥ e * B
  let L_min : ℝ := max (Real.log 2) (max (Real.log ((maxShift C : ℝ) + 1)) (Real.exp 1 * B))
  let Q₀ : ℕ := max 3 (Nat.ceil (Real.exp (s * L_min)) + 1)
  let c_L : ℝ := (1 - Real.exp (-1)) * Real.exp (-(B₂ + B_sq / 2)) * s ^ (-κ)
  have hc_L_pos : 0 < c_L := by
    have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : 0 < 1 - Real.exp (-1) := by linarith
    have h3 : 0 < Real.exp (-(B₂ + B_sq / 2)) := Real.exp_pos _
    have h4 : 0 < s ^ (-κ) := Real.rpow_pos_of_pos hs_pos _
    positivity
  refine ⟨c_L, hc_L_pos, Q₀, by omega, ?_⟩
  intro Q hQQ₀ S
  have hQ3 : 3 ≤ Q := le_trans (le_max_left _ _) hQQ₀
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_gt_exp : Real.exp (s * L_min) < (Q : ℝ) := by
    have h1 : Nat.ceil (Real.exp (s * L_min)) + 1 ≤ Q := le_trans (le_max_right _ _) hQQ₀
    have h2 : (Nat.ceil (Real.exp (s * L_min)) : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast h1
    have h3 : Real.exp (s * L_min) ≤ (Nat.ceil (Real.exp (s * L_min)) : ℝ) := Nat.le_ceil _
    linarith
  have hlogQ_gt : s * L_min < Real.log (Q : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hQ_gt_exp
    rwa [Real.log_exp] at this
  let z : ℝ := (Q : ℝ) ^ (1 / s)
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hQ_pos _
  have hlogz_eq : Real.log z = Real.log (Q : ℝ) / s := by
    simp only [z, Real.log_rpow hQ_pos]
    ring
  have hlogz_gt_Lmin : L_min < Real.log z := by
    rw [hlogz_eq, lt_div_iff₀ hs_pos, mul_comm]
    exact hlogQ_gt
  have hz_ge2 : 2 ≤ z := by
    have h1 : Real.log 2 ≤ L_min := le_max_left _ _
    have h2 : Real.log 2 < Real.log z := lt_of_le_of_lt h1 hlogz_gt_Lmin
    exact le_of_lt ((Real.log_lt_log_iff zero_lt_two hz_pos).mp h2)
  have hlogz_ge_eB : Real.exp 1 * B ≤ Real.log z := by
    have h1 : Real.exp 1 * B ≤ L_min := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le (mul_pos (Real.exp_pos 1) (by linarith)) hlogz_ge_eB
  let σ : ℝ := 1 / Real.log z
  have hσ_pos : 0 < σ := by positivity
  let T := (Finset.Ioc (maxShift C) ⌊z⌋₊).filter Nat.Prime
  let h : ℕ → ℝ := fun ℓ => (omegaS C hC S ℓ : ℝ) / ((ℓ : ℝ) - (omegaS C hC S ℓ : ℝ))
  have hT_prime : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2
  have hT_small : ∀ ℓ ∈ T, omegaS C hC S ℓ < ℓ := fun ℓ hℓ =>
    omegaS_lt_of_gt_maxShift hne hC S (Finset.mem_Ioc.mp (Finset.mem_filter.mp hℓ).1).1
  have hall_small : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → omegaS C hC S ℓ < ℓ := by
    intro ℓ hℓp _
    by_cases hgt : maxShift C < ℓ
    · exact omegaS_lt_of_gt_maxShift hne hC S hgt
    · rw [omegaS_eq_zero_of_le_maxShift C hC S (not_lt.mp hgt)]
      exact hℓp.pos
  have hrankin := rankin_trick_core hQ1 T hT_prime (omegaS C hC S) hT_small hall_small hσ_pos
  -- Step 4a: Bound ∏ (1 + h ℓ * ℓ^σ) ≤ exp(e κ + 1) * ∏ (1 + h ℓ)
  have hh_nn : ∀ ℓ ∈ T, 0 ≤ h ℓ := fun ℓ hℓ => by
    have hlt : (omegaS C hC S ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast hT_small ℓ hℓ
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hpt_factor : ∀ ℓ ∈ T,
      1 + h ℓ * (ℓ : ℝ) ^ σ ≤ (1 + h ℓ) * Real.exp (Real.exp 1 * h ℓ * (Real.log (ℓ : ℝ) / Real.log z)) := by
    intro ℓ hℓ
    have hℓ_mem := Finset.mem_filter.mp hℓ
    have hℓp : ℓ.Prime := hℓ_mem.2
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓp.pos
    have hℓ_ge1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓp.one_lt.le
    have hℓ_le_z : (ℓ : ℝ) ≤ z := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hℓ_mem.1).2) (Nat.floor_le hz_pos.le)
    let t : ℝ := Real.log (ℓ : ℝ) / Real.log z
    have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg hℓ_ge1) hlogz_pos.le
    have ht1 : t ≤ 1 := (div_le_one hlogz_pos).mpr (Real.log_le_log hℓ_pos hℓ_le_z)
    have hpow_eq : (ℓ : ℝ) ^ σ = Real.exp t := by
      rw [Real.rpow_def_of_pos hℓ_pos]
      congr 1; simp only [σ, t]; ring
    have hexp_le : (ℓ : ℝ) ^ σ ≤ 1 + Real.exp 1 * t := by
      rw [hpow_eq]; exact exp_le_one_add_exp_one_mul ht0 ht1
    have h1 : 1 + h ℓ * (ℓ : ℝ) ^ σ ≤ 1 + h ℓ + Real.exp 1 * h ℓ * t := by
      have hm := mul_le_mul_of_nonneg_left hexp_le (hh_nn ℓ hℓ)
      linarith
    have h2 : 1 + h ℓ + Real.exp 1 * h ℓ * t ≤ (1 + h ℓ) * (1 + Real.exp 1 * h ℓ * t) := by
      have hprod_nn : 0 ≤ h ℓ * (Real.exp 1 * h ℓ * t) := by
        have := hh_nn ℓ hℓ; positivity
      nlinarith
    have h3 : 1 + Real.exp 1 * h ℓ * t ≤ Real.exp (Real.exp 1 * h ℓ * t) := by
      linarith [Real.add_one_le_exp (Real.exp 1 * h ℓ * t)]
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left h3 (by linarith [hh_nn ℓ hℓ]))
  have hprod_bound : ∏ ℓ ∈ T, (1 + h ℓ * (ℓ : ℝ) ^ σ) ≤
      Real.exp (Real.exp 1 * κ + 1) * ∏ ℓ ∈ T, (1 + h ℓ) := by
    calc ∏ ℓ ∈ T, (1 + h ℓ * (ℓ : ℝ) ^ σ)
        ≤ ∏ ℓ ∈ T, ((1 + h ℓ) * Real.exp (Real.exp 1 * h ℓ * (Real.log (ℓ : ℝ) / Real.log z))) :=
          Finset.prod_le_prod₀ (fun ℓ hℓ => by
            have := hh_nn ℓ hℓ; positivity) hpt_factor
      _ = (∏ ℓ ∈ T, (1 + h ℓ)) * ∏ ℓ ∈ T, Real.exp (Real.exp 1 * h ℓ * (Real.log (ℓ : ℝ) / Real.log z)) :=
          Finset.prod_mul_distrib
      _ = (∏ ℓ ∈ T, (1 + h ℓ)) * Real.exp (∑ ℓ ∈ T, Real.exp 1 * h ℓ * (Real.log (ℓ : ℝ) / Real.log z)) := by
          rw [Real.exp_sum]
      _ ≤ (∏ ℓ ∈ T, (1 + h ℓ)) * Real.exp (Real.exp 1 * κ + 1) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (Finset.prod_nonneg fun ℓ hℓ => by linarith [hh_nn ℓ hℓ])
          have hsum_eq : ∑ ℓ ∈ T, Real.exp 1 * h ℓ * (Real.log (ℓ : ℝ) / Real.log z) =
              (Real.exp 1 / Real.log z) * ∑ ℓ ∈ T, h ℓ * Real.log (ℓ : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ => by ring
          rw [hsum_eq]
          have hsum_le := hB S z hz_ge2
          have h1 : (Real.exp 1 / Real.log z) * (∑ ℓ ∈ T, h ℓ * Real.log (ℓ : ℝ)) ≤
              (Real.exp 1 / Real.log z) * (κ * Real.log z + B) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
          have h2 : (Real.exp 1 / Real.log z) * (κ * Real.log z + B) =
              Real.exp 1 * κ + (Real.exp 1 * B) / Real.log z := by
            field_simp [hlogz_pos.ne']
          have h3 : (Real.exp 1 * B) / Real.log z ≤ 1 := (div_le_one hlogz_pos).mpr hlogz_ge_eB
          linarith
      _ = Real.exp (Real.exp 1 * κ + 1) * ∏ ℓ ∈ T, (1 + h ℓ) := mul_comm _ _
  -- Q^(-σ) = exp(-s) = exp(-(e κ + 2)), so Q^(-σ) * exp(e κ + 1) = exp(-1)
  have hQpow_eq : (Q : ℝ) ^ (-σ) = Real.exp (-s) := by
    have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
    rw [Real.rpow_def_of_pos hQ_pos]
    congr 1
    simp only [σ, hlogz_eq]
    field_simp [hlogQ_pos.ne', hs_pos.ne']
  have hL_ge_prod : (1 - Real.exp (-1)) * ∏ ℓ ∈ T, (1 + h ℓ) ≤ largeSieveDenom Q (omegaS C hC S) := by
    have hmul := mul_le_mul_of_nonneg_left hprod_bound (Real.rpow_nonneg hQ_pos.le (-σ))
    have hexp_comb : (Q : ℝ) ^ (-σ) * Real.exp (Real.exp 1 * κ + 1) = Real.exp (-1) := by
      rw [hQpow_eq, ← Real.exp_add]
      congr 1; simp only [s]; ring
    rw [← mul_assoc, hexp_comb] at hmul
    linarith
  -- Step 4b: Lower bound ∏_{ℓ ∈ T} (1 + h ℓ) via log(1 + u) ≥ u - u^2/2 and Mertens second
  have hprod_ge_exp : Real.exp (-(B₂ + B_sq / 2)) * (Real.log z) ^ κ ≤ ∏ ℓ ∈ T, (1 + h ℓ) := by
    have hterm_ge : ∀ ℓ ∈ T, Real.exp ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) -
        ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)) ^ 2 / 2) ≤ 1 + h ℓ := by
      intro ℓ hℓ
      have hℓp : ℓ.Prime := (Finset.mem_filter.mp hℓ).2
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓp.pos
      have hω_lt : (omegaS C hC S ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast hT_small ℓ hℓ
      have hu_nn : 0 ≤ (omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) := by positivity
      have hlog_lb := sub_half_sq_le_log_one_add hu_nn
      have h1 : Real.exp ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) -
          ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)) ^ 2 / 2) ≤ 1 + (omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) := by
        calc _ ≤ Real.exp (Real.log (1 + (omegaS C hC S ℓ : ℝ) / (ℓ : ℝ))) :=
              Real.exp_le_exp.mpr hlog_lb
          _ = 1 + (omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) := Real.exp_log (by positivity)
      have hh_ge : (omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) ≤ h ℓ := by
        simp only [h]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
      linarith
    have hsq_sum : ∑ ℓ ∈ T, ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)) ^ 2 ≤ B_sq := by
      calc ∑ ℓ ∈ T, ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)) ^ 2
          ≤ ∑ ℓ ∈ T, (1 + (C.card : ℝ)) ^ 2 * ((ℓ : ℝ) ^ (2 : ℝ))⁻¹ := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            rw [div_pow, div_eq_mul_inv, Real.rpow_two]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : (omegaS C hC S ℓ : ℝ) ≤ 1 + (C.card : ℝ) := by
              exact_mod_cast omegaS_le_one_add_card C hC S ℓ
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
        _ = (1 + (C.card : ℝ)) ^ 2 * ∑ ℓ ∈ T, ((ℓ : ℝ) ^ (2 : ℝ))⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ B_sq := mul_le_mul_of_nonneg_left (hsum2.sum_le_tsum T (fun _ _ => by positivity)) (by positivity)
    have hM2' : -B₂ ≤ (∑ ℓ ∈ T, (omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)) - κ * Real.log (Real.log z) :=
      (abs_le.mp (hM2 S z hz_ge2)).1
    have hsum_lb : κ * Real.log (Real.log z) - (B₂ + B_sq / 2) ≤
        ∑ ℓ ∈ T, ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) - ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)) ^ 2 / 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      linarith
    calc Real.exp (-(B₂ + B_sq / 2)) * (Real.log z) ^ κ
        = Real.exp (κ * Real.log (Real.log z) - (B₂ + B_sq / 2)) := by
          rw [Real.rpow_def_of_pos hlogz_pos, ← Real.exp_add]
          congr 1; ring
      _ ≤ Real.exp (∑ ℓ ∈ T, ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) -
            ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)) ^ 2 / 2)) := Real.exp_le_exp.mpr hsum_lb
      _ = ∏ ℓ ∈ T, Real.exp ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ) -
            ((omegaS C hC S ℓ : ℝ) / (ℓ : ℝ)) ^ 2 / 2) := Real.exp_sum _ _
      _ ≤ ∏ ℓ ∈ T, (1 + h ℓ) := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hterm_ge
  -- Substitute log z = (log Q) / s
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hpow_z : (Real.log z) ^ κ = s ^ (-κ) * (Real.log (Q : ℝ)) ^ κ := by
    rw [hlogz_eq, div_eq_mul_inv, mul_comm,
      Real.mul_rpow (inv_nonneg.mpr hs_pos.le) hlogQ_pos.le, Real.inv_rpow hs_pos.le,
      ← Real.rpow_neg hs_pos.le]
  have h1e : 0 < 1 - Real.exp (-1) := by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  calc c_L * (Real.log (Q : ℝ)) ^ κ
      = (1 - Real.exp (-1)) * (Real.exp (-(B₂ + B_sq / 2)) * (Real.log z) ^ κ) := by
        rw [hpow_z]; simp only [c_L]; ring
    _ ≤ (1 - Real.exp (-1)) * ∏ ℓ ∈ T, (1 + h ℓ) := mul_le_mul_of_nonneg_left hprod_ge_exp h1e.le
    _ ≤ largeSieveDenom Q (omegaS C hC S) := hL_ge_prod

/-! ### 4. Theorem 2 (Fixed-Shift Type II Sieve Upper Bound — 100% Unconditional) -/

/-- **Theorem 2 (Theorem F — Fixed-Shift Type II Sieve Upper Bound, 100% unconditional in
pure-kernel Lean 4)**:
For any finite nonempty set `C` of positive integers `c ≡ 3 (mod 4)`, there exists `K > 0`
(depending only on `C`) such that for all `N ≥ 3`,
`E_C(N) ≤ K * N * (log N)^(-(1 + |C|/2))`. -/
theorem theorem_main_typeII_upper_bound {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, c % 4 = 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 3 ≤ N →
      (typeIIFailCount C N : ℝ) ≤
        K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + (C.card : ℝ) / 2)) := by
  classical
  let κ : ℝ := 1 + (C.card : ℝ) / 2
  have hκ_pos : 0 < κ := by positivity
  rcases exists_largeSieveDenom_lower_bound hne hC with ⟨c_L, hc_L_pos, Q₀, hQ₀2, hL_lb⟩
  rcases exists_log_rpow_le_const_mul_sqrt hκ_pos with ⟨C_sq, hC_sq_pos, hlog_sq⟩
  let Q₁ : ℕ := max (max Q₀ (maxShift C)) 4
  let N₀ : ℕ := Q₁ ^ 2 + 1
  have hN₀3 : 3 ≤ N₀ := by
    have : 4 ≤ Q₁ := le_max_right _ _
    dsimp only [N₀]
    nlinarith
  let M_C : ℕ := Fintype.card (HalfSystemTuple C)
  let K_large : ℝ := C_sq + (M_C : ℝ) * ((Real.pi + 1) / c_L) * (3 : ℝ) ^ κ
  let K_small : ℝ := (Real.log (N₀ : ℝ)) ^ κ
  let K : ℝ := max K_large K_small + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ K_large := by positivity
    have : 0 ≤ max K_large K_small := le_trans this (le_max_left _ _)
    linarith
  refine ⟨K, hK_pos, ?_⟩
  intro N hN3
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hrpow_pos : 0 < (Real.log (N : ℝ)) ^ κ := Real.rpow_pos_of_pos hlogN_pos κ
  have hneg_rpow : (Real.log (N : ℝ)) ^ (-κ) = ((Real.log (N : ℝ)) ^ κ)⁻¹ :=
    Real.rpow_neg hlogN_pos.le κ
  by_cases hbig : N₀ ≤ N
  · -- Large N ≥ N₀: apply Steps 1, 2, 3 (Montgomery large sieve), 4 (Rankin)
    let Q : ℕ := Nat.sqrt N
    have hQ_ge_Q₁ : Q₁ ≤ Q := by
      have : Q₁ ^ 2 ≤ N := by omega
      exact (Nat.le_sqrt).mpr (by simpa [sq] using this)
    have hQ_ge_Q₀ : Q₀ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ_ge_Q₁
    have hQ_ge_cstar : maxShift C ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ_ge_Q₁
    have hQ_ge4 : 4 ≤ Q := le_trans (le_max_right _ _) hQ_ge_Q₁
    have hQ1 : 1 ≤ Q := by omega
    have hQ_sq_le : Q * Q ≤ N := Nat.sqrt_le N
    have hQ_sq_leR : (Q : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : (Q : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQ_sq_le
      linarith [sq (Q : ℝ)]
    have hQ_le_sqrt : (Q : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg Q) hN_pos.le]
      exact hQ_sq_leR
    -- Compare log Q ≥ (1/3) log N (since Q ≥ 4 implies Q + 1 ≤ Q^(3/2), so N < (Q+1)^2 ≤ Q^3)
    have hN_le_Q3 : N ≤ Q ^ 3 := by
      have hlt : N < (Q + 1) * (Q + 1) := Nat.lt_succ_sqrt N
      have h4 : (Q + 1) * (Q + 1) ≤ Q ^ 3 := by nlinarith
      omega
    have hlogQ_ge : Real.log (N : ℝ) / 3 ≤ Real.log (Q : ℝ) := by
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hleR : (N : ℝ) ≤ (Q : ℝ) ^ (3 : ℕ) := by exact_mod_cast hN_le_Q3
      have hlog := Real.log_le_log hN_pos hleR
      rw [Real.log_pow] at hlog
      norm_num at hlog
      linarith
    have hlogQ_pow_ge : (Real.log (N : ℝ)) ^ κ / (3 : ℝ) ^ κ ≤ (Real.log (Q : ℝ)) ^ κ := by
      have h := Real.rpow_le_rpow (by positivity) hlogQ_ge hκ_pos.le
      rwa [Real.div_rpow hlogN_pos.le (by norm_num : (0 : ℝ) ≤ 3)] at h
    -- Step 1: E_C(N) ≤ Q + ∑_S |A(S)|
    have hstep1 := typeIIFailCount_le_add_sum_halfSystems C hC Q N
      (fun c hc => le_trans (le_maxShift hc) hQ_ge_cstar)
    have hstep1R : (typeIIFailCount C N : ℝ) ≤
        (Q : ℝ) + ∑ S : HalfSystemTuple C, ((halfSystemSieveSet C hC S Q N).card : ℝ) := by
      exact_mod_cast hstep1
    -- Bound each |A(S)| via Step 2 + Step 3 (Montgomery large sieve) + Step 4 (Rankin)
    have hAS_bound : ∀ S : HalfSystemTuple C,
        ((halfSystemSieveSet C hC S Q N).card : ℝ) ≤
          ((Real.pi + 1) / c_L) * (3 : ℝ) ^ κ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) := by
      intro S
      have hA_sub : halfSystemSieveSet C hC S Q N ⊆ Finset.Icc 1 N := by
        intro p hp
        simp only [halfSystemSieveSet, Finset.mem_filter, Finset.mem_Ioc] at hp
        rw [Finset.mem_Icc]
        exact ⟨by omega, hp.1.2⟩
      have havoid : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → ∀ p ∈ halfSystemSieveSet C hC S Q N,
          (p : ZMod ℓ) ∉ forbiddenResidues C hC S ℓ :=
        fun ℓ hℓp hℓQ p hp => mem_sieveSet_not_mem_forbidden C hC S Q N hp hℓp hℓQ
      have hsmall : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → (forbiddenResidues C hC S ℓ).card < ℓ := by
        intro ℓ hℓp _
        change omegaS C hC S ℓ < ℓ
        by_cases hgt : maxShift C < ℓ
        · exact omegaS_lt_of_gt_maxShift hne hC S hgt
        · rw [omegaS_eq_zero_of_le_maxShift C hC S (not_lt.mp hgt)]
          exact hℓp.pos
      have hls := montgomery_arithmetic_large_sieve N Q (by omega) hQ1
        (halfSystemSieveSet C hC S Q N) hA_sub (forbiddenResidues C hC S) havoid hsmall
      have hL_ge := hL_lb Q hQ_ge_Q₀ S
      have hL_geN : c_L * ((Real.log (N : ℝ)) ^ κ / (3 : ℝ) ^ κ) ≤
          largeSieveDenom Q (omegaS C hC S) :=
        le_trans (mul_le_mul_of_nonneg_left hlogQ_pow_ge hc_L_pos.le) hL_ge
      have hnum_le : Real.pi * (N : ℝ) + (Q : ℝ) ^ 2 ≤ (Real.pi + 1) * (N : ℝ) := by linarith
      have hden_pos : 0 < c_L * ((Real.log (N : ℝ)) ^ κ / (3 : ℝ) ^ κ) := by positivity
      calc ((halfSystemSieveSet C hC S Q N).card : ℝ)
          ≤ (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) / largeSieveDenom Q (omegaS C hC S) := hls
        _ ≤ ((Real.pi + 1) * (N : ℝ)) / (c_L * ((Real.log (N : ℝ)) ^ κ / (3 : ℝ) ^ κ)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hL_geN
        _ = ((Real.pi + 1) / c_L) * (3 : ℝ) ^ κ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) := by
            rw [hneg_rpow]
            field_simp [hc_L_pos.ne', hrpow_pos.ne']
    -- Bound Q ≤ C_sq * N * (log N)^(-κ)
    have hQ_bound : (Q : ℝ) ≤ C_sq * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) := by
      have h1 := hlog_sq (N : ℝ) (by exact_mod_cast (by omega : 1 ≤ N))
      have hsqrt_mul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt hN_pos.le
      rw [hneg_rpow, ← div_eq_mul_inv, le_div_iff₀ hrpow_pos]
      calc (Q : ℝ) * (Real.log (N : ℝ)) ^ κ
          ≤ Real.sqrt (N : ℝ) * (C_sq * Real.sqrt (N : ℝ)) :=
            mul_le_mul hQ_le_sqrt h1 hrpow_pos.le (Real.sqrt_nonneg _)
        _ = C_sq * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = C_sq * (N : ℝ) := by rw [hsqrt_mul]
    -- Sum over M_C tuples
    have hsum_bound : ∑ S : HalfSystemTuple C, ((halfSystemSieveSet C hC S Q N).card : ℝ) ≤
        (M_C : ℝ) * ((Real.pi + 1) / c_L) * (3 : ℝ) ^ κ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) := by
      calc ∑ S : HalfSystemTuple C, ((halfSystemSieveSet C hC S Q N).card : ℝ)
          ≤ ∑ _S : HalfSystemTuple C,
              ((Real.pi + 1) / c_L) * (3 : ℝ) ^ κ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) :=
            Finset.sum_le_sum fun S _ => hAS_bound S
        _ = (M_C : ℝ) * (((Real.pi + 1) / c_L) * (3 : ℝ) ^ κ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ)) := by
            simp [M_C]
        _ = _ := by ring
    have hK_ge : K_large ≤ K := le_trans (le_max_left _ _) (by linarith)
    calc (typeIIFailCount C N : ℝ)
        ≤ (Q : ℝ) + ∑ S : HalfSystemTuple C, ((halfSystemSieveSet C hC S Q N).card : ℝ) := hstep1R
      _ ≤ C_sq * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) +
          (M_C : ℝ) * ((Real.pi + 1) / c_L) * (3 : ℝ) ^ κ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) :=
          add_le_add hQ_bound hsum_bound
      _ = K_large * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) := by simp only [K_large]; ring
      _ ≤ K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) := by
          gcongr
  · -- Small 3 ≤ N < N₀: trivial bound E_C(N) ≤ N ≤ K_small * N * (log N)^(-κ)
    push_neg at hbig
    have htriv : typeIIFailCount C N ≤ N := by
      unfold typeIIFailCount typeIIFailSet
      calc ((Finset.Icc 1 N).filter _).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        _ = N := by simp
    have htrivR : (typeIIFailCount C N : ℝ) ≤ (N : ℝ) := by exact_mod_cast htriv
    have hlog_le : (Real.log (N : ℝ)) ^ κ ≤ K_small := by
      refine Real.rpow_le_rpow hlogN_pos.le ?_ hκ_pos.le
      exact Real.log_le_log hN_pos (by exact_mod_cast hbig.le)
    have h1_le : (1 : ℝ) ≤ K * (Real.log (N : ℝ)) ^ (-κ) := by
      rw [hneg_rpow, ← div_eq_mul_inv, one_le_div hrpow_pos]
      have : K_small ≤ K := le_trans (le_max_right _ _) (by linarith)
      linarith
    calc (typeIIFailCount C N : ℝ) ≤ (N : ℝ) := htrivR
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (K * (Real.log (N : ℝ)) ^ (-κ)) := mul_le_mul_of_nonneg_left h1_le hN_pos.le
      _ = K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-κ) := by ring

/-! ### 5. Corollary 3 (Least-Shift Tail Upper Bound — 100% Unconditional) -/

theorem shiftsUpTo_nonempty {K : ℕ} (hK : 3 ≤ K) : (shiftsUpTo K).Nonempty :=
  ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hK⟩, by norm_num⟩⟩

theorem shiftsUpTo_mod4 {K : ℕ} : ∀ c ∈ shiftsUpTo K, c % 4 = 3 :=
  fun _ hc => (Finset.mem_filter.mp hc).2

/-- Exact cardinality `|C_K| = ⌊(K + 1) / 4⌋` for all `K : ℕ`. -/
theorem card_shiftsUpTo (K : ℕ) : (shiftsUpTo K).card = (K + 1) / 4 := by
  have heq : shiftsUpTo K = (Finset.range ((K + 1) / 4)).image (fun j => 4 * j + 3) := by
    ext c
    simp only [shiftsUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h3, hK⟩, hmod⟩
      refine ⟨c / 4, ?_, by omega⟩
      omega
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

/-- Pointwise dominance: `#{p ≤ N prime : k(p) > K} ≤ E_{C_K}(N)` for every `K ≥ 3`. -/
theorem leastShiftGtCount_le_typeIIFailCount {K : ℕ} (hK : 3 ≤ K) (N : ℕ) :
    leastShiftGtCount K N ≤ typeIIFailCount (shiftsUpTo K) N := by
  classical
  unfold leastShiftGtCount typeIIFailCount typeIIFailSet
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
  rcases hp with ⟨hIcc, hprime, hgtK⟩
  have hgt3 : (3 : ℕ∞) < leastShift p := lt_of_le_of_lt (Nat.cast_le.mpr hK) hgtK
  have hp4 : p % 4 = 1 := mod_four_eq_one_of_three_lt_leastShift hprime hgt3
  refine ⟨hIcc, hprime, hp4, ?_⟩
  intro c hc hII
  have hcle : c ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2
  have hshift := (typeIIWorks_gives_solution hprime.pos hII).1
  exact (lt_leastShift_iff.mp hgtK) c hcle hshift

/-- **Corollary 3 (Corollary F' — Least-Shift Tail Upper Bound, 100% unconditional in
pure-kernel Lean 4)**:
For every `K ≥ 3`, with `m = ⌊(K + 1) / 4⌋`, there exists `M > 0` such that for all `N ≥ 3`,
`#{p ≤ N prime : k(p) > K} ≤ M * N * (log N)^(-(1 + m / 2))`. -/
theorem corollary_leastShift_tail_upper_bound {K : ℕ} (hK : 3 ≤ K) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount K N : ℝ) ≤
        M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + (((K + 1) / 4 : ℕ) : ℝ) / 2)) := by
  rcases theorem_main_typeII_upper_bound (shiftsUpTo_nonempty hK) shiftsUpTo_mod4 with ⟨M, hM, hbound⟩
  refine ⟨M, hM, fun N hN => ?_⟩
  have hdom : (leastShiftGtCount K N : ℝ) ≤ (typeIIFailCount (shiftsUpTo K) N : ℝ) := by
    exact_mod_cast leastShiftGtCount_le_typeIIFailCount hK N
  have hb := hbound N hN
  rw [card_shiftsUpTo K] at hb
  exact le_trans hdom hb

/-- Explicit Corollary 3 specialization at `K = 7` (`m = 2`, exponent `-2`). -/
theorem corollary_k_gt_7 :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 7 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) := by
  rcases corollary_leastShift_tail_upper_bound (K := 7) (by norm_num) with ⟨M, hM, h⟩
  refine ⟨M, hM, fun N hN => ?_⟩
  have h1 := h N hN
  have hexp : -(1 + (((7 + 1) / 4 : ℕ) : ℝ) / 2) = (-2 : ℝ) := by norm_num
  rwa [hexp] at h1

/-- Explicit Corollary 3 specialization at `K = 11` (`m = 3`, exponent `-5/2`). -/
theorem corollary_k_gt_11 :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 11 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(5 / 2 : ℝ)) := by
  rcases corollary_leastShift_tail_upper_bound (K := 11) (by norm_num) with ⟨M, hM, h⟩
  refine ⟨M, hM, fun N hN => ?_⟩
  have h1 := h N hN
  have hexp : -(1 + (((11 + 1) / 4 : ℕ) : ℝ) / 2) = -(5 / 2 : ℝ) := by norm_num
  rwa [hexp] at h1

/-- Explicit Corollary 3 specialization at `K = 19` (`m = 5`, exponent `-7/2`). -/
theorem corollary_k_gt_19 :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 19 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(7 / 2 : ℝ)) := by
  rcases corollary_leastShift_tail_upper_bound (K := 19) (by norm_num) with ⟨M, hM, h⟩
  refine ⟨M, hM, fun N hN => ?_⟩
  have h1 := h N hN
  have hexp : -(1 + (((19 + 1) / 4 : ℕ) : ℝ) / 2) = -(7 / 2 : ℝ) := by norm_num
  rwa [hexp] at h1

/-- Explicit Corollary 3 specialization at `K = 23` (`m = 6`, exponent `-4`). -/
theorem corollary_k_gt_23 :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 23 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-4 : ℝ) := by
  rcases corollary_leastShift_tail_upper_bound (K := 23) (by norm_num) with ⟨M, hM, h⟩
  refine ⟨M, hM, fun N hN => ?_⟩
  have h1 := h N hN
  have hexp : -(1 + (((23 + 1) / 4 : ℕ) : ℝ) / 2) = (-4 : ℝ) := by norm_num
  rwa [hexp] at h1

end ErdosStrausTypeII
