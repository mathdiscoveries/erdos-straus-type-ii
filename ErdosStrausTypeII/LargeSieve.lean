/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosStrausTypeII.Specs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic

/-!
# Gallagher's Analytic Large Sieve and Montgomery's Arithmetic Large Sieve

Pure-kernel Lean 4 proof (zero external hypotheses) of:
1. 1D Sobolev / Gallagher mean-value inequality for `C¹` functions on `[α - δ/2, α + δ/2]`.
2. Periodic disjoint-interval integral bound for `δ`-well-spaced points in `[0, 1)`.
3. Parseval identities for centered trigonometric polynomials and their derivatives.
4. **Gallagher's Analytic Large Sieve (1967)** (`analytic_large_sieve_gallagher`):
   `∑_{q ≤ Q} ∑_{0 ≤ a < q, gcd(a,q)=1} ‖∑_{n=1}^N a_n e(n a / q)‖^2 ≤ (Q^2 + π N) ∑_{n=1}^N ‖a_n‖^2`.
5. **Montgomery's Local Prime Sieve** (`local_prime_sieve_lower`) and multiplicative squarefree
   CRT induction (`squarefree_sieve_lower`).
6. **Montgomery's Arithmetic Large Sieve (1968)** (`montgomery_arithmetic_large_sieve`):
   for `A ⊆ [1, N]` avoiding `Ω(ℓ)` of size `ω(ℓ) < ℓ` for primes `ℓ ≤ Q`,
   `|A| ≤ (π N + Q^2) / ∑_{m ≤ Q, squarefree} ∏_{ℓ ∣ m} ω(ℓ)/(ℓ - ω(ℓ))`.
-/

@[expose] public section

namespace ErdosStrausTypeII

open Complex MeasureTheory intervalIntegral Finset

/-! ### 1. Additive Character `e(x) = exp(2π i x)` -/

theorem eChar_zero : eChar 0 = 1 := by
  simp [eChar]

theorem eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eChar_neg (x : ℝ) : eChar (-x) = (eChar x)⁻¹ := by
  unfold eChar
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  have h : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [show ((k : ℝ) : ℂ) = (k : ℂ) by norm_cast, h]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem eChar_add_int (x : ℝ) (k : ℤ) : eChar (x + (k : ℝ)) = eChar x := by
  rw [eChar_add, eChar_int, mul_one]

theorem eChar_nat (k : ℕ) : eChar (k : ℝ) = 1 := by
  simpa using eChar_int (k : ℤ)

theorem eChar_norm (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

theorem conj_eChar (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem eChar_pow_nat (x : ℝ) (n : ℕ) : (eChar x) ^ n = eChar ((n : ℝ) * x) := by
  unfold eChar
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem hasDerivAt_eChar_mul (c : ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => eChar (c * u))
      ((2 * Real.pi * Complex.I * (c : ℂ)) * eChar (c * t)) t := by
  unfold eChar
  have h1 : HasDerivAt (fun u : ℝ => (2 : ℂ) * Real.pi * Complex.I * ((c * u : ℝ) : ℂ))
      (2 * Real.pi * Complex.I * (c : ℂ)) t := by
    have hmul : (fun u : ℝ => (2 : ℂ) * Real.pi * Complex.I * ((c * u : ℝ) : ℂ)) =
        (fun u : ℝ => (2 * Real.pi * Complex.I * (c : ℂ)) * (u : ℂ)) := by
      ext u; push_cast; ring
    rw [hmul]
    have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
    simpa [mul_one] using hof.const_mul (2 * Real.pi * Complex.I * (c : ℂ))
  simpa [mul_comm] using h1.cexp

/-- Integral orthogonality: `∫_0^1 e(k t) dt = 1` if `k = 0`, else `0`. -/
theorem integral_eChar_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..1, eChar ((k : ℝ) * t) = if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [eChar_zero]
  · set w : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hw : w ≠ 0 := by
      simp only [w, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => eChar ((k : ℝ) * u) / w) (eChar ((k : ℝ) * t)) t := by
      intro t _
      have hd := (hasDerivAt_eChar_mul (k : ℝ) t).div_const w
      have hcoef : (2 : ℂ) * Real.pi * Complex.I * (((k : ℝ) : ℂ)) = w := by
        simp [w]
      rw [hcoef] at hd
      simpa [mul_div_cancel_left₀ _ hw] using hd
    have hcont : Continuous (fun u : ℝ => eChar ((k : ℝ) * u)) := by
      unfold eChar
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    simp [mul_one, mul_zero, eChar_int, eChar_zero]

/-! ### 2. 1D Sobolev Lemma (Gallagher) and Periodic Disjoint-Interval Bound -/

/-- **Gallagher's 1D Sobolev inequality**: for a `C¹` function `f : ℝ → ℝ` with continuous
derivative `f'` and any `α : ℝ`, `δ > 0`,
`f(α) ≤ (1/δ) ∫_{α-δ/2}^{α+δ/2} f(t) dt + (1/2) ∫_{α-δ/2}^{α+δ/2} |f'(t)| dt`. -/
theorem gallagher_sobolev {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf'_cont : Continuous f')
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    f α ≤ (1 / δ) * (∫ t in (α - δ / 2)..(α + δ / 2), f t) +
      (1 / 2) * (∫ t in (α - δ / 2)..(α + δ / 2), |f' t|) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have habs_cont : Continuous (fun t => |f' t|) := continuous_abs.comp hf'_cont
  have hhalf : 0 < δ / 2 := half_pos hδ
  -- Right half: for x ∈ [α, α + δ/2], f α ≤ f x + ∫_α^{α + δ/2} |f'|
  have hright_pt : ∀ x ∈ Set.Icc α (α + δ / 2),
      f α ≤ f x + ∫ t in α..(α + δ / 2), |f' t| := by
    intro x hx
    have hftc : ∫ t in α..x, f' t = f x - f α :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hf'_cont.intervalIntegrable _ _)
    have h1 : f α - f x = -(∫ t in α..x, f' t) := by linarith
    have h2 : |∫ t in α..x, f' t| ≤ ∫ t in α..x, |f' t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.1
    have h3 : ∫ t in α..x, |f' t| ≤ ∫ t in α..(α + δ / 2), |f' t| := by
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (a := α) (b := x) (c := α + δ / 2)
        (habs_cont.intervalIntegrable (μ := volume) _ _)
        (habs_cont.intervalIntegrable (μ := volume) _ _)).symm
      rw [hsplit]
      have hnn : 0 ≤ ∫ t in x..(α + δ / 2), |f' t| :=
        intervalIntegral.integral_nonneg hx.2 (fun _ _ => abs_nonneg _)
      linarith
    have h4 : -(∫ t in α..x, f' t) ≤ |∫ t in α..x, f' t| := neg_le_abs _
    linarith
  have hright : (δ / 2) * f α ≤
      (∫ x in α..(α + δ / 2), f x) + (δ / 2) * (∫ t in α..(α + δ / 2), |f' t|) := by
    have hmono := intervalIntegral.integral_mono_on (le_of_lt (by linarith : α < α + δ / 2))
      intervalIntegrable_const
      ((hf_cont.intervalIntegrable (μ := volume) _ _).add intervalIntegrable_const)
      hright_pt
    rw [intervalIntegral.integral_const,
      intervalIntegral.integral_add (hf_cont.intervalIntegrable (μ := volume) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const] at hmono
    simp only [smul_eq_mul, add_sub_cancel_left] at hmono
    linarith
  -- Left half: for x ∈ [α - δ/2, α], f α ≤ f x + ∫_{α - δ/2}^α |f'|
  have hleft_pt : ∀ x ∈ Set.Icc (α - δ / 2) α,
      f α ≤ f x + ∫ t in (α - δ / 2)..α, |f' t| := by
    intro x hx
    have hftc : ∫ t in x..α, f' t = f α - f x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hf'_cont.intervalIntegrable (μ := volume) _ _)
    have h2 : |∫ t in x..α, f' t| ≤ ∫ t in x..α, |f' t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.2
    have h3 : ∫ t in x..α, |f' t| ≤ ∫ t in (α - δ / 2)..α, |f' t| := by
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (a := α - δ / 2) (b := x) (c := α)
        (habs_cont.intervalIntegrable (μ := volume) _ _)
        (habs_cont.intervalIntegrable (μ := volume) _ _)).symm
      rw [hsplit]
      have hnn : 0 ≤ ∫ t in (α - δ / 2)..x, |f' t| :=
        intervalIntegral.integral_nonneg hx.1 (fun _ _ => abs_nonneg _)
      linarith
    have h4 : f α - f x ≤ |∫ t in x..α, f' t| := by rw [← hftc]; exact le_abs_self _
    linarith
  have hleft : (δ / 2) * f α ≤
      (∫ x in (α - δ / 2)..α, f x) + (δ / 2) * (∫ t in (α - δ / 2)..α, |f' t|) := by
    have hmono := intervalIntegral.integral_mono_on (le_of_lt (by linarith : α - δ / 2 < α))
      intervalIntegrable_const
      ((hf_cont.intervalIntegrable (μ := volume) _ _).add intervalIntegrable_const)
      hleft_pt
    rw [intervalIntegral.integral_const,
      intervalIntegral.integral_add (hf_cont.intervalIntegrable (μ := volume) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const] at hmono
    simp only [smul_eq_mul, sub_sub_cancel] at hmono
    linarith
  have hsum_f := intervalIntegral.integral_add_adjacent_intervals
    (a := α - δ / 2) (b := α) (c := α + δ / 2)
    (hf_cont.intervalIntegrable (μ := volume) _ _) (hf_cont.intervalIntegrable (μ := volume) _ _)
  have hsum_f' := intervalIntegral.integral_add_adjacent_intervals
    (a := α - δ / 2) (b := α) (c := α + δ / 2)
    (habs_cont.intervalIntegrable (μ := volume) _ _) (habs_cont.intervalIntegrable (μ := volume) _ _)
  have hmul_f' : (δ / 2) * (∫ t in (α - δ / 2)..α, |f' t|) +
      (δ / 2) * (∫ t in α..(α + δ / 2), |f' t|) =
      (δ / 2) * (∫ t in (α - δ / 2)..(α + δ / 2), |f' t|) := by
    rw [← mul_add, hsum_f']
  have hcomb : δ * f α ≤ (∫ x in (α - δ / 2)..(α + δ / 2), f x) +
      (δ / 2) * (∫ t in (α - δ / 2)..(α + δ / 2), |f' t|) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hδ.le
  rw [mul_div_cancel_left₀ _ hδ.ne'] at hdiv
  calc f α ≤ ((∫ x in (α - δ / 2)..(α + δ / 2), f x) +
        (δ / 2) * (∫ t in (α - δ / 2)..(α + δ / 2), |f' t|)) / δ := hdiv
    _ = (1 / δ) * (∫ t in (α - δ / 2)..(α + δ / 2), f t) +
        (1 / 2) * (∫ t in (α - δ / 2)..(α + δ / 2), |f' t|) := by
      field_simp [hδ.ne']

/-- Sum of integrals of a continuous nonnegative function over disjoint non-overlapping
subintervals `[a i, b i] ⊆ [L, R]` is at most `∫_L^R g`. -/
theorem sum_integral_disjoint_subintervals {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ t, 0 ≤ g t) {k : ℕ} (a b : Fin k → ℝ) (L R : ℝ)
    (hLR : L ≤ R)
    (hab : ∀ i, a i ≤ b i)
    (hL : ∀ i, L ≤ a i)
    (hR : ∀ i, b i ≤ R)
    (hsep : ∀ i j : Fin k, i < j → b i ≤ a j) :
    ∑ i : Fin k, (∫ t in (a i)..(b i), g t) ≤ ∫ t in L..R, g t := by
  induction k generalizing L with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg hLR (fun t _ => hg_nn t)
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have h0_le : L ≤ a 0 := hL 0
    have h0_ab : a 0 ≤ b 0 := hab 0
    have h0_R : b 0 ≤ R := hR 0
    have htail := ih (fun i => a i.succ) (fun i => b i.succ) (b 0) h0_R
      (fun i => hab i.succ)
      (fun i => hsep 0 i.succ (Fin.succ_pos i))
      (fun i => hR i.succ)
      (fun i j hij => hsep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    have hnn_L : 0 ≤ ∫ t in L..(a 0), g t :=
      intervalIntegral.integral_nonneg h0_le (fun t _ => hg_nn t)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := L) (b := a 0) (c := b 0)
      (hg_cont.intervalIntegrable (μ := volume) _ _) (hg_cont.intervalIntegrable (μ := volume) _ _)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := L) (b := b 0) (c := R)
      (hg_cont.intervalIntegrable (μ := volume) _ _) (hg_cont.intervalIntegrable (μ := volume) _ _)
    linarith

/-- For a continuous nonnegative `1`-periodic function `g`, and a finite set `P ⊆ [0, 1)` of
points whose circular distance mod `1` is at least `δ ∈ (0, 1]`,
`∑_{α ∈ P} ∫_{α - δ/2}^{α + δ/2} g ≤ ∫_0^1 g`. -/
theorem sum_integral_periodic_wellSpaced' {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ t, 0 ≤ g t) (hg_per : Function.Periodic g 1)
    (P : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP_sep : ∀ α ∈ P, ∀ β ∈ P, α < β → δ ≤ β - α ∧ δ ≤ 1 - (β - α)) :
    ∑ α ∈ P, (∫ t in (α - δ / 2)..(α + δ / 2), g t) ≤ ∫ t in (0 : ℝ)..1, g t := by
  by_cases hP_empty : P = ∅
  · subst hP_empty
    simp only [Finset.sum_empty]
    exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => hg_nn t)
  · let e : Fin P.card ≃o P := P.orderIsoOfFin rfl
    have hcard_pos : 0 < P.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP_empty)
    have hsum_eq : ∑ α ∈ P, (∫ t in (α - δ / 2)..(α + δ / 2), g t) =
        ∑ i : Fin P.card, (∫ t in ((e i : ℝ) - δ / 2)..((e i : ℝ) + δ / 2), g t) := by
      rw [← Finset.sum_coe_sort P]
      exact (Equiv.sum_comp e.toEquiv (fun x : P => ∫ t in ((x : ℝ) - δ / 2)..((x : ℝ) + δ / 2), g t)).symm
    rw [hsum_eq]
    let i0 : Fin P.card := ⟨0, hcard_pos⟩
    let L : ℝ := (e i0 : ℝ) - δ / 2
    have hper_eq : ∫ t in L..(L + 1), g t = ∫ t in (0 : ℝ)..1, g t := by
      simpa [zero_add] using hg_per.intervalIntegral_add_eq L 0
    rw [← hper_eq]
    refine sum_integral_disjoint_subintervals hg_cont hg_nn
      (fun i => (e i : ℝ) - δ / 2) (fun i => (e i : ℝ) + δ / 2) L (L + 1) (by linarith) ?_ ?_ ?_ ?_
    · intro i; linarith
    · intro i
      have hle : (e i0 : ℝ) ≤ (e i : ℝ) := e.monotone (show i0 ≤ i from Nat.zero_le i.val)
      simp only [L]; linarith
    · intro i
      by_cases hi0 : i = i0
      · subst hi0; simp only [L]; linarith
      · have hlt : i0 < i := lt_of_le_of_ne (show i0 ≤ i from Nat.zero_le i.val) (Ne.symm hi0)
        have hsep0i := hP_sep (e i0) (e i0).2 (e i) (e i).2 (e.strictMono hlt)
        simp only [L]; linarith
    · intro i j hij
      have hsepij := hP_sep (e i) (e i).2 (e j) (e j).2 (e.strictMono hij)
      linarith

/-! ### 3. Trigonometric Polynomials, Parseval, and Gallagher's Analytic Large Sieve -/

/-- Centered exponential sum `S_c(t) = ∑_{n=1}^N a_n e((n - (N+1)/2) t)` (same modulus as `S`). -/
noncomputable def expPolyCentered (a : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * eChar (((n : ℝ) - ((N : ℝ) + 1) / 2) * t)

/-- Derivative of `expPolyCentered`. -/
noncomputable def expPolyCenteredDeriv (a : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (2 * Real.pi * Complex.I * (((n : ℝ) - ((N : ℝ) + 1) / 2 : ℝ) : ℂ)) *
      a n * eChar (((n : ℝ) - ((N : ℝ) + 1) / 2) * t)

theorem norm_expPolyCentered_eq (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    ‖expPolyCentered a N t‖ = ‖expPoly a N t‖ := by
  have h : expPolyCentered a N t =
      eChar (-(((N : ℝ) + 1) / 2) * t) * expPoly a N t := by
    unfold expPolyCentered expPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have harg : ((n : ℝ) - ((N : ℝ) + 1) / 2) * t =
        -(((N : ℝ) + 1) / 2) * t + (n : ℝ) * t := by ring
    rw [harg, eChar_add]
    ring
  rw [h, norm_mul, eChar_norm, one_mul]

theorem hasDerivAt_expPolyCentered (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    HasDerivAt (expPolyCentered a N) (expPolyCenteredDeriv a N t) t := by
  unfold expPolyCentered expPolyCenteredDeriv
  have hsum := HasDerivAt.fun_sum (u := Finset.Icc 1 N)
    (A := fun n u => a n * eChar (((n : ℝ) - ((N : ℝ) + 1) / 2) * u))
    (A' := fun n => a n * ((2 * Real.pi * Complex.I *
      (((n : ℝ) - ((N : ℝ) + 1) / 2 : ℝ) : ℂ)) * eChar (((n : ℝ) - ((N : ℝ) + 1) / 2) * t)))
    (fun n _ => (hasDerivAt_eChar_mul ((n : ℝ) - ((N : ℝ) + 1) / 2) t).const_mul (a n))
  convert hsum using 1
  refine Finset.sum_congr rfl fun n _ => by ring

/-- Derivative of `t ↦ ‖z(t)‖^2` for a differentiable `z : ℝ → ℂ`. -/
theorem hasDerivAt_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {t : ℝ}
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun u => ‖z u‖ ^ 2) (2 * ((z t).re * z'.re + (z t).im * z'.im)) t := by
  have hre : HasDerivAt (fun u => (z u).re) z'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz
  have him : HasDerivAt (fun u => (z u).im) z'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz
  have hsq : (fun u => ‖z u‖ ^ 2) = (fun u => (z u).re ^ 2 + (z u).im ^ 2) := by
    ext u
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd := (hre.pow 2).add (him.pow 2)
  convert hd using 1
  ring

/-- Cauchy-Schwarz in `ℝ²`: `|z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖`. -/
theorem abs_re_mul_add_im_mul_le_norm_mul (z w : ℂ) :
    |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have hnn : 0 ≤ ‖z‖ * ‖w‖ := by positivity
  exact abs_le_of_sq_le_sq hsq hnn

/-- Parseval identity for finite exponential sums `∑_{n=1}^N c_n e((n - shift) t)`. -/
theorem integral_norm_sq_expSum (c : ℕ → ℂ) (N : ℕ) (shift : ℝ) :
    ∫ t in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 N, c n * eChar (((n : ℝ) - shift) * t)‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
  let S : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N, c n * eChar (((n : ℝ) - shift) * t)
  have hnorm_eq : ∀ t : ℝ, (‖S t‖ ^ 2 : ℝ) =
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        c m * starRingEnd ℂ (c n) * eChar ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)).re := by
    intro t
    have hmul : (‖S t‖ ^ 2 : ℝ) = (S t * starRingEnd ℂ (S t)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [hmul]
    congr 1
    simp only [S, map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, conj_eChar]
    have harg : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t =
        ((m : ℝ) - shift) * t + -(((n : ℝ) - shift) * t) := by
      push_cast; ring
    rw [harg, eChar_add]
    ring
  simp_rw [show (fun t => ‖∑ n ∈ Finset.Icc 1 N, c n * eChar (((n : ℝ) - shift) * t)‖ ^ 2) =
      (fun t => (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        c m * starRingEnd ℂ (c n) * eChar ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)).re) from
      funext hnorm_eq]
  have hterm_cont : ∀ m n : ℕ, Continuous
      (fun t : ℝ => c m * starRingEnd ℂ (c n) * eChar ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) := by
    intro m n
    unfold eChar
    fun_prop
  have hterm_int : ∀ m n : ℕ, IntervalIntegrable
      (fun t : ℝ => c m * starRingEnd ℂ (c n) * eChar ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t))
      volume 0 1 := fun m n => (hterm_cont m n).intervalIntegrable 0 1
  have hinner_cont : ∀ m : ℕ, Continuous
      (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N,
        c m * starRingEnd ℂ (c n) * eChar ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) := fun m =>
    continuous_finset_sum _ fun n _ => hterm_cont m n
  have hsum_int : IntervalIntegrable
      (fun t : ℝ => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        c m * starRingEnd ℂ (c n) * eChar ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t))
      volume 0 1 :=
    (continuous_finset_sum _ fun m _ => hinner_cont m).intervalIntegrable 0 1
  have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hsum_int
  change ∫ t in (0 : ℝ)..1, Complex.reCLM _ = _
  rw [hre_comm]
  rw [intervalIntegral.integral_finset_sum (fun m _ => (hinner_cont m).intervalIntegrable 0 1)]
  simp only [Complex.reCLM_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [intervalIntegral.integral_finset_sum (fun n _ => hterm_int m n)]
  simp only [Complex.re_sum]
  rw [Finset.sum_eq_single m]
  · rw [intervalIntegral.integral_const_mul, integral_eChar_int_mul]
    simp [Complex.mul_conj, Complex.sq_norm]
  · intro n _ hnm
    rw [intervalIntegral.integral_const_mul, integral_eChar_int_mul]
    have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hne]
  · intro hm_not
    exact absurd hm hm_not

/-- **Gallagher's Analytic Large Sieve (1967)** for well-spaced points `P ⊆ [0, 1)` with circular
separation `δ ∈ (0, 1]`. -/
theorem analytic_large_sieve_wellSpaced (a : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N)
    (P : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hP_sep : ∀ α ∈ P, ∀ β ∈ P, α < β → δ ≤ β - α ∧ δ ≤ 1 - (β - α)) :
    ∑ α ∈ P, ‖expPoly a N α‖ ^ 2 ≤
      (1 / δ + Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  let f : ℝ → ℝ := fun t => ‖expPolyCentered a N t‖ ^ 2
  let f' : ℝ → ℝ := fun t =>
    2 * ((expPolyCentered a N t).re * (expPolyCenteredDeriv a N t).re +
      (expPolyCentered a N t).im * (expPolyCenteredDeriv a N t).im)
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := fun t =>
    hasDerivAt_norm_sq_complex (hasDerivAt_expPolyCentered a N t)
  have hS_cont : Continuous (expPolyCentered a N) := by
    unfold expPolyCentered eChar; fun_prop
  have hS'_cont : Continuous (expPolyCenteredDeriv a N) := by
    unfold expPolyCenteredDeriv eChar; fun_prop
  have hf_cont : Continuous f := by
    unfold f; fun_prop
  have hf'_cont : Continuous f' := by
    unfold f'
    have hre1 : Continuous (fun t => (expPolyCentered a N t).re) := Complex.continuous_re.comp hS_cont
    have him1 : Continuous (fun t => (expPolyCentered a N t).im) := Complex.continuous_im.comp hS_cont
    have hre2 : Continuous (fun t => (expPolyCenteredDeriv a N t).re) := Complex.continuous_re.comp hS'_cont
    have him2 : Continuous (fun t => (expPolyCenteredDeriv a N t).im) := Complex.continuous_im.comp hS'_cont
    fun_prop
  have hf_per : Function.Periodic f 1 := by
    intro t
    change ‖expPolyCentered a N (t + 1)‖ ^ 2 = ‖expPolyCentered a N t‖ ^ 2
    rw [norm_expPolyCentered_eq, norm_expPolyCentered_eq]
    congr 2
    unfold expPoly
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_add, mul_one, eChar_add, eChar_nat, mul_one]
  have habs_f'_per : Function.Periodic (fun t => |f' t|) 1 := by
    intro t
    -- expPolyCentered (t + 1) = eChar (-((N+1)/2)) * expPolyCentered t, same factor for deriv!
    let ζ : ℂ := eChar (-(((N : ℝ) + 1) / 2))
    have hζ_norm : ‖ζ‖ = 1 := eChar_norm _
    have hS1 : expPolyCentered a N (t + 1) = ζ * expPolyCentered a N t := by
      unfold expPolyCentered
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg : ((n : ℝ) - ((N : ℝ) + 1) / 2) * (t + 1) =
          -(((N : ℝ) + 1) / 2) + ((n : ℝ) - ((N : ℝ) + 1) / 2) * t + (n : ℤ) := by
        push_cast; ring
      rw [harg, eChar_add_int, eChar_add]
      simp only [ζ]; ring
    have hS'1 : expPolyCenteredDeriv a N (t + 1) = ζ * expPolyCenteredDeriv a N t := by
      unfold expPolyCenteredDeriv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg : ((n : ℝ) - ((N : ℝ) + 1) / 2) * (t + 1) =
          -(((N : ℝ) + 1) / 2) + ((n : ℝ) - ((N : ℝ) + 1) / 2) * t + (n : ℤ) := by
        push_cast; ring
      rw [harg, eChar_add_int, eChar_add]
      simp only [ζ]; ring
    have hinner : ∀ u v : ℂ, (ζ * u).re * (ζ * v).re + (ζ * u).im * (ζ * v).im =
        u.re * v.re + u.im * v.im := by
      intro u v
      have h1 : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
        have := Complex.sq_norm ζ
        rw [hζ_norm, one_pow, Complex.normSq_apply] at this
        linarith
      simp only [Complex.mul_re, Complex.mul_im]
      linear_combination (u.re * v.re + u.im * v.im) * h1
    show |f' (t + 1)| = |f' t|
    simp only [f', hS1, hS'1, hinner]
  -- Apply Sobolev at each α ∈ P
  have hstep1 : ∑ α ∈ P, ‖expPoly a N α‖ ^ 2 ≤
      (1 / δ) * (∑ α ∈ P, ∫ t in (α - δ / 2)..(α + δ / 2), f t) +
      (1 / 2) * (∑ α ∈ P, ∫ t in (α - δ / 2)..(α + δ / 2), |f' t|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [← norm_expPolyCentered_eq]
    exact gallagher_sobolev hf_deriv hf'_cont α hδ
  have hper1 := sum_integral_periodic_wellSpaced' hf_cont (fun t => sq_nonneg _) hf_per P hδ hδ1 hP_sep
  have hper2 := sum_integral_periodic_wellSpaced' (continuous_abs.comp hf'_cont)
    (fun t => abs_nonneg _) habs_f'_per P hδ hδ1 hP_sep
  -- Bound |f'(t)| ≤ π N ‖S(t)‖^2 + (π N)⁻¹ ‖S'(t)‖^2 via AM-GM
  have hpiN_pos : 0 < Real.pi * (N : ℝ) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    exact mul_pos Real.pi_pos hNpos
  have hf'_amgm : ∀ t : ℝ, |f' t| ≤
      (Real.pi * (N : ℝ)) * ‖expPolyCentered a N t‖ ^ 2 +
      (Real.pi * (N : ℝ))⁻¹ * ‖expPolyCenteredDeriv a N t‖ ^ 2 := by
    intro t
    have hcs : |f' t| ≤ 2 * ‖expPolyCentered a N t‖ * ‖expPolyCenteredDeriv a N t‖ := by
      unfold f'
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_re_mul_add_im_mul_le_norm_mul _ _) (by norm_num)
    have hsq := sq_nonneg ((Real.pi * (N : ℝ)) * ‖expPolyCentered a N t‖ - ‖expPolyCenteredDeriv a N t‖)
    have hdiv := div_nonneg hsq hpiN_pos.le
    have hkey : 2 * ‖expPolyCentered a N t‖ * ‖expPolyCenteredDeriv a N t‖ ≤
        (Real.pi * (N : ℝ)) * ‖expPolyCentered a N t‖ ^ 2 +
        (Real.pi * (N : ℝ))⁻¹ * ‖expPolyCenteredDeriv a N t‖ ^ 2 := by
      have : ((Real.pi * (N : ℝ)) * ‖expPolyCentered a N t‖ - ‖expPolyCenteredDeriv a N t‖) ^ 2 /
          (Real.pi * (N : ℝ)) =
        (Real.pi * (N : ℝ)) * ‖expPolyCentered a N t‖ ^ 2 +
        (Real.pi * (N : ℝ))⁻¹ * ‖expPolyCenteredDeriv a N t‖ ^ 2 -
        2 * ‖expPolyCentered a N t‖ * ‖expPolyCenteredDeriv a N t‖ := by
        field_simp [hpiN_pos.ne']
        ring
      linarith
    linarith
  have hint_f' : ∫ t in (0 : ℝ)..1, |f' t| ≤
      (Real.pi * (N : ℝ)) * (∫ t in (0 : ℝ)..1, ‖expPolyCentered a N t‖ ^ 2) +
      (Real.pi * (N : ℝ))⁻¹ * (∫ t in (0 : ℝ)..1, ‖expPolyCenteredDeriv a N t‖ ^ 2) := by
    have h0_int : IntervalIntegrable (fun t => |f' t|) volume 0 1 :=
      (continuous_abs.comp hf'_cont).intervalIntegrable 0 1
    have h1_int : IntervalIntegrable (fun t => (Real.pi * (N : ℝ)) * ‖expPolyCentered a N t‖ ^ 2) volume 0 1 :=
      (hf_cont.const_mul _).intervalIntegrable 0 1
    have h2_int : IntervalIntegrable (fun t => (Real.pi * (N : ℝ))⁻¹ * ‖expPolyCenteredDeriv a N t‖ ^ 2) volume 0 1 :=
      ((hS'_cont.norm.pow 2).const_mul _).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      h0_int (h1_int.add h2_int) (fun t _ => hf'_amgm t)
    rw [intervalIntegral.integral_add h1_int h2_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact hmono
  -- Parseval for S and S'
  have hparseval_S : ∫ t in (0 : ℝ)..1, ‖expPolyCentered a N t‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    integral_norm_sq_expSum a N (((N : ℝ) + 1) / 2)
  have hparseval_S' : ∫ t in (0 : ℝ)..1, ‖expPolyCenteredDeriv a N t‖ ^ 2 ≤
      (Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    let b : ℕ → ℂ := fun n =>
      (2 * Real.pi * Complex.I * (((n : ℝ) - ((N : ℝ) + 1) / 2 : ℝ) : ℂ)) * a n
    have hEq := integral_norm_sq_expSum b N (((N : ℝ) + 1) / 2)
    have hEq' : ∫ t in (0 : ℝ)..1, ‖expPolyCenteredDeriv a N t‖ ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
      simpa [expPolyCenteredDeriv, b] using hEq
    rw [hEq', Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
    have habs : |(n : ℝ) - ((N : ℝ) + 1) / 2| ≤ (N : ℝ) / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hbn : ‖b n‖ = 2 * Real.pi * |(n : ℝ) - ((N : ℝ) + 1) / 2| * ‖a n‖ := by
      simp only [b, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    rw [hbn, mul_pow]
    have hcoef : (2 * Real.pi * |(n : ℝ) - ((N : ℝ) + 1) / 2|) ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 := by
      have hle : 2 * Real.pi * |(n : ℝ) - ((N : ℝ) + 1) / 2| ≤ Real.pi * (N : ℝ) := by
        nlinarith [Real.pi_pos]
      have hnn : 0 ≤ 2 * Real.pi * |(n : ℝ) - ((N : ℝ) + 1) / 2| := by positivity
      exact pow_le_pow_left₀ hnn hle 2
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hint_f'_bound : ∫ t in (0 : ℝ)..1, |f' t| ≤
      2 * (Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hparseval_S' (inv_nonneg.mpr hpiN_pos.le)
    have hsimp : (Real.pi * (N : ℝ))⁻¹ * ((Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) =
        (Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
      field_simp [hpiN_pos.ne']
    rw [hsimp] at h1
    rw [hparseval_S] at hint_f'
    linarith
  have hper1' : (1 / δ) * (∑ α ∈ P, ∫ t in (α - δ / 2)..(α + δ / 2), f t) ≤
      (1 / δ) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
    rw [← hparseval_S]
    exact mul_le_mul_of_nonneg_left hper1 (by positivity)
  have hper2' : (1 / 2) * (∑ α ∈ P, ∫ t in (α - δ / 2)..(α + δ / 2), |f' t|) ≤
      (Real.pi * (N : ℝ)) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_left (le_trans hper2 hint_f'_bound) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have heq : (1 / 2 : ℝ) * (2 * (Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) =
        (Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    exact h.trans_eq heq
  have hadd_eq : (1 / δ + Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 =
      (1 / δ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 +
      (Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
  rw [hadd_eq]
  exact le_trans hstep1 (add_le_add hper1' hper2')

/-- **Gallagher's Analytic Large Sieve (1967)** over Farey fractions `a / q` (`1 ≤ q ≤ Q`,
`0 ≤ a < q`, `gcd(a, q) = 1`). -/
theorem analytic_large_sieve_gallagher (a : ℕ → ℂ) (N Q : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q,
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖expPoly a N ((r : ℝ) / (q : ℝ))‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 Q).biUnion fun q =>
      ((Finset.range q).filter (fun r => Nat.Coprime r q)).map
        ⟨fun r => (q, r), fun _ _ h => (Prod.mk.inj h).2⟩
  let toReal : ℕ × ℕ → ℝ := fun qr => (qr.2 : ℝ) / (qr.1 : ℝ)
  have hinj : Set.InjOn toReal (pairs : Set (ℕ × ℕ)) := by
    intro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
    simp only [pairs, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
      Finset.mem_filter, Finset.mem_range, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨_, ⟨hq₁, _⟩, _, ⟨hr₁lt, hcop₁⟩, rfl, rfl⟩
    rcases h₂ with ⟨_, ⟨hq₂, _⟩, _, ⟨hr₂lt, hcop₂⟩, rfl, rfl⟩
    simp only [toReal] at heq
    have hq₁pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (by omega)
    have hq₂pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (by omega)
    have hcrossR : (r₁ : ℝ) * (q₂ : ℝ) = (r₂ : ℝ) * (q₁ : ℝ) :=
      (div_eq_div_iff hq₁pos.ne' hq₂pos.ne').mp heq
    have hcross : r₁ * q₂ = r₂ * q₁ := by exact_mod_cast hcrossR
    have hq₁_dvd : q₁ ∣ q₂ := by
      have : q₁ ∣ r₁ * q₂ := ⟨r₂, by linarith⟩
      exact hcop₁.symm.dvd_of_dvd_mul_left this
    have hq₂_dvd : q₂ ∣ q₁ := by
      have : q₂ ∣ r₂ * q₁ := ⟨r₁, by linarith⟩
      exact hcop₂.symm.dvd_of_dvd_mul_left this
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hq₁_dvd hq₂_dvd
    subst hqeq
    have hreq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) hcross
    subst hreq
    rfl
  let P : Finset ℝ := pairs.image toReal
  have hsum_eq : ∑ q ∈ Finset.Icc 1 Q,
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖expPoly a N ((r : ℝ) / (q : ℝ))‖ ^ 2 =
      ∑ α ∈ P, ‖expPoly a N α‖ ^ 2 := by
    rw [Finset.sum_image hinj]
    unfold pairs
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_map]
      rfl
    · intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
      rcases hx₁ with ⟨_, _, rfl⟩
      rcases hx₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hsum_eq]
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
    exact div_le_one_of_le₀ this (by positivity)
  have hsep : ∀ α ∈ P, ∀ β ∈ P, α < β → δ ≤ β - α ∧ δ ≤ 1 - (β - α) := by
    intro α hα β hβ hlt
    rcases Finset.mem_image.mp hα with ⟨⟨q₁, r₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp hβ with ⟨⟨q₂, r₂⟩, h₂, rfl⟩
    simp only [pairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
      Finset.mem_filter, Finset.mem_range, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨_, ⟨hq₁1, hq₁Q⟩, _, ⟨hr₁lt, _⟩, rfl, rfl⟩
    rcases h₂ with ⟨_, ⟨hq₂1, hq₂Q⟩, _, ⟨hr₂lt, _⟩, rfl, rfl⟩
    simp only [toReal] at hlt ⊢
    have hq₁pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (by omega)
    have hq₂pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (by omega)
    have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₁Q
      have h2 : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₂Q
      nlinarith
    have hdiff_nat : r₁ * q₂ < r₂ * q₁ := by
      have hR : (r₁ : ℝ) * (q₂ : ℝ) < (r₂ : ℝ) * (q₁ : ℝ) :=
        (div_lt_div_iff₀ hq₁pos hq₂pos).mp hlt
      exact_mod_cast hR
    have hnum1 : (1 : ℝ) ≤ (r₂ : ℝ) * (q₁ : ℝ) - (r₁ : ℝ) * (q₂ : ℝ) := by
      have : r₁ * q₂ + 1 ≤ r₂ * q₁ := hdiff_nat
      have hR : (r₁ : ℝ) * (q₂ : ℝ) + 1 ≤ (r₂ : ℝ) * (q₁ : ℝ) := by exact_mod_cast this
      linarith
    have hnum2 : (1 : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) - ((r₂ : ℝ) * (q₁ : ℝ) - (r₁ : ℝ) * (q₂ : ℝ)) := by
      have h1 : q₁ * (q₂ - r₂) ≥ 1 := by
        have : 1 ≤ q₂ - r₂ := by omega
        exact Nat.mul_pos (by omega) this
      have h2 : q₁ * (q₂ - r₂) + r₁ * q₂ ≥ 1 := by omega
      have h2R : (q₁ : ℝ) * ((q₂ : ℝ) - (r₂ : ℝ)) + (r₁ : ℝ) * (q₂ : ℝ) ≥ 1 := by
        have : (q₂ - r₂ : ℕ) = (q₂ : ℝ) - (r₂ : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hr₂lt)]
        have hcast : (1 : ℝ) ≤ ((q₁ * (q₂ - r₂) + r₁ * q₂ : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast [this] at hcast
        linarith
      linarith
    have hqprod_pos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) := mul_pos hq₁pos hq₂pos
    constructor
    · have heq1 : (r₂ : ℝ) / (q₂ : ℝ) - (r₁ : ℝ) / (q₁ : ℝ) =
          ((r₂ : ℝ) * (q₁ : ℝ) - (r₁ : ℝ) * (q₂ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
        field_simp [hq₁pos.ne', hq₂pos.ne']
      rw [heq1]
      calc δ = 1 / (Q : ℝ) ^ 2 := rfl
        _ ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) := one_div_le_one_div_of_le hqprod_pos hprod_le
        _ ≤ ((r₂ : ℝ) * (q₁ : ℝ) - (r₁ : ℝ) * (q₂ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          div_le_div_of_nonneg_right hnum1 hqprod_pos.le
    · have heq2 : 1 - ((r₂ : ℝ) / (q₂ : ℝ) - (r₁ : ℝ) / (q₁ : ℝ)) =
          ((q₁ : ℝ) * (q₂ : ℝ) - ((r₂ : ℝ) * (q₁ : ℝ) - (r₁ : ℝ) * (q₂ : ℝ))) /
            ((q₁ : ℝ) * (q₂ : ℝ)) := by
        field_simp [hq₁pos.ne', hq₂pos.ne']
      rw [heq2]
      calc δ = 1 / (Q : ℝ) ^ 2 := rfl
        _ ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) := one_div_le_one_div_of_le hqprod_pos hprod_le
        _ ≤ ((q₁ : ℝ) * (q₂ : ℝ) - ((r₂ : ℝ) * (q₁ : ℝ) - (r₁ : ℝ) * (q₂ : ℝ))) /
            ((q₁ : ℝ) * (q₂ : ℝ)) :=
          div_le_div_of_nonneg_right hnum2 hqprod_pos.le
  have hmain := analytic_large_sieve_wellSpaced a N hN P hδ hδ1 hsep
  have hinv : 1 / δ = (Q : ℝ) ^ 2 := by simp [δ]
  rwa [hinv] at hmain

/-! ### 4. Montgomery's Local Prime Sieve and Squarefree Multiplicative Induction -/

/-- Discrete orthogonality mod `m > 0`:
`∑_{a=0}^{m-1} e(k a / m) = m` if `m ∣ k`, else `0`. -/
theorem sum_eChar_div_eq (m : ℕ) (hm : 0 < m) (k : ℤ) :
    ∑ a ∈ Finset.range m, eChar ((k : ℝ) * (a : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ k then (m : ℂ) else 0 := by
  let ζ : ℂ := eChar ((k : ℝ) / (m : ℝ))
  have hterm : ∀ a : ℕ, eChar ((k : ℝ) * (a : ℝ) / (m : ℝ)) = ζ ^ a := by
    intro a
    rw [eChar_pow_nat]
    congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      simp only [ζ]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have harg : (((m : ℤ) * q : ℤ) : ℝ) / (m : ℝ) = (q : ℝ) := by
        push_cast; field_simp [hm_ne]
      rw [harg]
      exact eChar_int q
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1
      have harg : ∃ q : ℤ, (2 : ℂ) * Real.pi * Complex.I * (((k : ℝ) / (m : ℝ) : ℝ) : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        exact Complex.exp_eq_one_iff.mp h1
      rcases harg with ⟨q, hq⟩
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (((k : ℝ) / (m : ℝ) : ℝ) : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2piI
        rw [hq]; ring
      have hdivR : (k : ℝ) / (m : ℝ) = (q : ℝ) := by exact_mod_cast hdiv
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have hkR : (k : ℝ) = (m : ℝ) * (q : ℝ) := by
        have := (div_eq_iff hmR).mp hdivR; linarith
      have hkZ : k = (m : ℤ) * q := by exact_mod_cast hkR
      exact hdvd ⟨q, hkZ⟩
    have hζm : ζ ^ m = 1 := by
      rw [eChar_pow_nat]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      have harg : (m : ℝ) * ((k : ℝ) / (m : ℝ)) = (k : ℝ) := by field_simp [hmR]
      rw [harg]
      exact eChar_int k
    have hgeom := geom_sum_mul ζ m
    rw [hζm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Discrete Parseval modulo `ℓ > 0` for any finite set `A` and complex weights `b`. -/
theorem discrete_parseval_mod (ℓ : ℕ) [NeZero ℓ] (A : Finset ℕ) (b : ℕ → ℂ) :
    ∑ a ∈ Finset.range ℓ, ‖∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ))‖ ^ 2 =
      (ℓ : ℝ) * ∑ r : ZMod ℓ, ‖∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod ℓ) = r), b n‖ ^ 2 := by
  have hℓpos : 0 < ℓ := NeZero.pos ℓ
  have hlhs : (∑ a ∈ Finset.range ℓ,
        ‖∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ))‖ ^ 2 : ℝ) =
      (∑ a ∈ Finset.range ℓ,
        (∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ))) *
        starRingEnd ℂ (∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ)))).re := by
    simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hlhs]
  have hexpand : ∑ a ∈ Finset.range ℓ,
        (∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ))) *
        starRingEnd ℂ (∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ))) =
      ∑ m ∈ A, ∑ n ∈ A, b m * starRingEnd ℂ (b n) *
        (if (ℓ : ℤ) ∣ ((m : ℤ) - (n : ℤ)) then (ℓ : ℂ) else 0) := by
    calc _ = ∑ a ∈ Finset.range ℓ, ∑ m ∈ A, ∑ n ∈ A,
            b m * starRingEnd ℂ (b n) *
              eChar ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (a : ℝ) / (ℓ : ℝ)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [map_mul, conj_eChar]
          have harg : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (a : ℝ) / (ℓ : ℝ) =
              (m : ℝ) * (a : ℝ) / (ℓ : ℝ) + -((n : ℝ) * (a : ℝ) / (ℓ : ℝ)) := by
            push_cast; ring
          rw [harg, eChar_add]
          ring
      _ = ∑ m ∈ A, ∑ n ∈ A, ∑ a ∈ Finset.range ℓ,
            b m * starRingEnd ℂ (b n) *
              eChar ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * (a : ℝ) / (ℓ : ℝ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.mul_sum, sum_eChar_div_eq ℓ hℓpos ((m : ℤ) - (n : ℤ))]
  rw [hexpand]
  -- Now expand RHS similarly
  have hrhs : (ℓ : ℝ) * ∑ r : ZMod ℓ, ‖∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod ℓ) = r), b n‖ ^ 2 =
      ((ℓ : ℂ) * ∑ r : ZMod ℓ,
        (∑ m ∈ A.filter (fun (m : ℕ) => (m : ZMod ℓ) = r), b m) *
        starRingEnd ℂ (∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod ℓ) = r), b n)).re := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [hrhs]
  congr 1
  rw [Finset.mul_sum]
  have h1 : ∀ r : ZMod ℓ,
      (ℓ : ℂ) * ((∑ m ∈ A.filter (fun (m : ℕ) => (m : ZMod ℓ) = r), b m) *
        starRingEnd ℂ (∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod ℓ) = r), b n)) =
      ∑ m ∈ A, ∑ n ∈ A, if (m : ZMod ℓ) = r ∧ (n : ZMod ℓ) = r then
        b m * starRingEnd ℂ (b n) * (ℓ : ℂ) else 0 := by
    intro r
    rw [map_sum, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hm : (m : ZMod ℓ) = r <;> by_cases hn : (n : ZMod ℓ) = r <;> simp [hm, hn, mul_comm, mul_left_comm]
  simp_rw [h1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hdvd_iff : (ℓ : ℤ) ∣ ((m : ℤ) - (n : ℤ)) ↔ (m : ZMod ℓ) = (n : ZMod ℓ) := by
    rw [← sub_eq_zero, show ((m : ZMod ℓ) - (n : ZMod ℓ)) = (((m : ℤ) - (n : ℤ) : ℤ) : ZMod ℓ) by push_cast; rfl,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hmn : (m : ZMod ℓ) = (n : ZMod ℓ)
  · rw [if_pos (hdvd_iff.mpr hmn)]
    rw [Finset.sum_eq_single (m : ZMod ℓ)]
    · simp [hmn]
    · intro r _ hrm
      simp [Ne.symm hrm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [if_neg (mt hdvd_iff.mp hmn), mul_zero]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hmn
    · rfl

/-- **Montgomery's Local Prime Sieve Inequality**: if `A` avoids `Ω ⊆ ZMod ℓ` of size `ω < ℓ`,
then for ANY complex weights `b : ℕ → ℂ`,
`∑_{a=1}^{ℓ-1} ‖∑_{n ∈ A} b n e(n a / ℓ)‖^2 ≥ (ω / (ℓ - ω)) * ‖∑_{n ∈ A} b n‖^2`. -/
theorem local_prime_sieve_lower (ℓ : ℕ) [NeZero ℓ] (A : Finset ℕ) (b : ℕ → ℂ)
    (Ω : Finset (ZMod ℓ)) (havoid : ∀ n ∈ A, (n : ZMod ℓ) ∉ Ω) (hsmall : Ω.card < ℓ) :
    ((Ω.card : ℝ) / ((ℓ : ℝ) - (Ω.card : ℝ))) * ‖∑ n ∈ A, b n‖ ^ 2 ≤
      ∑ a ∈ Finset.Ico 1 ℓ, ‖∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ))‖ ^ 2 := by
  have hℓpos : 0 < ℓ := NeZero.pos ℓ
  have hparseval := discrete_parseval_mod ℓ A b
  -- Split range ℓ into {0} and Ico 1 ℓ
  have hsplit : ∑ a ∈ Finset.range ℓ, ‖∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ))‖ ^ 2 =
      ‖∑ n ∈ A, b n‖ ^ 2 +
        ∑ a ∈ Finset.Ico 1 ℓ, ‖∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ))‖ ^ 2 := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hℓpos]
    congr 1
    simp [eChar_zero]
  -- Partition A by residue classes in Ωᶜ
  let B : ZMod ℓ → ℂ := fun r => ∑ n ∈ A.filter (fun (n : ℕ) => (n : ZMod ℓ) = r), b n
  have hB_zero : ∀ r ∈ Ω, B r = 0 := by
    intro r hr
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Finset.mem_filter] at hn
    exact absurd (hn.2 ▸ hr) (havoid n hn.1)
  have hsum_B : ∑ n ∈ A, b n = ∑ r ∈ Ωᶜ, B r := by
    have hfull : ∑ n ∈ A, b n = ∑ r : ZMod ℓ, B r := by
      unfold B
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun (n : ℕ) => (n : ZMod ℓ)) (fun _ _ => Finset.mem_univ _)]
    rw [hfull]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
    rw [Finset.mem_compl, not_not] at hr
    exact hB_zero r hr
  -- Cauchy-Schwarz on Ωᶜ
  have hcs : ‖∑ n ∈ A, b n‖ ^ 2 ≤ ((Ωᶜ).card : ℝ) * ∑ r ∈ Ωᶜ, ‖B r‖ ^ 2 := by
    have h1 : ‖∑ n ∈ A, b n‖ ≤ ∑ r ∈ Ωᶜ, ‖B r‖ := by
      rw [hsum_B]; exact norm_sum_le _ _
    have h2 : ‖∑ n ∈ A, b n‖ ^ 2 ≤ (∑ r ∈ Ωᶜ, ‖B r‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact le_trans h2 (sq_sum_le_card_mul_sum_sq)
  have hcard_compl : ((Ωᶜ).card : ℝ) = (ℓ : ℝ) - (Ω.card : ℝ) := by
    have hc := Finset.card_compl Ω
    rw [ZMod.card] at hc
    rw [hc, Nat.cast_sub (le_of_lt hsmall)]
  have hsum_le : ∑ r ∈ Ωᶜ, ‖B r‖ ^ 2 ≤ ∑ r : ZMod ℓ, ‖B r‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have hden_pos : (0 : ℝ) < (ℓ : ℝ) - (Ω.card : ℝ) := by
    have : (Ω.card : ℝ) < (ℓ : ℝ) := by exact_mod_cast hsmall
    linarith
  have hkey : ((ℓ : ℝ) / ((ℓ : ℝ) - (Ω.card : ℝ))) * ‖∑ n ∈ A, b n‖ ^ 2 ≤
      (ℓ : ℝ) * ∑ r : ZMod ℓ, ‖B r‖ ^ 2 := by
    have h1 : ‖∑ n ∈ A, b n‖ ^ 2 ≤ ((ℓ : ℝ) - (Ω.card : ℝ)) * ∑ r : ZMod ℓ, ‖B r‖ ^ 2 := by
      rw [← hcard_compl]
      exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    have h2 : ‖∑ n ∈ A, b n‖ ^ 2 / ((ℓ : ℝ) - (Ω.card : ℝ)) ≤ ∑ r : ZMod ℓ, ‖B r‖ ^ 2 :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg ℓ)
    calc ((ℓ : ℝ) / ((ℓ : ℝ) - (Ω.card : ℝ))) * ‖∑ n ∈ A, b n‖ ^ 2
        = (ℓ : ℝ) * (‖∑ n ∈ A, b n‖ ^ 2 / ((ℓ : ℝ) - (Ω.card : ℝ))) := by ring
      _ ≤ (ℓ : ℝ) * ∑ r : ZMod ℓ, ‖B r‖ ^ 2 := h3
  have hfrac : (ℓ : ℝ) / ((ℓ : ℝ) - (Ω.card : ℝ)) - 1 =
      (Ω.card : ℝ) / ((ℓ : ℝ) - (Ω.card : ℝ)) := by
    field_simp [hden_pos.ne']
    ring
  rw [← hparseval, hsplit] at hkey
  have : ((ℓ : ℝ) / ((ℓ : ℝ) - (Ω.card : ℝ)) - 1) * ‖∑ n ∈ A, b n‖ ^ 2 ≤
      ∑ a ∈ Finset.Ico 1 ℓ, ‖∑ n ∈ A, b n * eChar ((n : ℝ) * (a : ℝ) / (ℓ : ℝ))‖ ^ 2 := by
    linarith
  rwa [hfrac] at this

/-- CRT bijection for coprime moduli `ℓ, d`: reduced residues mod `ℓ * d` biject with pairs of
reduced residues mod `ℓ` and mod `d` via `(a₁, a₂) ↦ (a₁ * d + a₂ * ℓ) % (ℓ * d)`. -/
theorem sum_reduced_mul_coprime {ℓ d : ℕ} (hℓ : 0 < ℓ) (hd : 0 < d) (hcop : Nat.Coprime ℓ d)
    (f : ℝ → ℝ) (hf_per : Function.Periodic f 1) :
    ∑ a ∈ (Finset.range (ℓ * d)).filter (fun a => Nat.Coprime a (ℓ * d)),
        f ((a : ℝ) / ((ℓ * d : ℕ) : ℝ)) =
      ∑ a₂ ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
        ∑ a₁ ∈ (Finset.range ℓ).filter (fun a => Nat.Coprime a ℓ),
          f ((a₂ : ℝ) / (d : ℝ) + (a₁ : ℝ) / (ℓ : ℝ)) := by
  let Sℓ := (Finset.range ℓ).filter (fun a => Nat.Coprime a ℓ)
  let Sd := (Finset.range d).filter (fun a => Nat.Coprime a d)
  let Sℓd := (Finset.range (ℓ * d)).filter (fun a => Nat.Coprime a (ℓ * d))
  let φ : ℕ × ℕ → ℕ := fun p => (p.2 * d + p.1 * ℓ) % (ℓ * d)
  have hℓd_pos : 0 < ℓ * d := Nat.mul_pos hℓ hd
  have hmaps : ∀ p ∈ Sd ×ˢ Sℓ, φ p ∈ Sℓd := by
    intro ⟨a₂, a₁⟩ hp
    simp only [Finset.mem_product, Sd, Sℓ, Finset.mem_filter, Finset.mem_range] at hp
    simp only [Sℓd, Finset.mem_filter, Finset.mem_range, φ]
    refine ⟨Nat.mod_lt _ hℓd_pos, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
    refine Nat.Coprime.mul_right ?_ ?_
    · -- Coprime (a₁ * d + a₂ * ℓ) ℓ
      have h1 : Nat.Coprime (a₁ * d) ℓ := hp.2.2.mul_left hcop.symm
      simpa [add_comm] using (Nat.coprime_mul_right_add_left (a₁ * d) ℓ a₂).mpr h1
    · -- Coprime (a₁ * d + a₂ * ℓ) d
      have h2 : Nat.Coprime (a₂ * ℓ) d := hp.1.2.mul_left hcop
      exact (Nat.coprime_mul_right_add_left (a₂ * ℓ) d a₁).mpr h2
  have hinj : Set.InjOn φ ((Sd ×ˢ Sℓ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨a₂, a₁⟩ hp ⟨b₂, b₁⟩ hq heq
    simp only [Finset.mem_coe, Finset.mem_product, Sd, Sℓ, Finset.mem_filter, Finset.mem_range] at hp hq
    simp only [φ] at heq
    have hmod_ℓ : (a₁ * d + a₂ * ℓ) % ℓ = (b₁ * d + b₂ * ℓ) % ℓ := by
      have h1 := congrArg (· % ℓ) heq
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right ℓ d), Nat.mod_mod_of_dvd _ (dvd_mul_right ℓ d)] at h1
    have hmod_d : (a₁ * d + a₂ * ℓ) % d = (b₁ * d + b₂ * ℓ) % d := by
      have h1 := congrArg (· % d) heq
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left d ℓ), Nat.mod_mod_of_dvd _ (dvd_mul_left d ℓ)] at h1
    simp only [Nat.add_mul_mod_self_right] at hmod_ℓ
    simp only [Nat.mul_add_mod_self_right] at hmod_d
    have ha₁_eq : a₁ = b₁ := by
      have hcong : a₁ * d ≡ b₁ * d [MOD ℓ] := hmod_ℓ
      have hcancel : a₁ ≡ b₁ [MOD ℓ] := Nat.ModEq.cancel_right_of_coprime hcop hcong
      change a₁ % ℓ = b₁ % ℓ at hcancel
      rwa [Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hq.2.1] at hcancel
    have ha₂_eq : a₂ = b₂ := by
      have hcong : a₂ * ℓ ≡ b₂ * ℓ [MOD d] := hmod_d
      have hcancel : a₂ ≡ b₂ [MOD d] := Nat.ModEq.cancel_right_of_coprime hcop.symm hcong
      change a₂ % d = b₂ % d at hcancel
      rwa [Nat.mod_eq_of_lt hp.1.1, Nat.mod_eq_of_lt hq.1.1] at hcancel
    exact Prod.ext ha₂_eq ha₁_eq
  have hcard_eq : (Sd ×ˢ Sℓ).card = Sℓd.card := by
    rw [Finset.card_product]
    have htot : ∀ n, ((Finset.range n).filter (fun a => Nat.Coprime a n)).card = Nat.totient n := by
      intro n
      unfold Nat.totient
      congr 1; ext a; simp [Nat.coprime_comm]
    rw [htot, htot, htot, Nat.totient_mul hcop, mul_comm]
  have himg : (Sd ×ˢ Sℓ).image φ = Sℓd := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps) ?_
    rw [Finset.card_image_of_injOn hinj, hcard_eq]
  change ∑ a ∈ Sℓd, _ = _
  rw [← himg, Finset.sum_image hinj, Finset.sum_product]
  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
  have hdiv_mod : (φ (a₂, a₁) : ℝ) / ((ℓ * d : ℕ) : ℝ) +
      (((a₁ * d + a₂ * ℓ) / (ℓ * d) : ℕ) : ℝ) =
      (a₂ : ℝ) / (d : ℝ) + (a₁ : ℝ) / (ℓ : ℝ) := by
    have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hℓ)
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    have hdiv := Nat.mod_add_div (a₁ * d + a₂ * ℓ) (ℓ * d)
    have hdivR : ((φ (a₂, a₁) : ℕ) : ℝ) + ((ℓ * d : ℕ) : ℝ) * (((a₁ * d + a₂ * ℓ) / (ℓ * d) : ℕ) : ℝ) =
        (a₁ : ℝ) * (d : ℝ) + (a₂ : ℝ) * (ℓ : ℝ) := by
      have : ((a₁ * d + a₂ * ℓ) % (ℓ * d) + (ℓ * d) * ((a₁ * d + a₂ * ℓ) / (ℓ * d)) : ℕ) =
          a₁ * d + a₂ * ℓ := hdiv
      exact_mod_cast this
    push_cast at hdivR ⊢
    field_simp [hℓR, hdR]
    linarith
  have hper_nat : ∀ (x : ℝ) (k : ℕ), f (x + (k : ℝ)) = f x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, hf_per, ih]
  rw [← hdiv_mod, hper_nat]

/-- **Squarefree Multiplicative Sieve Lower Bound** (Montgomery 1968):
for squarefree `m ≥ 1` whose prime factors `ℓ ∣ m` avoid `Ω ℓ` of size `< ℓ`,
`∑_{0 ≤ a < m, gcd(a,m)=1} ‖∑_{n ∈ A} e(n a / m)‖^2 ≥ (∏_{ℓ ∈ m.primeFactors} h ℓ) * |A|^2`. -/
theorem squarefree_sieve_lower (A : Finset ℕ) (Ω : (ℓ : ℕ) → Finset (ZMod ℓ))
    (m : ℕ) (hm : 1 ≤ m) (hsq : Squarefree m)
    (havoid : ∀ ℓ ∈ m.primeFactors, ∀ n ∈ A, (n : ZMod ℓ) ∉ Ω ℓ)
    (hsmall : ∀ ℓ ∈ m.primeFactors, (Ω ℓ).card < ℓ) :
    (∏ ℓ ∈ m.primeFactors, ((Ω ℓ).card : ℝ) / ((ℓ : ℝ) - ((Ω ℓ).card : ℝ))) * (A.card : ℝ) ^ 2 ≤
      ∑ a ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
        ‖∑ n ∈ A, eChar ((n : ℝ) * (a : ℝ) / (m : ℝ))‖ ^ 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simp [eChar_zero, Nat.primeFactors_one]
    · have hge2 : 2 ≤ m := by omega
      let ℓ := m.minFac
      have hℓ_prime : ℓ.Prime := Nat.minFac_prime (by omega)
      have hℓ_dvd : ℓ ∣ m := Nat.minFac_dvd m
      let d := m / ℓ
      have hm_eq : m = ℓ * d := (Nat.mul_div_cancel' hℓ_dvd).symm
      have hd_pos : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h0 | hpos
        · rw [h0, mul_zero] at hm_eq; omega
        · exact hpos
      have hd_lt : d < m := by
        have := hℓ_prime.two_le
        nlinarith
      have hsq_d : Squarefree d := Squarefree.squarefree_of_dvd ⟨ℓ, by linarith⟩ hsq
      have hℓ_ndvd_d : ¬ ℓ ∣ d := by
        intro hℓd
        have hsq_dvd : ℓ * ℓ ∣ m := by rw [hm_eq]; exact Nat.mul_dvd_mul_left ℓ hℓd
        exact hℓ_prime.ne_one (Nat.isUnit_iff.mp (hsq ℓ hsq_dvd))
      have hcop_ℓd : Nat.Coprime ℓ d := hℓ_prime.coprime_iff_not_dvd.mpr hℓ_ndvd_d
      have hℓ_mem : ℓ ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ_prime, hℓ_dvd, by omega⟩
      have hd_sub : d.primeFactors ⊆ m.primeFactors :=
        Nat.primeFactors_mono ⟨ℓ, by linarith⟩ (by omega)
      have hpf_eq : m.primeFactors = insert ℓ d.primeFactors := by
        rw [hm_eq, Nat.primeFactors_mul (hℓ_prime.ne_zero) (by omega), hℓ_prime.primeFactors]
        simp
      have hℓ_notMem_d : ℓ ∉ d.primeFactors := fun h => hℓ_ndvd_d (Nat.dvd_of_mem_primeFactors h)
      have hprod_eq : (∏ q ∈ m.primeFactors, ((Ω q).card : ℝ) / ((q : ℝ) - ((Ω q).card : ℝ))) =
          (((Ω ℓ).card : ℝ) / ((ℓ : ℝ) - ((Ω ℓ).card : ℝ))) *
          (∏ q ∈ d.primeFactors, ((Ω q).card : ℝ) / ((q : ℝ) - ((Ω q).card : ℝ))) := by
        rw [hpf_eq, Finset.prod_insert hℓ_notMem_d]
      rw [hprod_eq, mul_assoc]
      have hih := ih d hd_lt hd_pos hsq_d
        (fun q hq => havoid q (hd_sub hq)) (fun q hq => hsmall q (hd_sub hq))
      have hℓ_hnn : 0 ≤ ((Ω ℓ).card : ℝ) / ((ℓ : ℝ) - ((Ω ℓ).card : ℝ)) := by
        have hlt : ((Ω ℓ).card : ℝ) < (ℓ : ℝ) := by exact_mod_cast hsmall ℓ hℓ_mem
        have hden : 0 < (ℓ : ℝ) - ((Ω ℓ).card : ℝ) := by linarith
        exact div_nonneg (Nat.cast_nonneg _) hden.le
      have hstep1 := mul_le_mul_of_nonneg_left hih hℓ_hnn
      -- Now apply CRT decomposition to the RHS
      let f_s : ℝ → ℝ := fun x => ‖∑ n ∈ A, eChar ((n : ℝ) * x)‖ ^ 2
      have hf_per : Function.Periodic f_s 1 := by
        intro x
        simp only [f_s]
        congr 2
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_add, mul_one, eChar_add, eChar_nat, mul_one]
      have hcrt : ∑ a ∈ (Finset.range m).filter (fun a => Nat.Coprime a m),
            ‖∑ n ∈ A, eChar ((n : ℝ) * (a : ℝ) / (m : ℝ))‖ ^ 2 =
          ∑ a₂ ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
            ∑ a₁ ∈ (Finset.range ℓ).filter (fun a => Nat.Coprime a ℓ),
              ‖∑ n ∈ A, eChar ((n : ℝ) * ((a₂ : ℝ) / (d : ℝ) + (a₁ : ℝ) / (ℓ : ℝ)))‖ ^ 2 := by
        have h1 := sum_reduced_mul_coprime hℓ_prime.pos (by omega : 0 < d) hcop_ℓd f_s hf_per
        rw [← hm_eq] at h1
        simpa only [f_s, mul_div_assoc] using h1
      rw [hcrt]
      refine le_trans hstep1 ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a₂ _ => ?_
      haveI : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
      -- For prime ℓ, {a₁ < ℓ : Coprime a₁ ℓ} = Ico 1 ℓ
      have hfilter_eq : (Finset.range ℓ).filter (fun a => Nat.Coprime a ℓ) = Finset.Ico 1 ℓ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hlt, hcop⟩
          refine ⟨?_, hlt⟩
          rcases Nat.eq_zero_or_pos a with rfl | hpos
          · simp [hℓ_prime.ne_one] at hcop
          · exact hpos
        · rintro ⟨h1, hlt⟩
          exact ⟨hlt, (hℓ_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h1 hlt)).symm⟩
      rw [hfilter_eq]
      let b : ℕ → ℂ := fun n => eChar ((n : ℝ) * (a₂ : ℝ) / (d : ℝ))
      have hlocal := local_prime_sieve_lower ℓ A b (Ω ℓ) (havoid ℓ hℓ_mem) (hsmall ℓ hℓ_mem)
      refine le_trans hlocal (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [b, ← eChar_add]
      congr 1; ring

/-! ### 5. Montgomery's Arithmetic Large Sieve (Main Theorem of this File) -/

theorem one_le_largeSieveDenom {Q : ℕ} (hQ : 1 ≤ Q) (ω : ℕ → ℕ)
    (hsmall : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → ω ℓ < ℓ) :
    1 ≤ largeSieveDenom Q ω := by
  unfold largeSieveDenom
  have h1mem : (1 : ℕ) ∈ (Finset.Icc 1 Q).filter Squarefree := by
    simp [hQ, squarefree_one]
  have hnn : ∀ m ∈ (Finset.Icc 1 Q).filter Squarefree,
      0 ≤ ∏ ℓ ∈ m.primeFactors, ((ω ℓ : ℝ) / ((ℓ : ℝ) - (ω ℓ : ℝ))) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    refine Finset.prod_nonneg fun ℓ hℓ => ?_
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
    have hℓle : ℓ ≤ Q := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hℓ)) hm.1.2
    have hlt : (ω ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast hsmall ℓ hℓp hℓle
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hsingle := Finset.single_le_sum hnn h1mem
  simpa [Nat.primeFactors_one] using hsingle

/-- **Montgomery's Arithmetic Large Sieve (1968)** (with Gallagher's constant `π N + Q^2`):
pure-kernel Lean 4, zero external hypotheses. -/
theorem montgomery_arithmetic_large_sieve
    (N Q : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (Ω : (ℓ : ℕ) → Finset (ZMod ℓ))
    (havoid : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → ∀ n ∈ A, (n : ZMod ℓ) ∉ Ω ℓ)
    (hsmall : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → (Ω ℓ).card < ℓ) :
    (A.card : ℝ) ≤
      (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) / largeSieveDenom Q (fun ℓ => (Ω ℓ).card) := by
  have hL_pos : 0 < largeSieveDenom Q (fun ℓ => (Ω ℓ).card) :=
    lt_of_lt_of_le zero_lt_one (one_le_largeSieveDenom hQ _ hsmall)
  rw [le_div_iff₀ hL_pos]
  by_cases hA0 : A.card = 0
  · rw [hA0, Nat.cast_zero, zero_mul]
    positivity
  · have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    -- Apply Gallagher's analytic large sieve to indicator a_n = 1_{n ∈ A}
    let a : ℕ → ℂ := fun n => if n ∈ A then 1 else 0
    have hana := analytic_large_sieve_gallagher a N Q hN hQ
    have hnorm_sum : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 = (A.card : ℝ) := by
      have h1 : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 = if n ∈ A then (1 : ℝ) else 0 := by
        intro n _; simp only [a]; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_boole]
      congr 2
      ext n
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hn => hA hn
    have hexp_eq : ∀ x : ℝ, expPoly a N x = ∑ n ∈ A, eChar ((n : ℝ) * x) := by
      intro x
      unfold expPoly
      have h1 : ∀ n ∈ Finset.Icc 1 N, a n * eChar ((n : ℝ) * x) =
          if n ∈ A then eChar ((n : ℝ) * x) else 0 := by
        intro n _; simp only [a]; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hn => hA hn
    rw [hnorm_sum] at hana
    simp_rw [hexp_eq] at hana
    -- Lower bound the sum over all q ≤ Q by the sum over squarefree m ≤ Q
    have hlower : (A.card : ℝ) ^ 2 * largeSieveDenom Q (fun ℓ => (Ω ℓ).card) ≤
        ∑ q ∈ Finset.Icc 1 Q,
          ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖∑ n ∈ A, eChar ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 := by
      unfold largeSieveDenom
      rw [Finset.mul_sum]
      calc ∑ m ∈ (Finset.Icc 1 Q).filter Squarefree,
            (A.card : ℝ) ^ 2 * ∏ ℓ ∈ m.primeFactors,
              (((Ω ℓ).card : ℝ) / ((ℓ : ℝ) - ((Ω ℓ).card : ℝ)))
          ≤ ∑ m ∈ (Finset.Icc 1 Q).filter Squarefree,
              ∑ r ∈ (Finset.range m).filter (fun r => Nat.Coprime r m),
                ‖∑ n ∈ A, eChar ((n : ℝ) * ((r : ℝ) / (m : ℝ)))‖ ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at hm
            rw [mul_comm]
            have hsq_lb := squarefree_sieve_lower A Ω m hm.1.1 hm.2
              (fun ℓ hℓ => havoid ℓ (Nat.prime_of_mem_primeFactors hℓ)
                (le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hℓ)) hm.1.2))
              (fun ℓ hℓ => hsmall ℓ (Nat.prime_of_mem_primeFactors hℓ)
                (le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hℓ)) hm.1.2))
            simpa only [mul_div_assoc] using hsq_lb
        _ ≤ ∑ q ∈ Finset.Icc 1 Q,
              ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                ‖∑ n ∈ A, eChar ((n : ℝ) * ((r : ℝ) / (q : ℝ)))‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hcomb : (A.card : ℝ) ^ 2 * largeSieveDenom Q (fun ℓ => (Ω ℓ).card) ≤
        ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * (A.card : ℝ) :=
      le_trans hlower hana
    have hcomb' : (A.card : ℝ) * ((A.card : ℝ) * largeSieveDenom Q (fun ℓ => (Ω ℓ).card)) ≤
        (A.card : ℝ) * (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left hcomb' hA_pos

end ErdosStrausTypeII
