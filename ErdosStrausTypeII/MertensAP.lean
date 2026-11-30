/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Complex.RealDeriv

import Mathlib.Tactic

/-!
# Mertens' First and Second Theorems in Arithmetic Progressions

Pure-kernel Lean 4 proofs (zero external hypotheses), built directly on Mathlib's
`DirichletCharacter.LFunction_ne_zero_of_one_le_re`, `LSeries_eq_mul_integral`,
`Chebyshev.psi_le_const_mul_self`, and `AbelSummation`:

1. Uniform character partial-sum bound `‖∑_{m=1}^n χ(m)‖ ≤ q` for nontrivial `χ (mod q)`.
2. Integral representation `LFunction χ 1 = ∫_{1}^{∞} S_χ(t) t^{-2} dt` and quantitative
   tail estimate `‖∑_{m=1}^N χ(m)/m - LFunction χ 1‖ ≤ 2 q / N`.
3. Uniform bound `‖∑_{n=1}^N χ(n) log n / n‖ ≤ 6 q`.
4. Von Mangoldt twist bound `‖∑_{d=1}^N χ(d) Λ(d) / d‖ ≤ C_χ` for every nontrivial `χ (mod q)`,
   via Dirichlet convolution `Λ * 1 = log`, Chebyshev's bound `ψ(x) ≤ (log 4 + 4) x`,
   and `L(χ, 1) ≠ 0`.
5. Principal Mertens' First Theorem `|∑_{d=1}^N Λ(d)/d - log N| ≤ C₀`.
6. **Mertens' First Theorem in AP** (`mertens_first_ap`):
   `∑_{p ≤ x, p ≡ a (q)} (log p) / p = (log x) / φ(q) + O_q(1)`.
7. **Mertens' Second Theorem in AP** (`mertens_second_ap`), by Abel summation:
   `∑_{p ≤ x, p ≡ a (q)} 1 / p = (log log x) / φ(q) + O_q(1)`.
8. Unweighted Mertens' theorems (`mertens_first_primes`, `mertens_second_primes`) as the `q = 1`
   specialization.
-/

@[expose] public section

namespace ErdosStrausTypeII

open Finset Filter MeasureTheory Complex ArithmeticFunction Chebyshev

open scoped Topology

/-! ### 1. Character Partial Sums and `L(χ, 1)` Tail Estimate -/

/-- The sum of a nontrivial Dirichlet character over `ZMod q` vanishes. -/
theorem sum_dirichletChar_eq_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ a : ZMod q, χ a = 0 := by
  have hex : ∃ u : (ZMod q)ˣ, χ u ≠ 1 := by
    by_contra hall
    push_neg at hall
    apply hχ
    ext u
    simpa [MulChar.one_apply u.isUnit] using hall u
  rcases hex with ⟨u, hu⟩
  have hmul : χ u * ∑ a : ZMod q, χ a = ∑ a : ZMod q, χ a := by
    rw [Finset.mul_sum]
    have hbij : Function.Bijective (fun a : ZMod q => (u : ZMod q) * a) :=
      (Units.mulLeft u).bijective
    simpa only [map_mul] using
      Fintype.sum_bijective (fun a : ZMod q => (u : ZMod q) * a) hbij
        (fun a => χ ((u : ZMod q) * a)) (fun a => χ a) (fun _ => rfl)
  have hsub : (χ u - 1) * ∑ a : ZMod q, χ a = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu)

/-- Sum of `χ` over any block of `q` consecutive positive integers vanishes. -/
theorem sum_dirichletChar_block {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (a : ℕ) : ∑ m ∈ Finset.Icc (a + 1) (a + q), χ (m : ZMod q) = 0 := by
  have hq : 0 < q := NeZero.pos q
  let f : ℕ → ZMod q := fun m => (m : ZMod q)
  have hcard : (Finset.Icc (a + 1) (a + q)).card = Fintype.card (ZMod q) := by
    rw [Nat.card_Icc, ZMod.card]
    omega
  have hinj : Set.InjOn f (Finset.Icc (a + 1) (a + q) : Set ℕ) := by
    intro x hx y hy heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
    have hdvd : (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr heq
    rcases hdvd with ⟨k, hk⟩
    have hlt : |(x : ℤ) - (y : ℤ)| < (q : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have hk0 : k = 0 := by
      by_contra hk_ne
      have habs : 1 ≤ |k| := Int.one_le_abs hk_ne
      have h1 : (q : ℤ) ≤ |(q : ℤ) * k| := by
        rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hq)]
        nlinarith
      rw [← hk] at h1
      linarith
    rw [hk0, mul_zero] at hk
    omega
  have himg : (Finset.Icc (a + 1) (a + q)).image f = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, hcard]
  rw [← sum_dirichletChar_eq_zero hχ, ← himg, Finset.sum_image hinj]

/-- Uniform partial-sum bound `‖∑_{m=1}^n χ(m)‖ ≤ q` for nontrivial `χ (mod q)`. -/
theorem norm_sum_dirichletChar_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤ (q : ℝ) := by
  have hq : 0 < q := NeZero.pos q
  have hblock : ∀ k : ℕ, ∑ m ∈ Finset.Icc 1 (k * q), χ (m : ZMod q) = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 ((k + 1) * q) =
          Finset.Icc 1 (k * q) ∪ Finset.Icc (k * q + 1) (k * q + q) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]
        have : (k + 1) * q = k * q + q := by ring
        rw [this]; omega
      have hdisj : Disjoint (Finset.Icc 1 (k * q)) (Finset.Icc (k * q + 1) (k * q + q)) := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, ih, zero_add, sum_dirichletChar_block hχ (k * q)]
  let k := n / q
  let r := n % q
  have hn : n = k * q + r := by
    dsimp only [k, r]
    rw [mul_comm]
    exact (Nat.div_add_mod n q).symm
  have hr : r < q := Nat.mod_lt n hq
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (k * q) ∪ Finset.Icc (k * q + 1) (k * q + r) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (k * q)) (Finset.Icc (k * q + 1) (k * q + r)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, hblock k, zero_add]
  calc ‖∑ m ∈ Finset.Icc (k * q + 1) (k * q + r), χ (m : ZMod q)‖
      ≤ ∑ m ∈ Finset.Icc (k * q + 1) (k * q + r), ‖χ (m : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc (k * q + 1) (k * q + r), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => χ.norm_le_one _
    _ = ((Finset.Icc (k * q + 1) (k * q + r)).card : ℝ) := by simp
    _ = (r : ℝ) := by rw [Nat.card_Icc]; congr 1; omega
    _ ≤ (q : ℝ) := by exact_mod_cast hr.le

/-- `LFunction χ 1` equals `∫_{t > 1} (∑_{m ≤ t} χ(m)) * t^{-2} dt` for nontrivial `χ`. -/
theorem LFunction_one_eq_integral {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    χ.LFunction 1 =
      ∫ t in Set.Ioi (1 : ℝ),
        (∑ m ∈ Finset.Icc 1 ⌊t⌋₊, χ (m : ZMod q)) * ((t ^ (-2 : ℝ) : ℝ) : ℂ) := by
  let S : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, χ (m : ZMod q)
  have hS_meas : AEStronglyMeasurable S (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hcomp : S = (fun n : ℕ => ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)) ∘ Nat.floor := rfl
    rw [hcomp]
    exact ((Measurable.of_discrete.comp Nat.measurable_floor).aestronglyMeasurable)
  -- For σ > 1, LFunction χ σ = σ * ∫_{t > 1} S(t) * t^{-(σ+1)} dt
  have heq_gt : ∀ σ : ℝ, 1 < σ →
      χ.LFunction (σ : ℂ) =
        (σ : ℂ) * ∫ t in Set.Ioi (1 : ℝ), S t * ((t : ℂ) ^ (-((σ : ℂ) + 1))) := by
    intro σ hσ
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    rw [χ.LFunction_eq_LSeries hre]
    have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound (q : ℝ) ?_
      filter_upwards with n
      simpa using norm_sum_dirichletChar_le hχ n
    have hS_sum : LSeriesSummable (fun n : ℕ => χ (n : ZMod q)) (σ : ℂ) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre
    have hint := LSeries_eq_mul_integral (fun n : ℕ => χ (n : ZMod q)) le_rfl
      (by simpa using (zero_lt_one.trans hσ)) hS_sum hO
    simpa [S] using hint
  -- Take limit as σ → 1⁺ via dominated convergence
  have hlim_lhs : Tendsto (fun σ : ℝ => χ.LFunction (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (χ.LFunction 1)) := by
    have hcont : Continuous (fun σ : ℝ => χ.LFunction (σ : ℂ)) :=
      (χ.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
    have h1 : Tendsto (fun σ : ℝ => χ.LFunction (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (χ.LFunction ((1 : ℝ) : ℂ))) :=
      (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rwa [Complex.ofReal_one] at h1
  have hlim_int : Tendsto
      (fun σ : ℝ => ∫ t in Set.Ioi (1 : ℝ), S t * ((t : ℂ) ^ (-((σ : ℂ) + 1))))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), S t * ((t ^ (-2 : ℝ) : ℝ) : ℂ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => (q : ℝ) * t ^ (-2 : ℝ)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ _
      refine hS_meas.mul ?_
      have hmeas : Measurable (fun t : ℝ => (t : ℂ) ^ (-((σ : ℂ) + 1))) :=
        (Complex.continuous_ofReal.measurable).pow_const _
      exact hmeas.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul]
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have h1 : ‖S t‖ ≤ (q : ℝ) := norm_sum_dirichletChar_le hχ ⌊t⌋₊
      have h2 : ‖(t : ℂ) ^ (-((σ : ℂ) + 1))‖ = t ^ (-(σ + 1)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp
      have h3 : t ^ (-(σ + 1)) ≤ t ^ (-2 : ℝ) := by
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by
          have : 1 < σ := hσ
          linarith)
      rw [h2]
      exact mul_le_mul h1 h3 (by positivity) (Nat.cast_nonneg _)
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (q : ℝ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have hlim_pow : Tendsto (fun σ : ℝ => (t : ℂ) ^ (-((σ : ℂ) + 1)))
          (𝓝[>] (1 : ℝ)) (𝓝 ((t : ℂ) ^ (-((1 : ℂ) + 1)))) := by
        have hcont : Continuous (fun σ : ℝ => (t : ℂ) ^ (-((σ : ℂ) + 1))) := by
          refine Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr ht_pos.ne'))
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hcast : ((t : ℂ) ^ (-((1 : ℂ) + 1))) = ((t ^ (-2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow ht_pos.le]
        congr 1; norm_num
      rw [hcast] at hlim_pow
      exact tendsto_const_nhds.mul hlim_pow
  have hlim_rhs : Tendsto
      (fun σ : ℝ => (σ : ℂ) * ∫ t in Set.Ioi (1 : ℝ), S t * ((t : ℂ) ^ (-((σ : ℂ) + 1))))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), S t * ((t ^ (-2 : ℝ) : ℝ) : ℂ))) := by
    have hσ1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [one_mul] using hσ1.mul hlim_int
  have hev : (fun σ : ℝ => χ.LFunction (σ : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun σ : ℝ => (σ : ℂ) * ∫ t in Set.Ioi (1 : ℝ), S t * ((t : ℂ) ^ (-((σ : ℂ) + 1)))) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ using heq_gt σ hσ
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev.symm)

/-- Tail bound for `∑_{m=1}^N χ(m) / m` around `LFunction χ 1`:
for nontrivial `χ (mod q)` and `N ≥ 1`, `‖∑_{m=1}^N χ(m)/m - LFunction χ 1‖ ≤ 2 q / N`. -/
theorem norm_sum_dirichletChar_div_sub_LFunction_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖(∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q) / (m : ℂ)) - χ.LFunction 1‖ ≤
      2 * (q : ℝ) / (N : ℝ) := by
  let c : ℕ → ℂ := fun m => if m = 0 then 0 else χ (m : ZMod q)
  have hc0 : c 0 = 0 := by simp [c]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let f : ℝ → ℂ := fun t => ((t : ℂ))⁻¹
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) (N : ℝ), DifferentiableAt ℝ f t := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
    exact (Complex.ofRealCLM.differentiableAt (x := t)).inv ht0
  have hf_deriv : ∀ t : ℝ, 0 < t → deriv f t = -((t ^ (-2 : ℝ) : ℝ) : ℂ) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
    have hd : HasDerivAt f (-(1 : ℂ) / (t : ℂ) ^ 2) t := hof.inv ht0
    rw [hd.deriv]
    rw [show (t ^ (-2 : ℝ) : ℝ) = (t ^ (2 : ℕ))⁻¹ by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]]
    push_cast
    field_simp [ht0]
  have hf_int : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) (N : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.congr (f := fun t : ℝ => -((t ^ (-2 : ℝ) : ℝ) : ℂ)) ?_ ?_
    · refine ContinuousOn.neg (Complex.continuous_ofReal.comp_continuousOn ?_)
      exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1]))
    · intro t ht; exact hf_deriv t (by linarith [ht.1])
  have habel := sum_mul_eq_sub_integral_mul₀' c hc0 N hf_diff hf_int
  have hsum_eq : ∑ k ∈ Finset.Icc 0 N, f k * c k =
      ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q) / (m : ℂ) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N), Finset.sum_insert (by simp),
      hc0, mul_zero, zero_add, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    simp [f, c, show m ≠ 0 by omega, div_eq_mul_inv, mul_comm]
  have hS_eq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 n, c k = ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q) := by
    intro n
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le n), Finset.sum_insert (by simp),
      hc0, zero_add, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    simp [c, show m ≠ 0 by omega]
  rw [hsum_eq, hS_eq] at habel
  have hint_congr : ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -(∫ t in Set.Ioc (1 : ℝ) (N : ℝ),
        (∑ m ∈ Finset.Icc 1 ⌊t⌋₊, χ (m : ZMod q)) * ((t ^ (-2 : ℝ) : ℝ) : ℂ)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hf_deriv t (zero_lt_one.trans ht.1), hS_eq]
    ring
  rw [hint_congr, sub_neg_eq_add] at habel
  -- Split LFunction χ 1 = ∫_{Ioi 1} = ∫_{Ioc 1 N} + ∫_{Ioi N}
  let g : ℝ → ℂ := fun t => (∑ m ∈ Finset.Icc 1 ⌊t⌋₊, χ (m : ZMod q)) * ((t ^ (-2 : ℝ) : ℝ) : ℂ)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hS_m : AEStronglyMeasurable (fun t : ℝ => ∑ m ∈ Finset.Icc 1 ⌊t⌋₊, χ (m : ZMod q))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      ((Measurable.of_discrete (f := fun n : ℕ => ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q))).comp
        Nat.measurable_floor).aestronglyMeasurable
    have hp_m : AEStronglyMeasurable (fun t : ℝ => ((t ^ (-2 : ℝ) : ℝ) : ℂ))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)).aestronglyMeasurable
    exact hS_m.mul hp_m
  have hg_int_Ioi1 : IntegrableOn g (Set.Ioi (1 : ℝ)) := by
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (q : ℝ))
      hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)]
    exact mul_le_mul_of_nonneg_right (norm_sum_dirichletChar_le hχ ⌊t⌋₊) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hsplit_set : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi hN1).symm
  have hdisj_set : Disjoint (Set.Ioc (1 : ℝ) (N : ℝ)) (Set.Ioi (N : ℝ)) :=
    Set.Ioc_disjoint_Ioi_same
  have hL_split : χ.LFunction 1 =
      (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), g t) + (∫ t in Set.Ioi (N : ℝ), g t) := by
    rw [LFunction_one_eq_integral hχ]
    change ∫ t in Set.Ioi (1 : ℝ), g t = _
    rw [hsplit_set, setIntegral_union hdisj_set measurableSet_Ioi
      (hg_int_Ioi1.mono_set (Set.Ioc_subset_Ioi_self))
      (hg_int_Ioi1.mono_set (Set.Ioi_subset_Ioi hN1))]
  have hdiff : (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q) / (m : ℂ)) - χ.LFunction 1 =
      f (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q)) - ∫ t in Set.Ioi (N : ℝ), g t := by
    rw [habel, hL_split]
    ring
  rw [hdiff]
  have hterm1 : ‖f (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q))‖ ≤ (q : ℝ) / (N : ℝ) := by
    rw [norm_mul]
    have hfN : ‖f (N : ℝ)‖ = (N : ℝ)⁻¹ := by
      simp [f, Complex.norm_real, Real.norm_of_nonneg hNpos.le]
    rw [hfN, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_sum_dirichletChar_le hχ N) hNpos.le
  have hterm2 : ‖∫ t in Set.Ioi (N : ℝ), g t‖ ≤ (q : ℝ) / (N : ℝ) := by
    have hnorm_le := MeasureTheory.norm_integral_le_integral_norm (f := g) (μ := volume.restrict (Set.Ioi (N : ℝ)))
    have hmono : ∫ t in Set.Ioi (N : ℝ), ‖g t‖ ≤ ∫ t in Set.Ioi (N : ℝ), (q : ℝ) * t ^ (-2 : ℝ) := by
      refine setIntegral_mono_on (hg_int_Ioi1.mono_set (Set.Ioi_subset_Ioi hN1)).norm
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hNpos).const_mul (q : ℝ))
        measurableSet_Ioi ?_
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hNpos.trans ht).le _)]
      exact mul_le_mul_of_nonneg_right (norm_sum_dirichletChar_le hχ ⌊t⌋₊) (Real.rpow_nonneg (hNpos.trans ht).le _)
    have hint_val : ∫ t in Set.Ioi (N : ℝ), (q : ℝ) * t ^ (-2 : ℝ) = (q : ℝ) / (N : ℝ) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hNpos]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    exact le_trans hnorm_le (hmono.trans_eq hint_val)
  calc ‖f (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q)) - ∫ t in Set.Ioi (N : ℝ), g t‖
      ≤ ‖f (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q))‖ + ‖∫ t in Set.Ioi (N : ℝ), g t‖ :=
        norm_sub_le _ _
    _ ≤ (q : ℝ) / (N : ℝ) + (q : ℝ) / (N : ℝ) := add_le_add hterm1 hterm2
    _ = 2 * (q : ℝ) / (N : ℝ) := by ring

/-- Uniform bound on `∑_{n=1}^N χ(n) * (log n / n)` for nontrivial `χ (mod q)`. -/
theorem norm_sum_dirichletChar_log_div_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * ((Real.log n / (n : ℝ) : ℝ) : ℂ)‖ ≤ 6 * (q : ℝ) := by
  let c : ℕ → ℂ := fun m => if m = 0 then 0 else χ (m : ZMod q)
  have hc0 : c 0 = 0 := by simp [c]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let f : ℝ → ℂ := fun t => ((Real.log t / t : ℝ) : ℂ)
  have hf_hasDeriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (((1 - Real.log t) / t ^ 2 : ℝ) : ℂ) t := by
    intro t ht
    have hr : HasDerivAt (fun u : ℝ => Real.log u / u) ((1 - Real.log t) / t ^ 2) t := by
      have h1 := (Real.hasDerivAt_log ht.ne').div (hasDerivAt_id t) ht.ne'
      convert h1 using 1
      · ext u; rfl
      · dsimp only [id]; field_simp [ht.ne']
    exact hr.ofReal_comp
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) (N : ℝ), DifferentiableAt ℝ f t := fun t ht =>
    (hf_hasDeriv t (by linarith [ht.1])).differentiableAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) (N : ℝ)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.congr (f := fun t : ℝ => (((1 - Real.log t) / t ^ 2 : ℝ) : ℂ)) ?_ ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.div (continuousOn_const.sub ?_) (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero 2 (by linarith [ht.1]))
      exact Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
    · intro t ht; exact (hf_hasDeriv t (by linarith [ht.1])).deriv
  have habel := sum_mul_eq_sub_integral_mul₀' c hc0 N hf_diff hf_int
  have hsum_eq : ∑ k ∈ Finset.Icc 0 N, f k * c k =
      ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * ((Real.log n / (n : ℝ) : ℝ) : ℂ) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N), Finset.sum_insert (by simp),
      hc0, mul_zero, zero_add, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    simp [f, c, show m ≠ 0 by omega, mul_comm]
  have hS_eq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 n, c k = ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q) := by
    intro n
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le n), Finset.sum_insert (by simp),
      hc0, zero_add, zero_add]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    simp [c, show m ≠ 0 by omega]
  rw [hsum_eq, hS_eq] at habel
  rw [habel]
  have hterm1 : ‖f (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q)‖ ≤ (q : ℝ) := by
    rw [norm_mul]
    have hfN : ‖f (N : ℝ)‖ ≤ 1 := by
      simp only [f, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hN1) hNpos.le)]
      rw [div_le_one hNpos]
      linarith [Real.log_le_sub_one_of_pos hNpos]
    calc ‖f (N : ℝ)‖ * ‖∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q)‖
        ≤ 1 * (q : ℝ) := mul_le_mul hfN (norm_sum_dirichletChar_le hχ N) (norm_nonneg _) zero_le_one
      _ = (q : ℝ) := one_mul _
  have hterm2 : ‖∫ t in Set.Ioc (1 : ℝ) (N : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖ ≤
      5 * (q : ℝ) := by
    let B : ℝ → ℝ := fun t => (q : ℝ) * (t ^ (-2 : ℝ) + 2 * t ^ (-(3 / 2 : ℝ)))
    have hB_int : IntegrableOn B (Set.Ioi (1 : ℝ)) := by
      have h1 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
      have h2 := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul 2
      exact (h1.add h2).const_mul (q : ℝ)
    have hfg_int : IntegrableOn (fun t : ℝ => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        (Set.Ioc (1 : ℝ) (N : ℝ)) :=
      (integrableOn_mul_sum_Icc c zero_le_one hf_int).mono_set Set.Ioc_subset_Icc_self
    have hnorm := MeasureTheory.norm_integral_le_integral_norm
      (f := fun t : ℝ => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      (μ := volume.restrict (Set.Ioc (1 : ℝ) (N : ℝ)))
    have hpt : ∀ t ∈ Set.Ioc (1 : ℝ) (N : ℝ),
        ‖deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖ ≤ B t := by
      intro t ht
      have ht1 : 1 < t := ht.1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [norm_mul, (hf_hasDeriv t ht0).deriv, hS_eq, Complex.norm_real, Real.norm_eq_abs]
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hlog_le : Real.log t ≤ 2 * t ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
        linarith
      have hderiv_le : |(1 - Real.log t) / t ^ 2| ≤ t ^ (-2 : ℝ) + 2 * t ^ (-(3 / 2 : ℝ)) := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos ht0)]
        have hnum : |1 - Real.log t| ≤ 1 + 2 * t ^ (1 / 2 : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        calc |1 - Real.log t| / t ^ 2 ≤ (1 + 2 * t ^ (1 / 2 : ℝ)) / t ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg t)
          _ = t ^ (-2 : ℝ) + 2 * t ^ (-(3 / 2 : ℝ)) := by
              have h2 : (t ^ (2 : ℕ) : ℝ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
              rw [h2, add_div, one_div, ← Real.rpow_neg ht0.le, mul_div_assoc, ← Real.rpow_sub ht0]
              norm_num
      calc |(1 - Real.log t) / t ^ 2| * ‖∑ m ∈ Finset.Icc 1 ⌊t⌋₊, χ (m : ZMod q)‖
          ≤ (t ^ (-2 : ℝ) + 2 * t ^ (-(3 / 2 : ℝ))) * (q : ℝ) :=
            mul_le_mul hderiv_le (norm_sum_dirichletChar_le hχ ⌊t⌋₊) (norm_nonneg _) (by positivity)
        _ = B t := by simp only [B]; ring
    have hmono1 : ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), ‖deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖ ≤
        ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), B t :=
      setIntegral_mono_on hfg_int.norm (hB_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hpt
    have hmono2 : ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), B t ≤ ∫ t in Set.Ioi (1 : ℝ), B t :=
      setIntegral_mono_set hB_int (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
        simp only [B]
        exact mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (Real.rpow_nonneg ht0 _) (mul_nonneg zero_le_two (Real.rpow_nonneg ht0 _))))
        (Set.Ioc_subset_Ioi_self.eventuallyLE)
    have hB_val : ∫ t in Set.Ioi (1 : ℝ), B t = 5 * (q : ℝ) := by
      simp only [B]
      rw [integral_const_mul,
        integral_add (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul 2),
        integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one,
        integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one]
      norm_num
      ring
    exact le_trans hnorm (le_trans hmono1 (hmono2.trans_eq hB_val))
  calc ‖f (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q)) -
        ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖
      ≤ ‖f (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, χ (m : ZMod q))‖ +
        ‖∫ t in Set.Ioc (1 : ℝ) (N : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k‖ :=
        norm_sub_le _ _
    _ ≤ (q : ℝ) + 5 * (q : ℝ) := add_le_add hterm1 hterm2
    _ = 6 * (q : ℝ) := by ring

/-! ### 2. Dirichlet Convolution Cancellation for Nontrivial Characters -/

/-- Divisor-sum rearrangement:
`∑_{n=1}^N χ(n) log n / n = ∑_{d=1}^N (χ(d) Λ(d) / d) * (∑_{m=1}^{N/d} χ(m) / m)`. -/
theorem sum_dirichletChar_log_div_eq_double {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * ((Real.log n / (n : ℝ) : ℝ) : ℂ) =
      ∑ d ∈ Finset.Icc 1 N,
        (χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) *
          (∑ m ∈ Finset.Icc 1 (N / d), χ (m : ZMod q) / (m : ℂ)) := by
  -- Express both sides as the sum over pairs (d, m) with 1 ≤ d, 1 ≤ m, d * m ≤ N
  let P : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)) |>.map
      ⟨fun x => (x.1, x.2), fun _ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)⟩
  have hmem_P : ∀ p : ℕ × ℕ, p ∈ P ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ N := by
    intro ⟨d, m⟩
    simp only [P, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨d', m'⟩, ⟨⟨hd1, hdN⟩, ⟨hm1, hmN⟩⟩, heq⟩
      cases heq
      have hdm := (Nat.le_div_iff_mul_le (by omega)).mp hmN
      exact ⟨hd1, hm1, by simpa [mul_comm] using hdm⟩
    · rintro ⟨hd1, hm1, hdm⟩
      refine ⟨⟨d, m⟩, ⟨⟨hd1, ?_⟩, ⟨hm1, ?_⟩⟩, rfl⟩
      · calc d = d * 1 := (mul_one d).symm
          _ ≤ d * m := Nat.mul_le_mul_left d hm1
          _ ≤ N := hdm
      · exact (Nat.le_div_iff_mul_le (k := d) (by omega)).mpr (by simpa [mul_comm] using hdm)
  have hrhs : ∑ d ∈ Finset.Icc 1 N,
        (χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) *
          (∑ m ∈ Finset.Icc 1 (N / d), χ (m : ZMod q) / (m : ℂ)) =
      ∑ p ∈ P, (χ (p.1 : ZMod q) * ((Λ p.1 : ℝ) : ℂ) / (p.1 : ℂ)) *
        (χ (p.2 : ZMod q) / (p.2 : ℂ)) := by
    simp only [P, Finset.sum_map, Finset.sum_sigma, Function.Embedding.coeFn_mk]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    rfl
  rw [hrhs]
  -- Group P by n = p.1 * p.2
  have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ Finset.Icc 1 N := by
    intro p hp
    rw [hmem_P] at hp
    rw [Finset.mem_Icc]
    exact ⟨Nat.mul_pos (by omega) (by omega), hp.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hlog : Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d := (ArithmeticFunction.vonMangoldt_sum).symm
  have hcast : ((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ) =
      ∑ d ∈ n.divisors, ((Λ d : ℝ) : ℂ) / (n : ℂ) := by
    rw [hlog, Finset.sum_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ => by push_cast; rfl
  rw [hcast, Finset.mul_sum]
  -- Bijection between n.divisors and P.filter (p.1 * p.2 = n) via d ↦ (d, n / d)
  refine Finset.sum_nbij (fun d => (d, n / d)) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter, hmem_P]
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hm_pos : 0 < n / d := by
      rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
      · rw [h0, mul_zero] at hmul; omega
      · exact hpos
    exact ⟨⟨hd_pos, hm_pos, by rw [hmul]; exact hn.2⟩, hmul⟩
  · intro d₁ _ d₂ _ h; exact (Prod.mk.inj h).1
  · intro ⟨d, m⟩ hmem
    rw [Finset.mem_coe, Finset.mem_filter, hmem_P] at hmem
    rcases hmem with ⟨⟨hd1, hm1, _⟩, hdm⟩
    refine ⟨d, Nat.mem_divisors.mpr ⟨⟨m, hdm.symm⟩, by omega⟩, ?_⟩
    exact Prod.ext rfl (by dsimp only; rw [← hdm, Nat.mul_div_cancel_left m (by omega)])
  · intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hcast_mul : (d : ℂ) * ((n / d : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hmul
    have hχ_mul : χ (n : ZMod q) = χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q) := by
      conv_lhs => rw [← hmul]
      rw [Nat.cast_mul, map_mul]
    dsimp only
    rw [hχ_mul, ← hcast_mul]
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- For every nontrivial Dirichlet character `χ (mod q)`, `∑_{d=1}^N χ(d) Λ(d) / d` is uniformly
bounded in `N`. -/
theorem exists_bound_sum_dirichletChar_vonMangoldt_div {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)‖ ≤ C := by
  have hL_ne : χ.LFunction 1 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simp)
  have hL_pos : 0 < ‖χ.LFunction 1‖ := norm_pos_iff.mpr hL_ne
  let B : ℝ := 6 * (q : ℝ) + 4 * (q : ℝ) * (Real.log 4 + 4)
  refine ⟨B / ‖χ.LFunction 1‖, by positivity, ?_⟩
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp; positivity
  · have hN1 : 1 ≤ N := hNpos
    rw [le_div_iff₀ hL_pos, mul_comm, ← norm_mul]
    have hdouble := sum_dirichletChar_log_div_eq_double χ N
    let E : ℕ → ℂ := fun d => (∑ m ∈ Finset.Icc 1 (N / d), χ (m : ZMod q) / (m : ℂ)) - χ.LFunction 1
    have hsplit : χ.LFunction 1 *
          (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) =
        (∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * ((Real.log n / (n : ℝ) : ℝ) : ℂ)) -
        (∑ d ∈ Finset.Icc 1 N, (χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) * E d) := by
      rw [hdouble, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by simp only [E]; ring
    rw [hsplit]
    have hterm1 := norm_sum_dirichletChar_log_div_le hχ hN1
    have hterm2 : ‖∑ d ∈ Finset.Icc 1 N, (χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) * E d‖ ≤
        4 * (q : ℝ) * (Real.log 4 + 4) := by
      have hN_Rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      calc ‖∑ d ∈ Finset.Icc 1 N, (χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) * E d‖
          ≤ ∑ d ∈ Finset.Icc 1 N, ‖(χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) * E d‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 N, (4 * (q : ℝ) / (N : ℝ)) * Λ d := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mem_Icc] at hd
            have hd_pos : 0 < d := by omega
            have hd_Rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
            have hNd_ge1 : 1 ≤ N / d := Nat.div_pos hd.2 hd_pos
            have hNd_Rpos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := Nat.cast_pos.mpr hNd_ge1
            have hE : ‖E d‖ ≤ 2 * (q : ℝ) / ((N / d : ℕ) : ℝ) :=
              norm_sum_dirichletChar_div_sub_LFunction_le hχ hNd_ge1
            have hinv_le : (1 : ℝ) / ((N / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (N : ℝ) := by
              have hdiv_bound : N < (N / d + 1) * d := by
                have := Nat.div_add_mod N d
                have := Nat.mod_lt N hd_pos
                nlinarith
              have h2 : N ≤ 2 * (N / d) * d := by nlinarith
              have h2R : (N : ℝ) ≤ 2 * ((N / d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast h2
              rw [div_le_div_iff₀ hNd_Rpos hN_Rpos]
              linarith
            have hE' : ‖E d‖ ≤ 4 * (q : ℝ) * (d : ℝ) / (N : ℝ) := by
              calc ‖E d‖ ≤ 2 * (q : ℝ) * (1 / ((N / d : ℕ) : ℝ)) := by
                    rw [mul_one_div]; exact hE
                _ ≤ 2 * (q : ℝ) * (2 * (d : ℝ) / (N : ℝ)) :=
                    mul_le_mul_of_nonneg_left hinv_le (by positivity)
                _ = 4 * (q : ℝ) * (d : ℝ) / (N : ℝ) := by ring
            have hcoef : ‖χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)‖ ≤ Λ d / (d : ℝ) := by
              rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              have hχ1 := χ.norm_le_one (d : ZMod q)
              have hnum : ‖χ (d : ZMod q)‖ * Λ d ≤ 1 * Λ d :=
                mul_le_mul_of_nonneg_right hχ1 ArithmeticFunction.vonMangoldt_nonneg
              rw [one_mul] at hnum
              exact div_le_div_of_nonneg_right hnum hd_Rpos.le
            rw [norm_mul]
            calc ‖χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)‖ * ‖E d‖
                ≤ (Λ d / (d : ℝ)) * (4 * (q : ℝ) * (d : ℝ) / (N : ℝ)) :=
                  mul_le_mul hcoef hE' (norm_nonneg _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_Rpos.le)
              _ = (4 * (q : ℝ) / (N : ℝ)) * Λ d := by field_simp [hd_Rpos.ne', hN_Rpos.ne']
        _ = (4 * (q : ℝ) / (N : ℝ)) * (∑ d ∈ Finset.Icc 1 N, Λ d) := by rw [← Finset.mul_sum]
        _ = (4 * (q : ℝ) / (N : ℝ)) * ψ (N : ℝ) := by
            congr 1
            rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
              ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
              Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add, zero_add]
        _ ≤ (4 * (q : ℝ) / (N : ℝ)) * ((Real.log 4 + 4) * (N : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hN_Rpos.le) (by positivity)
        _ = 4 * (q : ℝ) * (Real.log 4 + 4) := by field_simp [hN_Rpos.ne']
    calc ‖(∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * ((Real.log n / (n : ℝ) : ℝ) : ℂ)) -
          (∑ d ∈ Finset.Icc 1 N, (χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) * E d)‖
        ≤ ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * ((Real.log n / (n : ℝ) : ℝ) : ℂ)‖ +
          ‖∑ d ∈ Finset.Icc 1 N, (χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) * E d‖ := norm_sub_le _ _
      _ ≤ B := by linarith

/-! ### 3. Principal Mertens' First Theorem (`∑_{d ≤ N} Λ(d)/d = log N + O(1)`) -/

/-- Elementary Stirling-type bound `|∑_{n=1}^N log n - (N log N - N)| ≤ log N + 1` for `N ≥ 1`. -/
theorem abs_sum_log_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ)) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))| ≤
      Real.log (N : ℝ) + 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_int : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      ∫ t in a..b, Real.log t = (b * Real.log b - b) - (a * Real.log a - a) := by
    intro a b ha hab
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ => u * Real.log u - u) (Real.log t) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0) |>.sub (hasDerivAt_id t)
      convert h1 using 1
      · ext u; rfl
      · dsimp only [id]; field_simp [ht0]; ring
    have hcont : ContinuousOn Real.log (Set.uIcc a b) :=
      Real.continuousOn_log.mono (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht; exact ne_of_gt (by linarith [ht.1]))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable)
  -- Compare ∑_{k=1}^{N-1} log k ≤ ∫_1^N log t dt ≤ ∑_{k=2}^N log k
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log (k : ℝ) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t ∧
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hint : IntervalIntegrable Real.log volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      (Real.continuousOn_log.mono (fun t ht => by
        rw [Set.uIcc_of_le hle] at ht; exact ne_of_gt (by linarith [ht.1]))).intervalIntegrable
    constructor
    · have h1 := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
        (fun t ht => Real.log_le_log (by linarith) ht.1)
      rw [intervalIntegral.integral_const] at h1
      simpa using h1
    · have h2 := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
        (fun t ht => Real.log_le_log (by linarith [ht.1]) ht.2)
      rw [intervalIntegral.integral_const] at h2
      simpa using h2
  have hsum_int : ∑ k ∈ Finset.Ico 1 N, (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t) =
      (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 := by
    let F : ℕ → ℝ := fun k => (k : ℝ) * Real.log (k : ℝ) - (k : ℝ)
    have htel : ∀ k ∈ Finset.Ico 1 N,
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.log t = F (k + 1) - F k := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact hlog_int (k : ℝ) ((k + 1 : ℕ) : ℝ) (by exact_mod_cast hk.1) (by push_cast; linarith)
    rw [Finset.sum_congr rfl htel]
    have htele : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Ico 1 n, (F (k + 1) - F k) = F n - F 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih]
        ring
    rw [htele N hN]
    simp [F]
  have hlower : ∑ k ∈ Finset.Ico 1 N, Real.log (k : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 := by
    rw [← hsum_int]
    exact Finset.sum_le_sum fun k hk => (hstep k (Finset.mem_Ico.mp hk).1).1
  have hupper : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + 1 ≤ ∑ k ∈ Finset.Ico 1 N, Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [← hsum_int]
    exact Finset.sum_le_sum fun k hk => (hstep k (Finset.mem_Ico.mp hk).1).2
  have hsum_full_1 : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) =
      (∑ k ∈ Finset.Ico 1 N, Real.log (k : ℝ)) + Real.log (N : ℝ) := by
    have hsplit : Finset.Icc 1 N = insert N (Finset.Ico 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  have hsum_full_2 : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) =
      ∑ k ∈ Finset.Ico 1 N, Real.log ((k + 1 : ℕ) : ℝ) := by
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.log_one, zero_add]
    refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂; dsimp only at heq; omega
    · intro k hk; rw [Finset.mem_coe, Finset.mem_Ico] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro m hm; rw [Finset.mem_Icc] at hm
      congr 1; exact_mod_cast (by omega : m = m - 1 + 1)
  rw [abs_le]
  constructor
  · linarith [Real.log_nonneg hN1]
  · linarith

/-- Principal Mertens' First Theorem: `|∑_{d=1}^N Λ(d) / d - log N| ≤ log 4 + 7` for all `N ≥ 1`. -/
theorem abs_sum_vonMangoldt_div_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ)| ≤ Real.log 4 + 7 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- Identity: ∑_{n=1}^N log n = ∑_{d=1}^N Λ(d) * ⌊N / d⌋
  have hconv : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
    let P : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)) |>.map
        ⟨fun x => (x.1, x.2), fun _ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2)⟩
    have hmem_P : ∀ p : ℕ × ℕ, p ∈ P ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ N := by
      intro ⟨d, m⟩
      simp only [P, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨d', m'⟩, ⟨⟨hd1, hdN⟩, ⟨hm1, hmN⟩⟩, heq⟩
        cases heq
        have hdm := (Nat.le_div_iff_mul_le (by omega)).mp hmN
        exact ⟨hd1, hm1, by simpa [mul_comm] using hdm⟩
      · rintro ⟨hd1, hm1, hdm⟩
        refine ⟨⟨d, m⟩, ⟨⟨hd1, ?_⟩, ⟨hm1, ?_⟩⟩, rfl⟩
        · calc d = d * 1 := (mul_one d).symm
            _ ≤ d * m := Nat.mul_le_mul_left d hm1
            _ ≤ N := hdm
        · exact (Nat.le_div_iff_mul_le (k := d) (by omega)).mpr (by simpa [mul_comm] using hdm)
    have hrhs : ∑ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) = ∑ p ∈ P, Λ p.1 := by
      simp only [P, Finset.sum_map, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      change Λ d * ((N / d : ℕ) : ℝ) = ∑ _s ∈ Finset.Icc 1 (N / d), Λ d
      simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
    rw [hrhs]
    have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ Finset.Icc 1 N := by
      intro p hp; rw [hmem_P] at hp; rw [Finset.mem_Icc]
      exact ⟨Nat.mul_pos (by omega) (by omega), hp.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [← ArithmeticFunction.vonMangoldt_sum]
    refine Finset.sum_nbij (fun d => (d, n / d)) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, hmem_P]
      have hd_dvd := Nat.dvd_of_mem_divisors hd
      have hd_pos := Nat.pos_of_mem_divisors hd
      have hmul := Nat.mul_div_cancel' hd_dvd
      have hm_pos : 0 < n / d := by
        rcases Nat.eq_zero_or_pos (n / d) with h0 | hpos
        · rw [h0, mul_zero] at hmul; omega
        · exact hpos
      exact ⟨⟨hd_pos, hm_pos, by rw [hmul]; exact hn.2⟩, hmul⟩
    · intro d₁ _ d₂ _ h; exact (Prod.mk.inj h).1
    · intro ⟨d, m⟩ hmem
      rw [Finset.mem_coe, Finset.mem_filter, hmem_P] at hmem
      refine ⟨d, Nat.mem_divisors.mpr ⟨⟨m, hmem.2.symm⟩, by omega⟩,
        Prod.ext rfl (by dsimp only; rw [← hmem.2, Nat.mul_div_cancel_left m (by omega)])⟩
    · intro _ _; rfl
  -- Compare N * ∑ Λ(d)/d with ∑ Λ(d) * ⌊N/d⌋
  have hfrac_diff : |(N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) -
      ∑ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ)| ≤ (Real.log 4 + 4) * (N : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 N, ((N : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((N / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 N, |(N : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((N / d : ℕ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, Λ d := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          have hmul_sub : (N : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((N / d : ℕ) : ℝ) =
              Λ d * ((N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ)) := by ring
          rw [hmul_sub, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_pos]
            exact_mod_cast Nat.div_mul_le_self N d
          have h2 : (N : ℝ) / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ 1 := by
            have hlt : N < (N / d + 1) * d := by
              have := Nat.div_add_mod N d
              have := Nat.mod_lt N (by omega : 0 < d)
              nlinarith
            have hltR : (N : ℝ) ≤ (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt.le
            have hdiv : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 :=
              (div_le_iff₀ hd_pos).mpr hltR
            linarith
          rw [abs_of_nonneg (by linarith)]
          exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg h2
      _ = ψ (N : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
            ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
            Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add, zero_add]
      _ ≤ (Real.log 4 + 4) * (N : ℝ) := Chebyshev.psi_le_const_mul_self hNpos.le
  have hstirl := abs_sum_log_sub_le N hN
  rw [hconv] at hstirl
  have hcomb : |(N : ℝ) * ((∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ))| ≤
      (Real.log 4 + 5) * (N : ℝ) + Real.log (N : ℝ) + 1 := by
    have htri := abs_add_le
      ((N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ))
      ((∑ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ)) - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)))
    have hEq : ((N : ℝ) * (∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) -
          ∑ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ)) +
        ((∑ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ)) -
          ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))) =
        (N : ℝ) * ((∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ)) + (N : ℝ) := by ring
    rw [hEq] at htri
    have htri2 : |(N : ℝ) * ((∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ))| ≤
        |(N : ℝ) * ((∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ)) + (N : ℝ)| + (N : ℝ) := by
      have h := abs_sub
        ((N : ℝ) * ((∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ)) + (N : ℝ)) (N : ℝ)
      simp only [add_sub_cancel_right, abs_of_pos hNpos] at h
      exact h
    linarith
  have hlog_le_N : Real.log (N : ℝ) ≤ (N : ℝ) := by linarith [Real.log_le_sub_one_of_pos hNpos]
  rw [abs_mul, abs_of_pos hNpos] at hcomb
  have hfinal : (N : ℝ) * |(∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ)| ≤
      (N : ℝ) * (Real.log 4 + 7) := by
    nlinarith
  exact le_of_mul_le_mul_left hfinal hNpos

/-! ### 4. Mertens' First and Second Theorems in Arithmetic Progressions -/

/-- Prime powers dividing `q` contribute at most a finite `q`-dependent constant to
`∑_{d ≤ N} Λ(d) / d`. -/
theorem sum_vonMangoldt_div_not_coprime_le (q : ℕ) [NeZero q] (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Coprime d q), Λ d / (d : ℝ) ≤
      ∑ p ∈ q.primeFactors, 2 * Real.log (p : ℝ) / (p : ℝ) := by
  -- Every d with Λ d ≠ 0 and ¬ Coprime d q is p^k for some p ∈ q.primeFactors and k ≥ 1
  have hsub : ((Finset.Icc 1 N).filter (fun d => ¬ Nat.Coprime d q)).filter IsPrimePow ⊆
      q.primeFactors.biUnion (fun p => (Finset.Icc 1 N).image (fun k => p ^ k)) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image] at hd ⊢
    rcases hd with ⟨⟨⟨hd1, hdN⟩, hncop⟩, hpp⟩
    rcases (isPrimePow_nat_iff d).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hpq : p ∣ q := by
      by_contra hndvd
      have hcop : Nat.Coprime (p ^ k) q := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      exact hncop hcop
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩, k, ⟨hk, ?_⟩, rfl⟩
    have hk_le : k < 2 ^ k := Nat.lt_two_pow_self
    have h2_le : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    omega
  have hfilter : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Coprime d q), Λ d / (d : ℝ) =
      ∑ d ∈ ((Finset.Icc 1 N).filter (fun d => ¬ Nat.Coprime d q)).filter IsPrimePow,
        Λ d / (d : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
    have hnp : ¬ IsPrimePow d := fun hpp => hnot (Finset.mem_filter.mpr ⟨hd, hpp⟩)
    simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]
  rw [hfilter]
  have hsum_union_le : ∀ (s₁ s₂ : Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
    intro s₁ s₂ f hf
    have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
    have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
    linarith
  have hsum_biUnion_le : ∀ (s : Finset ℕ) (t : ℕ → Finset ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
    intro s t f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact le_trans (hsum_union_le _ _ f hf) (add_le_add le_rfl ih)
  have hsum_image_le : ∀ (s : Finset ℕ) (g : ℕ → ℕ) (f : ℕ → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x ∈ s.image g, f x ≤ ∑ i ∈ s, f (g i) := by
    intro s g f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      by_cases hm : g a ∈ u.image g
      · rw [Finset.insert_eq_of_mem hm]
        linarith [hf (g a)]
      · rw [Finset.sum_insert hm]
        linarith
  calc ∑ d ∈ ((Finset.Icc 1 N).filter (fun d => ¬ Nat.Coprime d q)).filter IsPrimePow, Λ d / (d : ℝ)
      ≤ ∑ d ∈ q.primeFactors.biUnion (fun p => (Finset.Icc 1 N).image (fun k => p ^ k)),
          Λ d / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ ≤ ∑ p ∈ q.primeFactors, ∑ d ∈ (Finset.Icc 1 N).image (fun k => p ^ k), Λ d / (d : ℝ) :=
        hsum_biUnion_le _ _ _ (fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ ≤ ∑ p ∈ q.primeFactors, 2 * Real.log (p : ℝ) / (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        calc ∑ d ∈ (Finset.Icc 1 N).image (fun k => p ^ k), Λ d / (d : ℝ)
            ≤ ∑ k ∈ Finset.Icc 1 N, Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) :=
              hsum_image_le _ _ _ (fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
          _ = Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 1 N, ((p : ℝ)⁻¹) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_Icc] at hk
              rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                ArithmeticFunction.vonMangoldt_apply_prime hprime]
              push_cast
              rw [div_eq_mul_inv, inv_pow]
          _ ≤ Real.log (p : ℝ) * (2 / (p : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by linarith))
              have hshift : ∑ k ∈ Finset.Icc 1 N, ((p : ℝ)⁻¹) ^ k =
                  (p : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ((p : ℝ)⁻¹) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
                · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
                · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at h; omega
                · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
                  exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
                · intro k hk; rw [Finset.mem_Icc] at hk
                  rw [← pow_succ', show k - 1 + 1 = k by omega]
              rw [hshift]
              have hgeom : ∑ j ∈ Finset.range N, ((p : ℝ)⁻¹) ^ j ≤ 2 := by
                have hlt : (p : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
                  rw [one_div]; exact inv_anti₀ (by norm_num) hp2
                calc ∑ j ∈ Finset.range N, ((p : ℝ)⁻¹) ^ j
                    ≤ ∑ j ∈ Finset.range N, ((1 / 2 : ℝ)) ^ j :=
                      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hlt j
                  _ = ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) := geom_sum_eq (by norm_num) N
                  _ ≤ 2 := by
                      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
                      have heq : ((1 / 2 : ℝ) ^ N - 1) / ((1 / 2 : ℝ) - 1) =
                          2 - 2 * (1 / 2 : ℝ) ^ N := by ring
                      linarith
              calc (p : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ((p : ℝ)⁻¹) ^ j
                  ≤ (p : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
                _ = 2 / (p : ℝ) := by ring
          _ = 2 * Real.log (p : ℝ) / (p : ℝ) := by ring

/-- **Mertens' First Theorem in Arithmetic Progressions** (pure-kernel Lean 4, zero external
hypotheses): for any `q ≥ 1` and unit `a : ZMod q`,
`∑_{p ≤ x prime, p ≡ a (q)} (log p) / p = (log x) / φ(q) + O_q(1)`. -/
theorem mertens_first_ap {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a),
          Real.log (p : ℝ) / (p : ℝ)) -
        Real.log x / (q.totient : ℝ)| ≤ C₁ := by
  classical
  have hq_pos : 0 < q := NeZero.pos q
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  -- For each nontrivial character χ, choose a uniform bound C_χ
  have hnt_bound : ∀ χ : DirichletCharacter ℂ q,
      ∃ C : ℝ, 0 ≤ C ∧ (χ ≠ 1 → ∀ N : ℕ,
        ‖∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)‖ ≤ C) := by
    intro χ
    by_cases hχ : χ = 1
    · exact ⟨0, le_rfl, fun h => absurd hχ h⟩
    · rcases exists_bound_sum_dirichletChar_vonMangoldt_div hχ with ⟨C, hC0, hC⟩
      exact ⟨C, hC0, fun _ => hC⟩
  choose Cχ hCχ0 hCχ using hnt_bound
  let C_nt : ℝ := ∑ χ : DirichletCharacter ℂ q, Cχ χ
  let C_cop : ℝ := ∑ p ∈ q.primeFactors, 2 * Real.log (p : ℝ) / (p : ℝ)
  have hnonprime_sum : Summable fun n : ℕ => (if n.Prime then 0 else vonMangoldt.residueClass a n) / (n : ℝ) :=
    vonMangoldt.summable_residueClass_non_primes_div a
  let C_pp : ℝ := ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt.residueClass a n) / (n : ℝ)
  have hC_pp_nn : 0 ≤ C_pp := tsum_nonneg fun n => by
    apply div_nonneg _ (Nat.cast_nonneg _)
    split_ifs
    · exact le_rfl
    · exact vonMangoldt.residueClass_nonneg a n
  have hC_cop_nn : 0 ≤ C_cop := Finset.sum_nonneg fun p hp => by
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.one_lt.le
    exact div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg this)) (by positivity)
  have hC_nt_nn : 0 ≤ C_nt := Finset.sum_nonneg fun χ _ => hCχ0 χ
  let C₁ : ℝ := (Real.log 4 + 7 + C_cop + C_nt) / (q.totient : ℝ) + C_pp + 1 / (q.totient : ℝ)
  refine ⟨C₁, by positivity, ?_⟩
  intro x hx2
  let N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx2
  have hN1 : 1 ≤ N := by omega
  have hN_Rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step A: Orthogonality identity for ∑_{d ≤ N, d ≡ a (q)} Λ(d)/d
  have horth : ((∑ d ∈ (Finset.Icc 1 N).filter (fun (d : ℕ) => (d : ZMod q) = a), Λ d / (d : ℝ) : ℝ) : ℂ) =
      ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ a⁻¹ * (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) := by
    rw [Finset.mul_sum]
    have hswap : ∑ χ : DirichletCharacter ℂ q,
          ((q.totient : ℂ))⁻¹ * (χ a⁻¹ *
            ∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) =
        ∑ d ∈ Finset.Icc 1 N,
          (((q.totient : ℂ))⁻¹ * (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (d : ZMod q))) *
            (((Λ d : ℝ) : ℂ) / (d : ℂ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [hswap]
    have hsimp : ∀ d ∈ Finset.Icc 1 N,
        (((q.totient : ℂ))⁻¹ * (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (d : ZMod q))) *
          (((Λ d : ℝ) : ℂ) / (d : ℂ)) =
        if (d : ZMod q) = a then (((Λ d : ℝ) : ℂ) / (d : ℂ)) else 0 := by
      intro d _
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (d : ZMod q)]
      by_cases heq : a = (d : ZMod q)
      · have hne : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
        rw [if_pos heq, if_pos heq.symm, inv_mul_cancel₀ hne, one_mul]
      · rw [if_neg heq, if_neg (Ne.symm heq), mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hsimp, ← Finset.sum_filter, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ => by push_cast; rfl
  -- Step B: Bound the difference between ∑_{d ≤ N, d ≡ a} Λ(d)/d and (log N)/φ(q)
  have htriv_diff : ‖(∑ d ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ q) (d : ZMod q) *
        ((Λ d : ℝ) : ℂ) / (d : ℂ)) - ((Real.log (N : ℝ) : ℝ) : ℂ)‖ ≤
      Real.log 4 + 7 + C_cop := by
    have h1_val : (∑ d ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ q) (d : ZMod q) *
          ((Λ d : ℝ) : ℂ) / (d : ℂ)) =
        (((∑ d ∈ (Finset.Icc 1 N).filter (fun d => Nat.Coprime d q), Λ d / (d : ℝ) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hcop : Nat.Coprime d q
      · have hu : IsUnit (d : ZMod q) := (ZMod.isUnit_iff_coprime d q).mpr hcop
        rw [if_pos hcop, MulChar.one_apply hu, one_mul]; push_cast; rfl
      · have hnu : ¬ IsUnit (d : ZMod q) := mt (ZMod.isUnit_iff_coprime d q).mp hcop
        rw [if_neg hcop, (1 : DirichletCharacter ℂ q).map_nonunit hnu, zero_mul, zero_div]
    rw [h1_val, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsplit_cop : ∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ) =
        (∑ d ∈ (Finset.Icc 1 N).filter (fun d => Nat.Coprime d q), Λ d / (d : ℝ)) +
        (∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Coprime d q), Λ d / (d : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hncop := sum_vonMangoldt_div_not_coprime_le q N
    have hncop_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Coprime d q), Λ d / (d : ℝ) :=
      Finset.sum_nonneg fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have hprin := abs_sum_vonMangoldt_div_sub_log_le hN1
    rw [abs_le] at hprin ⊢
    constructor <;> linarith
  have hvm_ap : |(∑ d ∈ (Finset.Icc 1 N).filter (fun (d : ℕ) => (d : ZMod q) = a), Λ d / (d : ℝ)) -
      Real.log (N : ℝ) / (q.totient : ℝ)| ≤ (Real.log 4 + 7 + C_cop + C_nt) / (q.totient : ℝ) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, horth]
    have hsplit_char : ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          χ a⁻¹ * (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)) -
        (((Real.log (N : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)) =
        ((q.totient : ℂ))⁻¹ * (
          ((∑ d ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ q) (d : ZMod q) *
            ((Λ d : ℝ) : ℂ) / (d : ℂ)) - ((Real.log (N : ℝ) : ℝ) : ℂ)) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
            χ a⁻¹ * (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ))) := by
      have ha_inv : IsUnit a⁻¹ := isUnit_of_dvd_one ⟨a, (ZMod.inv_mul_of_unit a ha).symm⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
        MulChar.one_apply ha_inv, one_mul]
      push_cast
      ring
    rw [hsplit_char, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hφ_pos.le
    calc ‖((∑ d ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ q) (d : ZMod q) *
              ((Λ d : ℝ) : ℂ) / (d : ℂ)) - ((Real.log (N : ℝ) : ℝ) : ℂ)) +
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              χ a⁻¹ * (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ))‖
        ≤ ‖(∑ d ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ q) (d : ZMod q) *
              ((Λ d : ℝ) : ℂ) / (d : ℂ)) - ((Real.log (N : ℝ) : ℝ) : ℂ)‖ +
          ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              χ a⁻¹ * (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ (Real.log 4 + 7 + C_cop) + C_nt := by
          refine add_le_add htriv_diff ?_
          calc ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                χ a⁻¹ * (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ))‖
              ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
                  ‖χ a⁻¹ * (∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), Cχ χ := by
                refine Finset.sum_le_sum fun χ hχ => ?_
                rw [Finset.mem_erase] at hχ
                rw [norm_mul]
                calc ‖χ a⁻¹‖ * ‖∑ d ∈ Finset.Icc 1 N, χ (d : ZMod q) * ((Λ d : ℝ) : ℂ) / (d : ℂ)‖
                    ≤ 1 * Cχ χ := mul_le_mul (χ.norm_le_one _) (hCχ χ hχ.1 N) (norm_nonneg _) zero_le_one
                  _ = Cχ χ := one_mul _
            _ ≤ ∑ χ : DirichletCharacter ℂ q, Cχ χ :=
                Finset.sum_le_univ_sum_of_nonneg hCχ0
  -- Step C: Subtract non-prime prime powers (bounded by C_pp)
  have hpp_diff : 0 ≤ (∑ d ∈ (Finset.Icc 1 N).filter (fun (d : ℕ) => (d : ZMod q) = a), Λ d / (d : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 N).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a), Real.log (p : ℝ) / (p : ℝ)) ∧
      (∑ d ∈ (Finset.Icc 1 N).filter (fun (d : ℕ) => (d : ZMod q) = a), Λ d / (d : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 N).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a), Real.log (p : ℝ) / (p : ℝ)) ≤ C_pp := by
    have hsplit : ∑ d ∈ (Finset.Icc 1 N).filter (fun (d : ℕ) => (d : ZMod q) = a), Λ d / (d : ℝ) =
        (∑ p ∈ (Finset.Icc 1 N).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a), Real.log (p : ℝ) / (p : ℝ)) +
        (∑ d ∈ Finset.Icc 1 N, (if d.Prime then 0 else vonMangoldt.residueClass a d) / (d : ℝ)) := by
      have h1 : (Finset.Icc 1 N).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a) =
          ((Finset.Icc 1 N).filter (fun (d : ℕ) => (d : ZMod q) = a)).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [h1, ← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 N).filter (fun (d : ℕ) => (d : ZMod q) = a)) Nat.Prime]
      congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_filter] at hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
      · rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hda : (d : ZMod q) = a <;> by_cases hdp : d.Prime <;>
          simp [hda, hdp, vonMangoldt.residueClass, Set.indicator]
    rw [hsplit, add_sub_cancel_left]
    constructor
    · refine Finset.sum_nonneg fun d _ => div_nonneg ?_ (Nat.cast_nonneg _)
      split_ifs
      · exact le_rfl
      · exact vonMangoldt.residueClass_nonneg a d
    · exact hnonprime_sum.sum_le_tsum (Finset.Icc 1 N) fun d _ => by
        refine div_nonneg ?_ (Nat.cast_nonneg _)
        split_ifs
        · exact le_rfl
        · exact vonMangoldt.residueClass_nonneg a d
  -- Step D: Replace log N with log x (since N ≤ x < N + 1 and N ≥ 2, 0 ≤ log x - log N ≤ 1)
  have hlog_xN : 0 ≤ Real.log x - Real.log (N : ℝ) ∧ Real.log x - Real.log (N : ℝ) ≤ 1 := by
    have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    constructor
    · exact sub_nonneg.mpr (Real.log_le_log hN_Rpos hNx)
    · rw [← Real.log_div (by linarith) hN_Rpos.ne']
      have hdiv_le : x / (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hN_Rpos]
        have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        linarith
      calc Real.log (x / (N : ℝ)) ≤ x / (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_Rpos)
        _ ≤ 1 := by linarith
  -- Combine Steps B, C, D
  rw [abs_le] at hvm_ap ⊢
  have hlog_div : 0 ≤ (Real.log x - Real.log (N : ℝ)) / (q.totient : ℝ) ∧
      (Real.log x - Real.log (N : ℝ)) / (q.totient : ℝ) ≤ 1 / (q.totient : ℝ) :=
    ⟨div_nonneg hlog_xN.1 hφ_pos.le, div_le_div_of_nonneg_right hlog_xN.2 hφ_pos.le⟩
  have hsub_div : Real.log x / (q.totient : ℝ) - Real.log (N : ℝ) / (q.totient : ℝ) =
      (Real.log x - Real.log (N : ℝ)) / (q.totient : ℝ) := by ring
  constructor <;> linarith

/-- **Mertens' Second Theorem in Arithmetic Progressions** (pure-kernel Lean 4, zero external
hypotheses): via Abel summation from `mertens_first_ap`, for any `q ≥ 1` and unit `a : ZMod q`,
`∑_{p ≤ x prime, p ≡ a (q)} 1 / p = (log log x) / φ(q) + O_q(1)`. -/
theorem mertens_second_ap {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a),
          (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x) / (q.totient : ℝ)| ≤ C₂ := by
  classical
  rcases mertens_first_ap ha with ⟨C₁, hC₁0, hM1⟩
  have hq_pos : 0 < q := NeZero.pos q
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℕ → ℝ := fun p => if p.Prime ∧ (p : ZMod q) = a then Real.log (p : ℝ) / (p : ℝ) else 0
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  have hf_hasDeriv : ∀ t : ℝ, 2 ≤ t → HasDerivAt f (-(t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 := (Real.hasDerivAt_log ht_pos.ne').inv hlt_pos.ne'
    convert h1 using 1
    field_simp [ht_pos.ne', hlt_pos.ne']
  let C₂ : ℝ := (1 + |Real.log (Real.log 2)|) / (q.totient : ℝ) + 2 * C₁ / Real.log 2
  refine ⟨C₂, by positivity, ?_⟩
  intro x hx2
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ f t := fun t ht =>
    (hf_hasDeriv t ht.1).differentiableAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) x) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.congr (f := fun t : ℝ => -(t * (Real.log t) ^ 2)⁻¹) ?_ ?_
    · refine ContinuousOn.neg (ContinuousOn.inv₀ ?_ ?_)
      · refine continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht =>
          ne_of_gt (by linarith [ht.1])).pow 2)
      · intro t ht
        have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 hlt_pos.ne')
    · intro t ht; exact (hf_hasDeriv t ht.1).deriv
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hf_diff hf_int
  -- Identify LHS with ∑_{p ≤ x, p ≡ a (q)} 1 / p
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a), (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp),
      hc0, mul_zero, zero_add, zero_add, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [c, f]
    split_ifs with hpa
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpa.1.two_le
      have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [hlogp]
    · simp
  have hS_eq : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a),
        Real.log (p : ℝ) / (p : ℝ) := by
    intro t
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp),
      hc0, zero_add, zero_add, Finset.sum_filter]
  rw [hlhs] at habel
  -- Write M(t) = (log t)/φ(q) + R(t) with |R(t)| ≤ C₁ for t ≥ 2
  let M : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  let R : ℝ → ℝ := fun t => M t - Real.log t / (q.totient : ℝ)
  have hR_le : ∀ t : ℝ, 2 ≤ t → |R t| ≤ C₁ := fun t ht => by
    simp only [R, M, hS_eq]; exact hM1 t ht
  -- Exact antiderivatives for ∫_2^x 1/(t log t) dt and ∫_2^x 1/(t (log t)^2) dt
  have hint_loglog : ∫ t in Set.Ioc (2 : ℝ) x, (t * Real.log t)⁻¹ =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx2]
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun u : ℝ => Real.log (Real.log u)) ((t * Real.log t)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hx2] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h1 := (Real.hasDerivAt_log hlt_pos.ne').comp t (Real.hasDerivAt_log ht_pos.ne')
      convert h1 using 1
      · ext u; rfl
      · rw [mul_inv_rev, mul_comm]
    have hcont : ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.uIcc (2 : ℝ) x) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · exact continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => by
          rw [Set.uIcc_of_le hx2] at ht; exact ne_of_gt (by linarith [ht.1]))
      · intro t ht
        rw [Set.uIcc_of_le hx2] at ht
        exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hint_invlog : ∫ t in Set.Ioc (2 : ℝ) x, (t * (Real.log t) ^ 2)⁻¹ =
      (Real.log 2)⁻¹ - (Real.log x)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hx2]
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hx2] at ht
      have h := (hf_hasDeriv t ht.1).neg
      simpa [f, Pi.neg_def] using h
    have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.uIcc (2 : ℝ) x) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht => by
          rw [Set.uIcc_of_le hx2] at ht; exact ne_of_gt (by linarith [ht.1])).pow 2)
      · intro t ht
        rw [Set.uIcc_of_le hx2] at ht
        exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    linarith
  -- Split the Abel integral into main term + remainder
  have hmain_int : IntegrableOn (fun t : ℝ => (q.totient : ℝ)⁻¹ * (t * Real.log t)⁻¹)
      (Set.Ioc (2 : ℝ) x) := by
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.const_mul ?_ _) |>.mono_set Set.Ioc_subset_Icc_self
    refine ContinuousOn.inv₀ ?_ ?_
    · exact continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1]))
    · intro t ht; exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
  have hfull_int : IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹ * M t)
      (Set.Ioc (2 : ℝ) x) := by
    have h1_pos : IntegrableOn (fun t : ℝ => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        (Set.Ioc (2 : ℝ) x) :=
      (integrableOn_mul_sum_Icc c (by norm_num : (0 : ℝ) ≤ 2) hf_int).mono_set Set.Ioc_subset_Icc_self
    refine h1_pos.neg.congr_fun ?_ measurableSet_Ioc
    intro t ht
    simp only [Pi.neg_apply, M, (hf_hasDeriv t ht.1.le).deriv]
    ring
  have hrem_int : IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹ * R t)
      (Set.Ioc (2 : ℝ) x) := by
    refine (hfull_int.sub hmain_int).congr_fun ?_ measurableSet_Ioc
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    simp only [Pi.sub_apply, R]
    field_simp [ht_pos.ne', hlt_pos.ne', hφ_pos.ne']
  have hint_eq : -(∫ t in Set.Ioc (2 : ℝ) x, deriv f t * M t) =
      (Real.log (Real.log x) - Real.log (Real.log 2)) / (q.totient : ℝ) +
      ∫ t in Set.Ioc (2 : ℝ) x, (t * (Real.log t) ^ 2)⁻¹ * R t := by
    rw [← integral_neg]
    have hcongr : ∫ t in Set.Ioc (2 : ℝ) x, -(deriv f t * M t) =
        ∫ t in Set.Ioc (2 : ℝ) x, ((q.totient : ℝ)⁻¹ * (t * Real.log t)⁻¹ +
          (t * (Real.log t) ^ 2)⁻¹ * R t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      rw [(hf_hasDeriv t ht.1.le).deriv]
      simp only [R]
      field_simp [hlt_pos.ne']
      ring
    rw [hcongr, integral_add hmain_int hrem_int, integral_const_mul, hint_loglog, inv_mul_eq_div]
  have hrem_bound : |∫ t in Set.Ioc (2 : ℝ) x, (t * (Real.log t) ^ 2)⁻¹ * R t| ≤ C₁ / Real.log 2 := by
    have h1 := abs_integral_le_integral_abs (f := fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹ * R t)
      (μ := volume.restrict (Set.Ioc (2 : ℝ) x))
    have hdom_int : IntegrableOn (fun t : ℝ => C₁ * (t * (Real.log t) ^ 2)⁻¹) (Set.Ioc (2 : ℝ) x) := by
      refine (ContinuousOn.integrableOn_Icc (ContinuousOn.const_mul ?_ _)).mono_set Set.Ioc_subset_Icc_self
      refine ContinuousOn.inv₀ ?_ ?_
      · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht =>
          ne_of_gt (by linarith [ht.1])).pow 2)
      · intro t ht; exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
    have hmono : ∫ t in Set.Ioc (2 : ℝ) x, |(t * (Real.log t) ^ 2)⁻¹ * R t| ≤
        ∫ t in Set.Ioc (2 : ℝ) x, C₁ * (t * (Real.log t) ^ 2)⁻¹ := by
      refine setIntegral_mono_on hrem_int.abs hdom_int measurableSet_Ioc fun t ht => ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ht_pos (sq_pos_of_pos hlt_pos))), mul_comm]
      exact mul_le_mul_of_nonneg_right (hR_le t ht.1.le) (by positivity)
    rw [integral_const_mul, hint_invlog] at hmono
    have hinv_le : (Real.log 2)⁻¹ - (Real.log x)⁻¹ ≤ (Real.log 2)⁻¹ := by
      linarith [inv_pos.mpr hlogx_pos]
    calc |∫ t in Set.Ioc (2 : ℝ) x, (t * (Real.log t) ^ 2)⁻¹ * R t|
        ≤ C₁ * ((Real.log 2)⁻¹ - (Real.log x)⁻¹) := le_trans h1 hmono
      _ ≤ C₁ * (Real.log 2)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hC₁0
      _ = C₁ / Real.log 2 := by rw [div_eq_mul_inv]
  -- Assemble final difference
  have hfx_eq : f x * M x = 1 / (q.totient : ℝ) + R x / Real.log x := by
    simp only [f, R]
    field_simp [hlogx_pos.ne']
    ring
  have hdiff_eq : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a),
        (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) / (q.totient : ℝ) =
      (1 - Real.log (Real.log 2)) / (q.totient : ℝ) + R x / Real.log x +
        ∫ t in Set.Ioc (2 : ℝ) x, (t * (Real.log t) ^ 2)⁻¹ * R t := by
    change _ = _ at habel
    have h1 : f x * M x - ∫ t in Set.Ioc (2 : ℝ) x, deriv f t * M t =
        f x * M x + -(∫ t in Set.Ioc (2 : ℝ) x, deriv f t * M t) := by ring
    rw [habel, h1, hfx_eq, hint_eq]
    ring
  rw [hdiff_eq]
  have hRx_bound : |R x / Real.log x| ≤ C₁ / Real.log 2 := by
    rw [abs_div, abs_of_pos hlogx_pos]
    calc |R x| / Real.log x ≤ C₁ / Real.log x := div_le_div_of_nonneg_right (hR_le x hx2) hlogx_pos.le
      _ ≤ C₁ / Real.log 2 := div_le_div_of_nonneg_left hC₁0 hlog2_pos (Real.log_le_log zero_lt_two hx2)
  have hconst_bound : |(1 - Real.log (Real.log 2)) / (q.totient : ℝ)| ≤
      (1 + |Real.log (Real.log 2)|) / (q.totient : ℝ) := by
    rw [abs_div, abs_of_pos hφ_pos]
    refine div_le_div_of_nonneg_right ?_ hφ_pos.le
    calc |1 - Real.log (Real.log 2)| ≤ |1| + |Real.log (Real.log 2)| := abs_sub _ _
      _ = 1 + |Real.log (Real.log 2)| := by simp
  calc |(1 - Real.log (Real.log 2)) / (q.totient : ℝ) + R x / Real.log x +
        ∫ t in Set.Ioc (2 : ℝ) x, (t * (Real.log t) ^ 2)⁻¹ * R t|
      ≤ |(1 - Real.log (Real.log 2)) / (q.totient : ℝ) + R x / Real.log x| +
        |∫ t in Set.Ioc (2 : ℝ) x, (t * (Real.log t) ^ 2)⁻¹ * R t| := abs_add_le _ _
    _ ≤ |(1 - Real.log (Real.log 2)) / (q.totient : ℝ)| + |R x / Real.log x| +
        |∫ t in Set.Ioc (2 : ℝ) x, (t * (Real.log t) ^ 2)⁻¹ * R t| := by
        linarith [abs_add_le ((1 - Real.log (Real.log 2)) / (q.totient : ℝ)) (R x / Real.log x)]
    _ ≤ C₂ := by
        have h2 : C₁ / Real.log 2 + C₁ / Real.log 2 = 2 * C₁ / Real.log 2 := by ring
        simp only [C₂]; linarith

/-- Unweighted Mertens' First Theorem (`q = 1` specialization):
`∑_{p ≤ x prime} (log p) / p = log x + O(1)`. -/
theorem mertens_first_primes :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
        Real.log x| ≤ C₁ := by
  rcases mertens_first_ap (q := 1) (a := (1 : ZMod 1)) isUnit_one with ⟨C₁, hC₁0, h⟩
  refine ⟨C₁, hC₁0, fun x hx => ?_⟩
  have h1 := h x hx
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod 1) = 1) =
      (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    ext p; simp [Subsingleton.elim (p : ZMod 1) 1]
  simpa [hfilt, Nat.totient_one] using h1

/-- Unweighted Mertens' Second Theorem (`q = 1` specialization):
`∑_{p ≤ x prime} 1 / p = log log x + O(1)`. -/
theorem mertens_second_primes :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)| ≤ C₂ := by
  rcases mertens_second_ap (q := 1) (a := (1 : ZMod 1)) isUnit_one with ⟨C₂, hC₂0, h⟩
  refine ⟨C₂, hC₂0, fun x hx => ?_⟩
  have h1 := h x hx
  have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod 1) = 1) =
      (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    ext p; simp [Subsingleton.elim (p : ZMod 1) 1]
  simpa [hfilt, Nat.totient_one] using h1

/-- Interval Mertens' Second Theorem with quantitative `O(1 / log a)` error term
(directly via Abel summation on `[a, b]` from `mertens_first_primes`):
`∑_{a < p ≤ b prime} 1 / p = log (log b / log a) + O(1 / log a)`. -/
theorem mertens_second_interval_primes :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log b / Real.log a)| ≤ C / Real.log a := by
  rcases mertens_first_primes with ⟨C₁, hC₁0, hM1⟩
  refine ⟨3 * C₁, by positivity, ?_⟩
  intro a b ha2 hab
  have ha_pos : 0 < a := by linarith
  have hb2 : 2 ≤ b := le_trans ha2 hab
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb_pos : 0 < Real.log b := Real.log_pos (by linarith)
  let c : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) / (p : ℝ) else 0
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  have hf_hasDeriv : ∀ t : ℝ, 2 ≤ t → HasDerivAt f (-(t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 := (Real.hasDerivAt_log ht_pos.ne').inv hlt_pos.ne'
    convert h1 using 1
    field_simp [ht_pos.ne', hlt_pos.ne']
  have hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t := fun t ht =>
    (hf_hasDeriv t (le_trans ha2 ht.1)).differentiableAt
  have hf_int : IntegrableOn (deriv f) (Set.Icc a b) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.congr (f := fun t : ℝ => -(t * (Real.log t) ^ 2)⁻¹) ?_ ?_
    · refine ContinuousOn.neg (ContinuousOn.inv₀ ?_ ?_)
      · refine continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht =>
          ne_of_gt (by linarith [ht.1])).pow 2)
      · intro t ht
        have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 hlt_pos.ne')
    · intro t ht; exact (hf_hasDeriv t (le_trans ha2 ht.1)).deriv
  have habel := sum_mul_eq_sub_sub_integral_mul c ha_pos.le hab hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [c, f]
    split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [hlogp]
    · simp
  have hS_eq : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    intro t
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp)]
    simp only [c, Nat.not_prime_zero, ↓reduceIte, zero_add, Finset.sum_filter]
  let M : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
  let R : ℝ → ℝ := fun t => M t - Real.log t
  have hR_le : ∀ t : ℝ, 2 ≤ t → |R t| ≤ C₁ := fun t ht => by
    simp only [R, M, hS_eq]; exact hM1 t ht
  have hint_loglog : ∫ t in Set.Ioc a b, (t * Real.log t)⁻¹ =
      Real.log (Real.log b) - Real.log (Real.log a) := by
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ => Real.log (Real.log u)) ((t * Real.log t)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h1 := (Real.hasDerivAt_log hlt_pos.ne').comp t (Real.hasDerivAt_log ht_pos.ne')
      convert h1 using 1
      · ext u; rfl
      · rw [mul_inv_rev, mul_comm]
    have hcont : ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.uIcc a b) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · exact continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => by
          rw [Set.uIcc_of_le hab] at ht; exact ne_of_gt (by linarith [ht.1]))
      · intro t ht
        rw [Set.uIcc_of_le hab] at ht
        exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hint_invlog : ∫ t in Set.Ioc a b, (t * (Real.log t) ^ 2)⁻¹ =
      (Real.log a)⁻¹ - (Real.log b)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * (Real.log t) ^ 2)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := (hf_hasDeriv t (le_trans ha2 ht.1)).neg
      simpa [f, Pi.neg_def] using h
    have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.uIcc a b) := by
      refine ContinuousOn.inv₀ ?_ ?_
      · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht => by
          rw [Set.uIcc_of_le hab] at ht; exact ne_of_gt (by linarith [ht.1])).pow 2)
      · intro t ht
        rw [Set.uIcc_of_le hab] at ht
        exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    linarith
  have hmain_int : IntegrableOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.Ioc a b) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    refine ContinuousOn.inv₀ ?_ ?_
    · exact continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1]))
    · intro t ht; exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
  have hfull_int : IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹ * M t) (Set.Ioc a b) := by
    have h1_pos : IntegrableOn (fun t : ℝ => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        (Set.Ioc a b) :=
      (integrableOn_mul_sum_Icc c ha_pos.le hf_int).mono_set Set.Ioc_subset_Icc_self
    refine h1_pos.neg.congr_fun ?_ measurableSet_Ioc
    intro t ht
    simp only [Pi.neg_apply, M, (hf_hasDeriv t (le_trans ha2 ht.1.le)).deriv]
    ring
  have hrem_int : IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹ * R t) (Set.Ioc a b) := by
    refine (hfull_int.sub hmain_int).congr_fun ?_ measurableSet_Ioc
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    simp only [Pi.sub_apply, R]
    field_simp [ht_pos.ne', hlt_pos.ne']
  have hint_eq : -(∫ t in Set.Ioc a b, deriv f t * M t) =
      (Real.log (Real.log b) - Real.log (Real.log a)) +
      ∫ t in Set.Ioc a b, (t * (Real.log t) ^ 2)⁻¹ * R t := by
    rw [← integral_neg]
    have hcongr : ∫ t in Set.Ioc a b, -(deriv f t * M t) =
        ∫ t in Set.Ioc a b, ((t * Real.log t)⁻¹ + (t * (Real.log t) ^ 2)⁻¹ * R t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      rw [(hf_hasDeriv t (le_trans ha2 ht.1.le)).deriv]
      simp only [R]
      field_simp [hlt_pos.ne']
      ring
    rw [hcongr, integral_add hmain_int hrem_int, hint_loglog]
  have hrem_bound : |∫ t in Set.Ioc a b, (t * (Real.log t) ^ 2)⁻¹ * R t| ≤ C₁ / Real.log a := by
    have h1 := abs_integral_le_integral_abs (f := fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹ * R t)
      (μ := volume.restrict (Set.Ioc a b))
    have hdom_int : IntegrableOn (fun t : ℝ => C₁ * (t * (Real.log t) ^ 2)⁻¹) (Set.Ioc a b) := by
      refine (ContinuousOn.integrableOn_Icc (ContinuousOn.const_mul ?_ _)).mono_set Set.Ioc_subset_Icc_self
      refine ContinuousOn.inv₀ ?_ ?_
      · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht =>
          ne_of_gt (by linarith [ht.1])).pow 2)
      · intro t ht; exact mul_ne_zero (by linarith [ht.1]) (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
    have hmono : ∫ t in Set.Ioc a b, |(t * (Real.log t) ^ 2)⁻¹ * R t| ≤
        ∫ t in Set.Ioc a b, C₁ * (t * (Real.log t) ^ 2)⁻¹ := by
      refine setIntegral_mono_on hrem_int.abs hdom_int measurableSet_Ioc fun t ht => ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      rw [abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ht_pos (sq_pos_of_pos hlt_pos))), mul_comm]
      exact mul_le_mul_of_nonneg_right (hR_le t (le_trans ha2 ht.1.le)) (by positivity)
    rw [integral_const_mul, hint_invlog] at hmono
    have hinv_le : (Real.log a)⁻¹ - (Real.log b)⁻¹ ≤ (Real.log a)⁻¹ := by
      linarith [inv_pos.mpr hlogb_pos]
    calc |∫ t in Set.Ioc a b, (t * (Real.log t) ^ 2)⁻¹ * R t|
        ≤ C₁ * ((Real.log a)⁻¹ - (Real.log b)⁻¹) := le_trans h1 hmono
      _ ≤ C₁ * (Real.log a)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hC₁0
      _ = C₁ / Real.log a := by rw [div_eq_mul_inv]
  have hdiff_eq : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log b / Real.log a) =
      R b / Real.log b - R a / Real.log a +
        ∫ t in Set.Ioc a b, (t * (Real.log t) ^ 2)⁻¹ * R t := by
    rw [← hlhs, habel, Real.log_div hlogb_pos.ne' hloga_pos.ne']
    have hfb : f b * M b = 1 + R b / Real.log b := by
      simp only [f, R]; field_simp [hlogb_pos.ne']; ring
    have hfa : f a * M a = 1 + R a / Real.log a := by
      simp only [f, R]; field_simp [hloga_pos.ne']; ring
    change (f b * M b - f a * M a - ∫ t in Set.Ioc a b, deriv f t * M t) - _ = _
    have h1 : f b * M b - f a * M a - ∫ t in Set.Ioc a b, deriv f t * M t =
        f b * M b - f a * M a + -(∫ t in Set.Ioc a b, deriv f t * M t) := by ring
    rw [h1, hfb, hfa, hint_eq]
    ring
  rw [hdiff_eq]
  have hRb : |R b / Real.log b| ≤ C₁ / Real.log a := by
    rw [abs_div, abs_of_pos hlogb_pos]
    calc |R b| / Real.log b ≤ C₁ / Real.log b := div_le_div_of_nonneg_right (hR_le b hb2) hlogb_pos.le
      _ ≤ C₁ / Real.log a := div_le_div_of_nonneg_left hC₁0 hloga_pos (Real.log_le_log ha_pos hab)
  have hRa : |R a / Real.log a| ≤ C₁ / Real.log a := by
    rw [abs_div, abs_of_pos hloga_pos]
    exact div_le_div_of_nonneg_right (hR_le a ha2) hloga_pos.le
  calc |R b / Real.log b - R a / Real.log a + ∫ t in Set.Ioc a b, (t * (Real.log t) ^ 2)⁻¹ * R t|
      ≤ |R b / Real.log b - R a / Real.log a| + |∫ t in Set.Ioc a b, (t * (Real.log t) ^ 2)⁻¹ * R t| :=
        abs_add_le _ _
    _ ≤ |R b / Real.log b| + |R a / Real.log a| + |∫ t in Set.Ioc a b, (t * (Real.log t) ^ 2)⁻¹ * R t| := by
        linarith [abs_sub (R b / Real.log b) (R a / Real.log a)]
    _ ≤ 3 * C₁ / Real.log a := by
        have h3 : C₁ / Real.log a + C₁ / Real.log a + C₁ / Real.log a = 3 * C₁ / Real.log a := by ring
        linarith

end ErdosStrausTypeII
