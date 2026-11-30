/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosStrausTypeII.Specs
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval

import Mathlib.Tactic

/-!
# Erdős–Straus Fixed-Shift Setup, Two-Branch Criterion, Shifts 3 & 7, and Worked Examples

Formalizes Section 2 of *Erdős–Straus: A Sieve Bound on the Type II Branch for Fixed Shifts*:
1. Core definitions: Erdős–Straus decomposition `HasErdosStraus`, shift denominator
   `shiftDenom p c = (p + c) / 4`, `ShiftWorks`, `TypeIIWorks`, `TypeIWorks`,
   least working shift `leastShift p : ℕ∞` (honest without assuming the Erdős–Straus conjecture),
   `typeIIFailSet C N`, `typeIIFailCount C N` (`E_C(N)`), and `leastShiftGtCount K N`.
2. Denominator bounds (`p/4 < x ≤ 3p/4`, `0 < c ≤ 2p`) and small prime cases
   (`k(2) = 2`, `k(p) = 1` for `p ≡ 3 (mod 4)`).
3. The two-unit-fraction divisor rule (`two_unit_fraction_iff`, `two_unit_fraction_iff_coprime`).
4. Remark 1 (`rem:branches` / Theorem B): Coprimality Lemma B0, equivalence of `ShiftWorks`
   with `TypeIIWorks ∨ TypeIWorks`, divisibility of `(x_c, y, z)` by `p` on each branch,
   and the signed prime-power valuation characterization of the Type II branch.
5. Remark 2 (`rem:shifts37`): Exact characterizations of shift 3 (`k(p) > 3`) and shift 7
   (`k(p) > 7`), and the exact identity `E_{3, 7}(N) = #{p ≤ N prime : k(p) > 7}` for all `N`.
6. Worked examples (`p = 3361, 73, 1129`) and converse counterexample (`p = 17, c = 7`).
-/

@[expose] public section

namespace ErdosStrausTypeII

/-! ### 1. Core Definitions -/

/-- `n` admits a three-unit-fraction Erdős–Straus representation `4/n = 1/x + 1/y + 1/z`. -/
def HasErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

/-! ### 2. Basic Properties of `leastShift` and Denominator Bounds -/

theorem leastShift_le_of_shiftWorks {p c : ℕ} (h : ShiftWorks p c) :
    leastShift p ≤ (c : ℕ∞) := by
  unfold leastShift
  exact iInf₂_le c h

theorem lt_leastShift_iff {p K : ℕ} :
    (K : ℕ∞) < leastShift p ↔ ∀ c : ℕ, c ≤ K → ¬ ShiftWorks p c := by
  rw [show (K : ℕ∞) < leastShift p ↔ ((K + 1 : ℕ) : ℕ∞) ≤ leastShift p by
    cases h : leastShift p with
    | top => simp
    | coe n =>
      simp only [Nat.cast_lt, Nat.cast_le]
      omega]
  unfold leastShift
  simp only [le_iInf_iff, Nat.cast_le]
  constructor
  · intro h c hc hwork
    have := h c hwork
    omega
  · intro h c hwork
    by_contra hlt
    exact h c (by omega) hwork

theorem leastShift_eq_of_min {p c₀ : ℕ} (h₀ : ShiftWorks p c₀)
    (hmin : ∀ c : ℕ, c < c₀ → ¬ ShiftWorks p c) :
    leastShift p = (c₀ : ℕ∞) := by
  apply le_antisymm
  · exact leastShift_le_of_shiftWorks h₀
  · unfold leastShift
    simp only [le_iInf_iff, Nat.cast_le]
    intro c hc
    by_contra hlt
    exact hmin c (by omega) hc

theorem shiftDenom_mul_four {p c : ℕ} (h4 : 4 ∣ p + c) :
    4 * shiftDenom p c = p + c := by
  unfold shiftDenom
  exact Nat.mul_div_cancel' h4

theorem shiftDenom_pos {p c : ℕ} (hp : 0 < p) (hc : 0 < c) (h4 : 4 ∣ p + c) :
    0 < shiftDenom p c := by
  have h := shiftDenom_mul_four h4
  omega

/-- If `4/p = 1/x + 1/y + 1/z` with `0 < x ≤ y ≤ z` and `p > 0`, then `p < 4x ≤ 3p`,
so `c = 4x - p` satisfies `0 < c ≤ 2p`, `4 ∣ p + c`, and `ShiftWorks p c`. -/
theorem shift_bounds_of_decomposition {p x y z : ℕ}
    (hp : 0 < p) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) :
    p < 4 * x ∧ 4 * x ≤ 3 * p ∧ ShiftWorks p (4 * x - p) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have hpq : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have hxq : (0 : ℚ) < x := Nat.cast_pos.mpr hx
  have hyq : (0 : ℚ) < y := Nat.cast_pos.mpr hy
  have hzq : (0 : ℚ) < z := Nat.cast_pos.mpr hz
  have h1 : (1 : ℚ) / (x : ℚ) < 4 / (p : ℚ) := by
    have hpos : (0 : ℚ) < 1 / (y : ℚ) + 1 / (z : ℚ) := by positivity
    linarith
  have hlt : p < 4 * x := by
    have h1' : (p : ℚ) < 4 * (x : ℚ) := by
      have := (div_lt_div_iff₀ hxq hpq).mp h1
      linarith
    exact_mod_cast h1'
  have h2 : (4 : ℚ) / (p : ℚ) ≤ 3 / (x : ℚ) := by
    have hyx : (1 : ℚ) / (y : ℚ) ≤ 1 / (x : ℚ) :=
      one_div_le_one_div_of_le hxq (Nat.cast_le.mpr hxy)
    have hzx : (1 : ℚ) / (z : ℚ) ≤ 1 / (x : ℚ) :=
      one_div_le_one_div_of_le hxq (Nat.cast_le.mpr (le_trans hxy hyz))
    have hsum3 : (1 : ℚ) / (x : ℚ) + 1 / (x : ℚ) + 1 / (x : ℚ) = 3 / (x : ℚ) := by ring
    linarith
  have hle : 4 * x ≤ 3 * p := by
    have h2' : 4 * (x : ℚ) ≤ 3 * (p : ℚ) := by
      have := (div_le_div_iff₀ hpq hxq).mp h2
      linarith
    exact_mod_cast h2'
  refine ⟨hlt, hle, by omega, ?_, y, z, hy, hz, ?_⟩
  · refine ⟨x, ?_⟩
    omega
  · have hden : shiftDenom p (4 * x - p) = x := by
      unfold shiftDenom
      have hadd : p + (4 * x - p) = 4 * x := by omega
      rw [hadd, Nat.mul_div_right x (by norm_num)]
    rw [hden]
    exact heq

/-- For `p = 2`: `4/2 = 1/1 + 1/2 + 1/2` gives `ShiftWorks 2 2` and `leastShift 2 = 2`. -/
theorem leastShift_two : leastShift 2 = (2 : ℕ∞) := by
  apply leastShift_eq_of_min
  · refine ⟨by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, ?_⟩
    unfold shiftDenom
    norm_num
  · intro c hc ⟨hcpos, h4, _⟩
    have hc_lt : c < 2 := Nat.cast_lt.mp hc
    have hc1 : c = 1 := by omega
    subst hc1
    norm_num at h4

/-- For every prime `p ≡ 3 (mod 4)`, shift `c = 1` succeeds with `x₁ = (p + 1)/4`,
`y = z = 2 * p * x₁`, so `leastShift p = 1`. -/
theorem leastShift_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    leastShift p = (1 : ℕ∞) := by
  apply leastShift_eq_of_min
  · have h4 : 4 ∣ p + 1 := by omega
    set x := shiftDenom p 1
    have hx4 : 4 * x = p + 1 := shiftDenom_mul_four h4
    have hxpos : 0 < x := by omega
    have hppos : 0 < p := hp.pos
    refine ⟨by norm_num, h4, 2 * p * x, 2 * p * x, by positivity, by positivity, ?_⟩
    have hxq : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hxpos)
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hppos)
    have hx4q : (4 : ℚ) * (x : ℚ) = (p : ℚ) + 1 := by exact_mod_cast hx4
    calc (4 : ℚ) / (p : ℚ) = ((4 : ℚ) * (x : ℚ)) / ((p : ℚ) * (x : ℚ)) := by field_simp
      _ = ((p : ℚ) + 1) / ((p : ℚ) * (x : ℚ)) := by rw [hx4q]
      _ = 1 / (x : ℚ) + 1 / ((2 * p * x : ℕ) : ℚ) + 1 / ((2 * p * x : ℕ) : ℚ) := by
          push_cast; field_simp; ring
  · intro c hc ⟨hcpos, _, _⟩
    omega

/-- Any prime `p` with `k(p) > 3` (in fact `k(p) > 2`) must satisfy `p ≡ 1 (mod 4)`. -/
theorem mod_four_eq_one_of_two_lt_leastShift {p : ℕ} (hp : p.Prime)
    (hgt : (2 : ℕ∞) < leastShift p) : p % 4 = 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · rw [leastShift_two] at hgt
    exact absurd hgt (lt_irrefl _)
  · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · exact h1
    · rw [leastShift_of_mod_four_eq_three hp h3] at hgt
      exact absurd hgt (by decide)

theorem mod_four_eq_one_of_three_lt_leastShift {p : ℕ} (hp : p.Prime)
    (hgt : (3 : ℕ∞) < leastShift p) : p % 4 = 1 :=
  mod_four_eq_one_of_two_lt_leastShift hp (lt_trans (by decide : (2 : ℕ∞) < 3) hgt)

/-! ### 3. Two-Unit-Fraction Divisor Rule (Theorem A) -/

/-- Rational-to-natural identity for `a / b = 1 / y + 1 / z`. -/
theorem two_unit_fraction_rat_iff {a b y z : ℕ}
    (hb : 0 < b) (hy : 0 < y) (hz : 0 < z) :
    (a : ℚ) / (b : ℚ) = 1 / (y : ℚ) + 1 / (z : ℚ) ↔ a * (y * z) = b * (y + z) := by
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy)
  have hzq : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hz)
  constructor
  · intro h
    have hq : (a : ℚ) * ((y : ℚ) * (z : ℚ)) = (b : ℚ) * ((y : ℚ) + (z : ℚ)) := by
      field_simp at h
      linarith
    exact_mod_cast hq
  · intro h
    have hq : (a : ℚ) * ((y : ℚ) * (z : ℚ)) = (b : ℚ) * ((y : ℚ) + (z : ℚ)) := by
      exact_mod_cast h
    field_simp
    linarith

/-- Theorem A (coprime form): for `a, b > 0`, `a/b = 1/y + 1/z` in positive integers `y, z`
iff there exist coprime positive `u, v` with `u * v ∣ b` and `a ∣ (b / (u * v)) * (u + v)`. -/
theorem two_unit_fraction_iff_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (a : ℚ) / (b : ℚ) = 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
      (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
        u * v ∣ b ∧ a ∣ (b / (u * v)) * (u + v)) := by
  constructor
  · rintro ⟨y, z, hy, hz, hrat⟩
    have heq : a * (y * z) = b * (y + z) := (two_unit_fraction_rat_iff hb hy hz).mp hrat
    set g := Nat.gcd y z
    have hg : 0 < g := Nat.gcd_pos_of_pos_left z hy
    set u := y / g
    set v := z / g
    have hy_eq : y = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y z)).symm
    have hz_eq : z = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right y z)).symm
    have hu : 0 < u := by
      rcases Nat.eq_zero_or_pos u with hu0 | hupos
      · rw [hu0, mul_zero] at hy_eq; omega
      · exact hupos
    have hv : 0 < v := by
      rcases Nat.eq_zero_or_pos v with hv0 | hvpos
      · rw [hv0, mul_zero] at hz_eq; omega
      · exact hvpos
    have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
    have heq' : a * g * (u * v) = b * (u + v) := by
      have hmul : g * (a * g * (u * v)) = g * (b * (u + v)) := by
        calc g * (a * g * (u * v))
            = a * ((g * u) * (g * v)) := by ring
          _ = a * (y * z) := by rw [← hy_eq, ← hz_eq]
          _ = b * (y + z) := heq
          _ = g * (b * (u + v)) := by rw [hy_eq, hz_eq]; ring
      exact Nat.eq_of_mul_eq_mul_left hg hmul
    have hcop_uv_sum : Nat.Coprime (u * v) (u + v) := by
      refine Nat.Coprime.mul_left ?_ ?_
      · simpa using (Nat.coprime_mul_left_add_right u v 1).mpr hcop
      · simpa [add_comm] using (Nat.coprime_mul_left_add_right v u 1).mpr hcop.symm
    have huv_dvd : u * v ∣ b := by
      have h1 : u * v ∣ b * (u + v) := ⟨a * g, by linarith⟩
      exact hcop_uv_sum.dvd_of_dvd_mul_right h1
    refine ⟨u, v, hu, hv, hcop, huv_dvd, ?_⟩
    set t := b / (u * v)
    have hb_eq : b = t * (u * v) := by
      rw [mul_comm]
      exact (Nat.mul_div_cancel' huv_dvd).symm
    have huv_pos : 0 < u * v := Nat.mul_pos hu hv
    have hag : a * g = t * (u + v) := by
      apply Nat.eq_of_mul_eq_mul_right huv_pos
      calc a * g * (u * v) = b * (u + v) := heq'
        _ = t * (u * v) * (u + v) := by rw [hb_eq]
        _ = t * (u + v) * (u * v) := by ring
    exact ⟨g, hag.symm⟩
  · rintro ⟨u, v, hu, hv, _, huv_dvd, hdvd⟩
    set t := b / (u * v)
    have hb_eq : b = t * (u * v) := by
      rw [mul_comm]
      exact (Nat.mul_div_cancel' huv_dvd).symm
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · rw [ht0, zero_mul] at hb_eq; omega
      · exact htpos
    rcases hdvd with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0, mul_zero] at hm
        have : 0 < t * (u + v) := Nat.mul_pos ht_pos (by omega)
        omega
      · exact hmpos
    refine ⟨m * v, m * u, Nat.mul_pos hm_pos hv, Nat.mul_pos hm_pos hu, ?_⟩
    rw [two_unit_fraction_rat_iff hb (Nat.mul_pos hm_pos hv) (Nat.mul_pos hm_pos hu)]
    calc a * (m * v * (m * u))
        = (a * m) * (m * (u * v)) := by ring
      _ = (t * (u + v)) * (m * (u * v)) := by rw [← hm]
      _ = (t * (u * v)) * (m * v + m * u) := by ring
      _ = b * (m * v + m * u) := by rw [← hb_eq]

/-- Theorem A when `gcd(a, b) = 1`: `a/b = 1/y + 1/z` iff there exist coprime positive
`u, v` with `u * v ∣ b` and `a ∣ u + v`. -/
theorem two_unit_fraction_iff_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (a : ℚ) / (b : ℚ) = 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
      (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ u * v ∣ b ∧ a ∣ u + v) := by
  rw [two_unit_fraction_iff_coprime ha hb]
  constructor
  · rintro ⟨u, v, hu, hv, huv_cop, huv_dvd, ha_dvd⟩
    have ht_dvd : b / (u * v) ∣ b := Nat.div_dvd_of_dvd huv_dvd
    have hcop_at : Nat.Coprime a (b / (u * v)) := hcop.coprime_dvd_right ht_dvd
    exact ⟨u, v, hu, hv, huv_cop, huv_dvd, hcop_at.dvd_of_dvd_mul_left ha_dvd⟩
  · rintro ⟨u, v, hu, hv, huv_cop, huv_dvd, ha_dvd⟩
    exact ⟨u, v, hu, hv, huv_cop, huv_dvd, dvd_mul_of_dvd_right ha_dvd _⟩

/-- Theorem A (divisor form): `a/b = 1/y + 1/z` iff `b` has positive divisors `d₁, d₂`
with `a ∣ d₁ + d₂`. -/
theorem two_unit_fraction_iff_divisors {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (a : ℚ) / (b : ℚ) = 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
      (∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d₁ ∣ b ∧ d₂ ∣ b ∧ a ∣ d₁ + d₂) := by
  constructor
  · intro h
    rcases (two_unit_fraction_iff_coprime ha hb).mp h with ⟨u, v, hu, hv, _, huv_dvd, ha_dvd⟩
    set t := b / (u * v)
    have hb_eq : b = t * (u * v) := by
      rw [mul_comm]; exact (Nat.mul_div_cancel' huv_dvd).symm
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with ht0 | htpos
      · rw [ht0, zero_mul] at hb_eq; omega
      · exact htpos
    refine ⟨t * u, t * v, Nat.mul_pos ht_pos hu, Nat.mul_pos ht_pos hv, ?_, ?_, ?_⟩
    · exact ⟨v, by linarith⟩
    · exact ⟨u, by linarith⟩
    · simpa [mul_add] using ha_dvd
  · rintro ⟨d₁, d₂, hd₁, hd₂, h1, h2, ha_dvd⟩
    rcases ha_dvd with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · rw [hm0, mul_zero] at hm; omega
      · exact hmpos
    rcases h1 with ⟨k₁, hk₁⟩
    rcases h2 with ⟨k₂, hk₂⟩
    have hk₁_pos : 0 < k₁ := by
      rcases Nat.eq_zero_or_pos k₁ with h0 | hpos
      · rw [h0, mul_zero] at hk₁; omega
      · exact hpos
    have hk₂_pos : 0 < k₂ := by
      rcases Nat.eq_zero_or_pos k₂ with h0 | hpos
      · rw [h0, mul_zero] at hk₂; omega
      · exact hpos
    refine ⟨k₁ * m, k₂ * m, Nat.mul_pos hk₁_pos hm_pos, Nat.mul_pos hk₂_pos hm_pos, ?_⟩
    rw [two_unit_fraction_rat_iff hb (Nat.mul_pos hk₁_pos hm_pos) (Nat.mul_pos hk₂_pos hm_pos)]
    have hmul : (d₁ * d₂) * (a * (k₁ * m * (k₂ * m))) = (d₁ * d₂) * (b * (k₁ * m + k₂ * m)) := by
      calc (d₁ * d₂) * (a * (k₁ * m * (k₂ * m)))
          = (a * m) * ((d₁ * k₁) * (d₂ * k₂)) * m := by ring
        _ = (d₁ + d₂) * (b * b) * m := by rw [← hm, ← hk₁, ← hk₂]
        _ = (d₁ * d₂) * (b * (k₁ * m + k₂ * m)) := by
          have haux : b * (d₁ + d₂) = d₁ * d₂ * (k₁ + k₂) := by
            calc b * (d₁ + d₂) = b * d₁ + b * d₂ := by ring
              _ = (d₂ * k₂) * d₁ + (d₁ * k₁) * d₂ := by nth_rw 1 [hk₂]; nth_rw 1 [hk₁]
              _ = d₁ * d₂ * (k₁ + k₂) := by ring
          calc (d₁ + d₂) * (b * b) * m = (b * (d₁ + d₂)) * b * m := by ring
            _ = (d₁ * d₂ * (k₁ + k₂)) * b * m := by rw [haux]
            _ = (d₁ * d₂) * (b * (k₁ * m + k₂ * m)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd₁ hd₂) hmul

/-! ### 4. Coprimality Lemma B0 and Two-Branch Criterion (Remark 1 / Theorem B) -/

/-- Coprimality of `x_c` and `c` whenever `p` is prime, `4 ∣ p + c`, and `c < p`. -/
theorem coprime_shiftDenom_of_lt {p c : ℕ} (hp : p.Prime) (hc : 0 < c)
    (hlt : c < p) (h4 : 4 ∣ p + c) :
    Nat.Coprime (shiftDenom p c) c := by
  refine Nat.coprime_of_dvd' fun r hr hrx hrc => ?_
  have hrp : r ∣ p := by
    have h4x : r ∣ 4 * shiftDenom p c := dvd_mul_of_dvd_right hrx 4
    rw [shiftDenom_mul_four h4] at h4x
    exact (Nat.dvd_add_left hrc).mp h4x
  have heq : r = p := (hp.eq_one_or_self_of_dvd r hrp).resolve_left hr.ne_one
  have hle : r ≤ c := Nat.le_of_dvd hc hrc
  omega

/-- Lemma B0: For prime `p ≥ 5` and `0 < c ≤ 2 * p` with `4 ∣ p + c`, we have
`gcd(c, p * x_c) = 1`, `gcd(x_c, c) = 1`, and `¬ p ∣ x_c`. -/
theorem coprime_shift_prod_of_le_two_mul {p c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : 0 < c) (hle : c ≤ 2 * p) (h4 : 4 ∣ p + c) :
    Nat.Coprime c (p * shiftDenom p c) ∧ Nat.Coprime (shiftDenom p c) c ∧
      ¬ p ∣ shiftDenom p c := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hc_odd : c % 2 = 1 := by omega
  have h4x : 4 * shiftDenom p c = p + c := shiftDenom_mul_four h4
  have hx_lt_p : shiftDenom p c < p := by omega
  have hx_pos : 0 < shiftDenom p c := by omega
  have hp_ndvd_x : ¬ p ∣ shiftDenom p c := Nat.not_dvd_of_pos_of_lt hx_pos hx_lt_p
  have hcop_cp : Nat.Coprime c p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpc
    rcases hpc with ⟨k, hk⟩
    have hk_eq : k = 1 := by
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
      have hk2 : k ≤ 2 := by nlinarith
      have hk_ne2 : k ≠ 2 := by rintro rfl; omega
      omega
    rw [hk_eq, mul_one] at hk
    omega
  have hcop_cx : Nat.Coprime c (shiftDenom p c) := by
    refine Nat.coprime_of_dvd' fun r hr hrc hrx => ?_
    have hrp : r ∣ p := by
      have h1 : r ∣ 4 * shiftDenom p c := dvd_mul_of_dvd_right hrx 4
      rw [h4x] at h1
      exact (Nat.dvd_add_left hrc).mp h1
    have heq : r = p := (hp.eq_one_or_self_of_dvd r hrp).resolve_left hr.ne_one
    rw [heq] at hrc
    exact False.elim ((hp.coprime_iff_not_dvd.mp hcop_cp.symm) hrc)
  exact ⟨hcop_cp.mul_right hcop_cx, hcop_cx.symm, hp_ndvd_x⟩

/-- Remark 1 / Theorem B: For prime `p ≥ 5` and `0 < c ≤ 2 * p` with `4 ∣ p + c`,
shift `c` works at `p` iff either the Type II branch or the Type I branch succeeds. -/
theorem shiftWorks_iff_typeII_or_typeI {p c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : 0 < c) (hle : c ≤ 2 * p) (h4 : 4 ∣ p + c) :
    ShiftWorks p c ↔ TypeIIWorks p c ∨ TypeIWorks p c := by
  have ⟨hcop_cN, _, hp_ndvd_x⟩ := coprime_shift_prod_of_le_two_mul hp hp5 hc hle h4
  have hp_pos : 0 < p := hp.pos
  have hx_pos : 0 < shiftDenom p c := shiftDenom_pos hp_pos hc h4
  have hN_pos : 0 < p * shiftDenom p c := Nat.mul_pos hp_pos hx_pos
  have h4x : 4 * shiftDenom p c = p + c := shiftDenom_mul_four h4
  have hshift_rat : ∀ y z : ℕ, 0 < y → 0 < z →
      ((4 : ℚ) / (p : ℚ) = 1 / ((shiftDenom p c : ℕ) : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) ↔
        (c : ℚ) / ((p * shiftDenom p c : ℕ) : ℚ) = 1 / (y : ℚ) + 1 / (z : ℚ)) := by
    intro y z _ _
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
    have hxq : ((shiftDenom p c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx_pos)
    have h4xq : (4 : ℚ) * ((shiftDenom p c : ℕ) : ℚ) = (p : ℚ) + (c : ℚ) := by exact_mod_cast h4x
    have hsub : (4 : ℚ) / (p : ℚ) - 1 / ((shiftDenom p c : ℕ) : ℚ) =
        (c : ℚ) / ((p * shiftDenom p c : ℕ) : ℚ) := by
      push_cast
      field_simp
      linarith
    constructor <;> intro h <;> linarith
  have hshift_iff_uv : ShiftWorks p c ↔
      ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ u * v ∣ p * shiftDenom p c ∧ c ∣ u + v := by
    rw [← two_unit_fraction_iff_of_coprime hc hN_pos hcop_cN]
    constructor
    · rintro ⟨_, _, y, z, hy, hz, hrat⟩
      exact ⟨y, z, hy, hz, (hshift_rat y z hy hz).mp hrat⟩
    · rintro ⟨y, z, hy, hz, hrat⟩
      exact ⟨hc, h4, y, z, hy, hz, (hshift_rat y z hy hz).mpr hrat⟩
  rw [hshift_iff_uv]
  constructor
  · rintro ⟨u, v, hu, hv, huv_cop, huv_dvd, hc_dvd⟩
    by_cases hpu : p ∣ u
    · rcases hpu with ⟨d₁, rfl⟩
      have hd₁ : 0 < d₁ := by
        rcases Nat.eq_zero_or_pos d₁ with rfl | hpos
        · simp at hu
        · exact hpos
      have hd₁v_cop : Nat.Coprime d₁ v := huv_cop.coprime_dvd_left (dvd_mul_left d₁ p)
      have hd₁v_dvd : d₁ * v ∣ shiftDenom p c := by
        have h1 : p * (d₁ * v) ∣ p * shiftDenom p c := by simpa [mul_assoc] using huv_dvd
        exact (Nat.mul_dvd_mul_iff_left hp_pos).mp h1
      exact Or.inr ⟨hc, h4, d₁, v, hd₁, hv, hd₁v_cop, hd₁v_dvd, hc_dvd⟩
    · by_cases hpv : p ∣ v
      · rcases hpv with ⟨d₁, rfl⟩
        have hd₁ : 0 < d₁ := by
          rcases Nat.eq_zero_or_pos d₁ with rfl | hpos
          · simp at hv
          · exact hpos
        have hd₁u_cop : Nat.Coprime d₁ u := huv_cop.symm.coprime_dvd_left (dvd_mul_left d₁ p)
        have hd₁u_dvd : d₁ * u ∣ shiftDenom p c := by
          have h1 : p * (d₁ * u) ∣ p * shiftDenom p c := by
            have : u * (p * d₁) = p * (d₁ * u) := by ring
            rwa [← this]
          exact (Nat.mul_dvd_mul_iff_left hp_pos).mp h1
        exact Or.inr ⟨hc, h4, d₁, u, hd₁, hu, hd₁u_cop, hd₁u_dvd, by simpa [add_comm] using hc_dvd⟩
      · have hcop_p_uv : Nat.Coprime p (u * v) :=
          (hp.coprime_iff_not_dvd.mpr hpu).mul_right (hp.coprime_iff_not_dvd.mpr hpv)
        have huv_dvd_x : u * v ∣ shiftDenom p c :=
          hcop_p_uv.symm.dvd_of_dvd_mul_left huv_dvd
        exact Or.inl ⟨hc, h4, u, v, hu, hv, huv_cop, huv_dvd_x, hc_dvd⟩
  · rintro (⟨_, _, d₁, d₂, hd₁, hd₂, hcop, hdvd, hc_dvd⟩ | ⟨_, _, d₁, d₂, hd₁, hd₂, hcop, hdvd, hc_dvd⟩)
    · exact ⟨d₁, d₂, hd₁, hd₂, hcop, dvd_mul_of_dvd_right hdvd p, hc_dvd⟩
    · have hp_ndvd_d₂ : ¬ p ∣ d₂ := fun h => hp_ndvd_x (dvd_trans (dvd_trans h (dvd_mul_left d₂ d₁)) hdvd)
      have hcop_pd₁_d₂ : Nat.Coprime (p * d₁) d₂ :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_d₂).mul_left hcop
      have hdvd' : p * d₁ * d₂ ∣ p * shiftDenom p c := by
        rw [mul_assoc]
        exact Nat.mul_dvd_mul_left p hdvd
      exact ⟨p * d₁, d₂, Nat.mul_pos hp_pos hd₁, hd₂, hcop_pd₁_d₂, hdvd', hc_dvd⟩

/-- Every Type II witness at shift `c` produces an explicit Erdős–Straus solution
`4/p = 1/x_c + 1/y + 1/z` with `p ∣ y`, `p ∣ z`, and (when `x_c < p`) `¬ p ∣ x_c`. -/
theorem typeIIWorks_gives_solution {p c : ℕ} (hp : 0 < p) (h : TypeIIWorks p c) :
    ShiftWorks p c ∧ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ p ∣ y ∧ p ∣ z ∧
      (4 : ℚ) / (p : ℚ) = 1 / ((shiftDenom p c : ℕ) : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
  rcases h with ⟨hc, h4, d₁, d₂, hd₁, hd₂, _, hdvd, hc_dvd⟩
  set x := shiftDenom p c
  have h4x : 4 * x = p + c := shiftDenom_mul_four h4
  have hx_pos : 0 < x := shiftDenom_pos hp hc h4
  rcases hdvd with ⟨t, ht⟩
  rcases hc_dvd with ⟨m, hm⟩
  have ht_pos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp at ht; omega
    · exact hpos
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hm; omega
    · exact hpos
  set y := p * (t * d₂ * m)
  set z := p * (t * d₁ * m)
  have hy_pos : 0 < y := by positivity
  have hz_pos : 0 < z := by positivity
  have hrat : (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have hxq : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx_pos)
    have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy_pos)
    have hzq : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hz_pos)
    have h4xq : (4 : ℚ) * (x : ℚ) = (p : ℚ) + (c : ℚ) := by exact_mod_cast h4x
    have htq : (x : ℚ) = (d₁ : ℚ) * (d₂ : ℚ) * (t : ℚ) := by exact_mod_cast ht
    have hmq : (d₁ : ℚ) + (d₂ : ℚ) = (c : ℚ) * (m : ℚ) := by exact_mod_cast hm
    have hydef : (y : ℚ) = (p : ℚ) * ((t : ℚ) * (d₂ : ℚ) * (m : ℚ)) := by
      dsimp only [y]; push_cast; ring
    have hzdef : (z : ℚ) = (p : ℚ) * ((t : ℚ) * (d₁ : ℚ) * (m : ℚ)) := by
      dsimp only [z]; push_cast; ring
    field_simp
    rw [hydef, hzdef]
    linear_combination
      (p : ℚ) * ((t : ℚ) * (d₂ : ℚ) * (m : ℚ)) * ((p : ℚ) * ((t : ℚ) * (d₁ : ℚ) * (m : ℚ))) * h4xq -
      (p : ℚ) * ((p : ℚ) * ((t : ℚ) * (d₁ : ℚ) * (m : ℚ))) * htq -
      (p : ℚ) * ((p : ℚ) * ((t : ℚ) * (d₂ : ℚ) * (m : ℚ))) * htq +
      (p : ℚ) ^ 2 * (t : ℚ) ^ 2 * (d₁ : ℚ) * (d₂ : ℚ) * (m : ℚ) * hmq.symm
  exact ⟨⟨hc, h4, y, z, hy_pos, hz_pos, hrat⟩, y, z, hy_pos, hz_pos,
    dvd_mul_right p _, dvd_mul_right p _, hrat⟩

/-- Type II branch equivalence with signed prime-power products `∏ q^{e_q} = -1` in `(ZMod c)ˣ`
(Remark 1, bullet 1). -/
theorem typeIIWorks_iff_signed_prime_powers {p c : ℕ} [NeZero c]
    (hc : 0 < c) (h4 : 4 ∣ p + c) (hp : 0 < p)
    (hcop_xc : Nat.Coprime (shiftDenom p c) c) :
    TypeIIWorks p c ↔
      ∃ e : ℕ → ℤ,
        (∀ q ∈ (shiftDenom p c).primeFactors, |e q| ≤ ((shiftDenom p c).factorization q : ℤ)) ∧
        (∏ q ∈ (shiftDenom p c).primeFactors,
          (if h : Nat.Coprime q c then (ZMod.unitOfCoprime q h) ^ (e q) else 1)) = (-1 : (ZMod c)ˣ) := by
  set x := shiftDenom p c
  have hx_pos : 0 < x := shiftDenom_pos hp hc h4
  have hq_cop : ∀ q ∈ x.primeFactors, Nat.Coprime q c := fun q hq =>
    hcop_xc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)
  constructor
  · rintro ⟨_, _, d₁, d₂, hd₁, hd₂, hd_cop, hdvd, hc_dvd⟩
    let e : ℕ → ℤ := fun q => (d₂.factorization q : ℤ) - (d₁.factorization q : ℤ)
    refine ⟨e, ?_, ?_⟩
    · intro q hq
      have hfac_le : d₁.factorization q + d₂.factorization q ≤ x.factorization q := by
        rw [← Finsupp.add_apply, ← Nat.factorization_mul (Nat.ne_of_gt hd₁) (Nat.ne_of_gt hd₂)]
        exact Nat.factorization_le_iff_dvd (Nat.ne_of_gt (Nat.mul_pos hd₁ hd₂)) (Nat.ne_of_gt hx_pos)
          |>.mpr hdvd q
      have habs : |e q| ≤ (d₁.factorization q : ℤ) + (d₂.factorization q : ℤ) := by
        simp only [e]
        rw [abs_le]
        omega
      have hcast : (d₁.factorization q : ℤ) + (d₂.factorization q : ℤ) ≤ (x.factorization q : ℤ) := by
        exact_mod_cast hfac_le
      exact le_trans habs hcast
    · have hd₁_dvd : d₁ ∣ x := dvd_trans (dvd_mul_right d₁ d₂) hdvd
      have hd₂_dvd : d₂ ∣ x := dvd_trans (dvd_mul_left d₂ d₁) hdvd
      have hcop_d₁ : Nat.Coprime d₁ c := hcop_xc.coprime_dvd_left hd₁_dvd
      have hcop_d₂ : Nat.Coprime d₂ c := hcop_xc.coprime_dvd_left hd₂_dvd
      have hprod_d : ∀ (d : ℕ) (hd : 0 < d) (hdd : d ∣ x) (hdc : Nat.Coprime d c),
          (∏ q ∈ x.primeFactors,
            (if h : Nat.Coprime q c then (ZMod.unitOfCoprime q h) ^ (d.factorization q : ℤ) else 1)) =
            ZMod.unitOfCoprime d hdc := by
        intro d hd hdd hdc
        ext
        rw [← Units.coeHom_apply, map_prod, ZMod.coe_unitOfCoprime]
        simp only [Units.coeHom_apply]
        have h1 : ∀ q ∈ x.primeFactors,
            ((if h : Nat.Coprime q c then (ZMod.unitOfCoprime q h) ^ (d.factorization q : ℤ) else 1 : (ZMod c)ˣ) : ZMod c) =
              ((q ^ d.factorization q : ℕ) : ZMod c) := by
          intro q hq
          rw [dif_pos (hq_cop q hq)]
          simp [zpow_natCast, ZMod.coe_unitOfCoprime]
        rw [Finset.prod_congr rfl h1, ← Nat.cast_prod]
        congr 1
        have hsub : d.primeFactors ⊆ x.primeFactors :=
          Nat.primeFactors_mono hdd (Nat.ne_of_gt hx_pos)
        rw [← Finset.prod_subset hsub]
        · rw [← Nat.support_factorization]
          exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hd)
        · intro q _ hq_not
          have h0 : d.factorization q = 0 := Finsupp.notMem_support_iff.mp (by
            rwa [Nat.support_factorization])
          simp [h0]
      have hsplit : (∏ q ∈ x.primeFactors,
            (if h : Nat.Coprime q c then (ZMod.unitOfCoprime q h) ^ (e q) else 1)) =
          (∏ q ∈ x.primeFactors,
            (if h : Nat.Coprime q c then (ZMod.unitOfCoprime q h) ^ (d₂.factorization q : ℤ) else 1)) *
          (∏ q ∈ x.primeFactors,
            (if h : Nat.Coprime q c then (ZMod.unitOfCoprime q h) ^ (d₁.factorization q : ℤ) else 1))⁻¹ := by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        rw [dif_pos (hq_cop q hq), dif_pos (hq_cop q hq), dif_pos (hq_cop q hq)]
        simp only [e, zpow_sub, div_eq_mul_inv]
      rw [hsplit, hprod_d d₂ hd₂ hd₂_dvd hcop_d₂, hprod_d d₁ hd₁ hd₁_dvd hcop_d₁]
      rw [mul_inv_eq_iff_eq_mul]
      ext
      simp only [Units.val_mul, Units.val_neg, Units.val_one, ZMod.coe_unitOfCoprime, neg_one_mul]
      have hzero : ((d₁ + d₂ : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hc_dvd
      push_cast at hzero
      exact eq_neg_of_add_eq_zero_right hzero
  · rintro ⟨e, he_le, hprod⟩
    let d₁ := ∏ q ∈ x.primeFactors, q ^ (-e q).toNat
    let d₂ := ∏ q ∈ x.primeFactors, q ^ (e q).toNat
    have hd₁ : 0 < d₁ := Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    have hd₂ : 0 < d₂ := Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    have hcop_d : Nat.Coprime d₁ d₂ := by
      refine Nat.coprime_of_dvd' fun r hr hr1 hr2 => ?_
      have hr1' : ∃ q ∈ x.primeFactors, r ∣ q ^ (-e q).toNat :=
        hr.prime.exists_mem_finset_dvd hr1
      rcases hr1' with ⟨q₁, hq₁, hrq₁⟩
      have hq₁p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁
      have hr_eq_q₁ : r = q₁ := (hq₁p.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrq₁)).resolve_left hr.ne_one
      have hpos1 : 0 < (-e q₁).toNat := by
        by_contra h0
        have h0' : (-e q₁).toNat = 0 := by omega
        rw [h0', pow_zero] at hrq₁
        exact hr.not_dvd_one hrq₁
      have hr2' : ∃ q ∈ x.primeFactors, r ∣ q ^ (e q).toNat :=
        hr.prime.exists_mem_finset_dvd hr2
      rcases hr2' with ⟨q₂, hq₂, hrq₂⟩
      have hq₂p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂
      have hr_eq_q₂ : r = q₂ := (hq₂p.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hrq₂)).resolve_left hr.ne_one
      have hq_eq : q₁ = q₂ := hr_eq_q₁.symm.trans hr_eq_q₂
      subst hq_eq
      have hpos2 : 0 < (e q₁).toNat := by
        by_contra h0
        have h0' : (e q₁).toNat = 0 := by omega
        rw [h0', pow_zero] at hrq₂
        exact hr.not_dvd_one hrq₂
      omega
    have hdvd_x : d₁ * d₂ ∣ x := by
      have hprod_mul : d₁ * d₂ = ∏ q ∈ x.primeFactors, q ^ ((-e q).toNat + (e q).toNat) := by
        simp only [d₁, d₂, ← Finset.prod_mul_distrib, ← pow_add]
      rw [hprod_mul]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hx_pos)]
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => Nat.pow_dvd_pow q ?_
      have hle := he_le q hq
      rw [abs_le] at hle
      omega
    have hc_dvd : c ∣ d₁ + d₂ := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      have hcop_d₁ : Nat.Coprime d₁ c := hcop_xc.coprime_dvd_left (dvd_trans (dvd_mul_right _ _) hdvd_x)
      have hcop_d₂ : Nat.Coprime d₂ c := hcop_xc.coprime_dvd_left (dvd_trans (dvd_mul_left _ _) hdvd_x)
      have hunit_eq : ZMod.unitOfCoprime d₂ hcop_d₂ * (ZMod.unitOfCoprime d₁ hcop_d₁)⁻¹ = (-1 : (ZMod c)ˣ) := by
        rw [← hprod]
        have hu : ∀ (f : ℕ → ℕ) (hcop_f : Nat.Coprime (∏ q ∈ x.primeFactors, q ^ f q) c),
            ZMod.unitOfCoprime (∏ q ∈ x.primeFactors, q ^ f q) hcop_f =
            ∏ q ∈ x.primeFactors, (if h : Nat.Coprime q c then (ZMod.unitOfCoprime q h) ^ (f q : ℤ) else 1) := by
          intro f hcop_f
          ext
          conv_rhs => rw [← Units.coeHom_apply, map_prod]
          simp only [ZMod.coe_unitOfCoprime, Nat.cast_prod, Units.coeHom_apply]
          refine Finset.prod_congr rfl fun q hq => ?_
          rw [dif_pos (hq_cop q hq)]
          simp [zpow_natCast, ZMod.coe_unitOfCoprime]
        rw [hu (fun q => (e q).toNat) hcop_d₂, hu (fun q => (-e q).toNat) hcop_d₁]
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        rw [dif_pos (hq_cop q hq), dif_pos (hq_cop q hq), dif_pos (hq_cop q hq)]
        rw [← zpow_neg, ← zpow_add]
        congr 1
        omega
      have hval := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hunit_eq)
      simp only [Units.val_mul, Units.val_neg, Units.val_one, ZMod.coe_unitOfCoprime, neg_one_mul] at hval
      rw [hval]
      ring
    exact ⟨hc, h4, d₁, d₂, hd₁, hd₂, hcop_d, hdvd_x, hc_dvd⟩

/-! ### 5. Remark 2: Exact Characterizations at Shifts 3 and 7 -/

/-- Helper: if every prime factor of `n > 0` satisfies `q % 3 = 1`, then `n % 3 = 1`. -/
theorem mod_three_eq_one_of_primeFactors {n : ℕ} (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ n → q % 3 = 1) : n % 3 = 1 := by
  have hprod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
  rw [← hprod, Finsupp.prod, Nat.support_factorization]
  have hz : ((∏ q ∈ n.primeFactors, q ^ n.factorization q : ℕ) : ZMod 3) = 1 := by
    push_cast
    refine Finset.prod_eq_one fun q hq => ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hq1 : (q : ZMod 3) = 1 := by
      have hm := h q hqp hqd
      rw [← ZMod.natCast_mod q 3, hm]
      rfl
    rw [hq1, one_pow]
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast] at hval
  exact hval

/-- Helper: if every prime factor of `n > 0` lies in `{1, 2, 4} mod 7`, then `n % 7 ∈ {1, 2, 4}`. -/
theorem mod_seven_qr_of_primeFactors {n : ℕ} (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ n → q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) :
    n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by
  have hprod := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn)
  rw [← hprod, Finsupp.prod, Nat.support_factorization]
  suffices ∀ S : Finset ℕ, (∀ q ∈ S, q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) →
      (∏ q ∈ S, q ^ n.factorization q) % 7 = 1 ∨
      (∏ q ∈ S, q ^ n.factorization q) % 7 = 2 ∨
      (∏ q ∈ S, q ^ n.factorization q) % 7 = 4 by
    exact this n.primeFactors fun q hq =>
      h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; left; simp
  | @insert a s ha ih =>
    intro hS
    rw [Finset.prod_insert ha]
    have ha' : a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4 := hS a (Finset.mem_insert_self a s)
    have hpow : ∀ k : ℕ, (a ^ k) % 7 = 1 ∨ (a ^ k) % 7 = 2 ∨ (a ^ k) % 7 = 4 := by
      intro k
      induction k with
      | zero => left; simp
      | succ k ihk =>
        rw [pow_succ, Nat.mul_mod]
        rcases ihk with h1 | h1 | h1 <;> rcases ha' with a1 | a1 | a1 <;>
          (rw [h1, a1]; decide)
    have h1 := hpow (n.factorization a)
    have h2 := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Nat.mul_mod]
    rcases h1 with x1 | x1 | x1 <;> rcases h2 with y1 | y1 | y1 <;>
      (rw [x1, y1]; decide)

/-- Exact characterization of shift 3 failure (Remark 2): for prime `p ≡ 1 (mod 4)`,
Type II fails at `c = 3`, both branches fail at `c = 3`, `k(p) > 3`, and
`p ≡ 1 (mod 24) ∧ ∀ q prime ∣ (p + 3)/4, q ≡ 1 (mod 3)` are all equivalent. -/
theorem shift3_fail_iff {p : ℕ} (hp : p.Prime) (hmod4 : p % 4 = 1) :
    (¬ TypeIIWorks p 3 ↔
      p % 24 = 1 ∧ ∀ q, q.Prime → q ∣ shiftDenom p 3 → q % 3 = 1) ∧
    (¬ TypeIIWorks p 3 ↔ ¬ ShiftWorks p 3) ∧
    (¬ ShiftWorks p 3 ↔ (3 : ℕ∞) < leastShift p) := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · by_contra hlt
      have : p = 3 := by omega
      subst this; omega
  have h4 : 4 ∣ p + 3 := by omega
  have h4x : 4 * shiftDenom p 3 = p + 3 := shiftDenom_mul_four h4
  have hx_pos : 0 < shiftDenom p 3 := shiftDenom_pos hp.pos (by norm_num) h4
  have hiff_cond : ¬ TypeIIWorks p 3 ↔
      p % 24 = 1 ∧ ∀ q, q.Prime → q ∣ shiftDenom p 3 → q % 3 = 1 := by
    constructor
    · intro hfail
      have h3ndvd_x : ¬ 3 ∣ shiftDenom p 3 := by
        intro h3x
        have h3p : 3 ∣ p := by
          have : 3 ∣ 4 * shiftDenom p 3 := dvd_mul_of_dvd_right h3x 4
          rw [h4x] at this
          exact (Nat.dvd_add_left (dvd_refl 3)).mp this
        have := (hp.eq_one_or_self_of_dvd 3 h3p).resolve_left (by norm_num)
        omega
      have hall1 : ∀ q, q.Prime → q ∣ shiftDenom p 3 → q % 3 = 1 := by
        intro q hqp hqd
        have hq3 : q % 3 ≠ 0 := fun h0 => h3ndvd_x (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqd)
        have hq2 : q % 3 ≠ 2 := by
          intro h2
          apply hfail
          refine ⟨by norm_num, h4, 1, q, by norm_num, hqp.pos, Nat.coprime_one_left q, ?_, ?_⟩
          · simpa using hqd
          · omega
        omega
      have hx1 : shiftDenom p 3 % 3 = 1 := mod_three_eq_one_of_primeFactors hx_pos hall1
      have h2ndvd_x : ¬ 2 ∣ shiftDenom p 3 := fun h2x => by
        have := hall1 2 Nat.prime_two h2x
        omega
      refine ⟨by omega, hall1⟩
    · rintro ⟨hp24, hall1⟩ hwork
      rcases hwork with ⟨_, _, d₁, d₂, hd₁, hd₂, _, hdvd, h3dvd⟩
      have hd₁_dvd : d₁ ∣ shiftDenom p 3 := dvd_trans (dvd_mul_right d₁ d₂) hdvd
      have hd₂_dvd : d₂ ∣ shiftDenom p 3 := dvd_trans (dvd_mul_left d₂ d₁) hdvd
      have hm1 : d₁ % 3 = 1 := mod_three_eq_one_of_primeFactors hd₁ fun q hqp hq =>
        hall1 q hqp (dvd_trans hq hd₁_dvd)
      have hm2 : d₂ % 3 = 1 := mod_three_eq_one_of_primeFactors hd₂ fun q hqp hq =>
        hall1 q hqp (dvd_trans hq hd₂_dvd)
      omega
  have hiff_both : ¬ TypeIIWorks p 3 ↔ ¬ ShiftWorks p 3 := by
    rw [shiftWorks_iff_typeII_or_typeI hp hp5 (by norm_num) (by omega) h4]
    constructor
    · intro hfail
      have ⟨hp24, hall1⟩ := hiff_cond.mp hfail
      rintro (hII | hI)
      · exact hfail hII
      · rcases hI with ⟨_, _, d₁, d₂, hd₁, hd₂, _, hdvd, h3dvd⟩
        have hd₁_dvd : d₁ ∣ shiftDenom p 3 := dvd_trans (dvd_mul_right d₁ d₂) hdvd
        have hd₂_dvd : d₂ ∣ shiftDenom p 3 := dvd_trans (dvd_mul_left d₂ d₁) hdvd
        have hm1 : d₁ % 3 = 1 := mod_three_eq_one_of_primeFactors hd₁ fun q hqp hq =>
          hall1 q hqp (dvd_trans hq hd₁_dvd)
        have hm2 : d₂ % 3 = 1 := mod_three_eq_one_of_primeFactors hd₂ fun q hqp hq =>
          hall1 q hqp (dvd_trans hq hd₂_dvd)
        have h3zero : (p * d₁ + d₂) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
        rw [Nat.add_mod, Nat.mul_mod, show p % 3 = 1 by omega, hm1, hm2] at h3zero
        norm_num at h3zero
    · intro hboth hII
      exact hboth (Or.inl hII)
  have hiff_k : ¬ ShiftWorks p 3 ↔ (3 : ℕ∞) < leastShift p := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, lt_leastShift_iff]
    constructor
    · intro h3 c hc hwc
      rcases hwc with ⟨hcpos, hc4, hrest⟩
      have hc3 : c = 3 := by omega
      subst hc3
      exact h3 ⟨hcpos, hc4, hrest⟩
    · intro hall
      exact hall 3 le_rfl
  exact ⟨hiff_cond, hiff_both, hiff_k⟩

/-- Exact characterization of shift 7 failure for primes `p ≡ 1 (mod 24)` (Remark 2 / Dahan):
Type II fails at `c = 7`, both branches fail at `c = 7`, and every prime factor of
`m_7 = (p + 7)/4` is a quadratic residue mod 7 (`q % 7 ∈ {1, 2, 4}`) are equivalent. -/
theorem shift7_fail_iff_of_mod24 {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1) :
    (¬ TypeIIWorks p 7 ↔
      ∀ q, q.Prime → q ∣ shiftDenom p 7 → q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) ∧
    (¬ TypeIIWorks p 7 ↔ ¬ ShiftWorks p 7) := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le; omega
  have hp_gt7 : 7 < p := by
    by_contra hle
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      have := hp.two_le
      omega
    rcases hcases with rfl | rfl | rfl | rfl <;> omega
  have h4 : 4 ∣ p + 7 := by omega
  have h4x : 4 * shiftDenom p 7 = p + 7 := shiftDenom_mul_four h4
  have hx_pos : 0 < shiftDenom p 7 := shiftDenom_pos hp.pos (by norm_num) h4
  have h2_dvd_x : 2 ∣ shiftDenom p 7 := by omega
  have h7_ndvd_x : ¬ 7 ∣ shiftDenom p 7 := by
    intro h7x
    have h7p : 7 ∣ p := by
      have : 7 ∣ 4 * shiftDenom p 7 := dvd_mul_of_dvd_right h7x 4
      rw [h4x] at this
      exact (Nat.dvd_add_left (dvd_refl 7)).mp this
    have := (hp.eq_one_or_self_of_dvd 7 h7p).resolve_left (by norm_num)
    omega
  have hiff_cond : ¬ TypeIIWorks p 7 ↔
      ∀ q, q.Prime → q ∣ shiftDenom p 7 → q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4 := by
    constructor
    · intro hfail q hqp hqd
      have hq0 : q % 7 ≠ 0 := fun h0 => h7_ndvd_x (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqd)
      have hq6 : q % 7 ≠ 6 := by
        intro h6
        apply hfail
        refine ⟨by norm_num, h4, 1, q, by norm_num, hqp.pos, Nat.coprime_one_left q, ?_, ?_⟩
        · simpa using hqd
        · omega
      have hq3 : q % 7 ≠ 3 := by
        intro h3
        have hcop2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h2q => by
          have := (hqp.eq_one_or_self_of_dvd 2 h2q).resolve_left (by norm_num)
          omega)
        have h2q_dvd : 2 * q ∣ shiftDenom p 7 := hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd_x hqd
        apply hfail
        refine ⟨by norm_num, h4, 1, 2 * q, by norm_num, Nat.mul_pos (by norm_num) hqp.pos,
          Nat.coprime_one_left _, ?_, ?_⟩
        · simpa using h2q_dvd
        · omega
      have hq5 : q % 7 ≠ 5 := by
        intro h5
        have hcop2q : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun h2q => by
          have := (hqp.eq_one_or_self_of_dvd 2 h2q).resolve_left (by norm_num)
          omega)
        have h2q_dvd : 2 * q ∣ shiftDenom p 7 := hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd_x hqd
        apply hfail
        refine ⟨by norm_num, h4, 2, q, by norm_num, hqp.pos, hcop2q, h2q_dvd, by omega⟩
      omega
    · intro hall hwork
      rcases hwork with ⟨_, _, d₁, d₂, hd₁, hd₂, _, hdvd, h7dvd⟩
      have hd₁_dvd : d₁ ∣ shiftDenom p 7 := dvd_trans (dvd_mul_right d₁ d₂) hdvd
      have hd₂_dvd : d₂ ∣ shiftDenom p 7 := dvd_trans (dvd_mul_left d₂ d₁) hdvd
      have h1 := mod_seven_qr_of_primeFactors hd₁ fun q hqp hq => hall q hqp (dvd_trans hq hd₁_dvd)
      have h2 := mod_seven_qr_of_primeFactors hd₂ fun q hqp hq => hall q hqp (dvd_trans hq hd₂_dvd)
      rcases h1 with a1 | a2 | a4 <;> rcases h2 with b1 | b2 | b4 <;> omega
  have hiff_both : ¬ TypeIIWorks p 7 ↔ ¬ ShiftWorks p 7 := by
    rw [shiftWorks_iff_typeII_or_typeI hp hp5 (by norm_num) (by omega) h4]
    constructor
    · intro hfail
      have hall := hiff_cond.mp hfail
      have hx_qr := mod_seven_qr_of_primeFactors hx_pos hall
      have hp_qr : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
        rcases hx_qr with h1 | h2 | h4' <;> omega
      rintro (hII | hI)
      · exact hfail hII
      · rcases hI with ⟨_, _, d₁, d₂, hd₁, hd₂, _, hdvd, h7dvd⟩
        have hd₁_dvd : d₁ ∣ shiftDenom p 7 := dvd_trans (dvd_mul_right d₁ d₂) hdvd
        have hd₂_dvd : d₂ ∣ shiftDenom p 7 := dvd_trans (dvd_mul_left d₂ d₁) hdvd
        have h1 := mod_seven_qr_of_primeFactors hd₁ fun q hqp hq => hall q hqp (dvd_trans hq hd₁_dvd)
        have h2 := mod_seven_qr_of_primeFactors hd₂ fun q hqp hq => hall q hqp (dvd_trans hq hd₂_dvd)
        have h7zero : (p * d₁ + d₂) % 7 = 0 := Nat.mod_eq_zero_of_dvd h7dvd
        rw [Nat.add_mod, Nat.mul_mod] at h7zero
        rcases hp_qr with p1 | p1 | p1 <;> rcases h1 with a1 | a1 | a1 <;> rcases h2 with b1 | b1 | b1 <;>
          (rw [p1, a1, b1] at h7zero; norm_num at h7zero)
    · intro hboth hII
      exact hboth (Or.inl hII)
  exact ⟨hiff_cond, hiff_both⟩

/-- Exact characterization of `k(p) > 7` for EVERY prime `p` (Remark 2):
`k(p) > 7` iff `p ≡ 1, 25, or 121 (mod 168)`, every prime factor of `(p + 3)/4` is `≡ 1 (mod 3)`,
and every prime factor of `(p + 7)/4` is `≡ 1, 2, or 4 (mod 7)`. -/
theorem leastShift_gt_seven_iff {p : ℕ} (hp : p.Prime) :
    (7 : ℕ∞) < leastShift p ↔
      (p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) ∧
      (∀ q, q.Prime → q ∣ shiftDenom p 3 → q % 3 = 1) ∧
      (∀ q, q.Prime → q ∣ shiftDenom p 7 → q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) := by
  constructor
  · intro hgt7
    have hgt3 : (3 : ℕ∞) < leastShift p := lt_trans (by decide : (3 : ℕ∞) < 7) hgt7
    have hmod4 : p % 4 = 1 := mod_four_eq_one_of_three_lt_leastShift hp hgt3
    have ⟨h3cond, h3both, h3k⟩ := shift3_fail_iff hp hmod4
    have h3fail : ¬ TypeIIWorks p 3 := h3both.mpr (h3k.mpr hgt3)
    have ⟨hp24, hall3⟩ := h3cond.mp h3fail
    have h7fail_both : ¬ ShiftWorks p 7 := ((lt_leastShift_iff (K := 7)).mp hgt7) 7 le_rfl
    have ⟨h7cond, h7both⟩ := shift7_fail_iff_of_mod24 hp hp24
    have hall7 := h7cond.mp (h7both.mpr h7fail_both)
    have h4 : 4 ∣ p + 7 := by omega
    have h4x : 4 * shiftDenom p 7 = p + 7 := shiftDenom_mul_four h4
    have hx_pos : 0 < shiftDenom p 7 := shiftDenom_pos hp.pos (by norm_num) h4
    have hx_qr := mod_seven_qr_of_primeFactors hx_pos hall7
    have hp168 : p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121 := by
      rcases hx_qr with h1 | h2 | h4' <;> omega
    exact ⟨hp168, hall3, hall7⟩
  · rintro ⟨hp168, hall3, hall7⟩
    have hp24 : p % 24 = 1 := by omega
    have hmod4 : p % 4 = 1 := by omega
    have ⟨h3cond, h3both, _⟩ := shift3_fail_iff hp hmod4
    have ⟨h7cond, h7both⟩ := shift7_fail_iff_of_mod24 hp hp24
    have h3s : ¬ ShiftWorks p 3 := h3both.mp (h3cond.mpr ⟨hp24, hall3⟩)
    have h7s : ¬ ShiftWorks p 7 := h7both.mp (h7cond.mpr hall7)
    rw [show (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) from rfl, lt_leastShift_iff]
    intro c hc hwc
    rcases hwc with ⟨hcpos, hc4, hrest⟩
    have hc37 : c = 3 ∨ c = 7 := by omega
    rcases hc37 with rfl | rfl
    · exact h3s ⟨hcpos, hc4, hrest⟩
    · exact h7s ⟨hcpos, hc4, hrest⟩

/-- For EVERY `N : ℕ`, `E_{3, 7}(N) = #{p ≤ N prime : k(p) > 7}` identically (Remark 2). -/
theorem typeIIFailCount_3_7_eq_leastShiftGtCount_7 (N : ℕ) :
    typeIIFailCount ({3, 7} : Finset ℕ) N = leastShiftGtCount 7 N := by
  classical
  unfold typeIIFailCount typeIIFailSet leastShiftGtCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq]
  constructor
  · rintro ⟨hIcc, hp, hmod4, hfail3, hfail7⟩
    refine ⟨hIcc, hp, ?_⟩
    have ⟨h3cond, _, _⟩ := shift3_fail_iff hp hmod4
    have ⟨hp24, hall3⟩ := h3cond.mp hfail3
    have ⟨h7cond, _⟩ := shift7_fail_iff_of_mod24 hp hp24
    have hall7 := h7cond.mp hfail7
    have h4 : 4 ∣ p + 7 := by omega
    have h4x : 4 * shiftDenom p 7 = p + 7 := shiftDenom_mul_four h4
    have hx_pos : 0 < shiftDenom p 7 := shiftDenom_pos hp.pos (by norm_num) h4
    have hx_qr := mod_seven_qr_of_primeFactors hx_pos hall7
    have hp168 : p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121 := by
      rcases hx_qr with h1 | h2 | h4' <;> omega
    exact (leastShift_gt_seven_iff hp).mpr ⟨hp168, hall3, hall7⟩
  · rintro ⟨hIcc, hp, hgt7⟩
    have hgt3 : (3 : ℕ∞) < leastShift p := lt_trans (by decide : (3 : ℕ∞) < 7) hgt7
    have hmod4 : p % 4 = 1 := mod_four_eq_one_of_three_lt_leastShift hp hgt3
    have ⟨h3cond, h3both, h3k⟩ := shift3_fail_iff hp hmod4
    have hfail3 : ¬ TypeIIWorks p 3 := h3both.mpr (h3k.mpr hgt3)
    have ⟨hp24, _⟩ := h3cond.mp hfail3
    have ⟨_, h7both⟩ := shift7_fail_iff_of_mod24 hp hp24
    have hfail7 : ¬ TypeIIWorks p 7 := h7both.mpr ((lt_leastShift_iff.mp hgt7) 7 le_rfl)
    exact ⟨hIcc, hp, hmod4, hfail3, hfail7⟩

/-! ### 6. Concrete Worked Examples (Sections 1–2) -/

/-- Worked example 1: `p = 3361` is prime, `x_3 = 841 = 29^2`, `4/3361 = 1/841 + 1/974690 + 1/28266010`,
and `k(3361) = 3`. -/
theorem worked_example_3361 :
    Nat.Prime 3361 ∧
    shiftDenom 3361 3 = 841 ∧
    (4 : ℚ) / 3361 = 1 / 841 + 1 / 974690 + 1 / 28266010 ∧
    TypeIIWorks 3361 3 ∧
    leastShift 3361 = (3 : ℕ∞) := by
  have hp : Nat.Prime 3361 := by norm_num
  have hrat : (4 : ℚ) / 3361 = 1 / 841 + 1 / 974690 + 1 / 28266010 := by norm_num
  have hx : shiftDenom 3361 3 = 841 := by rfl
  have hII : TypeIIWorks 3361 3 :=
    ⟨by norm_num, by norm_num, 1, 29, by norm_num, by norm_num, by norm_num,
      by rw [hx]; norm_num, by norm_num⟩
  have hshift : ShiftWorks 3361 3 := ⟨by norm_num, by norm_num, 974690, 28266010,
    by norm_num, by norm_num, by rw [hx]; exact hrat⟩
  have hk : leastShift 3361 = (3 : ℕ∞) := by
    apply leastShift_eq_of_min hshift
    intro c hc ⟨hcpos, hc4, _⟩
    omega
  exact ⟨hp, hx, hrat, hII, hk⟩

/-- Worked example 2: `p = 73` is prime, fails shift 3 (`x_3 = 19`), succeeds on Type II at
shift 7 (`x_7 = 20 = 2^2 * 5`, `4/73 = 1/20 + 1/292 + 1/730`), and `k(73) = 7`. -/
theorem worked_example_73 :
    Nat.Prime 73 ∧
    shiftDenom 73 3 = 19 ∧
    shiftDenom 73 7 = 20 ∧
    (4 : ℚ) / 73 = 1 / 20 + 1 / 292 + 1 / 730 ∧
    ¬ TypeIIWorks 73 3 ∧
    TypeIIWorks 73 7 ∧
    leastShift 73 = (7 : ℕ∞) := by
  have hp : Nat.Prime 73 := by norm_num
  have hx3 : shiftDenom 73 3 = 19 := by rfl
  have hx7 : shiftDenom 73 7 = 20 := by rfl
  have hrat : (4 : ℚ) / 73 = 1 / 20 + 1 / 292 + 1 / 730 := by norm_num
  have hfail3 : ¬ TypeIIWorks 73 3 := by
    rw [(shift3_fail_iff hp (by norm_num)).1]
    refine ⟨by norm_num, fun q hqp hqd => ?_⟩
    rw [hx3] at hqd
    have h19 : Nat.Prime 19 := by norm_num
    have := (h19.eq_one_or_self_of_dvd q hqd).resolve_left hqp.ne_one
    omega
  have hII7 : TypeIIWorks 73 7 :=
    ⟨by norm_num, by norm_num, 2, 5, by norm_num, by norm_num, by norm_num,
      by rw [hx7]; norm_num, by norm_num⟩
  have hshift7 : ShiftWorks 73 7 :=
    ⟨by norm_num, by norm_num, 292, 730, by norm_num, by norm_num, by rw [hx7]; exact hrat⟩
  have hk : leastShift 73 = (7 : ℕ∞) := by
    apply leastShift_eq_of_min hshift7
    intro c hc ⟨hcpos, hc4, hrest⟩
    have hc3 : c = 3 := by omega
    subst hc3
    exact (shift3_fail_iff hp (by norm_num)).2.1.mp hfail3 ⟨hcpos, hc4, hrest⟩
  exact ⟨hp, hx3, hx7, hrat, hfail3, hII7, hk⟩

/-- Worked example 3: `p = 1129` is prime, `k(1129) > 7` (`x_3 = 283`, `x_7 = 284 = 4 * 71`),
succeeds at shift 11 (`x_11 = 285 = 3 * 5 * 19`, `4/1129 = 1/285 + 1/33870 + 1/214510`),
and `k(1129) = 11`. -/
theorem worked_example_1129 :
    Nat.Prime 1129 ∧
    shiftDenom 1129 3 = 283 ∧
    shiftDenom 1129 7 = 284 ∧
    shiftDenom 1129 11 = 285 ∧
    (4 : ℚ) / 1129 = 1 / 285 + 1 / 33870 + 1 / 214510 ∧
    (7 : ℕ∞) < leastShift 1129 ∧
    TypeIIWorks 1129 11 ∧
    leastShift 1129 = (11 : ℕ∞) := by
  have hp : Nat.Prime 1129 := by norm_num
  have hx3 : shiftDenom 1129 3 = 283 := by rfl
  have hx7 : shiftDenom 1129 7 = 284 := by rfl
  have hx11 : shiftDenom 1129 11 = 285 := by rfl
  have hrat : (4 : ℚ) / 1129 = 1 / 285 + 1 / 33870 + 1 / 214510 := by norm_num
  have hgt7 : (7 : ℕ∞) < leastShift 1129 := by
    rw [leastShift_gt_seven_iff hp]
    refine ⟨by omega, ?_, ?_⟩
    · intro q hqp hqd
      rw [hx3] at hqd
      have h283 : Nat.Prime 283 := by norm_num
      have := (h283.eq_one_or_self_of_dvd q hqd).resolve_left hqp.ne_one
      omega
    · intro q hqp hqd
      rw [hx7] at hqd
      have h284 : (284 : ℕ) = 2 ^ 2 * 71 := by norm_num
      rw [h284] at hqd
      have h71 : Nat.Prime 71 := by norm_num
      rcases hqp.dvd_mul.mp hqd with h2 | h71d
      · have hq2 := (Nat.prime_two.eq_one_or_self_of_dvd q (hqp.dvd_of_dvd_pow h2)).resolve_left hqp.ne_one
        omega
      · have hq71 := (h71.eq_one_or_self_of_dvd q h71d).resolve_left hqp.ne_one
        omega
  have hII11 : TypeIIWorks 1129 11 :=
    ⟨by norm_num, by norm_num, 3, 19, by norm_num, by norm_num, by norm_num,
      by rw [hx11]; norm_num, by norm_num⟩
  have hshift11 : ShiftWorks 1129 11 :=
    ⟨by norm_num, by norm_num, 33870, 214510, by norm_num, by norm_num, by rw [hx11]; exact hrat⟩
  have hk : leastShift 1129 = (11 : ℕ∞) := by
    apply leastShift_eq_of_min hshift11
    intro c hc hwc
    have hc7 : c ≤ 7 := by
      rcases hwc with ⟨hcpos, hc4, _⟩
      omega
    exact (lt_leastShift_iff.mp hgt7) c hc7 hwc
  exact ⟨hp, hx3, hx7, hx11, hrat, hgt7, hII11, hk⟩

/-- Converse counterexample to Lemma 1 (Section 3.1): `p = 17 > 7`, `x_7 = 6 = 2 * 3`,
the prime-factor residue set `{2, 3} mod 7` contains no additive inverse pair, yet
`(d₁, d₂) = (1, 6)` witnesses `TypeIIWorks 17 7` and `4/17 = 1/6 + 1/17 + 1/102`. -/
theorem converse_counterexample_17_7 :
    Nat.Prime 17 ∧
    shiftDenom 17 7 = 6 ∧
    (4 : ℚ) / 17 = 1 / 6 + 1 / 17 + 1 / 102 ∧
    TypeIIWorks 17 7 ∧
    (∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → q₁ ∣ shiftDenom 17 7 → q₂ ∣ shiftDenom 17 7 →
      ¬ 7 ∣ q₁ + q₂) := by
  have hp : Nat.Prime 17 := by norm_num
  have hx : shiftDenom 17 7 = 6 := by rfl
  have hrat : (4 : ℚ) / 17 = 1 / 6 + 1 / 17 + 1 / 102 := by norm_num
  have hII : TypeIIWorks 17 7 :=
    ⟨by norm_num, by norm_num, 1, 6, by norm_num, by norm_num, by norm_num,
      by rw [hx], by norm_num⟩
  refine ⟨hp, hx, hrat, hII, ?_⟩
  intro q₁ q₂ hq₁ hq₂ hd₁ hd₂ h7
  rw [hx] at hd₁ hd₂
  have h6 : ∀ q, q.Prime → q ∣ 6 → q = 2 ∨ q = 3 := by
    intro q hqp hq6
    have : (6 : ℕ) = 2 * 3 := rfl
    rw [this] at hq6
    rcases hqp.dvd_mul.mp hq6 with h2 | h3
    · left; exact (Nat.prime_two.eq_one_or_self_of_dvd q h2).resolve_left hqp.ne_one
    · right; exact (Nat.prime_three.eq_one_or_self_of_dvd q h3).resolve_left hqp.ne_one
  rcases h6 q₁ hq₁ hd₁ with rfl | rfl <;> rcases h6 q₂ hq₂ hd₂ with rfl | rfl <;> omega

end ErdosStrausTypeII
