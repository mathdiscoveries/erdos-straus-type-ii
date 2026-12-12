/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

namespace ErdosStrausTypeII
open Finset Real

def shiftDenom (p c : ℕ) : ℕ :=
  (p + c) / 4
def ShiftWorks (p c : ℕ) : Prop :=
  0 < c ∧ 4 ∣ p + c ∧
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (p : ℚ) = 1 / ((shiftDenom p c : ℕ) : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)
def TypeIIWorks (p c : ℕ) : Prop :=
  0 < c ∧ 4 ∣ p + c ∧
    ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ Nat.Coprime d₁ d₂ ∧
      d₁ * d₂ ∣ shiftDenom p c ∧ c ∣ d₁ + d₂
def TypeIWorks (p c : ℕ) : Prop :=
  0 < c ∧ 4 ∣ p + c ∧
    ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ Nat.Coprime d₁ d₂ ∧
      d₁ * d₂ ∣ shiftDenom p c ∧ c ∣ p * d₁ + d₂
noncomputable def leastShift (p : ℕ) : ℕ∞ :=
  ⨅ (c : ℕ) (_ : ShiftWorks p c), (c : ℕ∞)
noncomputable def typeIIFailSet (C : Finset ℕ) (N : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 4 = 1 ∧ ∀ c ∈ C, ¬ TypeIIWorks p c)
noncomputable def typeIIFailCount (C : Finset ℕ) (N : ℕ) : ℕ :=
  (typeIIFailSet C N).card
noncomputable def leastShiftGtCount (K N : ℕ) : ℕ :=
  open Classical in
  ((Finset.Icc 1 N).filter (fun p => p.Prime ∧ (K : ℕ∞) < leastShift p)).card
structure HalfSystem (c : ℕ) where
  carrier : Finset (ZMod c)ˣ
  mem_iff_neg_notMem : ∀ a : (ZMod c)ˣ, a ∈ carrier ↔ -a ∉ carrier
noncomputable instance instFintypeHalfSystem (c : ℕ) : Fintype (HalfSystem c) :=
  letI : Fintype (ZMod c)ˣ := Nat.casesOn (motive := fun k => Fintype (ZMod k)ˣ) c
    UnitsInt.fintype
    (fun _ => inferInstance)
  letI : DecidablePred (fun S : Finset (ZMod c)ˣ => ∀ a : (ZMod c)ˣ, a ∈ S ↔ -a ∉ S) :=
    Classical.decPred _
  Fintype.ofEquiv
    { S : Finset (ZMod c)ˣ // ∀ a : (ZMod c)ˣ, a ∈ S ↔ -a ∉ S }
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun s => ⟨s.carrier, s.mem_iff_neg_notMem⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
noncomputable def primeFactorResidues (p c : ℕ) [NeZero c] : Finset (ZMod c)ˣ :=
  open Classical in
  Finset.univ.filter (fun u : (ZMod c)ˣ =>
    ∃ q ∈ (shiftDenom p c).primeFactors, (q : ZMod c) = u.val)
abbrev HalfSystemTuple (C : Finset ℕ) := (c : C) → HalfSystem c.1
noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
noncomputable def expPoly (a : ℕ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n * eChar ((n : ℝ) * t)
noncomputable def largeSieveDenom (Q : ℕ) (ω : ℕ → ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 Q).filter Squarefree,
    ∏ ℓ ∈ m.primeFactors, ((ω ℓ : ℝ) / ((ℓ : ℝ) - (ω ℓ : ℝ)))
def shiftsUpTo (K : ℕ) : Finset ℕ :=
  (Finset.Icc 3 K).filter (fun c => c % 4 = 3)
def IsBadForM3 (q : ℕ) : Prop :=
  q.Prime ∧ q % 3 = 2
def IsBadForM7 (q : ℕ) : Prop :=
  q.Prime ∧ (q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)
def badCountM3 (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors.filter (fun q => q % 3 = 2), n.factorization q
def badCountM7 (n : ℕ) : ℕ :=
  ∑ q ∈ n.primeFactors.filter (fun q => q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6), n.factorization q
def ehRemovedCount (ℓ : ℕ) : ℕ :=
  if ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 7 then 0
  else (if ℓ % 3 = 2 then 1 else 0) + (if ℓ % 7 = 3 ∨ ℓ % 7 = 5 ∨ ℓ % 7 = 6 then 1 else 0)
noncomputable def ehSieveDensity (ℓ : ℕ) : ℝ :=
  (ehRemovedCount ℓ : ℝ) / ((ℓ : ℝ) - 1)
noncomputable def ehSieveProduct (z : ℝ) : ℝ :=
  ∏ ℓ ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 - ehSieveDensity ℓ)
noncomputable def linearSieveF (s : ℝ) : ℝ :=
  2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s
noncomputable def ehSurvivors (N : ℕ) (z : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 N).filter (fun p =>
    p.Prime ∧ (p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) ∧
    (∀ q, IsBadForM3 q → (q : ℝ) < z → ¬ q ∣ shiftDenom p 3) ∧
    (∀ q, IsBadForM7 q → (q : ℝ) < z → ¬ q ∣ shiftDenom p 7))
def LinearSieveUnderEHHyp : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 10 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let z : ℝ := (N : ℝ) ^ (1 / 2 - δ)
      let s : ℝ := (1 - δ) / (1 / 2 - δ)
      (1 / 32 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) * ehSieveProduct z * linearSieveF s ≤
        (ehSurvivors N z).card
def NoLinearSieveUnderEH : Prop :=
  ¬ LinearSieveUnderEHHyp
noncomputable def ehTwoBadM3 (N : ℕ) (z : ℝ) : Finset ℕ :=
  (ehSurvivors N z).filter (fun p => badCountM3 (shiftDenom p 3) = 2)
noncomputable def ehTwoBadM7 (N : ℕ) (z : ℝ) : Finset ℕ :=
  (ehSurvivors N z).filter (fun p => badCountM7 (shiftDenom p 7) = 2)
noncomputable def singularSeries (n : ℕ) : ℝ :=
  ∏ ℓ ∈ n.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ)) ^ (-(5 / 2 : ℝ))
noncomputable def ehInnerM3 (N r q₁ : ℕ) (z₀ : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 ((N + 3) / (4 * r * q₁))).filter (fun q₂ =>
    q₂.Prime ∧ (4 * r * q₁ * q₂ - 3).Prime ∧
    ∀ q, IsBadForM7 q → (q : ℝ) < z₀ → ¬ q ∣ (r * q₁ * q₂ + 1))
noncomputable def ehInnerM7 (N r q₁ : ℕ) (z₀ : ℝ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 ((N + 7) / (4 * r * q₁))).filter (fun q₂ =>
    q₂.Prime ∧ (4 * r * q₁ * q₂ - 7).Prime ∧
    ∀ q, IsBadForM3 q → (q : ℝ) < z₀ → ¬ q ∣ (r * q₁ * q₂ - 1))
def SelbergDim52Hyp : Prop :=
  ∃ C_Sel : ℝ, 0 < C_Sel ∧
    ∀ (N : ℕ) (δ : ℝ), 16 ≤ N → 0 < δ → δ < 1 / 10 →
      ∀ r q₁ : ℕ, 1 ≤ r → (r : ℝ) ≤ (N : ℝ) ^ (2 * δ) →
        (N : ℝ) ^ (1 / 2 - δ) ≤ (q₁ : ℝ) → (q₁ : ℝ) ≤ Real.sqrt (N : ℝ) →
        ((ehInnerM3 N r q₁ ((N : ℝ) ^ (1 / 10 : ℝ))).card : ℝ) ≤
          C_Sel * singularSeries (r * q₁) * (((N : ℝ) + 3) / (4 * (r : ℝ) * (q₁ : ℝ))) /
            (Real.log (N : ℝ)) ^ (5 / 2 : ℝ) ∧
        ((ehInnerM7 N r q₁ ((N : ℝ) ^ (1 / 10 : ℝ))).card : ℝ) ≤
          C_Sel * singularSeries (r * q₁) * (((N : ℝ) + 7) / (4 * (r : ℝ) * (q₁ : ℝ))) /
            (Real.log (N : ℝ)) ^ (5 / 2 : ℝ)
def NoLinearSieveAndSelberg : Prop :=
  ¬ (LinearSieveUnderEHHyp ∧ SelbergDim52Hyp)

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
        (∃ S : HalfSystem c, primeFactorResidues p c ⊆ S.carrier))) := by sorry
theorem paper_thm2_main :
    (∀ C : Finset ℕ, C.Nonempty → (∀ c ∈ C, c % 4 = 3) →
      ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 3 ≤ N →
        (typeIIFailCount C N : ℝ) ≤
          K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + (C.card : ℝ) / 2))) := by sorry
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
      (leastShiftGtCount 23 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-4 : ℝ)) := by sorry
theorem paper_prop4_eh_lower
    (hLin : LinearSieveUnderEHHyp) (hSel : SelbergDim52Hyp) :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (leastShiftGtCount 7 N : ℝ)) ∧
    (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (leastShiftGtCount 7 N : ℝ) ∧
      (leastShiftGtCount 7 N : ℝ) ≤ C₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ)) := by sorry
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
      Odd (badCountM7 (shiftDenom p 7))) := by sorry
theorem shift_bounds_of_decomposition {p x y z : ℕ}
    (hp : 0 < p) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : (4 : ℚ) / (p : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) :
    p < 4 * x ∧ 4 * x ≤ 3 * p ∧ ShiftWorks p (4 * x - p) := by sorry
theorem leastShift_two : leastShift 2 = (2 : ℕ∞) := by sorry
theorem leastShift_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    leastShift p = (1 : ℕ∞) := by sorry
theorem two_unit_fraction_iff_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (a : ℚ) / (b : ℚ) = 1 / (y : ℚ) + 1 / (z : ℚ)) ↔
      (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧
        u * v ∣ b ∧ a ∣ (b / (u * v)) * (u + v)) := by sorry
theorem coprime_shiftDenom_of_lt {p c : ℕ} (hp : p.Prime) (hc : 0 < c)
    (hlt : c < p) (h4 : 4 ∣ p + c) :
    Nat.Coprime (shiftDenom p c) c := by sorry
theorem coprime_shift_prod_of_le_two_mul {p c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : 0 < c) (hle : c ≤ 2 * p) (h4 : 4 ∣ p + c) :
    Nat.Coprime c (p * shiftDenom p c) ∧ Nat.Coprime (shiftDenom p c) c ∧
      ¬ p ∣ shiftDenom p c := by sorry
theorem shiftWorks_iff_typeII_or_typeI {p c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : 0 < c) (hle : c ≤ 2 * p) (h4 : 4 ∣ p + c) :
    ShiftWorks p c ↔ TypeIIWorks p c ∨ TypeIWorks p c := by sorry
theorem typeIIWorks_gives_solution {p c : ℕ} (hp : 0 < p) (h : TypeIIWorks p c) :
    ShiftWorks p c ∧ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ p ∣ y ∧ p ∣ z ∧
      (4 : ℚ) / (p : ℚ) = 1 / ((shiftDenom p c : ℕ) : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ) := by sorry
theorem typeIIWorks_iff_signed_prime_powers {p c : ℕ} [NeZero c]
    (hc : 0 < c) (h4 : 4 ∣ p + c) (hp : 0 < p)
    (hcop_xc : Nat.Coprime (shiftDenom p c) c) :
    TypeIIWorks p c ↔
      ∃ e : ℕ → ℤ,
        (∀ q ∈ (shiftDenom p c).primeFactors, |e q| ≤ ((shiftDenom p c).factorization q : ℤ)) ∧
        (∏ q ∈ (shiftDenom p c).primeFactors,
          (if h : Nat.Coprime q c then (ZMod.unitOfCoprime q h) ^ (e q) else 1)) = (-1 : (ZMod c)ˣ) := by sorry
theorem shift3_fail_iff {p : ℕ} (hp : p.Prime) (hmod4 : p % 4 = 1) :
    (¬ TypeIIWorks p 3 ↔
      p % 24 = 1 ∧ ∀ q, q.Prime → q ∣ shiftDenom p 3 → q % 3 = 1) ∧
    (¬ TypeIIWorks p 3 ↔ ¬ ShiftWorks p 3) ∧
    (¬ ShiftWorks p 3 ↔ (3 : ℕ∞) < leastShift p) := by sorry
theorem shift7_fail_iff_of_mod24 {p : ℕ} (hp : p.Prime) (hp24 : p % 24 = 1) :
    (¬ TypeIIWorks p 7 ↔
      ∀ q, q.Prime → q ∣ shiftDenom p 7 → q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) ∧
    (¬ TypeIIWorks p 7 ↔ ¬ ShiftWorks p 7) := by sorry
theorem leastShift_gt_seven_iff {p : ℕ} (hp : p.Prime) :
    (7 : ℕ∞) < leastShift p ↔
      (p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) ∧
      (∀ q, q.Prime → q ∣ shiftDenom p 3 → q % 3 = 1) ∧
      (∀ q, q.Prime → q ∣ shiftDenom p 7 → q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) := by sorry
theorem typeIIFailCount_3_7_eq_leastShiftGtCount_7 (N : ℕ) :
    typeIIFailCount ({3, 7} : Finset ℕ) N = leastShiftGtCount 7 N := by sorry
theorem worked_example_3361 :
    Nat.Prime 3361 ∧
    shiftDenom 3361 3 = 841 ∧
    (4 : ℚ) / 3361 = 1 / 841 + 1 / 974690 + 1 / 28266010 ∧
    TypeIIWorks 3361 3 ∧
    leastShift 3361 = (3 : ℕ∞) := by sorry
theorem worked_example_73 :
    Nat.Prime 73 ∧
    shiftDenom 73 3 = 19 ∧
    shiftDenom 73 7 = 20 ∧
    (4 : ℚ) / 73 = 1 / 20 + 1 / 292 + 1 / 730 ∧
    ¬ TypeIIWorks 73 3 ∧
    TypeIIWorks 73 7 ∧
    leastShift 73 = (7 : ℕ∞) := by sorry
theorem worked_example_1129 :
    Nat.Prime 1129 ∧
    shiftDenom 1129 3 = 283 ∧
    shiftDenom 1129 7 = 284 ∧
    shiftDenom 1129 11 = 285 ∧
    (4 : ℚ) / 1129 = 1 / 285 + 1 / 33870 + 1 / 214510 ∧
    (7 : ℕ∞) < leastShift 1129 ∧
    TypeIIWorks 1129 11 ∧
    leastShift 1129 = (11 : ℕ∞) := by sorry
theorem converse_counterexample_17_7 :
    Nat.Prime 17 ∧
    shiftDenom 17 7 = 6 ∧
    (4 : ℚ) / 17 = 1 / 6 + 1 / 17 + 1 / 102 ∧
    TypeIIWorks 17 7 ∧
    (∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → q₁ ∣ shiftDenom 17 7 → q₂ ∣ shiftDenom 17 7 →
      ¬ 7 ∣ q₁ + q₂) := by sorry
theorem neg_ne_self_units_of_odd {c : ℕ} [NeZero c] (hodd : c % 2 = 1) (hc3 : 3 ≤ c)
    (a : (ZMod c)ˣ) : -a ≠ a := by sorry
theorem even_totient_of_odd_ge_three {c : ℕ} [NeZero c] (hodd : c % 2 = 1) (hc3 : 3 ≤ c) :
    2 ∣ Nat.totient c := by sorry
theorem card_halfSystem {c : ℕ} [NeZero c] (hodd : c % 2 = 1) (hc3 : 3 ≤ c) :
    Fintype.card (HalfSystem c) = 2 ^ (Nat.totient c / 2) := by sorry
theorem lemma_involution {p c : ℕ} [NeZero c] (hp : p.Prime) (hp4 : p % 4 = 1)
    (hc4 : c % 4 = 3) (hlt : c < p) (hfail : ¬ TypeIIWorks p c) :
    Nat.Coprime (shiftDenom p c) c ∧
      ∀ a ∈ primeFactorResidues p c, -a ∉ primeFactorResidues p c := by sorry
theorem exists_halfSystem_superset {c : ℕ} [NeZero c] (hodd : c % 2 = 1) (hc3 : 3 ≤ c)
    (T : Finset (ZMod c)ˣ) (hfree : ∀ a ∈ T, -a ∉ T) :
    ∃ S : HalfSystem c, T ⊆ S.carrier := by sorry
theorem lemma_involution_halfSystem {p c : ℕ} [NeZero c] (hp : p.Prime) (hp4 : p % 4 = 1)
    (hc4 : c % 4 = 3) (hlt : c < p) (hfail : ¬ TypeIIWorks p c) :
    ∃ S : HalfSystem c, primeFactorResidues p c ⊆ S.carrier := by sorry
theorem card_halfSystemTuple (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3) :
    Fintype.card (HalfSystemTuple C) = ∏ c ∈ C, 2 ^ (Nat.totient c / 2) := by sorry
theorem halfSystem_counts_table2 :
    2 ^ (Nat.totient 3 / 2) = 2 ∧
    2 ^ (Nat.totient 7 / 2) = 8 ∧
    2 ^ (Nat.totient 11 / 2) = 32 ∧
    2 ^ (Nat.totient 15 / 2) = 16 ∧
    2 ^ (Nat.totient 19 / 2) = 512 ∧
    2 ^ (Nat.totient 23 / 2) = 2048 ∧
    (∏ c ∈ ({3, 7, 11} : Finset ℕ), 2 ^ (Nat.totient c / 2)) = 512 := by sorry
theorem analytic_large_sieve_gallagher (a : ℕ → ℂ) (N Q : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q,
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖expPoly a N ((r : ℝ) / (q : ℝ))‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + Real.pi * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by sorry
theorem montgomery_arithmetic_large_sieve
    (N Q : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (Ω : (ℓ : ℕ) → Finset (ZMod ℓ))
    (havoid : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → ∀ n ∈ A, (n : ZMod ℓ) ∉ Ω ℓ)
    (hsmall : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → (Ω ℓ).card < ℓ) :
    (A.card : ℝ) ≤
      (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) / largeSieveDenom Q (fun ℓ => (Ω ℓ).card) := by sorry
theorem mertens_first_ap {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a),
          Real.log (p : ℝ) / (p : ℝ)) -
        Real.log x / (q.totient : ℝ)| ≤ C₁ := by sorry
theorem mertens_second_ap {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = a),
          (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x) / (q.totient : ℝ)| ≤ C₂ := by sorry
theorem mertens_first_primes :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
        Real.log x| ≤ C₁ := by sorry
theorem mertens_second_primes :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x)| ≤ C₂ := by sorry
theorem mertens_second_interval_primes :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log b / Real.log a)| ≤ C / Real.log a := by sorry
theorem theorem_main_typeII_upper_bound {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, c % 4 = 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 3 ≤ N →
      (typeIIFailCount C N : ℝ) ≤
        K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + (C.card : ℝ) / 2)) := by sorry
theorem card_shiftsUpTo (K : ℕ) : (shiftsUpTo K).card = (K + 1) / 4 := by sorry
theorem leastShiftGtCount_le_typeIIFailCount {K : ℕ} (hK : 3 ≤ K) (N : ℕ) :
    leastShiftGtCount K N ≤ typeIIFailCount (shiftsUpTo K) N := by sorry
theorem corollary_leastShift_tail_upper_bound {K : ℕ} (hK : 3 ≤ K) :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount K N : ℝ) ≤
        M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(1 + (((K + 1) / 4 : ℕ) : ℝ) / 2)) := by sorry
theorem corollary_k_gt_7 :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 7 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) := by sorry
theorem corollary_k_gt_11 :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 11 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(5 / 2 : ℝ)) := by sorry
theorem corollary_k_gt_19 :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 19 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(7 / 2 : ℝ)) := by sorry
theorem corollary_k_gt_23 :
    ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 3 ≤ N →
      (leastShiftGtCount 23 N : ℝ) ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-4 : ℝ) := by sorry
theorem even_badCountM3_iff {n : ℕ} (hn : 0 < n) (h3 : ¬ 3 ∣ n) :
    Even (badCountM3 n) ↔ n % 3 = 1 := by sorry
theorem even_badCountM7_iff {n : ℕ} (hn : 0 < n) (h7 : ¬ 7 ∣ n) :
    (Even (badCountM7 n) ↔ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) ∧
    (Odd (badCountM7 n) ↔ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) := by sorry
theorem even_badCounts_of_mod_168 {p : ℕ} (hp : p.Prime)
    (hp168 : p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) :
    shiftDenom p 3 % 6 = 1 ∧
    (shiftDenom p 7 % 7 = 1 ∨ shiftDenom p 7 % 7 = 2 ∨ shiftDenom p 7 % 7 = 4) ∧
    2 ∣ shiftDenom p 7 ∧ ¬ 3 ∣ shiftDenom p 7 ∧
    Even (badCountM3 (shiftDenom p 3)) ∧
    Even (badCountM7 (shiftDenom p 7)) := by sorry
theorem odd_badCountM7_of_nonresidue {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 = 1) (hnr : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    Odd (badCountM7 (shiftDenom p 7)) := by sorry
theorem leastShift_gt_seven_iff_badCount_zero {p : ℕ} (hp : p.Prime)
    (hp168 : p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) :
    (7 : ℕ∞) < leastShift p ↔
      badCountM3 (shiftDenom p 3) = 0 ∧ badCountM7 (shiftDenom p 7) = 0 := by sorry
theorem eh_local_sieve_geometry {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (ℓ = 5 → ehRemovedCount 5 = 2 ∧ ehSieveDensity 5 = 1 / 2 ∧ (-3 : ZMod 5) ≠ (-7 : ZMod 5)) ∧
    (7 < ℓ → (-3 : ZMod ℓ) ≠ (-7 : ZMod ℓ) ∧ (-3 : ZMod ℓ) ≠ 0 ∧ (-7 : ZMod ℓ) ≠ 0 ∧
      ehRemovedCount ℓ ≤ 2 ∧ ehSieveDensity ℓ ≤ 2 / ((ℓ : ℝ) - 1) ∧ ehSieveDensity ℓ < 1) := by sorry
theorem exists_ehSieveProduct_lower_bound :
    ∃ c_V : ℝ, 0 < c_V ∧ ∀ z : ℝ, 8 ≤ z → c_V / Real.log z ≤ ehSieveProduct z := by sorry
theorem linearSieve_param_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    let s : ℝ := (1 - δ) / (1 / 2 - δ)
    s = 2 + 2 * δ / (1 - 2 * δ) ∧
    2 < s ∧ s < 4 ∧
    (Real.exp Real.eulerMascheroniConstant / 2) * δ ≤ linearSieveF s := by sorry
theorem exists_ehSurvivors_lower_bound (hLin : LinearSieveUnderEHHyp) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        c₁ * δ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
          ((ehSurvivors N ((N : ℝ) ^ (1 / 2 - δ))).card : ℝ) := by sorry
theorem survivors_card_le_k7_add_twoBad {N : ℕ} (hN : 3 ≤ N) {z : ℝ} (hz : 1 < z)
    (hNz3 : (N : ℝ) < z ^ 3) :
    (ehSurvivors N z).card ≤
      leastShiftGtCount 7 N + (ehTwoBadM3 N z).card + (ehTwoBadM7 N z).card := by sorry
theorem exists_euler_sum_r3_bound :
    ∃ C_r3 : ℝ, 0 < C_r3 ∧ ∀ (δ : ℝ), 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
            (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 3 = 1),
          singularSeries r / (r : ℝ) ≤
        C_r3 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by sorry
theorem exists_euler_sum_r7_bound :
    ∃ C_r7 : ℝ, 0 < C_r7 ∧ ∀ (δ : ℝ), 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
            (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 7 = 1 ∨ ℓ % 7 = 2 ∨ ℓ % 7 = 4),
          singularSeries r / (r : ℝ) ≤
        C_r7 * (δ * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by sorry
theorem exists_badQ1_sum_bound :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ q₁ ∈ (Finset.Icc ⌈(N : ℝ) ^ (1 / 2 - δ)⌉₊ ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime,
          (1 : ℝ) / (q₁ : ℝ) ≤ 5 * δ := by sorry
theorem ehTwoBadM3_card_le_double_sum {N : ℕ} (hN : 16 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    let z : ℝ := (N : ℝ) ^ (1 / 2 - δ)
    let z₀ : ℝ := (N : ℝ) ^ (1 / 10 : ℝ)
    (ehTwoBadM3 N z).card ≤
      ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
          (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 3 = 1),
        ∑ q₁ ∈ (Finset.Icc ⌈z⌉₊ ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime,
          (ehInnerM3 N r q₁ z₀).card := by sorry
theorem ehTwoBadM7_card_le_double_sum {N : ℕ} (hN : 16 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    let z : ℝ := (N : ℝ) ^ (1 / 2 - δ)
    let z₀ : ℝ := (N : ℝ) ^ (1 / 10 : ℝ)
    (ehTwoBadM7 N z).card ≤
      ∑ r ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (2 * δ)⌋₊).filter
          (fun r => ∀ ℓ ∈ r.primeFactors, ℓ % 7 = 1 ∨ ℓ % 7 = 2 ∨ ℓ % 7 = 4),
        ∑ q₁ ∈ (Finset.Icc ⌈z⌉₊ ⌊Real.sqrt (N : ℝ)⌋₊).filter Nat.Prime,
          (ehInnerM7 N r q₁ z₀).card := by sorry
theorem exists_twoBad_upper_bound (hSel : SelbergDim52Hyp) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 10 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ((ehTwoBadM3 N ((N : ℝ) ^ (1 / 2 - δ))).card : ℝ) +
          ((ehTwoBadM7 N ((N : ℝ) ^ (1 / 2 - δ))).card : ℝ) ≤
        c₂ * δ ^ (3 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by sorry
theorem proposition_eh_lower_bound_k7
    (hLin : LinearSieveUnderEHHyp) (hSel : SelbergDim52Hyp) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (leastShiftGtCount 7 N : ℝ) := by sorry
theorem eh_two_sided_k7 (hLin : LinearSieveUnderEHHyp) (hSel : SelbergDim52Hyp) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) ≤ (leastShiftGtCount 7 N : ℝ) ∧
      (leastShiftGtCount 7 N : ℝ) ≤ C₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-2 : ℝ) := by sorry

end ErdosStrausTypeII
