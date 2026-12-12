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

end ErdosStrausTypeII
