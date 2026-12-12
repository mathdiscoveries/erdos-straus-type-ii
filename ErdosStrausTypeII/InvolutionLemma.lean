/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import ErdosStrausTypeII.DefsAndBranches
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic

/-!
# Lemma 1 (Involution Lemma), Half Systems, and Sieve Decomposition (Steps 1–2 of Theorem 2)

Formalizes Section 3.1 and Steps 1–2 of Section 3.2 of
*Erdős–Straus: A Sieve Bound on the Type II Branch for Fixed Shifts*:
1. Fixed-point-free involution `a ↦ -a` on `(ZMod c)ˣ` for odd `c ≥ 3`.
2. `HalfSystem c`: subsets `S ⊆ (ZMod c)ˣ` containing exactly one element from each pair
   `{a, -a}`, with exact cardinality `|S| = φ(c)/2`, complement cardinality `|Sᶜ| = φ(c)/2`,
   and exact count `Fintype.card (HalfSystem c) = 2 ^ (φ(c)/2)`.
3. **Lemma 1 (`lemma_involution`, `lemma_involution_halfSystem`)**: if shift `c ≡ 3 (mod 4)`
   fails Type II at prime `p ≡ 1 (mod 4)` with `p > c`, then `T_c(p)` contains no additive
   inverse pair (opposite residues) `{a, -a}` modulo `c` and lies in at least one half system `S_c`.
4. **Step 1 (`typeIIFailCount_le_sqrt_add_sum_halfSystems`)**: union-bound decomposition of
   `E_C(N)` into primes `≤ Q` plus the `M(C) = ∏_{c ∈ C} 2^(φ(c)/2)` half-system sets `A(S)`.
5. **Step 2 (`forbiddenResidues`, `mem_sieveSet_not_mem_forbidden`, `card_forbiddenResidues`,
   `omega_lt_prime`)**: pairwise distinctness and exact count
   `ω_S(ℓ) = 1 + #{c ∈ C : ℓ mod c ∉ S_c} ≤ 1 + |C| < ℓ` for all primes `ℓ > max C`.
-/

@[expose] public section

namespace ErdosStrausTypeII

/-! ### 1. Fixed-Point-Free Negation Involution and Half Systems -/

/-- For odd `c ≥ 3`, negation `a ↦ -a` on `(ZMod c)ˣ` has no fixed points. -/
theorem neg_ne_self_units_of_odd {c : ℕ} [NeZero c] (hodd : c % 2 = 1) (hc3 : 3 ≤ c)
    (a : (ZMod c)ˣ) : -a ≠ a := by
  intro h
  have hval : (-a.val : ZMod c) = a.val := congrArg Units.val h
  have h2a : (2 : ZMod c) * a.val = 0 := by
    calc (2 : ZMod c) * a.val = a.val + a.val := two_mul _
      _ = -a.val + a.val := by rw [hval]
      _ = 0 := neg_add_cancel _
  have h2cop : Nat.Coprime 2 c := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  have h2unit : IsUnit (2 : ZMod c) := (ZMod.isUnit_iff_coprime 2 c).mpr h2cop
  rcases h2unit with ⟨u2, hu2⟩
  have ha0 : a.val = 0 := by
    have : (u2 : ZMod c) * a.val = 0 := by rwa [hu2]
    have hmul := congrArg (fun x => (u2⁻¹ : ZMod c) * x) this
    simpa [← mul_assoc] using hmul
  have h10 : (1 : ZMod c) = 0 := by
    calc (1 : ZMod c) = a.val * (a⁻¹).val := by simp
      _ = 0 := by rw [ha0, zero_mul]
  haveI : Nontrivial (ZMod c) := ZMod.nontrivial_iff.mpr (by omega)
  exact one_ne_zero h10

@[ext]
theorem HalfSystem.ext {c : ℕ} {s t : HalfSystem c} (h : s.carrier = t.carrier) : s = t := by
  cases s; cases t; simp only [HalfSystem.mk.injEq]; exact h

instance instDecidableEqHalfSystem (c : ℕ) : DecidableEq (HalfSystem c) :=
  fun s t => decidable_of_iff (s.carrier = t.carrier) (by
    constructor
    · intro h; ext x; rw [h]
    · intro h; rw [h])

/-- The canonical half system `{a ∈ (ZMod c)ˣ : a.val.val < c / 2 + 1}` for odd `c ≥ 3`. -/
def canonicalHalfSystem (c : ℕ) [NeZero c] (hodd : c % 2 = 1) (hc3 : 3 ≤ c) : HalfSystem c where
  carrier := Finset.univ.filter (fun a : (ZMod c)ˣ => a.val.val ≤ c / 2)
  mem_iff_neg_notMem := by
    intro a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have haval_ne : a.val ≠ 0 := by
      intro h0
      have h10 : (1 : ZMod c) = 0 := by
        calc (1 : ZMod c) = a.val * (a⁻¹).val := by simp
          _ = 0 := by rw [h0, zero_mul]
      haveI : Nontrivial (ZMod c) := ZMod.nontrivial_iff.mpr (by omega)
      exact one_ne_zero h10
    have hpos : 0 < a.val.val := Nat.pos_of_ne_zero (fun h => haval_ne (by
      rw [← ZMod.natCast_zmod_val a.val, h, Nat.cast_zero]))
    have hlt : a.val.val < c := ZMod.val_lt a.val
    have hneg_val : ((-a).val).val = c - a.val.val := by
      change (-a.val).val = c - a.val.val
      rw [ZMod.neg_val]
      simp [haval_ne]
    rw [hneg_val]
    omega

/-- The complement of a half system `S` is its negation `S.image (- ·)`. -/
theorem HalfSystem.compl_eq_image_neg {c : ℕ} [NeZero c] (S : HalfSystem c) :
    S.carrierᶜ = S.carrier.image (fun a => -a) := by
  ext a
  simp only [Finset.mem_compl, Finset.mem_image]
  constructor
  · intro ha
    refine ⟨-a, ?_, neg_neg a⟩
    by_contra hnot
    exact ha ((S.mem_iff_neg_notMem a).mpr hnot)
  · rintro ⟨b, hb, rfl⟩
    exact (S.mem_iff_neg_notMem b).mp hb

/-- Every half system `S` has exact cardinality `φ(c) / 2`, and `2 ∣ φ(c)`. -/
theorem HalfSystem.card_mul_two {c : ℕ} [NeZero c] (S : HalfSystem c) :
    2 * S.carrier.card = Nat.totient c := by
  have hcompl : S.carrierᶜ.card = S.carrier.card := by
    rw [S.compl_eq_image_neg, Finset.card_image_of_injective _ neg_injective]
  have hsum := Finset.card_add_card_compl S.carrier
  rw [hcompl, ZMod.card_units_eq_totient] at hsum
  omega

theorem even_totient_of_odd_ge_three {c : ℕ} [NeZero c] (hodd : c % 2 = 1) (hc3 : 3 ≤ c) :
    2 ∣ Nat.totient c :=
  ⟨(canonicalHalfSystem c hodd hc3).carrier.card, (canonicalHalfSystem c hodd hc3).card_mul_two.symm⟩

theorem HalfSystem.card_eq {c : ℕ} [NeZero c] (S : HalfSystem c) :
    S.carrier.card = Nat.totient c / 2 := by
  have := S.card_mul_two
  omega

theorem HalfSystem.card_compl_eq {c : ℕ} [NeZero c] (S : HalfSystem c) :
    S.carrierᶜ.card = Nat.totient c / 2 := by
  rw [S.compl_eq_image_neg, Finset.card_image_of_injective _ neg_injective, S.card_eq]

/-- Exact count of half systems modulo odd `c ≥ 3`: `|HalfSystem c| = 2 ^ (φ(c) / 2)`. -/
theorem card_halfSystem {c : ℕ} [NeZero c] (hodd : c % 2 = 1) (hc3 : 3 ≤ c) :
    Fintype.card (HalfSystem c) = 2 ^ (Nat.totient c / 2) := by
  let S₀ := canonicalHalfSystem c hodd hc3
  let e : HalfSystem c ≃ (S₀.carrier → Bool) :=
    { toFun := fun S x => decide (x.1 ∈ S.carrier)
      invFun := fun f =>
        { carrier := Finset.univ.filter fun a =>
            if ha : a ∈ S₀.carrier then f ⟨a, ha⟩ = true
            else f ⟨-a, of_not_not ((S₀.mem_iff_neg_notMem a).not.mp ha)⟩ = false
          mem_iff_neg_notMem := by
            intro a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases ha : a ∈ S₀.carrier
            · have hna : -a ∉ S₀.carrier := (S₀.mem_iff_neg_notMem a).mp ha
              simp [ha, hna]
            · have hna : -a ∈ S₀.carrier := by
                by_contra h; exact ha ((S₀.mem_iff_neg_notMem a).mpr h)
              simp [ha, hna] }
      left_inv := by
        intro S
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha : a ∈ S₀.carrier
        · simp [ha]
        · simp only [ha, ↓reduceDIte, decide_eq_false_iff_not]
          exact (S.mem_iff_neg_notMem a).symm
      right_inv := by
        intro f
        ext ⟨a, ha⟩
        simp [ha] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, S₀.card_eq]

/-! ### 2. Prime-Factor Residue Set `T_c(p)` and Lemma 1 (Involution Lemma) -/

/-- Membership characterization for `T_c(p)` when `gcd(x_c, c) = 1`. -/
theorem mem_primeFactorResidues_iff {p c : ℕ} [NeZero c] (u : (ZMod c)ˣ) :
    u ∈ primeFactorResidues p c ↔
      ∃ q ∈ (shiftDenom p c).primeFactors, (q : ZMod c) = u.val := by
  classical
  simp [primeFactorResidues]

/-- Every prime factor `q ∣ x_c` lands in `T_c(p)` when `gcd(x_c, c) = 1`. -/
theorem prime_factor_mem_primeFactorResidues {p c q : ℕ} [NeZero c]
    (hcop : Nat.Coprime (shiftDenom p c) c) (hq : q ∈ (shiftDenom p c).primeFactors) :
    ZMod.unitOfCoprime q (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hq)) ∈
      primeFactorResidues p c := by
  rw [mem_primeFactorResidues_iff]
  exact ⟨q, hq, (ZMod.coe_unitOfCoprime q _).symm⟩

/-- **Lemma 1 (Involution Lemma, part 1)**: Let `p` be a prime with `p ≡ 1 (mod 4)`,
`c ≡ 3 (mod 4)` with `p > c`. Then `gcd(x_c, c) = 1`, and if shift `c` fails on the Type II
branch at `p`, then `T_c(p)` contains no additive inverse pair `{a, -a}` modulo `c`. -/
theorem lemma_involution {p c : ℕ} [NeZero c] (hp : p.Prime) (hp4 : p % 4 = 1)
    (hc4 : c % 4 = 3) (hlt : c < p) (hfail : ¬ TypeIIWorks p c) :
    Nat.Coprime (shiftDenom p c) c ∧
      ∀ a ∈ primeFactorResidues p c, -a ∉ primeFactorResidues p c := by
  have hc_pos : 0 < c := by omega
  have hc3 : 3 ≤ c := by omega
  have hodd : c % 2 = 1 := by omega
  have h4 : 4 ∣ p + c := by omega
  have hcop := coprime_shiftDenom_of_lt hp hc_pos hlt h4
  refine ⟨hcop, ?_⟩
  intro a ha hna
  rcases (mem_primeFactorResidues_iff a).mp ha with ⟨q₁, hq₁, hq₁_eq⟩
  rcases (mem_primeFactorResidues_iff (-a)).mp hna with ⟨q₂, hq₂, hq₂_eq⟩
  have hq₁p : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁
  have hq₂p : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂
  have hq₁d : q₁ ∣ shiftDenom p c := Nat.dvd_of_mem_primeFactors hq₁
  have hq₂d : q₂ ∣ shiftDenom p c := Nat.dvd_of_mem_primeFactors hq₂
  have hne : q₁ ≠ q₂ := by
    intro heq
    subst heq
    have hu : -a = a := by
      ext
      rw [← hq₂_eq, hq₁_eq]
    exact neg_ne_self_units_of_odd hodd hc3 a hu
  have hcop_q : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁p hq₂p).mpr hne
  have hmul_dvd : q₁ * q₂ ∣ shiftDenom p c := hcop_q.mul_dvd_of_dvd_of_dvd hq₁d hq₂d
  have hc_dvd : c ∣ q₁ + q₂ := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hq₁_eq, hq₂_eq]
    simp
  exact hfail ⟨hc_pos, h4, q₁, q₂, hq₁p.pos, hq₂p.pos, hcop_q, hmul_dvd, hc_dvd⟩

/-- Extension lemma: any subset `T ⊆ (ZMod c)ˣ` (for odd `c ≥ 3`) containing no additive
inverse pair (opposite residues) `{a, -a}` is contained in at least one half system
`S : HalfSystem c`. -/
theorem exists_halfSystem_superset {c : ℕ} [NeZero c] (hodd : c % 2 = 1) (hc3 : 3 ≤ c)
    (T : Finset (ZMod c)ˣ) (hfree : ∀ a ∈ T, -a ∉ T) :
    ∃ S : HalfSystem c, T ⊆ S.carrier := by
  let S₀ := canonicalHalfSystem c hodd hc3
  let S : HalfSystem c :=
    { carrier := Finset.univ.filter (fun a : (ZMod c)ˣ =>
        a ∈ T ∨ (-a ∉ T ∧ a ∈ S₀.carrier))
      mem_iff_neg_notMem := by
        intro a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
        by_cases haT : a ∈ T
        · have hnaT : -a ∉ T := hfree a haT
          simp [haT, hnaT]
        · by_cases hnaT : -a ∈ T
          · simp [haT, hnaT]
          · simp only [haT, hnaT, false_or, not_false_eq_true, true_and]
            exact S₀.mem_iff_neg_notMem a }
  refine ⟨S, ?_⟩
  intro a ha
  simp [S, ha]

/-- **Lemma 1 (Involution Lemma, half-system form)**: if shift `c ≡ 3 (mod 4)` fails Type II
at prime `p ≡ 1 (mod 4)` with `p > c`, then `T_c(p) ⊆ S_c` for some half system `S_c`. -/
theorem lemma_involution_halfSystem {p c : ℕ} [NeZero c] (hp : p.Prime) (hp4 : p % 4 = 1)
    (hc4 : c % 4 = 3) (hlt : c < p) (hfail : ¬ TypeIIWorks p c) :
    ∃ S : HalfSystem c, primeFactorResidues p c ⊆ S.carrier := by
  have ⟨_, hfree⟩ := lemma_involution hp hp4 hc4 hlt hfail
  exact exists_halfSystem_superset (by omega) (by omega) (primeFactorResidues p c) hfree

/-! ### 3. Half-System Tuples and Step 1 (Decomposition of `E_C(N)`) -/

/-- Total number of half-system tuples `M(C) = ∏_{c ∈ C} 2^(φ(c)/2)`. -/
theorem card_halfSystemTuple (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3) :
    Fintype.card (HalfSystemTuple C) = ∏ c ∈ C, 2 ^ (Nat.totient c / 2) := by
  rw [Fintype.card_pi]
  rw [← Finset.prod_coe_sort C (fun c => 2 ^ (Nat.totient c / 2))]
  refine Finset.prod_congr rfl fun ⟨c, hc⟩ _ => ?_
  have hc4 : c % 4 = 3 := hC c hc
  haveI : NeZero c := ⟨by omega⟩
  dsimp only
  exact card_halfSystem (by omega) (by omega)

/-- Concrete half-system counts from Table 2 and Section 4 (`M({3, 7, 11}) = 512`). -/
theorem halfSystem_counts_table2 :
    2 ^ (Nat.totient 3 / 2) = 2 ∧
    2 ^ (Nat.totient 7 / 2) = 8 ∧
    2 ^ (Nat.totient 11 / 2) = 32 ∧
    2 ^ (Nat.totient 15 / 2) = 16 ∧
    2 ^ (Nat.totient 19 / 2) = 512 ∧
    2 ^ (Nat.totient 23 / 2) = 2048 ∧
    (∏ c ∈ ({3, 7, 11} : Finset ℕ), 2 ^ (Nat.totient c / 2)) = 512 := by
  decide

/-- The sifted set `A(S)` for a half-system tuple `S`: primes `p ∈ (Q, N]`, `p ≡ 1 (mod 4)`,
such that `T_c(p) ⊆ S_c` for every `c ∈ C`. -/
noncomputable def halfSystemSieveSet (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3)
    (S : HalfSystemTuple C) (Q N : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Ioc Q N).filter (fun p =>
    p.Prime ∧ p % 4 = 1 ∧
      ∀ c : C,
        letI : NeZero c.1 := ⟨by have := hC c.1 c.2; omega⟩
        primeFactorResidues p c.1 ⊆ (S c).carrier)

/-- **Step 1 of Theorem 2**: For `Q ≥ max C` (i.e. `∀ c ∈ C, c ≤ Q`),
`E_C(N) ≤ Q + ∑_S |A(S)|`. -/
theorem typeIIFailCount_le_add_sum_halfSystems (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3)
    (Q N : ℕ) (hQ : ∀ c ∈ C, c ≤ Q) :
    typeIIFailCount C N ≤
      Q + ∑ S : HalfSystemTuple C, (halfSystemSieveSet C hC S Q N).card := by
  classical
  unfold typeIIFailCount
  have hsub : typeIIFailSet C N ⊆
      Finset.Icc 1 Q ∪ Finset.univ.biUnion (fun S : HalfSystemTuple C => halfSystemSieveSet C hC S Q N) := by
    intro p hp
    simp only [typeIIFailSet, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hprime, hp4, hfail⟩
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_univ, true_and]
    by_cases hpQ : p ≤ Q
    · exact Or.inl ⟨hp1, hpQ⟩
    · right
      have hgt : Q < p := by omega
      have hex : ∀ c : C, ∃ Sc : HalfSystem c.1,
          letI : NeZero c.1 := ⟨by have := hC c.1 c.2; omega⟩
          primeFactorResidues p c.1 ⊆ Sc.carrier := by
        intro ⟨c, hc⟩
        have hc4 := hC c hc
        haveI : NeZero c := ⟨by omega⟩
        have hlt : c < p := lt_of_le_of_lt (hQ c hc) hgt
        exact lemma_involution_halfSystem hprime hp4 hc4 hlt (hfail c hc)
      choose S hS using hex
      refine ⟨S, ?_⟩
      simp only [halfSystemSieveSet, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hgt, hpN⟩, hprime, hp4, hS⟩
  calc (typeIIFailSet C N).card
      ≤ (Finset.Icc 1 Q ∪
          Finset.univ.biUnion (fun S : HalfSystemTuple C => halfSystemSieveSet C hC S Q N)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 Q).card +
          (Finset.univ.biUnion (fun S : HalfSystemTuple C => halfSystemSieveSet C hC S Q N)).card :=
        Finset.card_union_le _ _
    _ ≤ Q + ∑ S : HalfSystemTuple C, (halfSystemSieveSet C hC S Q N).card := by
        gcongr
        · simp
        · exact Finset.card_biUnion_le

/-! ### 4. Step 2: Forbidden Residue Classes `Ω_S(ℓ)` and `ω_S(ℓ)` -/

/-- `c* = max C` (0 if empty). -/
def maxShift (C : Finset ℕ) : ℕ :=
  C.sup id

theorem le_maxShift {C : Finset ℕ} {c : ℕ} (hc : c ∈ C) : c ≤ maxShift C :=
  Finset.le_sup (f := id) hc

/-- Lower bound `c* ≥ 4 |C| - 1` for a nonempty finite set `C` of positive integers `≡ 3 (mod 4)`. -/
theorem four_mul_card_sub_one_le_maxShift {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, c % 4 = 3) :
    4 * C.card - 1 ≤ maxShift C := by
  have hsub : C ⊆ (Finset.range ((maxShift C + 1) / 4)).image (fun k => 4 * k + 3) := by
    intro c hc
    have hc4 := hC c hc
    have hle := le_maxShift hc
    rw [Finset.mem_image]
    refine ⟨c / 4, Finset.mem_range.mpr ?_, by omega⟩
    omega
  have hcard : C.card ≤ (maxShift C + 1) / 4 := by
    calc C.card ≤ ((Finset.range ((maxShift C + 1) / 4)).image (fun k => 4 * k + 3)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range ((maxShift C + 1) / 4)).card := Finset.card_image_le
      _ = (maxShift C + 1) / 4 := Finset.card_range _
  have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos hne
  omega

/-- For `C` nonempty with all `c ≡ 3 (mod 4)`, `|C| + 2 ≤ maxShift C`. -/
theorem card_add_two_le_maxShift {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, c % 4 = 3) :
    C.card + 2 ≤ maxShift C := by
  have h1 := four_mul_card_sub_one_le_maxShift hne hC
  have hpos : 1 ≤ C.card := Finset.Nonempty.card_pos hne
  omega

/-- The set of shifts `c ∈ C` for which prime `ℓ > c*` falls outside the half system `S_c`. -/
noncomputable def excludedShifts (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3)
    (S : HalfSystemTuple C) (ℓ : ℕ) : Finset C :=
  open Classical in
  Finset.univ.filter (fun c : C =>
    letI : NeZero c.1 := ⟨by have := hC c.1 c.2; omega⟩
    ∃ hcop : Nat.Coprime ℓ c.1, ZMod.unitOfCoprime ℓ hcop ∉ (S c).carrier)

/-- Forbidden residue classes `Ω_S(ℓ) ⊆ ZMod ℓ` for primes `ℓ > maxShift C`, and `∅` for `ℓ ≤ maxShift C`. -/
noncomputable def forbiddenResidues (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3)
    (S : HalfSystemTuple C) (ℓ : ℕ) : Finset (ZMod ℓ) :=
  open Classical in
  if maxShift C < ℓ then
    insert (0 : ZMod ℓ) ((excludedShifts C hC S ℓ).image (fun c : C => -(c.1 : ZMod ℓ)))
  else
    ∅

/-- `ω_S(ℓ) = |Ω_S(ℓ)|`. -/
noncomputable def omegaS (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3)
    (S : HalfSystemTuple C) (ℓ : ℕ) : ℕ :=
  (forbiddenResidues C hC S ℓ).card

/-- For any prime `ℓ > maxShift C` and `c ∈ C`, `gcd(ℓ, c) = 1`. -/
theorem coprime_prime_shift_of_gt_maxShift {C : Finset ℕ} (hC : ∀ c ∈ C, c % 4 = 3)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hgt : maxShift C < ℓ) {c : ℕ} (hc : c ∈ C) :
    Nat.Coprime ℓ c := by
  have hc4 := hC c hc
  have hcle := le_maxShift hc
  exact hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

/-- **Step 2 (avoidance)**: No prime `p ∈ A(S)` lies in any forbidden class of `Ω_S(ℓ)`
for prime `ℓ` with `c* < ℓ ≤ Q`. -/
theorem mem_sieveSet_not_mem_forbidden (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3)
    (S : HalfSystemTuple C) (Q N : ℕ) {p : ℕ}
    (hp : p ∈ halfSystemSieveSet C hC S Q N) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓQ : ℓ ≤ Q) :
    (p : ZMod ℓ) ∉ forbiddenResidues C hC S ℓ := by
  classical
  unfold forbiddenResidues
  split_ifs with hgt
  · simp only [halfSystemSieveSet, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨hQp, _⟩, hp_prime, hp4, hTsub⟩
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    constructor
    · intro h0
      have hℓp : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp h0
      have heq : ℓ = p := (hp_prime.eq_one_or_self_of_dvd ℓ hℓp).resolve_left hℓ.ne_one
      omega
    · intro ⟨c, hc⟩ hmem hpeq
      have hc4 := hC c hc
      haveI : NeZero c := ⟨by omega⟩
      simp only [excludedShifts, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨hcop_ℓc, hnotS⟩
      have hℓ_dvd_pc : ℓ ∣ p + c := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        dsimp only at hpeq
        rw [← hpeq]
        ring
      have h4 : 4 ∣ p + c := by omega
      have h4x : 4 * shiftDenom p c = p + c := shiftDenom_mul_four h4
      have hℓ3 : 3 < ℓ := by
        have := le_maxShift hc
        omega
      have hcop_ℓ4 : Nat.Coprime ℓ 4 := by
        have hodd_ℓ : ℓ % 2 = 1 := by
          rcases hℓ.eq_two_or_odd with rfl | hodd
          · omega
          · exact hodd
        have h2 : Nat.Coprime ℓ 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd_ℓ)
        simpa [show (4 : ℕ) = 2 * 2 by rfl] using h2.mul_right h2
      have hℓ_dvd_x : ℓ ∣ shiftDenom p c := by
        rw [← h4x] at hℓ_dvd_pc
        exact hcop_ℓ4.dvd_of_dvd_mul_left hℓ_dvd_pc
      have hx_pos : 0 < shiftDenom p c := shiftDenom_pos hp_prime.pos (by omega) h4
      have hℓ_mem : ℓ ∈ (shiftDenom p c).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hℓ, hℓ_dvd_x, Nat.ne_of_gt hx_pos⟩
      have hlt_cp : c < p := lt_of_le_of_lt (le_trans (le_maxShift hc) hgt.le) (lt_of_le_of_lt hℓQ hQp)
      have hcop_xc := coprime_shiftDenom_of_lt hp_prime (by omega) hlt_cp h4
      have hu_mem : ZMod.unitOfCoprime ℓ hcop_ℓc ∈ primeFactorResidues p c := by
        rw [mem_primeFactorResidues_iff]
        exact ⟨ℓ, hℓ_mem, (ZMod.coe_unitOfCoprime ℓ hcop_ℓc).symm⟩
      exact hnotS (hTsub ⟨c, hc⟩ hu_mem)
  · simp

/-- **Step 2 (exact cardinality)**: For every prime `ℓ > maxShift C`, the classes in `Ω_S(ℓ)`
are pairwise distinct, so `ω_S(ℓ) = 1 + #{c ∈ C : ℓ mod c ∉ S_c}`. -/
theorem omegaS_eq_of_gt_maxShift (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3)
    (S : HalfSystemTuple C) {ℓ : ℕ} (hgt : maxShift C < ℓ) :
    omegaS C hC S ℓ = 1 + (excludedShifts C hC S ℓ).card := by
  classical
  unfold omegaS forbiddenResidues
  rw [if_pos hgt]
  have hzero_notMem : (0 : ZMod ℓ) ∉
      (excludedShifts C hC S ℓ).image (fun c : C => -(c.1 : ZMod ℓ)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro ⟨c, hc⟩ _ hneg0
    have hc0 : (c : ZMod ℓ) = 0 := neg_eq_zero.mp hneg0
    have hℓc : ℓ ∣ c := (ZMod.natCast_eq_zero_iff c ℓ).mp hc0
    have hc4 := hC c hc
    have hcle := le_maxShift hc
    have := Nat.le_of_dvd (by omega) hℓc
    omega
  have hinj : Set.InjOn (fun c : C => -(c.1 : ZMod ℓ)) (excludedShifts C hC S ℓ : Set C) := by
    intro ⟨c₁, hc₁⟩ _ ⟨c₂, hc₂⟩ _ heq
    have hcast : (c₁ : ZMod ℓ) = (c₂ : ZMod ℓ) := neg_injective heq
    have h1 : c₁ < ℓ := lt_of_le_of_lt (le_maxShift hc₁) hgt
    have h2 : c₂ < ℓ := lt_of_le_of_lt (le_maxShift hc₂) hgt
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact Subtype.ext hval
  rw [Finset.card_insert_of_notMem hzero_notMem, Finset.card_image_of_injOn hinj]
  omega

theorem omegaS_eq_zero_of_le_maxShift (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3)
    (S : HalfSystemTuple C) {ℓ : ℕ} (hle : ℓ ≤ maxShift C) :
    omegaS C hC S ℓ = 0 := by
  classical
  unfold omegaS forbiddenResidues
  rw [if_neg (not_lt.mpr hle)]
  simp

theorem omegaS_le_one_add_card (C : Finset ℕ) (hC : ∀ c ∈ C, c % 4 = 3)
    (S : HalfSystemTuple C) (ℓ : ℕ) :
    omegaS C hC S ℓ ≤ 1 + C.card := by
  classical
  by_cases hgt : maxShift C < ℓ
  · rw [omegaS_eq_of_gt_maxShift C hC S hgt]
    have hle : (excludedShifts C hC S ℓ).card ≤ Fintype.card C := Finset.card_le_univ _
    rw [Fintype.card_coe] at hle
    omega
  · rw [omegaS_eq_zero_of_le_maxShift C hC S (not_lt.mp hgt)]
    omega

/-- For nonempty `C` with all `c ≡ 3 (mod 4)` and every `ℓ > maxShift C`,
`ω_S(ℓ) ≤ 1 + |C| < ℓ`. -/
theorem omegaS_lt_of_gt_maxShift {C : Finset ℕ} (hne : C.Nonempty)
    (hC : ∀ c ∈ C, c % 4 = 3) (S : HalfSystemTuple C) {ℓ : ℕ} (hgt : maxShift C < ℓ) :
    omegaS C hC S ℓ < ℓ := by
  have h1 := omegaS_le_one_add_card C hC S ℓ
  have h2 := card_add_two_le_maxShift hne hC
  omega

end ErdosStrausTypeII
