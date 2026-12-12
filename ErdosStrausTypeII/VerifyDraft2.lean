/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosStrausTypeII.PaperDraft2

/-!
# Draft 2 Axiom Verification Audit for `ErdosStrausTypeII`

Prints the Lean 4 kernel axioms used by the 152 explicitly listed public theorems and lemmas in
`ErdosStrausTypeII` (including `HalfSystem.ext` and the 5 alignment bundles in
`ErdosStrausTypeII.PaperDraft2`; `152/152` audited declarations). A clean audit must show ONLY Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom axiom.
-/

-- Section 2: Definitions, Two-Branch Criterion, Shifts 3 & 7, Worked Examples (29 decls)
#print axioms ErdosStrausTypeII.leastShift_le_of_shiftWorks
#print axioms ErdosStrausTypeII.lt_leastShift_iff
#print axioms ErdosStrausTypeII.leastShift_eq_of_min
#print axioms ErdosStrausTypeII.shiftDenom_mul_four
#print axioms ErdosStrausTypeII.shiftDenom_pos
#print axioms ErdosStrausTypeII.shift_bounds_of_decomposition
#print axioms ErdosStrausTypeII.leastShift_two
#print axioms ErdosStrausTypeII.leastShift_of_mod_four_eq_three
#print axioms ErdosStrausTypeII.mod_four_eq_one_of_two_lt_leastShift
#print axioms ErdosStrausTypeII.mod_four_eq_one_of_three_lt_leastShift
#print axioms ErdosStrausTypeII.two_unit_fraction_rat_iff
#print axioms ErdosStrausTypeII.two_unit_fraction_iff_coprime
#print axioms ErdosStrausTypeII.two_unit_fraction_iff_of_coprime
#print axioms ErdosStrausTypeII.two_unit_fraction_iff_divisors
#print axioms ErdosStrausTypeII.coprime_shiftDenom_of_lt
#print axioms ErdosStrausTypeII.coprime_shift_prod_of_le_two_mul
#print axioms ErdosStrausTypeII.shiftWorks_iff_typeII_or_typeI
#print axioms ErdosStrausTypeII.typeIIWorks_gives_solution
#print axioms ErdosStrausTypeII.typeIIWorks_iff_signed_prime_powers
#print axioms ErdosStrausTypeII.mod_three_eq_one_of_primeFactors
#print axioms ErdosStrausTypeII.mod_seven_qr_of_primeFactors
#print axioms ErdosStrausTypeII.shift3_fail_iff
#print axioms ErdosStrausTypeII.shift7_fail_iff_of_mod24
#print axioms ErdosStrausTypeII.leastShift_gt_seven_iff
#print axioms ErdosStrausTypeII.typeIIFailCount_3_7_eq_leastShiftGtCount_7
#print axioms ErdosStrausTypeII.worked_example_3361
#print axioms ErdosStrausTypeII.worked_example_73
#print axioms ErdosStrausTypeII.worked_example_1129
#print axioms ErdosStrausTypeII.converse_counterexample_17_7

-- Lemma 1 (Involution Lemma), Half Systems, and Theorem 2 Steps 1–2 (24 decls)
#print axioms ErdosStrausTypeII.neg_ne_self_units_of_odd
#print axioms ErdosStrausTypeII.HalfSystem.compl_eq_image_neg
#print axioms ErdosStrausTypeII.HalfSystem.card_mul_two
#print axioms ErdosStrausTypeII.even_totient_of_odd_ge_three
#print axioms ErdosStrausTypeII.HalfSystem.card_eq
#print axioms ErdosStrausTypeII.HalfSystem.card_compl_eq
#print axioms ErdosStrausTypeII.card_halfSystem
#print axioms ErdosStrausTypeII.mem_primeFactorResidues_iff
#print axioms ErdosStrausTypeII.prime_factor_mem_primeFactorResidues
#print axioms ErdosStrausTypeII.lemma_involution
#print axioms ErdosStrausTypeII.exists_halfSystem_superset
#print axioms ErdosStrausTypeII.lemma_involution_halfSystem
#print axioms ErdosStrausTypeII.card_halfSystemTuple
#print axioms ErdosStrausTypeII.halfSystem_counts_table2
#print axioms ErdosStrausTypeII.typeIIFailCount_le_add_sum_halfSystems
#print axioms ErdosStrausTypeII.le_maxShift
#print axioms ErdosStrausTypeII.four_mul_card_sub_one_le_maxShift
#print axioms ErdosStrausTypeII.card_add_two_le_maxShift
#print axioms ErdosStrausTypeII.coprime_prime_shift_of_gt_maxShift
#print axioms ErdosStrausTypeII.mem_sieveSet_not_mem_forbidden
#print axioms ErdosStrausTypeII.omegaS_eq_of_gt_maxShift
#print axioms ErdosStrausTypeII.omegaS_eq_zero_of_le_maxShift
#print axioms ErdosStrausTypeII.omegaS_le_one_add_card
#print axioms ErdosStrausTypeII.omegaS_lt_of_gt_maxShift

-- Theorem 2 Step 3: Gallagher Analytic & Montgomery Arithmetic Large Sieve (28 decls)
#print axioms ErdosStrausTypeII.eChar_zero
#print axioms ErdosStrausTypeII.eChar_add
#print axioms ErdosStrausTypeII.eChar_neg
#print axioms ErdosStrausTypeII.eChar_int
#print axioms ErdosStrausTypeII.eChar_add_int
#print axioms ErdosStrausTypeII.eChar_nat
#print axioms ErdosStrausTypeII.eChar_norm
#print axioms ErdosStrausTypeII.conj_eChar
#print axioms ErdosStrausTypeII.eChar_pow_nat
#print axioms ErdosStrausTypeII.hasDerivAt_eChar_mul
#print axioms ErdosStrausTypeII.integral_eChar_int_mul
#print axioms ErdosStrausTypeII.gallagher_sobolev
#print axioms ErdosStrausTypeII.sum_integral_disjoint_subintervals
#print axioms ErdosStrausTypeII.sum_integral_periodic_wellSpaced'
#print axioms ErdosStrausTypeII.norm_expPolyCentered_eq
#print axioms ErdosStrausTypeII.hasDerivAt_expPolyCentered
#print axioms ErdosStrausTypeII.hasDerivAt_norm_sq_complex
#print axioms ErdosStrausTypeII.abs_re_mul_add_im_mul_le_norm_mul
#print axioms ErdosStrausTypeII.integral_norm_sq_expSum
#print axioms ErdosStrausTypeII.analytic_large_sieve_wellSpaced
#print axioms ErdosStrausTypeII.analytic_large_sieve_gallagher
#print axioms ErdosStrausTypeII.sum_eChar_div_eq
#print axioms ErdosStrausTypeII.discrete_parseval_mod
#print axioms ErdosStrausTypeII.local_prime_sieve_lower
#print axioms ErdosStrausTypeII.sum_reduced_mul_coprime
#print axioms ErdosStrausTypeII.squarefree_sieve_lower
#print axioms ErdosStrausTypeII.one_le_largeSieveDenom
#print axioms ErdosStrausTypeII.montgomery_arithmetic_large_sieve

-- Theorem 2 Step 4a: Mertens' First & Second Theorems in Arithmetic Progressions (16 decls)
#print axioms ErdosStrausTypeII.sum_dirichletChar_eq_zero
#print axioms ErdosStrausTypeII.sum_dirichletChar_block
#print axioms ErdosStrausTypeII.norm_sum_dirichletChar_le
#print axioms ErdosStrausTypeII.LFunction_one_eq_integral
#print axioms ErdosStrausTypeII.norm_sum_dirichletChar_div_sub_LFunction_le
#print axioms ErdosStrausTypeII.norm_sum_dirichletChar_log_div_le
#print axioms ErdosStrausTypeII.sum_dirichletChar_log_div_eq_double
#print axioms ErdosStrausTypeII.exists_bound_sum_dirichletChar_vonMangoldt_div
#print axioms ErdosStrausTypeII.abs_sum_log_sub_le
#print axioms ErdosStrausTypeII.abs_sum_vonMangoldt_div_sub_log_le
#print axioms ErdosStrausTypeII.sum_vonMangoldt_div_not_coprime_le
#print axioms ErdosStrausTypeII.mertens_first_ap
#print axioms ErdosStrausTypeII.mertens_second_ap
#print axioms ErdosStrausTypeII.mertens_first_primes
#print axioms ErdosStrausTypeII.mertens_second_primes
#print axioms ErdosStrausTypeII.mertens_second_interval_primes

-- Theorem 2 (Fixed-Shift Sieve Upper Bound) & Corollary 3 (Least-Shift Tail) (18 decls)
#print axioms ErdosStrausTypeII.exp_le_one_add_exp_one_mul
#print axioms ErdosStrausTypeII.sub_half_sq_le_log_one_add
#print axioms ErdosStrausTypeII.exists_log_rpow_le_const_mul_sqrt
#print axioms ErdosStrausTypeII.exists_bound_sum_omegaS_log_div
#print axioms ErdosStrausTypeII.exists_bound_sum_omegaS_div
#print axioms ErdosStrausTypeII.exists_bound_sum_hS_log
#print axioms ErdosStrausTypeII.rankin_trick_core
#print axioms ErdosStrausTypeII.exists_largeSieveDenom_lower_bound
#print axioms ErdosStrausTypeII.theorem_main_typeII_upper_bound
#print axioms ErdosStrausTypeII.shiftsUpTo_nonempty
#print axioms ErdosStrausTypeII.shiftsUpTo_mod4
#print axioms ErdosStrausTypeII.card_shiftsUpTo
#print axioms ErdosStrausTypeII.leastShiftGtCount_le_typeIIFailCount
#print axioms ErdosStrausTypeII.corollary_leastShift_tail_upper_bound
#print axioms ErdosStrausTypeII.corollary_k_gt_7
#print axioms ErdosStrausTypeII.corollary_k_gt_11
#print axioms ErdosStrausTypeII.corollary_k_gt_19
#print axioms ErdosStrausTypeII.corollary_k_gt_23

-- Proposition 4: Conditional EH Lower Bound at K = 7 & Two-Sided Order (31 decls)
#print axioms ErdosStrausTypeII.badCountM3_eq_zero_iff
#print axioms ErdosStrausTypeII.badCountM7_eq_zero_iff
#print axioms ErdosStrausTypeII.even_badCountM3_iff
#print axioms ErdosStrausTypeII.even_badCountM7_iff
#print axioms ErdosStrausTypeII.even_badCounts_of_mod_168
#print axioms ErdosStrausTypeII.odd_badCountM7_of_nonresidue
#print axioms ErdosStrausTypeII.leastShift_gt_seven_iff_badCount_zero
#print axioms ErdosStrausTypeII.eh_local_sieve_geometry
#print axioms ErdosStrausTypeII.neg_sub_sq_le_log_one_sub
#print axioms ErdosStrausTypeII.exists_ehSieveProduct_lower_bound
#print axioms ErdosStrausTypeII.linearSieve_param_lower
#print axioms ErdosStrausTypeII.exists_ehSurvivors_lower_bound
#print axioms ErdosStrausTypeII.pow_badCountM3_le
#print axioms ErdosStrausTypeII.pow_badCountM7_le
#print axioms ErdosStrausTypeII.survivors_card_le_k7_add_twoBad
#print axioms ErdosStrausTypeII.factor_of_badCountM3_eq_two
#print axioms ErdosStrausTypeII.factor_of_badCountM7_eq_two
#print axioms ErdosStrausTypeII.singularSeries_factor_ge_one
#print axioms ErdosStrausTypeII.singularSeries_pos
#print axioms ErdosStrausTypeII.singularSeries_mul_le
#print axioms ErdosStrausTypeII.singularSeries_prime_le
#print axioms ErdosStrausTypeII.sum_singularSeries_div_le_euler_prod
#print axioms ErdosStrausTypeII.euler_term_le_50
#print axioms ErdosStrausTypeII.exists_euler_sum_r3_bound
#print axioms ErdosStrausTypeII.exists_euler_sum_r7_bound
#print axioms ErdosStrausTypeII.exists_badQ1_sum_bound
#print axioms ErdosStrausTypeII.ehTwoBadM3_card_le_double_sum
#print axioms ErdosStrausTypeII.ehTwoBadM7_card_le_double_sum
#print axioms ErdosStrausTypeII.exists_twoBad_upper_bound
#print axioms ErdosStrausTypeII.proposition_eh_lower_bound_k7
#print axioms ErdosStrausTypeII.eh_two_sided_k7

-- Headline Alignment Bundles & HalfSystem.ext (6 decls)
#print axioms ErdosStrausTypeII.paper_lem1_involution
#print axioms ErdosStrausTypeII.paper_thm2_main
#print axioms ErdosStrausTypeII.paper_cor3_leastShift_tail
#print axioms ErdosStrausTypeII.paper_prop4_eh_lower
#print axioms ErdosStrausTypeII.paper_setup_and_examples
#print axioms ErdosStrausTypeII.HalfSystem.ext
