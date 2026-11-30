# Erdős–Straus: A Sieve Bound on the Type II Branch for Fixed Shifts

Pure-kernel Lean 4.35 + Mathlib formalization covering **3 of 4 proved main results** without external hypotheses (Lemma 1, Theorem 2, and Corollary 3) and **1 of 4 proved main results** (Proposition 4) as a pure-kernel reduction parameterized solely by the two atomic textbook sieve hypotheses `LinearSieveUnderEHHyp` and `SelbergDim52Hyp` (`63` compared theorems in `Challenge.lean` / `Solution.lean`; `151/151` axiom-audited public declarations in the companion manuscript's verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/erdos-straus-type-ii
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Setup, two-branch criterion, shifts 3 & 7, and worked examples (`paper_setup_and_examples`, `shiftWorks_iff_typeII_or_typeI`, `typeIIWorks_iff_signed_prime_powers`, `leastShift_gt_seven_iff`, `typeIIFailCount_3_7_eq_leastShiftGtCount_7`):** Exact two-branch decomposition of $4/p = 1/x_c + 1/y + 1/z$ at $x_c = (p + c)/4$, signed prime-power valuation criterion for Type II, exact characterization of $k(p) > 3$ and $k(p) > 7$, the identity $E_{\{3, 7\}}(N) = \#\{p \le N \text{ prime} : k(p) > 7\}$ for every $N$, worked examples ($p = 3{,}361, 73, 1{,}129$), and the converse counterexample ($p = 17, c = 7$).
- **Lemma 1 — Involution Lemma (`paper_lem1_involution`, `lemma_involution`, `lemma_involution_halfSystem`, `card_halfSystem`, `halfSystem_counts_table2`):** Fixed-point-free negation $a \mapsto -a$ on $(\mathbb{Z}/c\mathbb{Z})^\times$ for $c \equiv 3 \pmod 4$, exact half-system cardinality $\varphi(c)/2$ and count $2^{\varphi(c)/2}$ (with Table 2 counts `2, 8, 32, 16, 512, 2048` and $M(\{3, 7, 11\}) = 512$), and for $p > c$, $\gcd(x_c, c) = 1$ and containment $T_c(p) \subseteq S_c$ upon Type II failure.
- **Gallagher–Montgomery Large Sieve and Mertens in AP (`analytic_large_sieve_gallagher`, `montgomery_arithmetic_large_sieve`, `mertens_first_ap`, `mertens_second_ap`, `mertens_first_primes`, `mertens_second_primes`, `mertens_second_interval_primes`):** Standalone Lean 4 proofs (built on Mathlib) of Gallagher's analytic large sieve (1967, via Sobolev inequality on the circle), Montgomery's arithmetic large sieve (1968, via discrete Parseval over squarefree moduli), and Mertens' first and second theorems in arithmetic progressions.
- **Theorem 2 and Corollary 3 (`paper_thm2_main`, `theorem_main_typeII_upper_bound`, `paper_cor3_leastShift_tail`, `corollary_leastShift_tail_upper_bound`, `corollary_k_gt_7`, `corollary_k_gt_11`, `corollary_k_gt_19`, `corollary_k_gt_23`):** For every finite nonempty set $C$ of positive shifts $c \equiv 3 \pmod 4$ and every integer $N \ge 3$, $E_C(N) \ll_C N (\log N)^{-1 - |C|/2}$; hence for every integer $K \ge 3$ and every integer $N \ge 3$, $\#\{p \le N \text{ prime} : k(p) > K\} \ll_K N (\log N)^{-1 - \lfloor (K+1)/4 \rfloor / 2}$ (exponents $-2, -5/2, -7/2, -4$ at $K = 7, 11, 19, 23$).
- **Proposition 4 — Conditional Lower Bound & Two-Sided Order at $K = 7$ (`paper_prop4_eh_lower`, `proposition_eh_lower_bound_k7`, `eh_two_sided_k7`, `even_badCounts_of_mod_168`, `odd_badCountM7_of_nonresidue`, `exists_ehSieveProduct_lower_bound`, `linearSieve_param_lower`, `survivors_card_le_k7_add_twoBad`, `exists_euler_sum_r3_bound`, `exists_euler_sum_r7_bound`, `exists_badQ1_sum_bound`):** Proves in pure-kernel Lean 4 all parity laws modulo $168$, Check F4 negative-control plant, local sifting geometry, Mertens product $V(z) \ge c_V / \log z$, $f(s)$ lower bound, $0$-or-$2$ bad-factor split, $(r, q_1, q_2)$ double-sum reduction, singular-series submultiplicativity, interval Mertens sum, Euler-product bounds, and $\delta$-optimization, parameterized solely by `LinearSieveUnderEHHyp` and `SelbergDim52Hyp`.

## Verification

```sh
lake build Challenge Solution
```

Conjecture 5 (unconditional lower bound for $k(p) > 7$ and sharpness of $1 + |C|/2$ for $|C| \ge 2$) remains open. Secondary finite-range Python checks through $N = 2^{24}$ are separated in Section 4 of the companion manuscript. No human mathematician has yet refereed the proof.
