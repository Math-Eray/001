# A063880: condensed summary (honest version, 2026-11-30)

Conjecture: `σ(n) = 2σ*(n) ⇒ n ≡ 108 (mod 216)`. **Open.**

## 1. Proved (pure proofs)
1. **Reformulation (Lean).** Conjecture `⇔` the only core (powerful part) with `R = σ/σ* = 2` is
   `108` `⇔` `4 | n` and `27 | n`.
2. **Small cores (Lean).** Every core with at most 3 primes is `108`.
3. **Non-vanishing tools (Lean).** T1 (parity) and T2/T3 (sign), in `A063880Structure.lean`.
4. **Structure theorem for even cores (explicit paper proof; [`A063880-explicit-structure.md`](A063880-explicit-structure.md)).**
   Explicit constants `C_k = 6k(26/25)^k`, `N₀(k) = ⌈36 k² (26/25)^(2k)⌉` (e.g., `N₀(3) = 410, N₀(4) = 789`), and explicit size/exponent recursions `X_k`; failure occurs only at `|F| ≥ 2` solutions at infinity.
5. **Complete impossibility of `|F| = 1` solutions at infinity (Lean 4, zero `sorry`, standard axioms; [`MathProof/A063880InfF1.lean`](../MathProof/A063880InfF1.lean)).**
   Purely rational (`ℚ`, no `Real.log`) formalization of `prod_lemma_sharp` and `no_inf_F1_target2`, `no_inf_F1_target3`, `no_inf_F1_target_100_91`, and `no_inf_F1_target_even` (all odd `N ≥ 7`). All `|F| = 1` mixed defects `Q_{{i},S,L}` are unconditionally nonzero for every `k`.
6. **Unconditional full-`k` sparsity (paper proof; [`A063880-sparsity.md`](A063880-sparsity.md)).**
   The count of powerful cores `n ≤ x` with any integer `R(n) = σ(n)/σ*(n) ≥ 2` satisfies `E(x) ≤ x^{1/2} exp(−(1/√2 − o(1))√(log x log log x))` (elementary monotonicity + smoothness gives exponent `1/2`; mod-12 decoupling + dimension-2 Selberg sieve boosts it to `1/√2`).

## 2. Proved with a finite computation as part of the proof
* **Counterexample cores are `> 10^26`** for every integer `R = σ/σ* ≥ 2` (surpassing A. Eldar's `10^18` bound for `R = 2`, OEIS 2024, by `10^8×`; exact 128-bit pruned C survey in 13.6 s, [`scripts/a063880_powerful_survey_fast.c`](../scripts/a063880_powerful_survey_fast.c)).
* Odd cores have at least 6 primes; the `100/91` branch has at least 5 primes.
* Unified conjecture (`σ/σ*` integer ⇒ it is 1 or 2) for cores with at most 3 primes: a paper
  reduction, then a congruence sieve and a finite box.
* **`k = 3` even cores (`a ≤ 15` eliminated; `a ≥ 280` leaves ≤ 21 patterns, 6 balanced; infinite progressions of `a` eliminated unconditionally).** Exact C+GMP tail-pinning certification ([`scripts/a063880_k3_small_a.c`](../scripts/a063880_k3_small_a.c)) rules out all `a ≤ 15` across all exponents `≥ 2`, making `a ≥ 16` and `C₃^sharp = 7` unconditional. Pure `Fraction` certification ([`scripts/a063880_k3_exact.py`](../scripts/a063880_k3_exact.py)) leaves at most 21 patterns (6 balanced) for `a ≥ 280` (`a ≥ 56` leaves `≤ 27`, `a ≥ 28` leaves `≤ 34`). Combined with cyclotomic prime-class obstructions ([`A063880-k3-small-a-and-233.md`](A063880-k3-small-a-and-233.md)), all `k = 3` even cores are eliminated unconditionally for infinite progressions of `a ≥ 280` (e.g. `a ≡ 22 mod 23`, `29, 57 mod 58`, ...; 32.8% of `[280, 2000]`), every `k = 3` even core satisfies `q_mid < N(N+3)`, and `(2, 3, 3)` is eliminated whenever `ℓ ≡ 11 (mod 12)` divides `(2^{a+1}−1)(2^a+1)` or odd `a` has `9 | a` or `27 | (a+1)` (67.9% of `[15, 120]`).

## 3. Where we are stuck: stated precisely
1. **Solutions at infinity (2a), `|F| ≥ 2`.** Does `∏_F r(q,e) · ∏_S q/(q−1) = 2` (or `(N+3)/N`) have a
   solution with `|F| ≥ 2`? (`|F| = 1` is now completely eliminated in Lean 4.)
2. **Balanced patterns.** The 6 surviving balanced exponent patterns for `k = 3`: `(2,3,3)`, `(2,5,7)`, `(3,3,4)`, `(3,5,5)`, `(4,5,7)`, `(4,7,9)`.
3. **Odd counterexample heuristic (`A063880-counterexample-heuristic.md`).** The odd `e ∈ {2,3}` family has zero prime-exponent drift, is LP- and `F_2/F_3/F_5/F_7`-feasible, and crosses a Gaussian entropy phase transition around `B ≈ 16,000–20,000` (with an estimated `~2,900`-bit subset-sum hardness barrier after lossless Markowitz reduction). This is heuristic evidence only, not a disproof.

## 4. Relation to known open problems: analogy only, nothing proved
* "No solutions at infinity" is a **sufficient** condition for our method. It is **not** a
  consequence of the conjecture: a solution at infinity is not a counterexample. So it cannot be
  *equivalent* to the conjecture.
* The `|F| = 1` case (`φ(K)/K = r(p,e)/T`) is now **unconditionally proved impossible** for all four A063880 targets without needing Lehmer's totient conjecture.
* What is proved is only one-directional: the conjecture follows from three explicit Diophantine
  statements, namely (no solutions at infinity for `|F| ≥ 2`) ∧ (balanced patterns have no solutions) ∧
  (finite checks for each `k`). None of these is a named open problem in the literature.
