# A063880: condensed summary (honest version, 2026-11-30)

Conjecture: `σ(n) = 2σ*(n) ⇒ n ≡ 108 (mod 216)`. **Open.**

## 1. Proved (pure proofs)
1. **Reformulation (Lean).** Conjecture `⇔` the only core (powerful part) with `R = σ/σ* = 2` is
   `108` `⇔` `4 | n` and `27 | n`.
2. **Small cores (Lean).** Every core with at most 3 primes is `108`.
3. **Non-vanishing tools (Lean).** T1 (parity) and T2/T3 (sign), in `A063880Structure.lean`.
4. **Structure theorem for even cores (paper proof; the constant `N₀(k)` is not yet explicit).**
   Bounded prime sizes imply bounded exponents. For `k = 3`, the sizes are bounded too.
5. **Complete impossibility of `|F| = 1` solutions at infinity (paper proof, computer-free; [`A063880-F1-impossibility.md`](A063880-F1-impossibility.md)).**
   Using a sharp tail-product bound (removing the `n`-factor from Nielsen's `prod_lemma`), there is **no** `|F| = 1` solution at infinity for `T = 2`, `T = 3`, `T = 100/91`, or `T = (N+3)/N` (all odd `N ≥ 7`). All `|F| = 1` mixed defects `Q_{{i},S,L}` are unconditionally nonzero for every `k`.

## 2. Proved with a finite computation as part of the proof
* Counterexample cores are `> 10^18`; this is A. Eldar's computation (OEIS, 2024). We independently confirmed it up to `10^16`, and extended it to every integer value `c ≥ 3` of `σ/σ*`.
* Odd cores have at least 6 primes; the `100/91` branch has at least 5 primes.
* Unified conjecture (`σ/σ*` integer ⇒ it is 1 or 2) for cores with at most 3 primes: a paper
  reduction, then a congruence sieve and a finite box.
* **Not yet a proof:** "`k = 3` leaves 28 exponent patterns". This relies on floating-point LP.

## 3. Where we are stuck: stated precisely
1. **Solutions at infinity (2a), `|F| ≥ 2`.** Does `∏_F r(q,e) · ∏_S q/(q−1) = 2` (or `(N+3)/N`) have a
   solution with `|F| ≥ 2`? (`|F| = 1` is now completely eliminated.)
2. **Balanced patterns.** For example, the 7 surviving exponent patterns for `k = 3`.
3. **Odd counterexample heuristic (`A063880-counterexample-heuristic.md`).** The odd `e ∈ {2,3}` family has zero prime-exponent drift, is LP- and `F_2/F_3/F_5/F_7`-feasible, and crosses a Gaussian entropy phase transition around `B ≈ 16,000–20,000` (with an estimated `~2,900`-bit subset-sum hardness barrier after lossless Markowitz reduction). This is heuristic evidence only, not a disproof.

## 4. Relation to known open problems: analogy only, nothing proved
* "No solutions at infinity" is a **sufficient** condition for our method. It is **not** a
  consequence of the conjecture: a solution at infinity is not a counterexample. So it cannot be
  *equivalent* to the conjecture.
* The `|F| = 1` case (`φ(K)/K = r(p,e)/T`) is now **unconditionally proved impossible** for all four A063880 targets without needing Lehmer's totient conjecture.
* What is proved is only one-directional: the conjecture follows from three explicit Diophantine
  statements, namely (no solutions at infinity for `|F| ≥ 2`) ∧ (balanced patterns have no solutions) ∧
  (finite checks for each `k`). None of these is a named open problem in the literature.
