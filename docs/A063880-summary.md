# A063880: condensed summary (honest version, 2026-11-30)

Conjecture: `σ(n) = 2σ*(n) ⇒ n ≡ 108 (mod 216)`. **Open.**

## 1. Proved (pure proofs)
1. **Reformulation (Lean).** Conjecture `⇔` the only core (powerful part) with `R = σ/σ* = 2` is
   `108` `⇔` `4 | n` and `27 | n`.
2. **Small cores (Lean).** Every core with at most 3 primes is `108`.
3. **Non-vanishing tools (Lean).** T1 (parity) and T2/T3 (sign), in `A063880Structure.lean`.
4. **Structure theorem for even cores (paper proof; the constant `N₀(k)` is not yet explicit).**
   Bounded prime sizes imply bounded exponents. For `k = 3`, the sizes are bounded too.

## 2. Proved with a finite computation as part of the proof
* Counterexample cores are `> 10^16`. This is a finite statement, checked exactly.
* Odd cores have at least 6 primes; the `100/91` branch has at least 5 primes.
* Unified conjecture (`σ/σ*` integer ⇒ it is 1 or 2) for cores with at most 3 primes: a paper
  reduction, then a congruence sieve and a finite box.
* **Not yet a proof:** "`k = 3` leaves 28 exponent patterns". This relies on floating-point LP.

## 3. Where we are stuck: stated precisely
1. **Solutions at infinity (2a).** Does `∏_F r(q,e) · ∏_S q/(q−1) = 2` (or `(N+3)/N`) have a
   solution?
2. **Balanced patterns.** For example, the 7 surviving exponent patterns for `k = 3`.

## 4. Relation to known open problems: analogy only, nothing proved
* "No solutions at infinity" is a **sufficient** condition for our method. It is **not** a
  consequence of the conjecture: a solution at infinity is not a counterexample. So it cannot be
  *equivalent* to the conjecture.
* The `|F| = 1` case becomes `φ(K)/K = r(p,e)/2`. This **looks like** Lehmer's totient problem,
  but no implication in either direction is proved.
* What is proved is only one-directional: the conjecture follows from three explicit Diophantine
  statements, namely (no solutions at infinity) ∧ (balanced patterns have no solutions) ∧
  (finite checks for each `k`). None of these is a named open problem in the literature.
