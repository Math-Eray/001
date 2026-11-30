# A063880: status summary (2026-11-30)

**Conjecture.** `σ(n) = 2σ*(n)` implies `n ≡ 108 (mod 216)`. This is open; OEIS has only
numerical evidence. We have **not** proved it. Below: what is proved, how, and what is missing.

Equivalent forms (Lean):
* Every member is `n = core × squarefree`, where only the core matters, since `r(p,1) = 1`.
* The conjecture `⇔ 108 | n` `⇔ (4 | n and 27 | n)`, because `v₂ ≤ 2` and `v₃ ≤ 3` are automatic
  once `4 | n` and `9 | n`.
* So it splits into three blocks:
  1. there is no odd member;
  2. an even member has `3` in its core;
  3. `v₃ ≠ 2` (the `100/91` branch).

## Main results

| # | Result | Status |
|---|---|---|
| M1 | Every core with at most 3 primes is `108` (`eq_108_of_card_primeFactors_le_three`) | **Lean**, no sorry, standard axioms |
| M2 | An odd member's core has at least 6 distinct primes, for all exponents | exact computation (`a063880_rigorous_odd.py`); `k ≤ 3` also in Lean |
| M3 | The `100/91` branch (block 3) needs at least 5 primes, for all exponents | exact computation; "at least 2" in Lean |
| M4 | Radical bound: `core < (2·rad)^{2^{2k−1}}`, for every member | paper proof (Nielsen's Lemma 1) |
| M5 | Even core `2^a q^b s^c` impossible for **every** `a`: the first unconditional result in the degenerate direction | **Lean** (`not_core_even_three_prime`) |

## Smaller results and tools

* **Lean:**
  * the 2-adic identity (gives the exponent shapes);
  * the 3-adic identity;
  * local and seed congruences;
  * the automatic upper bounds;
  * the key identity, sandwich inequality, w-trick, covering lemma and quadratic finite check
    for three-prime cores.
* **Paper:**
  * generalized sandwich lemma `r(P^e) r(R^f) = 1 + c/M`;
  * defect identity `∏(1 + (p+1)/(p^{e+1}−1)) = L/T`, with `Δ` a positive odd integer;
  * `2^{a+1} ≤ 3p_min + 4`, so every odd core prime of an even member is about `N/3` or larger;
  * `δ = 3(p−1) − N ≥ 1` whenever `e ≥ 3` (even case);
  * `Δ_S ≥ 1` for all mixed exact/limit configurations.
* **Structure of the difficulty:**
  * no spoof solutions: exhaustive for odd `≤ 5` bases with exponents `2–8`, and even cases for
    small `a`;
  * no all-`k` local obstruction (valuations plus unit characters mod 16, 9, 25);
  * so the obstruction is archimedean combined with exact arithmetic, as in the sandwich proofs.

## What is missing

1. **Block 1 (odd), `k ≥ 6`.** Exhaustive search costs about 400× more per extra prime. A bound in
   terms of `k` alone needs a non-degeneracy argument that parity no longer provides (see
   "Why Heath-Brown's iteration does not transfer directly").
2. **Block 2 (even, no 3 in the core), `≥ 3` odd primes.** For fixed `k` everything is polynomial
   in `N = 2^{a+1} − 1`, but `a` itself is not bounded. With 2 odd primes the limiting object is a
   curve, and Runge/sandwich works. With 3 or more it is a surface, and no general method exists.
   The only extra structure is that `N + 1` is a power of 2, which points to Baker-type methods.
3. **Block 3 (`100/91`), `k ≥ 5`.** Same situation as block 1.
4. **All `k` at once.** This is the same barrier as odd perfect numbers, Subbarao–Warren and
   Ligh–Wall. No known technique bounds the number of prime factors.
5. **Engineering.** Formalize M2 and M3 in Lean (certificate-style), and write the paper.
