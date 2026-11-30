# A063880: literature notes (2026-11-30)

The condition `σ(n) = 2σ*(n)` is the same as `σ#(n) = σ*(n)`, where `σ# = σ − σ*` is the sum of the
*non-unitary* divisors. We found **no paper that studies this equation directly**. The closest
literature, and what it offers us, is listed below.

## 1. Non-unitary divisor functions (Ligh–Wall 1987, Hagis 1990)

* **Ligh & Wall, "Functions of non-unitary divisors", Fibonacci Quart. 25 (1987) 333–338.**
  * They define non-unitary perfect numbers (`σ#(n) = n`).
  * They prove that `2^{p+1}(2^p − 1)` is non-unitary perfect whenever `2^p − 1` is prime.
  * They conjecture these are the only ones.
  * Their formula `σ#(n) = σ(n_sf) · (σ(n_pf) − σ*(n_pf))` (squarefree part times powerful part)
    is the same reduction as our "core × squarefree" (Eldar 2024).
  * They say nothing about `σ# = σ*`.
* **Zelinsky (MathOverflow, 2024; OEIS A064591):** a non-unitary perfect number of the form
  `2^m p^a` is 4 times an even perfect number. This is a two-prime classification of the same
  kind as our `two_prime_core`.
* **Hagis, "Odd nonunitary perfect numbers", Fibonacci Quart. 28 (1990).** This is the closest
  analogue of our *odd* case.
  * Hagis proves `ω(n) ≥ 4`, using exactly our tools: ratio bounds such as
    `(3/2)(7/6)(11/10) < 2`, a case analysis of `3·5·{7, 11, 13}`, and mod-3 and 2-adic
    arguments.
  * He gets lower bounds when `3 | n` or `gcd(15, n) = 1`.
  * Our odd results (no odd core with ≤ 4 primes; the first two Lean-verified) are at or beyond
    this level. The mod-3 lemma in his paper ("`p ≡ 1 (mod 3)` forces `e ≡ 4 (mod 6)`") relies
    on `3 | n` appearing on the right-hand side. In our equation the right-hand side is
    `2σ*(n)`, so that lemma does not transfer directly.

## 2. Unitary perfect numbers: handling the power of 2

* **Subbarao–Warren (1966).** There are no odd unitary perfect numbers. The proof is a 2-adic
  count: `2^{ω(n)} | σ*(n)`. Our 2-adic identity is the analogue, but in our equation the count
  balances exactly instead of giving a contradiction.
* **Graham (Fibonacci Quart. 27, 1989)** classifies unitary perfect numbers `2^m s` with `s`
  squarefree. The key point is that the primes involved grow fast (`p₂ > 2p₁`, …), so the
  relevant product converges.
* **Goto (Rocky Mountain J. Math. 37, 2007)** proves `N < 2^{2^k}` for unitary perfect `N` with
  `k` prime factors. The argument is of Heath-Brown type, and it works there because the target
  `σ*(n)/n = 2` is a fixed distance from 1. **This is not the case for our even cores**: after
  removing `r(2, a) ≈ 2`, the target tends to 1.
* **"Bounded-box reductions in the Subbarao–Warren problem" (arXiv 2605.20475, 2026)** has the
  most transferable machinery:
  * **Seed congruences.** The 2-part is kept explicit, and every prime `q` that must be
    "absorbed" by the seed pins the exponent `a` to a residue class through `ord_q(2)`.
  * **Needs/debt bookkeeping.** For each prime `q`, compare `v_q` of both sides. This is our
    p-adic identities, done for all `q` at once.
  * **A dependency graph** on primes, with an edge `p → r` when `r | p^e + 1`. Kernels are source
    strongly connected components.
  * **Zsigmondy filters** on admissible exponents.

  The paper itself is conditional: its finiteness results rest on conjectures, and some of its
  counts are inconsistent. It is a source of *methods*, not of results we can cite as proved.

## 3. Odd perfect numbers: Heath-Brown and Nielsen bounds

* **Nielsen, "An upper bound for odd perfect numbers", Integers 3 (2003).** He proves
  `N < 2^{4^k}`. His Proposition 1 rewrites the equation as `∏(1 − 1/x_i) = a/b` with
  `x_i = p_i^{e_i+1}`, which bounds the exponents in terms of the primes.
* The method needs a **non-degeneracy** condition: no subproduct with limit values hits the
  target exactly. For odd perfect numbers this follows from parity. For our odd cores it is a
  separate condition, which we have verified for `k ≤ 4`.

## What this suggests for us

1. **Even cores: seed congruences.** Here the seed is the Mersenne-type number `σ(2^a) = 2^{a+1} − 1`
   on the left and `1 + 2^a` on the right. Since `gcd(2^{a+1} − 1, 2(2^a + 1)) | 3`:
   * every prime `q ≠ 3` of `2^{a+1} − 1` divides some `1 + p^e`, so `ord_q(p) | 2e` and
     `ord_q(p) ∤ e`;
   * every prime `q ≠ 3` of `2^a + 1` divides some `σ(p^e)`, so `q | p^{e+1} − 1` and
     `ord_q(p) | e + 1`.

   With Zsigmondy primitive divisors of `2^{a+1} − 1` (which are `≡ 1 (mod a + 1)`) this links
   `a` to the exponents of the odd primes. This is the most promising route to bounding `a`.
2. **Odd cores.** Our results already go beyond Hagis's analogue (`ω ≥ 4`). The next step in the
   same style is the general non-degeneracy question. We know of no published method for it.
3. **Local congruences** (`local_congruences`, Lean) are the single-prime case of the
   needs/debt bookkeeping. They should be combined with item 1.
