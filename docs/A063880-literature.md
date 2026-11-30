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

---

# Round 2 (2026-11-30): Zsigmondy methods, the bounded-box paper, and the general case

## 4. What the bounded-box paper (arXiv 2605.20475) actually solves

* **Problem.** It studies the Subbarao–Warren conjecture: the five known unitary perfect numbers
  (`σ*(n) = 2n`) are the only ones. It works with the balance
  `(2^a + 1) ∏(p^e + 1) = 2^{a+1} ∏ p^e`.
* **Unconditional result.** It eliminates everything inside a *bounded enumeration box*:
  * odd prime kernels with `p ≤ 2000`, organised as source strongly connected components of a
    dependency graph;
  * seed exponents `a ≤ 10000`.

  Only the known kernels `3²` and `5⁴` survive. It also proves some structural lemmas about the
  exceptional set `H_even`, and a thinness bound via Ford's theorem.
* **Conditional results.** Finiteness of `H_even` (Conjecture 7) and Theorems 28 and 31 depend on
  hypotheses about `Φ_{4p}(2)`: mod-16 equidistribution and ω-growth. The author says explicitly
  that the full conjecture is **not** proved.
* **Tools.**
  * Zsigmondy and Bilu–Hanrot–Voutier primitive divisors;
  * seed congruences from `ord_ℓ(2)`;
  * three filters: Zsigmondy, non-Higgs witnesses, and 2-adic overshoot;
  * Pratt trees, Aurifeuillean factorisations, and factor tables (Cunningham, FactorDB).

**Cited works that matter for us:**

| Work | Content | Use for us |
|---|---|---|
| Subbarao–Warren 1966 | no odd UPN (2-adic count) | our 2-adic identity is the analogue, but balanced |
| Wall 1975 / 1988 | 5th UPN; new UPN has ≥ 9 odd components | bounding by ratio products + case analysis (what we do) |
| Graham 1989 | UPN `2^m s`, `s` squarefree: only 3 | "chain" argument, see below |
| Bilu–Hanrot–Voutier 2001 | primitive divisors of Lucas/Lehmer `u_n` for all `n > 30` | general Zsigmondy |
| Stewart 1977/2013, Hong 2022 | the primitive part of `2^n − 1` is large: `P(2^n − 1) ≥ n^{1+c/log log n}` | size of primes forced by `N = 2^{a+1} − 1` |
| Ford 2014; Ford–Konyagin–Luca 2010 | Pratt trees, thin sets of primes | density only, no finiteness |

## 5. How Zsigmondy is used in this family of problems

* **Graham (UPN, squarefree odd part).** The proof does *not* actually use Zsigmondy.
  * Every odd prime of `2^m + 1` must divide `s`.
  * For each such `p`, every odd prime of `p + 1` must divide `s` too.
  * This forces chains with `p' ≡ −1 (mod p)`, so `p' ≥ 2p − 1`. The primes therefore grow
    geometrically, and the product converges below the target.
  * It works because every prime contributes exactly `(p+1)/p`.
* **Nielsen (odd perfect numbers, `ω ≥ 9, 10`).**
  * Write `σ(p^a) = ∏_{d | a+1, d > 1} Φ_d(p)`.
  * Each `Φ_d(p)` has a primitive prime `q ≡ 1 (mod d)`, which must divide `N`.
  * The result is a finite but huge case tree, closed by computation.
* **Yamada (odd superperfect numbers), Pomerance / Heath-Brown / Nielsen (fixed `ω`).**
  * They get *effective finiteness for each fixed number of primes*.
  * The engine is non-degeneracy: the "limit" equation, with some exponents sent to ∞, has no
    solution, so some exponent or prime is bounded. Induct on this.

In our problem the integer identity `∏ σ(p^e) = 2 ∏ (1 + p^e)` can be split into cyclotomic factors:
`∏∏_{d | e+1, d>1} Φ_d(p) = 2 ∏∏_{d | 2e, d ∤ e} Φ_d(p)`. A primitive prime `ℓ ≡ 1 (mod e+1)` of
`Φ_{e+1}(p)` must divide some `Φ_{d'}(p')` with `d' | 2e'` and `d' ∤ e'`, and the reverse holds too.
This is a needs/debt graph like the one in the bounded-box paper. Unlike Graham's setting, the
edges do **not** force primes to grow, so on its own this gives no finiteness.

## 6. Two new elementary facts (checked numerically; easy to formalise)

**(A) The power of 2 is tied to the smallest odd core prime.** For `e ≥ 2`,
`r(p,e) − 1 ≥ 1/(p+1)`. In an even core, `∏_{odd} r(p_i, e_i) = 1 + 3/N`, so every odd core prime
satisfies **`p ≥ N/3 − 1`**, i.e. `2^{a+1} ≤ 3p + 4`. Conversely `r(p,e) − 1 < 1/(p−1)` forces
the smallest odd core prime to be at most about `kN/3`. So all odd core primes have size
comparable to `N = 2^{a+1} − 1`. This is the rigidity behind the three-prime proof.

**(B) Defect identity.** `(p/(p−1)) / r(p,e) = 1 + (p+1)/(p^{e+1} − 1)`. Hence, for an even core
with odd primes `p_1, …, p_k`,

  `∏_i (1 + (p_i+1)/(p_i^{e_i+1} − 1)) = 1 + Δ / ((N+3) ∏(p_i − 1))`,
  where `Δ = N ∏ p_i − (N+3) ∏ (p_i − 1)`.

`Δ` is a **positive odd integer**, because `N ∏ p_i` is odd and `(N+3) ∏(p_i − 1)` is even. For
`108`, `Δ = 7·3 − 10·2 = 1`. So the left side exceeds 1 by at least `1/((N+3)∏ p_i) ≈ N^{−(k+1)}`.
This forces **some** `p_i^{e_i+1} ≲ k(N+3) ∏ p_j`, i.e. the smallest exponent is at most about
`k + 1`. This is the first step of a Heath-Brown-type induction, and the "limit equation" has no
solution by parity. The odd case is the same, with `Δ = ∏ p_i − 2 ∏ (p_i − 1)` odd.

## 7. Assessment: how could the general case be proved?

1. **Realistic, and new: effective finiteness for each fixed `k`, in both parities.**
   * Use (B) to bound one exponent, then repeat with that component fixed. Each partial limit
     equation again has an odd, nonzero defect.
   * Use (A) to keep `N` tied to the primes.
   * What remains: equations with all exponents bounded, where `N, p_1, …, p_k` are comparable.
     For `k = 2` the integer sandwich (our Lean proof) settles this. For larger `k` it is a
     higher-dimensional Runge problem, and is the hard step.
   * Even so, this gives "finitely many cores with `k` primes" (Dickson–Pomerance type), not the
     conjecture.
2. **The full conjecture** requires bounding `k`. This is exactly where all the classical relatives
   are stuck:
   * odd perfect numbers;
   * Subbarao–Warren (unitary perfect numbers);
   * Ligh–Wall (non-unitary perfect numbers are `2^{p+1}(2^p − 1)`).

   No known technique bounds the number of prime factors. Zsigmondy and primitive divisors give
   congruence and size constraints, but Graham's growth mechanism does not transfer, because our
   squarefree part contributes nothing and core primes carry exponents. We therefore regard the
   full statement as out of reach of current methods. The honest target is (1) plus the
   unconditional small-`k` classification (done for `k ≤ 3` in Lean).

## 8. Spoof test: is primality even used? (2026-11-30)

A *spoof* replaces the primes by arbitrary odd integers `x ≥ 3`, keeping
`r(x,e) = σ(x^e)/(1+x^e)` with `σ(x^e) = (x^{e+1}−1)/(x−1)`. Descartes' spoof
`3²·7²·11²·13²·22021` shows that local, congruence-type arguments cannot prove the odd perfect
number conjecture. We ran the same test here (`scripts/a063880_spoof.py`, exact rationals; the last
base is solved exactly, never guessed).

| search | range | spoofs found |
|---|---|---|
| odd, 3 bases | bases < 200, exponents 2–8 | **none** |
| odd, 4 bases | bases < 60, exponents 2–8 | **none** |
| odd, 3 bases, repeats allowed | bases < 120, exponents 2–12 | **none** |
| even `2^a` × up to 3 odd bases | `a ≤ 12`, bases < 400 / 80, exponents 2–8 | only `2²·3³` = **108 itself** |

**Interpretation.** Unlike odd perfect numbers, our equation shows no spoofs in these ranges. If
the *spoof conjecture* holds (no solution over odd integers except 108), then a proof need not
use primality at all. It could come from the arithmetic of the rational function `r(x,e)` alone:
valuations (the 2-adic identity is valid for spoofs, since LTE needs only `x` odd), sizes, and the
defect identity of §6. That is the kind of argument (Subbarao–Warren's 2-adic count) that has
settled an "all `k`" statement before. Small ranges are only evidence, but they make this route
worth trying.

### 8.1 Pruned exhaustive spoof search (`scripts/a063880_spoof_dfs.py`)

Method: a depth-first search with bases increasing (odd, distinct, `≥ 3`), exponents `2–8`.
With `m` bases still to choose, all `≥ y`, the product is `< (y/(y−1))^m`, which bounds `y`. The
last base is solved exactly. The runs report whether the base cap was ever reached. When it was
**not** reached, the search is **exhaustive** for that number of bases and exponent range.

| case | result | exhaustive? |
|---|---|---|
| odd, 3 bases | no spoof (48 nodes) | yes |
| odd, 4 bases | no spoof (2 736 nodes) | yes |
| odd, 5 bases | no spoof (841 992 nodes) | yes |
| even, `2^a` × 2 odd bases | no spoof, `2 ≤ a ≤ 16` | yes for those `a` |
| even, `2^a` × 3 odd bases | no spoof, `2 ≤ a ≤ 6` | yes for those `a` |

So **with exponents in 2–8, there is no odd spoof with at most 5 bases at all**: no primality
assumption and no size cap on the bases. The remaining gap is large exponents, where `r(x,e)` is
within `~x^{−e}` of `x/(x−1)`. The defect identity (§6) is the tool for these: the limit product
`∏ x/(x−1)` misses `2` by an odd integer `Δ ≥ 1` over `∏(x−1)`.

### 8.2 No all-`k` local obstruction (`scripts/a063880_local_obstruction.py`)

**Extra rule.** The equation `∏σ(x^e) = 2∏(1+x^e)` is an equality of integers. So for every prime
`ℓ`, the `ℓ`-adic valuations must agree, **and** the `ℓ`-free unit parts must agree modulo `ℓ^j`.
Each component `(x, e)` contributes a vector `(v₂ diff, unit mod 16, v₃ diff, unit mod 9, v₅ diff,
unit mod 25)`, and the components must sum (in the monoid) to the vector of the factor `2`. If
the target were unreachable, this would kill every odd member at once, for all `k`, in the
style of Subbarao–Warren.

**Result.** There are 8 133 distinct component types (`x < 3000`, `e < 40`), and the target **is
reachable**. So no argument using only these valuations and characters can rule out odd members
for all `k`. Together with §8.1 (no spoofs), the obstruction must come from the interaction of
**size** (archimedean) with exact arithmetic. This is the mechanism of the three-prime sandwich
proof, and of Dickson/Heath-Brown-type arguments.
