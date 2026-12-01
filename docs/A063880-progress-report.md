# Progress report: OEIS A063880 (`σ(n) = 2σ*(n) ⟹ n ≡ 108 mod 216`)

*Math-Eray/001, 2026-11-30. This is a progress report, not a paper. Main Lean file:
`MathProof/A063880.lean` and `MathProof/A063880Even3.lean`. Detailed notes: `docs/A063880.md`,
`docs/A063880-literature.md`, `docs/A063880-status.md`.*

## 0. Bottom line

* **The conjecture is not proved.** It is open in the literature too: OEIS lists numerical evidence
  only, and Eldar's classification `n = 108·s` is conditional.
* **What we have:**
  * a complete classification of small cores (in Lean);
  * the first unconditional result in the "degenerate" even direction (in Lean);
  * rigorous computer-assisted lower bounds on the number of primes;
  * a general radical bound;
  * a precise map of where every known method stops.

## 0.1 Relation to the OEIS comments (Eldar, 2024)

OEIS calls a term *primitive* if no proper divisor of it is in the sequence. Eldar notes that
primitive terms are powerful, that every term is (primitive term) × (squarefree, coprime), that
`108` is the only primitive term below `10^18`, and that *if there are no other primitive terms*,
then `a(n) = 108·A276378(n)` (A276378: `k` with `6k` squarefree).

In our language, a primitive term is exactly a member that equals its own **core**.
**The following are equivalent:**
1. `108` is the only primitive term;
2. Eldar's formula `a(n) = 108·A276378(n)`;
3. the mod-216 conjecture.

(3)⇒(1): if `108 | c` for a powerful member `c = 108·m` with `m > 1` coprime to 6, then
`r(c) = 2·r(m) > 2`, a contradiction. So our results are statements about primitive terms:
* a primitive term `≠ 108` has **≥ 4 distinct primes** (Lean);
* if odd, **≥ 6** (exact computation);
* every primitive term satisfies `c² < (4k·rad c)^{4^k}` (Lean).

## 1. Setting

Write `r(p,e) = σ(p^e)/(1 + p^e)`. Then `n` is a member iff `∏_{p^e ∥ n} r(p,e) = 2`. Since
`r(p,1) = 1`, every member is **core × squarefree**, where the core collects the primes with
exponent `≥ 2`. Proved in Lean:

* the conjecture `⇔ 108 | n ⇔ 4 | n and 27 | n`;
* once `4 | n` and `9 | n`, `v₂ = 2` and `v₃ ≤ 3` are automatic.

The problem splits into three blocks:

| block | statement | nature |
|---|---|---|
| 1 | no odd member | like odd perfect numbers |
| 2 | an even member has `3` in its core | **degenerate**: `r(2,a) → 2 =` target as `a → ∞` |
| 3 | `v₃ ≠ 2`, i.e. no odd-prime product equals `100/91` | fixed target, like block 1 |

## 2. Results

### 2.1 Lean (no `sorry`, no `native_decide`, only `propext`, `Classical.choice`, `Quot.sound`)

| theorem | content |
|---|---|
| `eq_108_of_card_primeFactors_le_three` | **every core with ≤ 3 primes is `108`** |
| `not_core_even_three_prime` | no core `2^a q^b s^c`, for every `a` (degenerate direction) |
| `card_primeFactors_ne_three_of_odd` | no odd core with 3 primes |
| `two_adic_identity`, `three_adic_identity` | exact valuation balances (exponent shapes) |
| `local_congruences`, `seed_left/right` | congruence constraints from each prime and from `2^{a+1} − 1` |
| `exponentPinning_of_lower_bounds` | reduction of the conjecture to `4 \| n`, `27 \| n` |
| `two_le_card_squared_of_three_sq` | the `100/91` branch needs ≥ 2 extra squared primes |
| `even3_key_identity`, `even3_sandwich`, `e3_*` | the sandwich machinery (pure algebra + inequalities) |

**The idea behind the three-prime theorem.** With `N = 2^{a+1} − 1` and `δ = 3(P−1) − N`, the
equation forces

  `−T · D · (y − R) = (N+3)(P+1)N(y − R) + δD(R² − 1)`.

So a positive integer is a sum of two small positive numbers. The 2-adic shapes of the exponents
make that sum `< 1` in every case except `e = 5`, `P ≤ 17`. Those cases are settled by one
quadratic inequality each.

### 2.2 Exact computer-assisted results (exact rationals; all exponents; no cap on primes)

| result | method |
|---|---|
| **an odd member's core has ≥ 6 primes** | search with large-exponent classes + interval refinement; `k = 5`: 2 257 793 nodes, 0 degenerate nodes |
| **the `100/91` branch needs ≥ 5 primes** | same, `k = 4`: 1 342 391 nodes |

The program was validated by recovering known components with large exponents, for example
`3²³·7²·19⁵` and `3⁴·5²·11¹⁷`, and by recovering `108` from the target `10/7`.

### 2.3 Paper proofs

* **Radical bound — now in Lean** (`MathProof/A063880Bounds.lean`, `radical_bound`):
  every member satisfies **`n² < (4k·rad n)^{4^k}`**. The Lean proof uses our own variant of
  Nielsen's Lemma 1 (`prod_lemma`: `a∏x_i < (r(a+1))^{2^r}`). The smallest `x` satisfies
  `x₁ ≤ r(a+1)` by Bernoulli; then induct. This variant needs no distinctness, hence no Catalan.
  The paper version was `core < (2·rad(core))^{2^{2k−1}}`. Write
  `r(p,e) = (1−1/p)^{−1}(1−1/p^{e+1})(1−1/(p^e+1))`, which gives `∏_{x∈X}(1−1/x) = 2P'/P` over
  `2k` distinct integers. Then apply Nielsen's Lemma 1.
* **Defect identity — in Lean** (`defect_identity`, `ratio_mul_one_sub`).
  `∏(1 + (p+1)/(p^{e+1}−1)) = L/T`, where `Δ = N∏p − (N+3)∏(p−1)` is a
  positive odd integer (`= 1` for `108`).
* **Even case.**
  * `2^{a+1} ≤ 3p_min + 4`, so all odd core primes are about `N/3` or larger.
  * `δ ≥ 1` for primes with exponent `≥ 3`.
  * `Δ_S ≥ 1` for all mixed exact/limit configurations (positivity).
  * **Defect–exponent lemma:** `min_i (q_i^{e_i+1} − 1)/(q_i + 1) ≤ k(N+3)∏(q_j − 1)`, so some
    odd prime has a small exponent.
* **Generalized sandwich lemma** for `r(P^e) r(R^f) = 1 + c/M`.
* **Non-degeneracy facts for Heath-Brown's iteration (new).**
  * A degenerate stage requires the 2-adic equality
    `Σ_{V, e odd}(v₂(e+1) − 1) = 1 + #{V, e even} + Σ_S v₂(p−1)`.
  * The simplest degeneracy, `r(q,f) = 1 + (p+1)/(p^{e+1}−1)`, is impossible: reducing mod `q`
    gives `q | p+1`, but `q` must be about `p^e` or larger.

### 2.4 Structural / negative findings

* **No spoofs.** With primes replaced by arbitrary odd integers there is no solution: exhaustive
  for `≤ 5` odd bases with exponents 2–8, and none found in the even cases tested. This is unlike
  odd perfect numbers (Descartes' spoof).
* **No all-`k` local obstruction.** Valuations plus unit characters mod 16, 9, 25 can reach the
  target. So a Subbarao–Warren-style proof is impossible here; the obstruction is
  archimedean combined with arithmetic.

## 3. What is missing

1. **A bound in terms of `k` alone (odd case and block 3).**
   * Heath-Brown's iteration needs, at every stage, `∏_S(1−1/p) ≠` (remaining target)⁻¹.
   * For odd perfect numbers parity gives this. For us `1 + p^e` is even, so parity works only
     at the first stage.
   * We showed that degeneracy needs a special 2-adic coincidence, and that the simplest case is
     impossible.
   * **Open:** the general partial degeneracy `∏_R r = ∏_{S⊂R} p/(p−1)`.
2. **Bounding `a` (block 2).** For fixed `k` everything is polynomial in `N`. With 2 odd primes the
   limiting object is a **curve** (Runge applies, and our proof works). With ≥ 3 it is a
   **surface**, where integer points can be infinite in general. The one extra structure,
   `N + 1 = 2^{a+1}`, suggests Baker-type linear forms in logarithms. Not attempted in detail.
3. **All `k` at once.** This is the barrier shared with odd perfect numbers, Subbarao–Warren and
   Ligh–Wall. No known technique bounds the number of prime factors.
4. **Engineering.** Lean certificates for §2.2. Lean versions of the radical bound and the defect
   identity, which are straightforward.

## 4. Suggested next steps (in order of certainty)

1. ~~Lean: the radical bound and the defect identity.~~ **Done** (`A063880Bounds.lean`).
2. Lean certificates for "odd core ≥ 6 primes" and "`100/91` needs ≥ 5 primes".
   **Assessment (2026-11-30): not feasible as stated.** The `k = 5` search has 2.26M nodes. Without
   `native_decide`, the Lean kernel would have to check millions of rational inequalities. This
   needs a mathematical reduction of the search tree first. The `k ≤ 3` parts are already in Lean.
3. Research: classify partial degeneracies `∏_R r = ∏_S p/(p−1)` (would give `core < C^{4^{2k}}`).
   **Progress.**
   * `|S| = 1` is proved impossible (`q | p+1` versus size).
   * For `|Q| = 1` the equation becomes `Z(1 + q^f) = B·q·σ(q^{f−2})` with
     `B = ∏_S(p^{e+1}−1)`, `Z = ∏_S p(p^e+1) − B`, so `q | Z`.
   * Exact search (`scripts/a063880_degeneracy.py`, Miller–Rabin, no cap on `q`): `|S| = 1` with
     `e ≤ 12`; `|S| = 2` with `p < 200`, `e ≤ 8`; `|S| = 3` with the 15 smallest odd primes and
     `e ≤ 5`. It found **no degeneracy with `|Q| = 1`**. This is evidence, not a proof.
4. Research: Baker's method for even cores with 3 odd primes.
   **Correction:** Baker's linear forms in logarithms handle *fixed bases, unknown exponents*.
   Here the odd primes are unknown as well, so the method does not apply directly. A workable
   version would first need the primes bounded in terms of `a`, which is what we are missing.
   The realistic route for block 2 is a surface analogue of the sandwich argument, using the
   defect–exponent lemma to make one exponent small. This remains open.

## 5. Where exactly we are stuck, and routes around it (2026-11-30, no new enumeration)

### 5.1 The two sticking points
* **S1. Partial degeneracies (odd case, block 3, and any fixed-`k` bound).**
  A degeneracy is a configuration with `∏_{q∈Q} r(q,f_q) = ∏_{p∈S}(1 + (p+1)/(p^{e+1}−1))`.
  In Pollack's "compactification" view of Dickson-type theorems, these are exactly the
  *solutions at infinity*:
  * a prime tending to `∞` contributes a factor `1`;
  * an exponent tending to `∞` contributes `p/(p−1)`.

  So the obstruction is intrinsic, not an artefact of Heath-Brown's bookkeeping. Fixed-`k`
  finiteness stands or falls with the absence of such configurations.
* **S2. The even direction (`a → ∞`).** Here a solution at infinity *does* exist: `r(2,∞) = 2`
  equals the target. For 2 odd primes the scaled limit is a curve, and the sandwich argument
  works. For 3 or more it is a surface.

### 5.2 Routes around them
| route | idea | status |
|---|---|---|
| **R1. Cyclotomic matching / Goormaghtigh link** | `108` works via the single coincidence `σ(2²) = 7 = (1+3³)/4`. A primitive term is a perfect matching of cyclotomic prime factors between `∏σ(p^e)` and `2∏(1+p^e)`. New primitive terms need new closed cycles of such coincidences, which are equations of Goormaghtigh / Nagell–Ljunggren type (conjecturally finite, only sporadic solutions known). | reformulation; could make "no new primitive term" **conditional on** Goormaghtigh-type conjectures |
| **R2. Sparsity instead of non-existence** | A Hornfeck–Wirsing-type bound: the number of primitive terms `≤ X` is `≤ X^{o(1)}`. Wirsing's method works for `σ(n)/n = α`; `σ/σ*` should be similar. | plausible **unconditional** theorem; not started |
| **R3. abc-conditional finiteness** | Radical bounds (we have `n² < (4k·rad n)^{4^k}` in Lean) combined with abc give finiteness results for multiperfect-type problems in the literature. | conditional; not started |
| **R4. Exclude S1 for structured cases** | `|S| = 1` is done. `|Q| = 1` reduces to `q \| Z` plus `z(1+q^f) = B·σ(q^{f−2})`, two independent divisibility conditions. | partial |

### 5.3 Could the conjecture be false?
* **Data.** Eldar: no primitive term other than `108` below `10^18`.
* **Heuristic.** A powerful `c` has ratio exactly 2 with "probability" about `c^{−1+o(1)}`.
  Powerful numbers have counting function about `X^{1/2}`, so the expected number of primitive
  terms is finite, and beyond `10^18` it is about `10^{−9}`.
* **The usual loophole is a structural family**, like Euclid's family for even perfect numbers.
  We have **proved** that there is none with at most 3 primes (Lean). Spoofs, the next most
  likely source, do not exist in the tested ranges.
* **Verdict.** All evidence points to the conjecture being true, but a counterexample with many
  primes cannot be excluded by any current method.

## 6. Route R2 (sparsity): what transfers and what does not

**Why Wirsing's method does not transfer directly.** For `σ(n)/n = a/b` in lowest terms, the
denominator `b` divides `n`. Each partial quotient therefore *reveals a prime of the remaining
part*, and Wirsing peels `n` one prime power at a time, with few choices per step. For our ratio
`σ/σ*`, the reduced denominator divides `σ*(t) = ∏(1+q^f)`, whose primes are **not** primes of
`t`. So nothing is revealed, and the peeling breaks down.

**Lemma (components are almost injective).** For odd `q`, the values `r(q,e)` with `e ≥ 2` lie in
`[r(q,2), q/(q−1))`, and `r` is strictly increasing in `e`. These intervals are pairwise
disjoint for distinct odd `q`, because `1/(q'−1) < q/(q²+1)` for `q' ≥ q+2`. The interval of `2`,
`[7/5, 2)`, meets only that of `q = 3`. Hence every rational value is `r(p,e)` for **at most two**
prime powers. (Checked for all odd primes `< 2000` and `e < 30`.)

**Theorem (weak sparsity, paper proof).** The number of primitive terms `≤ X` is
`≪ X^{1/2}/(log log X)²`. Primitive terms therefore have relative density 0 among powerful numbers.

*Proof sketch.*
1. Let `c` be primitive with `ω(c) = k`, and let `P` be its largest prime-power component.
   Then `P ≥ c^{1/k}`, and `r(P) = 2/f(c/P)` is determined by `m = c/P`. By the lemma there are
   at most 2 choices of `P`.
2. Here `m` is powerful and `m ≤ X^{1−1/k}`, so there are `≪ X^{(1−1/k)/2}` choices of `m`.
3. Powerful `c ≤ X` satisfy `k ≤ K = (1+o(1)) log X/(2 log log X)`.
4. Summing, `Σ_{k≤K} X^{−1/(2k)} ≪ 1/(log log X)²`. The exponent `log X/(2k)` changes by 1 only
   when `k` changes by about `K/log log X`, and at `k = K` the term is `1/log X`. ∎

**Assessment.** This is genuine but weak. The strong form `X^{o(1)}` would need a substitute for
Wirsing's "denominator reveals a prime". The natural candidate is the cyclotomic matching (R1):
a large primitive prime `ℓ` of `σ(p^e)` forces its partner `q` into `≤ φ(d)` residue classes mod
`ℓ`. This needs `ℓ` large, i.e. lower bounds for the *largest* prime factor of `Φ_n(p)`. The
known bounds (Stewart) are far too weak for this.

## 7. Attack on 2b (bounding `a`): the geometry, computed

**Setting.** Fix the number `k` of odd primes and their exponents. The even-core equation
`N ∏(q_j^{e_j+1} − 1) = (N+3) ∏ (q_j − 1)(q_j^{e_j} + 1)` defines an affine variety
`X_k ⊂ A^{k+1}` (coordinates `N, q_1, …, q_k`) of dimension `k`.

**Boundary at infinity (symbolic computation, any `k`).**
* The top-degree parts cancel identically. This is the algebraic form of the degeneracy.
* The next homogeneous part factors as
  **`∏ q_j^{e_j} · (N·e_{k−1}(q) − 3·e_k(q))`**, where `e_i` is the elementary symmetric
  polynomial.
* So the boundary consists of the `k` hyperplanes `{q_j = 0}` and the **Egyptian-fraction cone**
  `C_k : 3/N = Σ 1/q_j`. Every genuine solution approaches `C_k` (consistent with Fact A, all
  `q_j ≍ N`).
* Checked symbolically for `(k, exponents) = (2,(2,3))`, `(3,(2,3,5))`, `(3,(4,2,2))`.

**Arithmetic structure.** Solutions are integral, and `N + 1 = 2^{a+1}` is an `S`-unit for
`S = {∞, 2}`. So the points are also integral with respect to the affine divisor `{N = −1}`, and
2-adically they are close to it. This gives **`k + 2` boundary components on a `k`-dimensional
variety**.

**What known theorems give.**

| tool | requirement | our count | verdict |
|---|---|---|---|
| Levin–Autissier / Levin (subspace theorem) | about `2·dim = 2k` components in general position | `k + 2` | holds exactly at **`k = 2`**, which matches our Lean proof; fails for `k ≥ 3` |
| Vojta's conjecture | `dim + 2 = k + 2` in general position | `k + 2` | numerically on the threshold, **but the boundary is not in general position**: `C_k ⊃ {q_i = q_j = 0}` |
| Runge (effective) | at each place of `S`, the points are close to few components | at `∞` only `C_k`; at `2` only `{N=−1}` | **favourable**, but the components meet, so Levin's higher-dimensional Runge does not apply as stated; Le Fourn's *tubular* Runge is designed for exactly this situation |

**The `k = 2` proof as a Runge argument.** Our integer `T = δR − K₀` equals
`−(N(P+R) − 3PR) − 3(P+R) + N + 3`. It is the cone form `C_2` plus a lower-order correction.
That is, the sandwich proof finds a function that is integral at every solution and *bounded*
near `C_2`. **The task for `k ≥ 3` is to find the analogous function for `C_k`.** Degree counting
shows that `C_k` itself equals a degree-`(k−1)` expression on `X_k`, so for `k ≥ 3` one must
divide out further. This is the precise open step for 2b.

## 8. Route 2a: solutions at infinity (computed on the user's machine, 2026-11-30)

**Reformulation.** Every degeneracy that Heath-Brown's iteration can meet is a *solution at
infinity* of the membership equation:

  `∏_{F} r(p,e) · ∏_{S} p/(p−1) = 2`, with `S ≠ ∅`

(primes in `S` carry "exponent `∞`"). If none exist with at most `k` components, the iteration
gives an effective bound for cores with `k` primes. The even case needs the same with target
`(N+3)/N`: if the odd primes split into scales, the small-scale cluster faces exactly this
problem. So **2a is also the core of 2b**.

**Exact search** (`scripts/a063880_infinity.py`; large-exponent classes with interval
refinement; full leaves with upper end exactly equal to the target are recorded):

| target | components | nodes | solutions at infinity |
|---|---|---|---|
| `2` (odd case) | ≤ 5 | 2 955 257 (37 s) | **none** |
| `100/91` (block 3) | ≤ 4 | 1 797 667 (20 s) | **none** |

**Validation.** Targets built from known configurations, such as `r(3,3)·5/4` and
`5/4·r(7,3)·13/12`, are recovered. The program also found an unrequested coincidence,
`r(3,2)·7/6 = r(3,5)·61/60 = 91/60`. So solutions at infinity **do exist for other targets**,
and 2a is a genuine arithmetic statement about the targets `2`, `100/91` and `(N+3)/N`, not a
formal triviality.

**Consequence.** No new range for the conjecture: `k ≤ 5` was already settled. But the open
problem is now sharp. 2a for all `k` is the statement that the specific target `2` (resp.
`100/91`, `(N+3)/N`) is not a "limit value" of the multiplicative system `{r(p,e)} ∪ {p/(p−1)}`.
That is again a statement about all `k`, i.e. the same barrier in a cleaner form.

### 8.1 Structure of solutions at infinity (paper proofs)

Integer form (target `2`, odd primes, `S ≠ ∅`):
`∏_F σ(p^e) · ∏_S q = 2 ∏_F (1 + p^e) · ∏_S (q − 1)`.

**Lemma A (any `F`).** The largest prime `q_max` of `S` divides some `1 + p^e` with `p ∈ F`.
In particular `F ≠ ∅`: the case `F = ∅` is also excluded by parity.

**Lemma B (`|F| = 1`, component `p^e`).**
1. `e ≡ 3 (mod 4)`. More precisely `v₂(e+1) = 2 + Σ_S v₂(q−1) ≥ 3`. Even `e` is impossible by
   parity.
2. Every odd prime factor of `p^e + 1` that does not divide `p + 1` lies in `S`. Reason: the
   reduced numerator of `∏_S q/(q−1)` divides `∏_S q`, and
   `gcd(p^e+1, p^{e+1}−1) | p+1`, since `p^{e+1} − 1 = p(p^e+1) − (p+1)`.
3. Every prime `ℓ` of `σ(p^e)(p−1)/G` (with `G` the gcd above) divides `q − 1` for some `q ∈ S`.
   So `q ≡ 1 (mod ℓ)` and `q ≥ 2ℓ + 1`.
4. Every `q ∈ S` not dividing `p^e + 1` divides `q' − 1` for some larger `q' ∈ S`.

Items 3–4 are exactly **Graham's chain structure** from the unitary-perfect problem: primes are
forced to grow along chains. It appears here for the first time, but only on the
solutions-at-infinity side.

**Why this is not yet a contradiction.** Chains give growth, not a contradiction by themselves.
The coincidence `r(3,2)·7/6 = r(3,5)·61/60` (found in §8) shows that constraints of this shape
*can* be satisfied for other targets. Excluding target `2` must therefore use its specific
arithmetic, presumably the 2-adic condition `v₂(e+1) ≥ 3` together with Lemma B.2 (all primes of
`p^e + 1`, `e ≡ 3 mod 4`, are in `S`). Open.

### 8.2 A 2-adic weight bound, and `|F| = 1` (2026-11-30, checks run on the user's machine)

**Lemma C (any `F`).** For a solution at infinity with target `2`, define the 2-adic weight
`W(F) = Σ_{F, e odd}(v₂(e+1) − 1) − #{F, e even}`. Then

  `W(F) = 1 + Σ_{q∈S} v₂(q−1) ≥ 1 + |S|`.

*Proof:* compare 2-adic valuations of both sides. For odd `e`,
`v₂σ(p^e) − v₂(1+p^e) = v₂(e+1) − 1`; for even `e` it is `−1`. ∎

A genuine solution has total weight exactly `1` (the 2-adic identity). So a solution at infinity
needs its exact part `F` to carry **more** 2-adic weight than an entire genuine solution, by at
least `|S|`.

**Corollary (`|F| = 1`, component `p^e`).** `e` is odd and `|S| ≤ v₂(e+1) − 2`. Moreover:
* `|S| = 1` is impossible: `q/(q−1) > 2(1−1/p)` forces `(p−2)(q−2) < 2`.
* `|S| = 2` is impossible. The size window `2(1−1/p) < L_S < 2` leaves exactly 9 candidates
  `(p; S)`: `(3;5,7)`, `(3;5,11)`, `(3;5,13)`, `(5;3,7)`, `(5;3,11)`, `(5;3,13)`, `(7;3,5)`,
  `(11;3,5)`, `(13;3,5)`. The list was recomputed independently. For each, the linear equation
  `2(p−1)(x+1) = L(px − 1)` has a solution `x` that is not an odd power of `p`.
* Hence **`|F| = 1` forces `|S| ≥ 3` and `32 | e+1`, i.e. `e ≥ 31`.**

For each fixed `m = |S|`, the same method is finite. `L_S` cannot equal `2` (parity), so it lies
at distance `≥ c_m > 0` below `2`; this bounds `p < 2/c_m`, and `e` is then unique. But `m` is
only bounded by `v₂(e+1) − 2`, so this does not yet close `|F| = 1` for all `e`.

### 8.3 Combining Lemma C with the exact search

The search of §8 (run on the user's machine) is complete for **all** solutions at infinity with
`|F| + |S| ≤ 5`, and found none. With Lemma C:

* **`|F| = 1` ⇒ `|S| ≥ 5` ⇒ `v₂(e+1) ≥ 7`, i.e. `128 | e+1` and `e ≥ 127`.**
* In general: `|F| + |S| ≥ 6` and `W(F) ≥ |S| + 1`. The smaller `F` is, the more 2-adic weight it
  must carry. For example, `|F| = 2` needs `|S| ≥ 4`, so
  `v₂(e₁+1) + v₂(e₂+1) ≥ 7` when both exponents are odd.

**Attempted general step (open).** For `|F| = 1` the window is extremely narrow:
`L_S − 2(1−1/p) = 2(p²−1)/(p(p^{e+1}−1)) < 2/p^e`. Remove the largest prime `Q ∈ S`. By parity
the remaining product misses `2(1−1/p)` by a nonzero amount `J/(p·D')`, with
`D' = ∏_{S∖Q}(q−1)` and `J ≥ 1` an integer. This gives `J·Q ≈ 2(p−1)·D'` up to a correction of
size about `t/h` (notation of §8.1). Turning this into a contradiction needs control of the
divisibility relations between `Q` (a prime of `(p^e+1)/(p+1)`) and `D'`. Not yet achieved.

### 8.4 `|F| = 1` is a Lehmer-type totient equation (paper proof; identities checked on the user's machine)

Let `u = (p^e+1)/(p+1)` and `w = (p^{e+1}−1)/(p²−1)`, so `σ(p^e) = (p+1)w`. Here `e` is odd. The
`|F| = 1` equation becomes `w·∏_S q = 2u·∏_S (q−1)`.

1. Modulo `p`: `u ≡ w ≡ 1`, so `p | Δ_S := ∏q − 2∏(q−1)`.
2. `w − u = pR` with `R = (p^{e−1}−1)/(p²−1)`, which gives `|Δ_S|/p = 2R∏(q−1)/w`.
3. `gcd(w, R) = 1`, since they are repunits of consecutive lengths in base `p²`. Hence
   **`w | 2∏(q−1)`**.
4. Put `k = 2∏(q−1)/w`. Then **`∏_S q = u·k`**.

**Theorem.** Solutions at infinity with `|F| = 1` correspond exactly to triples `(p, e, k)` with:
* `u` squarefree;
* `k` odd, squarefree and coprime to `pu`;
* **`2 φ(u) φ(k) = w·k`**, equivalently `φ(k)/k = w/(2φ(u))`.

Here `S` is the set of primes of `uk`.

**Consequences.**
* (Primitive prime.) Let `ℓ*` be a primitive prime of `Φ_{e+1}(p)`, so `ℓ* ≡ 1 (mod e+1)`. If
  `ℓ* ∈ S`, it alone exceeds the 2-adic budget `Σ_S v₂(q−1) = v₂(e+1) − 2` of Lemma C. So
  `ℓ* ∉ S`, and `ℓ*` divides `q − 1` for some `q ∈ S`.
* (Graham chain.) The largest prime of `k` divides `φ(u)`, i.e. it divides `ℓ − 1` for some
  prime `ℓ | u`.
* (Size.) `φ(k)/k = (r(p,e)/2)·∏_{ℓ|u} ℓ/(ℓ−1)` is just above `1/2`. Equality `φ(k)/k = 1/2`
  is impossible for odd `k`. Values just above `1/2` arise from Fermat-like structures, e.g.
  `φ(F₀F₁F₂F₃F₄)/(F₀⋯F₄) = 2^{31}/(2^{32}−1)`.

This places the `|F| = 1` case of 2a in the territory of equations `φ(n)/n = a/b`, i.e. Lehmer's
totient problem and its relatives. That literature (Lehmer, Cohen–Hagis, Pomerance) has
finiteness and structure results for fixed `ω(n)`, but no result for all `ω`. Still open, but now
in a standard form.

### 8.5 The `|F| = 1` case in the language of totient equations; literature

With `n = ∏_S q = u·k`, the theorem of §8.4 reads simply

  **`φ(n)/n = σ(p^e) / (2(1 + p^e)) = r(p,e)/2`**, with `n` odd, squarefree and coprime to `p`.

So the degenerate configurations of our `σ/σ*` problem are exactly **solutions of a
`φ(n)/n`-equation**. The original problem is `∏ r = 2`; the degenerate one is `φ(n)/n = r(p,e)/2`.

**Extra structure.**
* The reduced denominator of `φ(n)/n` is `n/gcd(n, φ(n))`, which here must equal `u/h'`. Hence
  every prime of `k` divides `φ(n)`: each `r | k` divides `q − 1` for some `q ∈ S`. This is
  Graham's chain again, rooted at the primes of `u = (p^e+1)/(p+1)`.
* `ω(n) ≤ v₂(e+1) − 2` (Lemma C), so for each `(p, e)` there are only finitely many `n`.

**State of the art for this type of equation.**
* *Lehmer's totient problem* (`φ(n) | n−1`): open since 1932. Cohen–Hagis showed `ω(n) ≥ 14`
  and `n > 10^20`. Pomerance showed `n ≤ r^{2^r}` when `ω(n) ≤ r`, and that the counting
  function is `O(x^{1/2} log^{3/4} x)`.
* *`φ(n) = (2/3)(n+1)`* (Steinerberger's conjecture, arXiv 2504.19915, 2025). The solutions are
  squarefree, `p ∤ r−1` for prime factors `p, r`, and the classification is complete up to 4
  prime factors. There are no solutions with 5 or 6 prime factors (computer-assisted), and only
  finitely many for each fixed `ω`. **The general conjecture remains open.**

**Conclusion for 2a.** The `|F| = 1` case is a member of the same family, a `φ(n)/n = target`
equation with Graham-chain structure. In that family, *every* known result is "classified up to
`ω ≤ c`, finite for each fixed `ω`, open in general". Our status fits exactly that pattern:
`|S| ≥ 5` by computation, finiteness for each `(p, e)` by Lemma C. A proof of 2a for all `k`
would, in method, also be a breakthrough on problems like Steinerberger's.

## 9. Literature check (Nov 2026) and a new tool: the valuation-budget / closure lemma

### 9.1 What is new on Lehmer and Steinerberger (searched 2026-11-30)
* **Steinerberger / Erdős #411.** Still open. Hercher (arXiv 2504.19915): any further solution of
  `φ(n) = (2/3)(n+1)` has at least 7 prime factors and is `≥ 10^14`. An AI-generated working
  report (July 2026) lists Erdős #411 as open. No primary paper since 2025.
  Note: the known solutions follow the Sylvester-type recurrence `q_{k+1} = ∏ q_i + 2`
  (`5, 7, 37, 1297`). Hercher's abstract writes 1195 for 1295, a typo.
* **Lehmer's totient problem.** Still open. Unrefereed Zenodo deposits (Oct 2026) claim
  `ω(n) ≥ 16`, and `≥ 20001` prime factors when the quotient is `≥ 3`. A public issue tracker
  (Nov 2026) records that a "March 2026 claimed proof" fails: an intermediate lemma is falsified
  by the support `{7, 89, 683, 7213}`.
* **No breakthrough** in either problem. The pattern is unchanged: classified up to small `ω`,
  finite for each `ω`, open in general.

**Inspirations.**
1. Hercher's key structural fact is that for prime factors `p, r` of a solution, `p ∤ r − 1`, an
   *anti-chain*. Our degenerate configurations are the opposite: they are *forced* to have chains.
2. "Last prime determined by the prefix" is the shared engine of all these searches, ours
   included.
3. The Sylvester recurrence shows why Steinerberger's equation *has* a chain of solutions. Our
   equation has no such family for `≤ 3` primes (Lean).

### 9.2 New tool: exact `ℓ`-adic budgets (closure lemma)

**Lemma (valuation budget).** For a solution at infinity with target 2,
`∏_F σ(p^e) · ∏_S q = 2 ∏_F (1+p^e) · ∏_S (q−1)`, and **every** prime `t` satisfies

  `Σ_{q∈S} v_t(q−1) = v_t(∏_F σ(p^e)) + [t ∈ S] − v_t(2 ∏_F (1+p^e))`.

(Compare `t`-adic valuations of the two sides.) The case `t = 2` is Lemma C. The new content is
that it holds for **all** `t`:
* **Closure.** If `t ∉ S ∪ P(∏_F σ)`, then `t ∤ q − 1` for every `q ∈ S`. So every `q − 1` is
  supported on `{2} ∪ S ∪ P(∏_F σ)`.
* **Exact multiplicities.** A prime of `S` that does not divide `∏_F σ` appears in `∏_S (q−1)`
  at most once.

**`|F| = 1`: the Pratt-forest picture.** Combine with §8.4, where `∏(q−1) = w·k/2` and `∏ q = u·k`:
* Primes of `u = (p^e+1)/(p+1)` are **sinks**: for primitive `ℓ | u`, `Σ v_ℓ(q−1) = 0`.
* Primes `r` of `k` have budget `1 + v_r(w)` (usually exactly 1). Each points to a larger prime
  `q ∈ S` with `r | q − 1`.
* So `S` is a **forest whose roots are the primes of `u`**. Every other prime of `S` lies on a
  chain `r → q → … → ℓ | u`. The multiset of all prime factors of all `q − 1` is exactly that of
  `w·k/2`.
* The smallest prime of `S` satisfies `q_min − 1 = 2^v ·` (primes of `w` below `q_min`), with
  `v ≤ v₂(e+1) − 2`.

This is the structure that Graham exploited for unitary perfect numbers, and that the
bounded-box paper encodes as Pratt trees. Its use here is to turn 2a into a **combinatorial**
question: can such a forest, with exact budgets, reach the size `∏ q/(q−1) = 2(1−1/p)(1+η)`?
Open, but now with a concrete finite-structure handle.

### 9.3 Attempt: forest + budgets ⇒ contradiction? (partial)

**Exact form.** From §8.4, `k/φ(k) = 2φ(u)/w` *exactly*. The reduced numerator of `k/φ(k)` divides
`k`. Hence the odd part of `2φ(u)/gcd(2φ(u), w)` divides `k`.

**Proposition (relative Pratt closure).** For each prime `ℓ | u`, every odd prime `t | ℓ − 1` with
`t ∤ w` lies in `S`, and recursively for those `t`. So the *Pratt closure of `P(u)` relative to
`P(w)`* is contained in `S`. By Lemma C it therefore has at most `v₂(e+1) − 2` elements. Here
`u = (p^e+1)/(p+1)` is at least `3^{126}`, by §8.3 (`e ≥ 127`).

This is a strong smallness condition: a huge cyclotomic value whose primes have tiny Pratt trees.
Heuristically it never happens, since Pratt trees of large primes have about `log` many nodes.

**Why it is not yet a proof.**
1. Fermat-type primes have one-level Pratt trees, and there is no unconditional lower bound on
   Pratt-tree size valid for *all* primes. Ford–Konyagin–Luca bound heights only for almost all
   primes.
2. Size arguments alone cannot work. Take `p = 257` and `k ⊇ {3, 5, 17}`: then
   `k`-part `= 255/128` and the target `2(1−1/257) = 512/257`, so the `u`-part must supply
   `65536/65535`. This is almost exactly the contribution `65537/65536` of the Fermat prime
   `65537`. The obstruction is only that `u = Φ_{254}(257)` is astronomically larger than `65537`.
   The constraint `∏_{ℓ|u} ℓ = u` is what kills it, not the size of the product.

**Open step.** Combine `∏_{ℓ|u} ℓ = u ≈ p^{e−1}` (very few, very large roots) with "the roots'
`ℓ − 1` factor over `S ∪ P(w)` with exact budgets". The natural tool would be a lower bound for
the number of distinct prime factors of `ℓ − 1` over primitive primes `ℓ` of `Φ_{2d}(p)`. No such
bound exists in the literature in the needed generality.

## 10. Cyclotomic pairing view (user's reformulation) and a pruning experiment (2026-11-30)

**Reformulation (checked).**
* `σ(p^e) = ∏_{d | e+1, d>1} Φ_d(p)` and `1 + p^e = ∏_{d | 2e, d ∤ e} Φ_d(p)`. For odd `e`, the
  factor `Φ_2(p)` cancels.
* `108` is the pair of coincidences `Φ_3(2) = 7 = Φ_6(3)` and `Φ_4(3) = 10 = 2·Φ_4(2)`. The
  equation reads `7·10 = 2·5·7`.
* A member is a **perfect matching** of primitive primes `ℓ` between numerator and denominator,
  with order constraints when `ℓ ∤ d`:
  * denominator side: `ord_ℓ(q)` is even with 2-adic valuation `v₂(e_q)+1`, so
    `ℓ ≡ 1 (mod 2^{v₂(e_q)+1})`;
  * numerator side with even `e_p`: `ord_ℓ(p)` is odd.
* For the even direction: `2^{a+1}−1 | 3∏(1+q^b)` and `2^a+1 | 3∏σ(q^b)`, with Zsigmondy primes
  constraining `ord_ℓ(q)`. This is a systematic version of the Lean "seed congruences".

**Where the matching can prune.** At the leaves of the interval DFS the last prime is solved
exactly, so the matching is used in full there automatically. The bottleneck is the
second-to-last level, a long loop over `q₁`. There the reduced remaining target `X/Y` satisfies
`Y | (1+q₁^{f₁})(1+q₂^{f₂})`. So the prime absorbing each `ℓ | Y` lies in the classes
`{x : x^f ≡ −1 (mod ℓ)}`; loop it over those classes and solve the other prime exactly.

**Experiment** (user's machine; odd primes, exponents 2–8, target 2; both methods recover
constructed test solutions):

| method | `k = 4` work | `k = 5` work / time |
|---|---|---|
| interval DFS (baseline) | 2 310 | 299 152 / 1.5 s |
| pairing, largest `ℓ \| Y` | 1 900 | 272 295 / 3.2 s |
| pairing, all `ℓ \| Y` (CRT over splits) | 2 232 | > 321 402, timeout at 110 s |

**Conclusion.** Divisibility pruning gives only about 10% at the bottleneck. The denominators `Y`
there come from `1+q^e` with small `q` and have only small primes, so the residue classes are
coarse. Size pruning remains the effective engine. The pairing view's value is structural rather
than computational: the coincidence table, and order constraints that feed the Zsigmondy /
Pratt-forest arguments of §8–9.

## 11. Attack on 2b for `k = 3` odd primes: the Runge functions are the cluster defects

**Key identification (verified symbolically).** In the `k = 2` sandwich proof, the integer is
`T = δR − (N+3)(P−1) = −Δ`, where `Δ = N·PR − (N+3)(P−1)(R−1)` is the limit defect. So the
"Runge function on the Egyptian cone" sought in §7 is simply a **cluster defect**

  `Δ_{F,S} = N ∏_F σ(q^e) ∏_S q − (N+3) ∏_F (1+q^e) ∏_S (q−1)`

(exponents in `S` replaced by `∞`). It is an integer, and
`Δ_{F,S} = (N+3)∏_F(1+q^e)∏_S(q−1)·(∏_S(1+η_q) − 1)`, which is small when the exponents in `S`
are large. **Non-vanishing** of `Δ_{F,S}` is exactly Lemma C (2-adic weight): it is guaranteed
whenever `W(F) ≤ |S|`.

**Balanced regime** (all three odd primes `≍ N`). Here `|Δ_{F,S}| ≍ N^{1 + Σ_F e + |S| − min_S e}`.
If this exponent is negative and `W(F) ≤ |S|`, then `Δ_{F,S}` is a nonzero integer of absolute
value `< 1` for large `N`, a contradiction. Exhaustive check over all exponent triples allowed by
the 2-adic identity, with exponents `< 40`:

* **1187 of 1213 triples are excluded** (for `N` large, with explicit constants obtainable).
* **Residual:**
  * the infinite family **`(3, 3, even)`**, where non-vanishing fails because `W(F) = 2 > |S| = 1`.
    It needs the solution-at-infinity equation
    `r(q₁,3)·r(q₂,3)·q₃/(q₃−1) = (N+3)/N` to be ruled out;
  * 13 sporadic patterns: `(2,3,3)`, `(2,5,7)`, `(3,3,4)` [family], `(3,5,5)`, `(3,5,9)`,
    `(3,6,11)`, `(4,5,7)`, `(4,7,9)`, `(4,7,13)`, … (full list in the run log). For these, every
    cluster defect grows.

**Still to do for a complete `k = 3` theorem.**
1. **Unbalanced regimes** (some primes `≫ N`): use cluster defects over sub-clusters `C`. In the
   regime `q₃ ≫ N`, the defect of `{q₁, q₂}` is bounded and the last prime is determined.
2. The **`(3,3,even)` family**: rule out the one-limit solution at infinity above. Same type as
   the `|F| = 1` analysis of §8.4–8.5, but with an `N`-dependent target.
3. The **13 sporadic fixed-exponent patterns**: integral points on fixed 3-folds near the cone.
   These need divisibility tricks like the `w`-trick (exponent-3 primes give
   `R² − R + 1 | N σ₁ σ₂`).
4. **Explicit constants**, plus a finite computation for small `N`.

This turns 2b for `k = 3` from "surface Runge in general" into a finite list of concrete
sub-problems.

## 12. 2b, `k = 3`: three kinds of small integers, and a correction to §11

Write `q_i = N^{x_i}`. Since `∏ r = 1 + 3/N` and `r(q,e) − 1 ≈ 1/q`, every `q_i > N/3`, and the
smallest one satisfies `q_min ≤ N + 1`. So `x_min = 1` and `x_i ≥ 1`.

**Three kinds of limit.** Split the primes into `F` (exact), `S` (`e → ∞`, `r → q/(q−1)`) and
`L` (`q → ∞`, `r → 1`). The integer

  `Q_{F,S,L} = N ∏_F σ(q^e) ∏_S q − (N+3) ∏_F (1+q^e) ∏_S (q−1)`

has `|Q| ≪ N^{g}`, where `g = 1 + Σ_F e x + Σ_S x + max({−e x : S} ∪ {−x : L})`.

**Non-vanishing (correction to §11).**
* `L = ∅`: `Q > 0` automatically, because `r(q,e) < q/(q−1)`. **Lemma C is not needed here.**
  The `W(F) ≤ |S|` condition in §11 was redundant. In particular, the `(3,3,even)` family is
  excluded in the balanced regime as soon as `e ≥ 10`.
* `S = ∅`: `Q < 0` automatically, because `r > 1`.
* `S, L` both nonempty: `Q = 0` exactly when `F ∪ S` is a solution at infinity. This is excluded by
  Lemma C when `W(F) ≤ |S|`.

**Example: a family that only parity kills.** Take a small prime `q₁ ≈ N` with a huge exponent
and two primes of size `N^t` with exponents `2, 3`, with `e₁ ≈ 5t`. Every `S`-only and `L`-only
quantity has `g ≥ 0` there. Only the mixed quantity `F = ∅, S = {q₁}, L = {q₂, q₃}` is small:

  `Q = N q₁ − (N+3)(q₁−1) = N + 3 − 3q₁`,  with `|Q| ≪ N^{2−t}`.

But `N + 3` is even and `3q₁` is odd, so `Q` is odd and `|Q| ≥ 1`. Hence `t ≤ 2 + o(1)`.
So the 2-adic structure is an **essential** ingredient beyond Runge, not a convenience.

**Uniform polynomial bounds (rigorous).** Take `F = {q_min}`, `L = the rest`: the quantity
`N σ − (N+3)(1+q^e)` is a nonzero integer. This gives `q_mid ≪ N^{1+e_min}`, and inductively
`q_max ≪ N q_min^{e} q_mid^{e'}`. So for a **fixed exponent pattern**, all three primes are
`≤ N^{C(e)}`.

**Correction to §11.** The figure "1187/1213" was checked only at the single point `x = (1,1,1)`.
The non-balanced region is genuinely larger. A first exponent-space LP check (exponents `< 12`)
was inconclusive: it included a trivial split (`Q = −3`), and the rerun with mixed splits did not
finish within the time limit. Following the instruction to prefer reasoning over enumeration, it
was not pushed further.

**Status of 2b (`k = 3`).** The method is: "every sub-cluster equation is impossible exactly
(k ≤ 2 theorems, Lemma C, parity), so near-solutions must be quantitatively near." Whether the
three kinds of quantity cover all of exponent space is **not yet proved**. The missing piece is a
**covering lemma** in the `(x₂, x₃)` plane for each exponent pattern, together with a proof that
only finitely many patterns can be uncovered.

## 13. Theorem (2b, `k = 3`, hand proof): finitely many exponent patterns, primes polynomial in `N`

**Theorem.** There is an effective absolute `N₀` with the following property. If `n = 2^a q₁^{e₁} q₂^{e₂} q₃^{e₃}`
is a member with three odd primes and `N = 2^{a+1} − 1 ≥ N₀`, then

* every exponent satisfies `e_i ≤ 30`, and
* every prime satisfies `q_i ≤ N^{13}`.

So for large `N`, 2b with `k = 3` reduces to finitely many exponent patterns, with all primes of
polynomial size in `N`.

### Setup

Let `p` be the smallest odd prime, with exponent `f`. Call the other two `u` and `v`, with exponents
`b` and `c`, and sizes `u = N^y`, `v = N^z`, where `1 ≤ y ≤ z`. As noted in §12, `x_p = 1`.

Every quantity `Q_{F,S,L}` from §12 satisfies `|Q| ≤ C·N^{g}` with an absolute constant `C`. When
`Q ≠ 0` this forces `g ≥ −ε`, where `ε = O(1/log N)`. Below, `ε` is dropped. The inequalities
used are:

| name | `F / S / L` | inequality | why `Q ≠ 0` |
|---|---|---|---|
| L1 | `p / – / u,v` | `y ≤ 1+f` | sign |
| L2 | `p,u / – / v` | `z ≤ 1+f+by` | sign |
| S∗ | `– / p,u,v / –` | `min(f,by,cz) ≤ 2+y+z` | sign |
| Sp, Su, Sv | single `S` | `f ≤ 2+by+cz`, `(b−1)y ≤ 1+f+cz`, `(c−1)z ≤ 1+f+by` | sign |
| Suv, Spu, Spv | two in `S` | `min(by,cz) ≤ 1+f+y+z`, `min(f,by) ≤ 2+cz+y`, `min(f,cz) ≤ 2+by+z` | sign |
| M1 | `– / p / u,v` | `min(f,y) ≤ 2` | Lemma C (`W(∅)=0`), i.e. parity |
| M2 | `– / p,u / v` | `min(f,by,z) ≤ 2+y` | Lemma C |
| M3 | `p / u / v` | `min(by,z) ≤ 1+f+y` | Lemma C, needs `W({p}) ≤ 1` |
| M4 | `u / p / v` | `min(f,z) ≤ 2+by` | Lemma C, needs `W({u}) ≤ 1` |

Recall that `W({q}) ≤ 1` holds unless the exponent `e` is odd with `v₂(e+1) ≥ 3`. In particular it
holds for every `e ≤ 6`.

### Proof

**Case I: `f ≥ 3`.** By M1, `y ≤ 2`. By M2, `min(f, by, z) ≤ 4`.

* **(a) `z ≤ 4`.** Then all sizes are at most 4. By S∗, the smallest height (`e·x`) is at most 8.
  The two-element `S` inequality for the two largest heights bounds the middle height by
  `1 + 8 + 8 = 17`. The single `S` inequality for the largest height gives
  `h_max ≤ 1 + 8 + 17 + 4 = 30`. Since every size is at least 1, every exponent is `≤ 30`.
* **(b) `by ≤ 4`.** Then `b ≤ 4`, so M4 applies and gives `min(f, z) ≤ 6`.
  * If `f ≤ cz`, combine with Spv and Sv: either `f ≤ 6` and then `c ≤ 12, z ≤ 11`; or `z ≤ 6` and
    then `f ≤ 12, c ≤ 18`.
  * If `f > cz`, Spv gives `(c−1)z ≤ 6`, and Sp gives `f ≤ 18`.
* **(c) `f ≤ 4`, i.e. `f ∈ {3,4}`.** Then M3 applies and gives `min(by, z) ≤ 7`.
  * If `by ≤ cz`: either `b ≤ 7` and then Sv gives `c ≤ 13`; or `z ≤ 7`, and then Suv gives
    `by ≤ 14` and Sv gives `c ≤ 20`.
  * If `cz < by`: Suv gives `(c−1)z ≤ 7`, and Su gives `b ≤ 20`.

**Case II: `f = 2`.** By L1, `y ≤ 3`. M3 applies (since `W({p}) = −1`) and gives
`min(by, z) ≤ 6`.

* If `z ≤ 6`: Suv makes one of `b, c` at most 12, and then Su or Sv bounds the other by 16.
* If `by ≤ 6`: Sv gives `(c−1)z ≤ 9`, so `c ≤ 10` and `z ≤ 9`.

In every case all exponents are `≤ 30`. The sizes satisfy `y ≤ 3` and, via L2 together with the
bounds above, `z ≤ 12 + ε`. ∎

### Remarks

* The parity and Lemma C quantities (M1–M4) are essential. Without them, the infinite family of
  §12 (`e₁ ≈ 5t`, `y = z = t`) survives.
* **What remains for `k = 3`:** for each admissible pattern with exponents `≤ 30`, the primes lie
  in a box `N ≤ q ≤ N^{13}`, and the equation becomes a fixed polynomial family in `N`. Two routes
  to close it:
  1. Show that the uncovered polytope of each pattern is empty, using all `Q`'s. This is a finite,
     exact linear-algebra check, not a numerical search.
  2. For patterns whose polytope is nonempty, apply divisibility. In the reduced form
     `r = A/B`, the reduced denominator of each prime must divide `N` times the numerators of the
     other two primes, as in the `w`-trick used for `k = 2`.
* An explicit `N₀` and the cases with `N < N₀` still need to be worked out.

## 14. 2b, `k = 3`: from 592 exponent patterns down to 39

By §13, it is enough to consider exponents `≤ 30` and sizes `1 ≤ x_i ≤ 13`. For each admissible
pattern (592 of them), `scripts/a063880_k3_polytope.py` decides whether the uncovered polytope is
empty. This is an exponent-space linear-algebra check, not a search over numbers. The polytope is
cut out by every `Q_{F,S,L}` whose non-vanishing is guaranteed (by sign, or by Lemma C when
`S` and `L` are both nonempty). The check is a DFS over disjunctions with an LP at each node and
takes about 17 seconds.

**Result: 553 patterns are excluded for large `N`. 39 remain:**

```
(2,2,15) (2,3,3) (2,3,11) (2,4,15) (2,5,7) (2,6,15) (2,7,9) (2,7,13) (2,7,17) (2,8,15) (2,11,11)
(3,3,4) (3,3,6) (3,3,8) (3,3,10) (3,3,12) (3,3,14) (3,3,16) (3,3,18) (3,3,20)
(3,4,11) (3,4,19) (3,5,5) (3,5,9) (3,5,13) (3,5,17) (3,6,11) (3,8,11) (3,9,9)
(4,4,15) (4,5,7) (4,6,15) (4,7,9) (4,7,13) (5,5,11) (5,6,7) (5,7,8) (5,7,10) (6,7,9)
```

* Every surviving exponent is `≤ 20`, and the witness points have sizes `≤ 4.5`. The
  `(3,3,even)` family stops at 20.
* Eleven of these patterns survive at the balanced point `x = (1,1,1)`: `(2,3,3)`, `(2,5,7)`,
  `(3,3,4/6/8)`, `(3,5,5)`, `(3,5,9)`, `(3,6,11)`, `(4,5,7)`, `(4,7,9)` and `(4,7,13)`. These are the
  core of the difficulty: at the balanced point, no Runge-type quantity is small.
* **Rigor caveat.** Survival is certified by an explicit witness point. Exclusion relies on HiGHS
  reporting infeasibility in floating point. It should be re-certified with exact rational
  arithmetic, for example by Farkas certificates.

**What 2b (`k = 3`) now means.** For `N` large, the only possible even three-odd-prime cores have
one of the 39 patterns above, with primes `N/3 < q ≤ N^{13}`. For each pattern the equation is a
fixed polynomial identity. Runge's method is provably exhausted on these, so new input is needed:
divisibility, or a "second-order" defect that expands one order beyond the leading term.

Divisibility uses the reduced cyclotomic form of `r(q,e)`:
* for odd `e`, `r = [σ/(q+1)] / [(1+q^e)/(q+1)]`, both of degree `e−1`;
* for even `e`, `r = σ/(1+q^e)`, both of degree `e`.

The only common factor of numerator and denominator is `Φ₂`. Each reduced denominator must divide
`N` times the other two reduced numerators, up to a bounded factor.

## 15. Cyclotomic reduction: 39 → 28 patterns; the attempt on `(3,3,4)`

**Observation.** For odd `e`, the numerator and denominator of `r(q,e) = σ(q^e)/(1+q^e)` share
the factor `Φ₂(q) = q+1`, and only that factor (as polynomials). So the integer `Q_{F,S,L}` stays
an integer after dividing by `q+1` for every prime in `F` with odd exponent. In the exponent
inequalities, the height of such a prime drops from `e·x` to `(e−1)·x`. Rerunning
`scripts/a063880_k3_polytope.py 30 reduce` gives **28 surviving patterns**:

```
(2,2,15) (2,3,3) (2,3,11) (2,4,15) (2,5,7) (2,6,15) (2,7,9) (2,7,13) (2,7,17) (2,8,15) (2,11,11)
(3,3,4) (3,3,6) (3,3,8) (3,3,10) (3,3,12) (3,4,11) (3,5,5) (3,5,9) (3,5,13) (3,6,11)
(4,4,15) (4,6,15) (4,5,7) (4,7,9) (5,6,7) (5,7,8) (6,7,9)
```

Seven of them survive at the balanced point: `(2,3,3)`, `(2,5,7)`, `(3,3,4)`, `(3,3,6)`, `(3,5,5)`,
`(4,5,7)` and `(4,7,9)`.

**Update (exact rational certification, `scripts/a063880_k3_exact.py`).** Replacing the floating-point
LP with 100% exact `Fraction` 2D half-plane clipping, adding the exact coprime divisibility
`B_i | N ∏_{j≠i} A_j` (`deg(e_i) x_i ≤ 1 + Σ_{j≠i} deg(e_j) x_j`), and using unconditional `|F|=1`
non-vanishing (`MathProof/A063880InfF1.lean`) with explicit margin `ε = 1/100` (valid for all
`N ≥ e^301`, `a ≥ 434`, see `docs/A063880-explicit-structure.md`) reduces the count rigorously to
**27 surviving patterns** (`(3,3,12)` is eliminated completely) and **6 balanced patterns** at
`x = (1,1,1)`: `(2,3,3)`, `(2,5,7)`, `(3,3,4)`, `(3,5,5)`, `(4,5,7)`, `(4,7,9)` (`(3,3,6)` is
excluded at `(1,1,1)` by `6 ≤ 1 + 2 + 2 = 5`, surviving only off-balance).

**Attempt on `(3,3,4)`.** Write `u, v` for the primes with exponent 3 and `w` for the prime with
exponent 4. The equation is

  `N (u²+1)(v²+1) Φ₅(w) = (N+3)(u²−u+1)(v²−v+1) Φ₈(w)`.

* The following pairs are coprime: `Φ₅(w), Φ₈(w)`; `u²+1, u²−u+1`; `v²+1, v²−v+1`. Hence
  `Φ₈(w) | N(u²+1)(v²+1)` and `Φ₅(w) | (N+3)(u²−u+1)(v²−v+1)`.
* So the common ratio `K = N(u²+1)(v²+1)/Φ₈(w)` is an integer. At the balanced point,
  `K ≈ N`, which is not small.
* Second-order expansion:
  `Δ = N·uvw − (N+3)(u−1)(v−1)(w−1) = (N+3)[ (v−1)(w−1)/(u²+1) + (u−1)(w−1)/(v²+1) ] + O(1)`.
  Turning this into an integer requires multiplying by `(u²+1)(v²+1) ≈ N⁴`. The error term
  grows by the same factor, so no small integer results.

**Conclusion.** At the balanced point the equation defines a 3-dimensional family of
near-solutions in which no rational function of bounded height is small. Methods of Runge type
(including the cyclotomic reduction) are exhausted on these 7 patterns. Closing them needs a
genuinely different tool. Candidates:

1. Divisibility combined with the prime-factor shape of cyclotomic values. For example, every
   odd prime factor of `Φ₈(w)` is `≡ 1 (mod 8)`, and every odd prime factor of `u²+1` is
   `≡ 1 (mod 4)`, while `N = 2^{a+1}−1`.
2. An upper bound on `#{(u,v,w)}` combined with the heuristic. This gives density results only,
   not a proof.
## 16. Balanced patterns: local and cyclotomic-shape attempts (negative result)

**Local test** (`scripts/a063880_k3_local.py`). For the seven balanced patterns and every prime
power `m` among 3, 9, 27, 5, 25, 7, 49 and the primes 11–97, we computed the classes
`a mod ord_m(2)` for which there are units `u, v, w (mod m)` with

  `N·∏σ ≡ (N+3)·∏(1+q^e) (mod m)`.

Then we intersected over `m`, since `a` is shared. **Every class of `a` survives for every
pattern. There is no local obstruction.**

**Cyclotomic prime shapes.** In the reduced equation `N ∏A = (N+3) ∏B`, we have
`gcd(N, N+3) | 3`. So every prime `ℓ ≠ 3` dividing `N` must divide some `B`, a product of values
`Φ_m(q)`, and then `ℓ ≡ 1 (mod m)` or `ℓ | m`. Likewise, odd primes dividing `2^a+1` must divide
`∏A`. For `(3,3,4)` this means:

* primes of `2^{a+1}−1`, other than 3, must be `≡ 1 (mod 6)` or `≡ 1 (mod 8)`;
* odd primes of `2^a+1` must be `≡ 1 (mod 4)` or `≡ 1 (mod 5)`, or equal to 5, with 3 balanced
  3-adically: `v₃(a+1) − v₃(a) = #{exponent-3 primes ≡ 2 mod 3} ≥ 0`.

These conditions restrict `a` to a thin set, but they cannot be shown to be empty. For example,
for `a` with `a+1` prime, a Mersenne prime `2^{a+1} − 1` is `≡ 7 (mod 24)`, which is allowed.
Proving emptiness would require statements about the prime factorisation of `2^m ± 1` of the same
kind as open problems on Mersenne numbers.

**Assessment.** The seven balanced patterns `(2,3,3)`, `(2,5,7)`, `(3,3,4)`, `(3,3,6)`, `(3,5,5)`,
`(4,5,7)` and `(4,7,9)` are closed under every elementary tool tried so far:

* Runge and cluster defects, with sign, parity and Lemma C;
* the cyclotomic reduction;
* divisibility;
* local congruences;
* prime shapes.

They are where 2b for `k = 3` meets the difficulty that is typical of odd-perfect-number-type
problems.

## 17. All `k`: the structure theorem for even cores (proved by hand)

**Setting.** `n = 2^a ∏_{i=1}^k q_i^{e_i}`, `N = 2^{a+1} − 1`, and `∏ r(q_i,e_i) = (N+3)/N`.
Write `q_i = N^{x_i}` and call `h_i = e_i x_i` the *height*. As before, every `q_i > N/3` and
`q_min ≤ kN/3 + 1`, so `x_i ≥ 1 − o(1)` and the smallest `x` is `1 + o(1)`. Here `o(1)` means
`O_k(1/log N)` and is dropped below.

**Three tools.** For a partition `(F, S, L)` of the primes, let

  `Q = N ∏_F σ(q^e) ∏_S q − (N+3) ∏_F (1+q^e) ∏_S (q−1)`.

Then `|Q| ≤ C_k N^{g}` with `g = 1 + Σ_F h + Σ_S x + max({−h : S} ∪ {−x : L})`.

* **T1 (`F = ∅`, parity).** `Q = N∏_S q − (N+3)∏_S(q−1)` is **odd**, because the first term is
  odd and the second is even. So it never vanishes, and
  `min(min_S h, min_L x) ≤ 1 + Σ_S x`.
* **T2 (`S = ∅`, sign).** If `F ≠ ∅` and `L ≠ ∅`, then `Q < 0`, and `min_L x ≤ 1 + Σ_F h`.
* **T3 (`L = ∅`, sign).** If `S ≠ ∅`, then `Q > 0`, and `min_S h ≤ 1 + Σ_F h + Σ_S x`.
* **T4 (mixed).** If `W(F) ≤ |S|`, Lemma C gives `Q ≠ 0`, and
  `min(min_S h, min_L x) ≤ 1 + Σ_F h + Σ_S x`.

### Theorem A (unconditional, every `k`): bounded sizes force bounded heights

If all `x_i ≤ X`, then every height `h_i ≤ 2^{k−1}(1 + kX)`, so every `e_i ≤ 2^{k−1}(1 + kX)`.

*Proof.* T1 with `S = all` (so `L = ∅`) gives `min h ≤ 1 + kX`. Now order the primes by height
and apply T3 with `F` = the `m` lowest heights and `S` = the rest. This gives
`h_{(m+1)} ≤ 1 + kX + Σ_{i≤m} h_{(i)}`. Induction gives `Σ_{i≤m} h_{(i)} ≤ (2^m − 1)(1+kX)`. ∎

### Theorem B: sizes are bounded, unless a solution at infinity intervenes

Order the primes by size, `x_1 ≤ … ≤ x_k`, and suppose `x_1, …, x_j ≤ X_j`.

1. T1 with `S = {1..j}` gives: either `x_{j+1} ≤ 1 + jX_j`, or some `i ≤ j` has
   `h_i ≤ 1 + jX_j`.
2. In the second case, peel: put `F = {i}` and `S = {1..j} \ F`. As long as `W(F) ≤ |S|`, T4
   gives that either `x_{j+1}` is bounded, or another prime of `S` has bounded height. Move that
   prime to `F` and repeat.
3. When `S = ∅`, T2 bounds `x_{j+1}` directly.

Each step at most doubles the bound, so `X_{j+1} ≤ 2^j (1 + jX_j) + 1`.

The **only** way this chain can fail is the following. At some stage `W(F) > |S|`, and the
cluster `F ∪ S ⊆ {1..j}` is an **even solution at infinity**:

  `∏_F r(q,e) · ∏_S q/(q−1) = (N+3)/N`,  with `|F ∪ S| ≤ k−1`.

**Corollary.**
1. **`k = 3` is unconditional.** At `j = 2` the peeled prime has `h ≤ 5`, hence `e ≤ 5`, hence
   `W ≤ 1 = |S|`. This gives `x ≤ 15` and `e ≤ 4·(1 + 45) = 184`. This is a second, simpler proof
   of the §13 theorem; §13 has sharper constants.
2. **Every `k`.** For `N ≥ N₀(k)`, every even core with `k` odd primes either has all exponents
   `≤ C(k)` and all primes `≤ N^{C(k)}`, or contains an even solution at infinity on at most
   `k − 1` of its primes. The first failure point is at `k = 4`: a prime with exponent
   `e ≡ 15 (mod 16)` at size 1.

**Meaning.** The general even branch (2b, all `k`) is reduced, uniformly in `k`, to:

* (i) finitely many exponent patterns for each `k`, with primes of polynomial size in `N`; and
* (ii) the absence of **even solutions at infinity**. These are Lehmer-type equations of the same
  kind as 2a, now with target `(N+3)/N`.

So 2b is no longer an independent obstacle. The two genuinely hard parts are "solutions at
infinity" (the 2a type) and the "balanced patterns" (see §16).

## 18. Exact survey of cores up to `10^16`; the sister equations `σ = c·σ*`

`scripts/a063880_powerful_survey.py` (run on the user's machine; 90 s for `X = 10^16`) enumerates
**every powerful number** `n ≤ X`. For each, it tests exactly, with integer arithmetic, whether
`R(n) = σ(n)/σ*(n)` is an integer. Since `R(p) = 1` for a prime `p` with exponent 1, every
solution of `σ(m) = c·σ*(m)` is a powerful core `n` with `R(n) = c`, times a squarefree number
coprime to `n`.

**Result (`X = 10^12`, `10^14`, `10^16`):** the only powerful `n ≤ 10^16` with integer
`R(n) ≥ 2` is `n = 108`, with `R = 2`.

**Corollaries.**
1. Every counterexample to the A063880 conjecture has a core (powerful part) **greater than
   `10^16`**. Previously the conjecture had been checked only for `n ≤ 10^6` (OEIS) or
   `n ≤ 2·10^6` (our sieve). The statement is now: every member `n` whose powerful part is
   `≤ 10^16` satisfies `n ≡ 108 (mod 216)`. This includes every member `n ≤ 10^16`.
2. **Sister equations.** For every integer `c ≥ 3`, `σ(m) = c·σ*(m)` has no solution whose
   powerful part is `≤ 10^16`.

**A natural strengthening (conjecture).** `σ(n)/σ*(n)` is an integer only when it equals 1
(`n` squarefree) or 2 (`n = 108·k`, `k` squarefree and coprime to 6). The 2-adic identity
generalises: for `R = c` one gets
`Σ_{odd e}(v₂(e+1) − 1) − #{even e} = v₂(c)` over the odd primes. So the structural tools of
§§11–17 apply to every `c`.

The survey found no `c ≥ 3`, and no fully solvable sister case. Each integer `c ≥ 3` appears to
be of the same "multiperfect-type" difficulty as `c = 2`. The direction "solve a sister problem
completely" therefore does not give an easy unconditional theorem. What it gives is the uniform
conjecture above, together with the bound `10^16`.

## 19. A first theorem on the unified conjecture: cores with at most 3 primes

**Unified conjecture (§18).** If `R(n) = σ(n)/σ*(n)` is an integer, then `R(n) ∈ {1, 2}`.

**Theorem.** The unified conjecture holds for every `n` whose core (powerful part) has at most
3 prime factors. Equivalently: if the core has at most 3 primes and `R(n) = c ≥ 2` is an integer,
then `c = 2` and the core is `108`.

*Proof.*

**Step 1: `c = 2`.** This is the Lean theorem `eq_108_of_card_primeFactors_le_three`.

**Step 2: `c ≥ 4` is impossible.** We have `R < ∏ p/(p−1)`. Over at most 3 distinct primes, this
bound is at most `2 · 3/2 · 5/4 = 3.75`.

**Step 3: `c = 3` forces the core `2^a 3^b q^e`.** Any 3 primes other than `{2, 3, q}` give
`∏ p/(p−1) ≤ 2 · 5/4 · 7/6 < 3`. The pair `{2, 3}` alone gives a product strictly below 3, since
`r < p/(p−1)`. So the core is `2^a 3^b q^e` with `q ≥ 5` and `a, b, e ≥ 2`.

**Step 4: exact reformulation.** Put `N = 2^{a+1}−1`, `M = 3^b`, `A = 3(N+3)(M+1)` and
`D = 4N+9M+9`. Then

  `r(2,a) r(3,b) r(q,e) = 3`  ⟺  `P(q) = 0`,  where `P(z) = D z^{e+1} − A z^e + A z − D`.

Moreover `P(1) = 0`, `P` is anti-palindromic, and `q | D`.

**Step 5: 2-adic constraints.** The identity `Σ_{odd e}(v₂(e+1)−1) − #{even e} = v₂(3) = 0`
gives: if `e = 2` then `b ≡ 3 (mod 4)`; if `e = 3` then `b` is even.

**Step 6: `e = 2`.** Here `P = (z−1)(D z² − (A−D) z + D)`, so `Δ₂ = (A−D)² − 4D²` must be a
perfect square.
* A direct search over `a < 400`, `b < 260` finds exactly one square, at `(a, b) = (2, 3)`. Its
  root is `q = 1`. This is `108` itself: formally, `r(1,2) = 3/2` would turn `R = 2` into `3`.
* Every remaining `(a, b)` is excluded by congruences: `Δ₂` is a non-square modulo a suitable
  modulus. The modulus combines powers of 2 and 3 with primes up to about 1300 and differs by
  region (`a ≥ 10, b ≥ 9`; `a = 2..9`; `b = 3, 7`).

**Step 7: `e = 3`.** Here `P = (z−1)(z+1)(D z² − A z + D)`, so `Δ₃ = A² − 4D²` must be a square.
* For `a ≥ 3`: write `M + 1 = 2μ` with `μ ≡ 1 (mod 4)`. A short computation gives
  `Δ₃ = 16(α−δ)(α+δ)` with `v₂(α−δ) = 2` and `v₂(α+δ) = 1`. Hence `v₂(Δ₃) = 7` is odd, and `Δ₃`
  is not a square.
* For `a = 2`: congruences exclude `b ≥ 9`, and a direct check excludes `b < 9`.

**Step 8: `e ≥ 4`.** Put `X = N+3`, `Y = M+1`, `α = q^e − q` and `β = q^{e+1} − 1`. The equation
becomes

  `(3αX − 9β)(3αY − 4β) = 36 β (β − α)`.

* Both factors are positive. If both were negative, we would get `X < 3`.
* The two factors satisfy `3αX − 9β ≡ −9(q²−1) (mod 3α)` and `3αY − 4β ≡ α or 2α, minus 4(q²−1)`.
  So `3αX − 9β ≥ 3α/2` and `3αY − 4β ≥ α/2`.
* This gives `X ≤ 24q(q+1) + 3(q+1)` and `Y ≤ 8q(q+1) + (4/3)(q+1)`, hence `D ≤ 200q²` for
  `q ≥ 7`.
* On the other hand, `q | D` and `(q^{e−1}−1)/(q^{gcd(e−1,2)}−1)` divides `D/q`. So `D > q³` and
  `D ≥ q^{e−2}`.
* Therefore `q < 200` and `e ≤ 7`, with `a ≤ 18` and `b ≤ 11`. An exact check of the box
  `q < 200`, `e ≤ 12`, `a ≤ 22`, `b ≤ 14` finds no solution.

∎ Computational parts: `scripts/sister_c3_three_primes.py`. This was a congruence sieve plus a
small box, not a search over `n`; it runs in a few minutes.

**Remarks.**
* `108` reappears as the **only global obstruction** to the local sieve for `c = 3`. The class
  `(a, b) = (2, 3)` survives every congruence because it carries the degenerate root `q = 1`.
  That is exactly why `2`-adic and `3`-adic moduli are needed.
* This is the first unconditional result on the unified conjecture beyond `c = 2`. It is a
  candidate theorem for the paper. The congruence steps are machine-checkable certificates.

## 20. 2a, the case `|F| = 1`: an absorption theorem (pure proof)

**Setting.** A solution at infinity with one exact prime: an odd prime `p` with exponent `e ≥ 2`,
and a nonempty set `S` of odd primes `s ≠ p`, such that

  `r(p,e) · ∏_S s/(s−1) = 2`,  i.e.  `σ(p^e) K = 2(1+p^e) φ(K)` with `K = ∏_S s`.

**Theorem.** Write `e+1 = 2^t u` with `u` odd. Then:

1. `e` is odd and `t = 2 + Σ_S v₂(s−1)`, so `|S| ≤ t − 2`.
2. Put `B' = (1+p^e)/(p+1)`. Then `B'` is odd and squarefree, and **every prime factor of `B'`
   lies in `S`**: `B' | K`.
3. `B'` has at least `τ(e) − 1` distinct prime factors. Hence `τ(e) − 1 ≤ ω(B') ≤ |S| ≤ t − 2`,
   that is, **`τ(e) ≤ v₂(e+1) − 1`**.
4. ~~`S` also contains a prime not dividing `B'`.~~ **Retracted:** the argument given below for (4) is invalid. Distinct primes `≡ 1 (mod 6)` *can* push `∏(1 − 1/ℓ)` below `3/4` once there are about a dozen of them, so `j = 1` is not excluded. Writing `K = B'·j` (with `j ≥ 1`), we have
   `φ(B') φ(j) = σ(p^e) j / (2(p+1))`. *(Update: the entire `|F| = 1` case was subsequently proved completely impossible in Lean 4; see `docs/A063880-F1-impossibility.md` and `MathProof/A063880InfF1.lean`.)*

*Proof.*

(1) This is Lemma C with `F = {p}`: `W({p}) = 1 + Σ_S v₂(s−1) ≥ 2`. That forces `e` odd and
`v₂(e+1) − 1 = 1 + Σ_S v₂(s−1)`.

(2) Since `e` is odd, `p+1` divides both `σ(p^e)` and `1+p^e`. With `σ' = σ(p^e)/(p+1)` the
equation becomes `σ' K = 2B' φ(K)`. Now

  `σ' = ∏_{d | e+1, d ≥ 3} Φ_d(p)`  and  `B' = ∏_{d'' | e, d'' > 1} Φ_{2d''}(p)`.

Two values `Φ_m(p)` and `Φ_n(p)` can share a prime `ℓ` only if `m/n` is a power of `ℓ`. Here
`gcd(d, d'') = 1` (since `d | e+1` and `d'' | e`), `d ≥ 3` and `d'' > 1`, so no ratio `d/(2d'')` is
a prime power. Hence `gcd(σ', B') = 1`. The relation `B' | σ' K` then gives `B' | K`. Since `K` is
squarefree, so is `B'`, and its primes lie in `S`. Finally, `B'` is a sum of `e` odd terms
(`e` odd), so it is odd.

(3) For each divisor `d'' > 1` of `e`, Zsigmondy's theorem gives a prime of order exactly `2d''`
modulo `p`. This applies because `p` is odd and `2d'' ≥ 6`, so there is no exception. Such a prime
divides `Φ_{2d''}(p)`, hence `B'`. Different `d''` give different primes. Now combine with (1)
and (2).

(4) We have `φ(K)/K = σ'/(2B') = r(p,e)/2 < p/(2(p−1)) ≤ 3/4`. Every prime of `B'` has order
`2d'' ≥ 6`, so it is `≡ 1 (mod 6)` and at least 7. If `j = 1`, then
`φ(K)/K = ∏_{ℓ | B'}(1 − 1/ℓ)`. Its primes are distinct and `≡ 1 (mod 6)`, and there are at most
`t − 2` of them, which is far too few to push the product below `3/4`. Hence `j > 1`.
The displayed identity is `φ(K) = σ' j/2`. ∎

**Consequences.**
* `e` must have **few divisors compared with `v₂(e+1)`**. If `e+1 = 2^t` exactly, then
  `e = 2^t − 1` needs `τ(2^t − 1) ≤ t − 1`. This is why `e = 127 = 2^7 − 1` (a prime) was the
  first exponent found possible by the search in §8.
* The whole factor `(1+p^e)/(p+1)`, which has about `(e−1) log p` bits, is "absorbed" by at most
  `log₂(e+1) − 2` primes of `S`.

**Status.** This is a genuine structural theorem, not a computation. It does **not** settle
`|F| = 1`. What remains is the exact equation `φ(B')φ(j) = σ' j/2` with `B' | K`. It is a
Lehmer-type equation in `j`: the relation to Lehmer's problem is **analogy only**.

**Plan for general `F`.** The same argument gives an *absorption graph*. For each `q ∈ F`, the
primitive primes of `(1+q^e)/(q+1)` must lie in `S` or divide `σ(q'^{e'})` for another `q' ∈ F`.
Combined with Lemma C, which gives `|S| ≤ W(F) − 1 ≤ Σ_F log₂(e+1)`, the aim is a counting
contradiction between Zsigmondy primes, which grow like `Σ τ(e)`, and the 2-adic budget, which
grows like `Σ log e`.

## 21. Spoof solutions of `σ = 2σ*`: what the multiplicative structure alone can and cannot do

**Definition.** A *spoof* is a list of distinct integer bases `x_i` with `|x_i| ≥ 2` and exponents
`a_i ≥ 2` such that

  `∏ r̃(x_i, a_i) = 2`,  where `r̃(x,a) = (1 + x + ⋯ + x^a)/(1 + x^a)`.

Exponent 1 is excluded because it gives ratio 1. A spoof is *primitive* if no proper sub-product
equals 1 or 2. The genuine solution is `{2², 3³}`, that is, `108`.

**Explicit spoofs.** Each was verified with exact rational arithmetic.

| bases^exponents | type |
|---|---|
| `3² · 4² · 12² · 13³ · 17³` | all positive; composite bases 4 and 12 |
| `4² · 5³ · 8² · 13³ · 27² · 28³` | all positive; composite bases |
| `4² · 7² · 8³ · 12² · 13³ · 17³` | all positive; composite bases |
| `(−9)³ · 2³ · 4⁵` | negative base |
| `(−5)³ · 2⁴ · 4³` | negative base |

**Theorem (rigorous, by example).** Fix any argument that uses only the following:

* the product formula `R = ∏ r̃(x,a)` over a list of distinct positive integer bases `≥ 2` with
  exponents `≥ 2`;
* the "core" reduction.

Such an argument cannot prove the conjecture. The first spoof above satisfies every such
constraint, yet it is not `108`. A proof must use that the bases are **primes**, or at least
that they are **pairwise coprime**: every positive spoof found shares factors between bases,
for example `4` and `12`.

**Rigidity (search result, bounded).** No spoof with **pairwise coprime** bases was found:

* positive or negative bases, `|x| ≤ 120`, exponents `≤ 10`, at most 4 bases;
* positive bases, `x ≤ 40`, exponents `≤ 8`, at most 6 bases.

Compare odd perfect numbers. There Descartes' spoof `3²·7²·11²·13²·22021` has pairwise coprime
positive bases, and the BYU group found many such spoofs. So, **within the searched range**,
`σ = 2σ*` is more rigid than the odd-perfect-number equation: coprimality alone already blocks
spoofs. This is evidence, not a theorem.

**The mechanism behind spoofs and behind 108: a telescoping identity.** As polynomials,

  `Φ₃(x) = Φ₆(x+1)`,  hence  `r̃(x, 2) · r̃(x+1, 3) = ((x+1)² + 1)/(x² + 1)`.

* `x = 2` gives `10/5 = 2`. **This is exactly 108 = 2²·3³.** It is also the only `x` with this
  pair equal to 2, since `(x+1)²+1 = 2(x²+1)` gives `x² = 2x`.
* The spoofs reuse the same coincidence. For example, `Φ₃(12) = Φ₆(13) = 157` in the first
  spoof. Also `Φ₆(17) = 273 = Φ₃(3)·Φ₃(4)`.
* For **prime** bases, the pair `(x, x+1)` must consist of consecutive primes, which forces
  `x = 2`. This is a concrete reason why primality is the rigid ingredient.

**Consequence for the proof strategy.** Every successful argument must exploit primality in the
way the identity above suggests. The cancellations that make spoofs possible are coincidences
between cyclotomic values at *different* bases, such as `Φ_m(x) = Φ_n(y)` or products of them.
Classifying when such coincidences can happen with prime bases is a well-posed sub-problem. For
two values it is a Goormaghtigh / Ramanujan–Nagell-type equation. It targets exactly what the
spoofs show is necessary.

Scripts: `scripts/a063880_spoof_any.py` (any sign; coprime and non-coprime modes),
`scripts/a063880_spoof_positive.py`, `scripts/a063880_spoof_positive_coprime.py`.
All were run on the user's machine.

## 22. A new tool: classification of cyclotomic coincidences of degree ≤ 4 (pure proof)

Spoofs (§21) and `108` itself both come from equal cyclotomic values at different bases. This
section classifies all such equalities in low degree.

**Theorem.** Let `m, n ∈ {3, 4, 6}` (degree 2) or `{5, 8, 10, 12}` (degree 4). Let `a, b ≥ 2` be
integers with `(m, a) ≠ (n, b)` and `Φ_m(a) = Φ_n(b)`. Then, up to swapping the two sides, one of
the following holds:

1. `Φ₃(a) = Φ₆(a+1)` (polynomial identity `Φ₃(x) = Φ₆(x+1)`);
2. `Φ₈(a) = Φ₄(a²)`;
3. `Φ₁₂(a) = Φ₆(a²)`;
4. `Φ₁₂(a) = Φ₃(a² − 1)`;
5. the sporadic value `Φ₅(2) = Φ₃(5) = Φ₆(6) = 31` (the first Goormaghtigh number).

**Corollary (prime bases).** If `a ≠ b` are primes, the common value is one of the following, and
every one of them involves the prime 2:

* `7 = Φ₃(2) = Φ₆(3)`. This is the coincidence behind `108`.
* `13 = Φ₁₂(2) = Φ₃(3)`.
* `31 = Φ₅(2) = Φ₃(5)`.

*Proof of the corollary.* In family 1, `a` and `a+1` are both prime, so `a = 2`. Families 2 and 3
need the square `a²` to be prime, which is impossible. In family 4, `a² − 1 = (a−1)(a+1)` is prime
only for `a = 2`.

**Proof of the theorem.** All identities and polynomial inequalities below were checked
symbolically in `scripts/cyclotomic_coincidences_check.py`.

* **Equal arguments.** Each `Φ_m` with `m ≥ 3` is strictly increasing on `[1, ∞)`. So
  `Φ_m(a) = Φ_m(b)` forces `a = b`.
* **Degree 2 against degree 2.**
  * `Φ₃(a) = Φ₆(b)` means `(b − a − 1)(b + a) = 0`, so `b = a + 1`. This is family 1.
  * `Φ₃(a) = Φ₄(b)` gives `(2a+1)² − (2b)² = 1`, which has no solution with `a, b ≥ 1`.
  * `Φ₄(a) = Φ₆(b)` gives `(2b−1)² − (2a)² = 1`, which also has no solution.
* **Degree 4 against degree 2 (Runge-style sandwich).** Write `4Φ₃(b) = (2b+1)² + 3`,
  `4Φ₄(b) = (2b)² + 4` and `4Φ₆(b) = (2b−1)² + 3`. So we need `4Φ_n(a) − c` to be a perfect
  square, with `c ∈ {3, 4}`. Then:
  * `(2a²+a)² < 4Φ₅(a) − c < (2a²+a+1)²` for `a ≥ 3`. The two differences are
    `3a² + 4a + 4 − c` and `a² − 2a − 3 + c`.
  * `(2a²−a)² < 4Φ₁₀(a) − c < (2a²−a+1)²` for `a ≥ 2`.
  * `4Φ₈(a) − 4 = (2a²)²`. This gives `b = a²`, family 2. Also `4Φ₈(a) − 3 = (2a²)² + 1` is
    never a square.
  * `4Φ₁₂(a) − 3 = (2a²−1)²`. This gives `b = a²` (family 3, with `Φ₆`) or `b = a² − 1`
    (family 4, with `Φ₃`). Also `4Φ₁₂(a) − 4 = (2a²−1)² − 1` is never a square.
  * The case `a = 2` for `Φ₅` gives the value `31`, which is the sporadic case 5.
* **Degree 4 against degree 4.** We have:
  * `(4a²+2a+1)² < 16Φ₅(a) < (4a²+2a+2)²` for `a ≥ 4`;
  * `(4b²−2b+1)² < 16Φ₁₀(b) < (4b²−2b+2)²` for `b ≥ 1`;
  * `(4a²)² < 16Φ₈(a) < (4a²+1)²`;
  * `(4a²−2)² < 16Φ₁₂(a) < (4a²−1)²`.

  These are open intervals between consecutive squares, so equal values must have equal lower
  endpoints. That gives equations such as `4a²+2a+1 = 4b²`, `4a²+2a = 4b²−2b`, `4a² = 4b²−2` and
  so on. Each fails by parity or modulo 4, or (for `Φ₅` against `Φ₁₀`) reduces to
  `2(b−a) = 1`. The remaining cases `a ∈ {2, 3}` for `Φ₅` give the values `31` and `121`, and
  these are checked directly. An independent brute-force check over `a, b ≤ 3000` finds nothing
  outside the five cases. ∎

**Why this is a tool, and how far it goes.**

* It turns "the 108 coincidence" into a theorem. Among all low-degree cyclotomic values at two
  different primes, equality happens only at `7`, `13` and `31`, all involving the prime 2. The
  value `7` is the one used by `108 = 2²·3³`.
* **What it does not yet do.** The real equation matches values *prime by prime*, so products
  can match without any single equality. The next tool needed is the **multiplicative
  version**: classify when products of low-degree cyclotomic values at distinct primes can
  agree, up to the factors `N`, `N+3` and 2. This is an S-unit-type problem.
* **Extension.** Degree 6 (`Φ₇, Φ₉, Φ₁₄, Φ₁₈`) is needed for exponents 6, 7 and 9. The same
  Runge sandwich applies when degrees differ by an even factor. Beyond that one meets
  Goormaghtigh-type equations, for example `Φ₁₃(2) = Φ₃(90) = 8191`, whose general case is open.


## Correction & update (2026-11-30): Eldar's `10^18` bound and the subsequent `10^26` survey

The OEIS entry A063880 has a comment by A. Eldar (Aug 31 2024): primitive terms are powerful, and
**108 is the only primitive term below `10^18`**. So the claim in §18, "previously verified only to
`10^6` (OEIS)", was wrong: our initial `10^16` Python survey was an independent re-confirmation of
part of Eldar's computation for `R = 2` (while new for `R ≥ 3`).

Subsequently, an exact 128-bit pruned C survey (`scripts/a063880_powerful_survey_fast.c`) pushed
the exhaustive bound to **`10^26`** for **all integer `R ≥ 2`** (surpassing Eldar's `10^18` bound
for `R = 2` by `10^8×`), confirming `108` as the unique powerful core `≤ 10^26` with integer
`R(n) ≥ 2`.

## 23. Routes 2–6 (σ*-literature directions): results

**Route 5: sister equations for other divisor classes (complete, pure proof).**
Let `σ**` be the bi-unitary divisor sum and `σ_∞` the infinitary divisor sum. Their values on
prime powers are:
* `σ**(p^e) = σ(p^e)` for odd `e`, and `σ**(p^e) = σ(p^e) − p^{e/2}` for even `e`;
* `σ_∞(p^e) = ∏_{i ∈ bits(e)} (1 + p^{2^i})`.

*Theorem.* For every `n`, `ν₂(σ(n)/σ**(n)) ≤ 0` and `ν₂(σ(n)/σ_∞(n)) ≤ 0`. Hence neither ratio is
ever an even integer. In particular `σ(n) = 2σ**(n)` and `σ(n) = 2σ_∞(n)` have **no solutions**.

*Proof.* Work prime by prime.
* `p = 2`: all the factors involved are odd.
* Odd `p`, bi-unitary: for odd `e` the factor is 1. For even `e`, `σ(p^e)` is odd and
  `σ(p^e) − p^{e/2}` is even, so the valuation is negative.
* Odd `p`, infinitary: `ν₂(1+p) = ν₂(p+1)` and `ν₂(1+p^{2^i}) = 1` for `i ≥ 1`. So:
  * for odd `e` the valuation is `ν₂(e+1) − popcount(e) ≤ 0`, because the trailing ones of `e`
    are among its 1-bits;
  * for even `e` it is `−popcount(e) < 0`. ∎

Numerically, `n ≤ 10^6` gives no positive valuation and no integer ratio `≥ 2`
(`scripts/sister_divisor_classes.py`).

**Meaning.** Among the classical divisor classes, the unitary one is the **only** one for which a
prime power can contribute a *positive* 2-adic valuation to `σ/σ_class`. That happens for
`ν₂(r(p,e)) = ν₂(e+1) − 1 > 0`, i.e. `e ≡ 3 (mod 4)`. This is exactly why `σ = 2σ*` has solutions
(`108` uses `3³`) while its bi-unitary and infinitary siblings have none. It also isolates what
is special about the unitary problem.

**Route 2: the non-unitary viewpoint (Ligh–Wall, Hagis) is subsumed.**
`σ(n) = 2σ*(n)` is equivalent to `σ#(n) = σ*(n)`, where `σ# = σ − σ*` is the non-unitary divisor
sum. Hagis characterised when `σ#(n)` is odd (`n = 2^a M²`). For `n` not a power of 2, `σ*(n)` is
even, so this parity information is implied by our exact 2-adic identity (Theorem 2.3 of the
paper), which determines `ν₂(σ(n)) − ν₂(σ*(n))` completely. Nothing new arises here. We record it
so that the route is closed.

**Route 6: polynomial analogue (no new solutions in range; an `x`-adic identity).**
In `F_q[x]` both `σ(P^e)` and `σ*(P^e) = 1 + P^e` are monic of the same degree. So
`σ(A) = c·σ*(A)` forces `c = 1`: the analogue of A063880 itself is empty, and the meaningful
analogue is "`σ(A) = σ*(A)` implies `A` squarefree".
* Exhaustive check over `F₂` (`scripts/poly_F2_sigma_usigma.py`): no non-squarefree solution
  * with irreducibles of degree `≤ 6`, exponents `≤ 8` and `≤ 3` components, or
  * with degree `≤ 4`, exponents `≤ 7` and `≤ 4` components.
* Over `F₂`, the analogue of the 2-adic identity is an `x`-adic identity. Write
  `t_P = v_x(1+P)` and use the characteristic-2 identity `1 + P^{2^s m} = (1 + P^m)^{2^s}`. Then a
  solution must satisfy

  `Σ_{e odd} t_P (2^{ν₂(e+1)} − 2) = Σ_{e even} t_P 2^{ν₂(e)}`,

  and the same holds at `x + 1`.
* This is the same "budget" structure as Lemma C. So the polynomial problem is a genuine model of
  the integer one, and possibly a fully solvable one. It is a candidate for a separate short
  note.

**Route 4: `|F| = 2` solutions at infinity (new partial theorem, pure proof).**
Take target `T = 2` (odd primes) and `F = {p^e, q^f}`.
* If `e` and `f` are both even, then `W(F) = −2 < 1 + |S|`, which is impossible by Lemma C.
* *Theorem.* If `f` is even and `1 + q^f < p^{13/2}/6`, there is no solution at infinity.

*Proof.* We follow the `|F| = 1` argument (`A063880-F1-impossibility.md`), keeping `q^f` exact and sending `p^e` to its
limit.
1. *2-adic lower bound.* Lemma C gives `ν₂(e+1) = 3 + Σ_S ν₂(s−1)`, so `e+1 ≥ 2^{n+3}` for the
   crossing index `n ≤ |S|`.
2. *Setup.* Put `b = 2(p−1)(1+q^f)` and `a = pσ(q^f)`. Then `a` is odd because `f` is even, so
   every `D_k = bΦ_k − aK_k` is odd and hence non-zero. This replaces the separate
   non-degeneracy argument.
3. *Positivity.* `D₀ = b − a > 0`, because `r(q,f) < 2(p−1)/p` (check `p = 3` and `p ≥ 5`
   separately).
4. *Upper bound.* The sharp tail-product lemma with `B = b` and `c₀ ≥ 1/(a+1)` gives
   `p^{e+1} − 1 < (p+1)(13p²(1+q^f)²)^{2^{n−1}}`.
5. *Contradiction.* By step 1, `p^{e+1} − 1 ≥ p^{16·2^{n−1}} − 1`. This is larger than the bound
   in step 4 whenever `26(1+q^f)² < p^{13}`. ∎

What remains for `|F| = 2`:
* `(odd, even)` with `q^f ≳ p^{6.5}`;
* `(odd, odd)`. Here `a` is even, so parity no longer gives non-degeneracy and a `p`-adic
  substitute is needed.

**Route 3: sparsity of exceptional cores (plan; no theorem yet).**
Goal: `#{exceptional cores ≤ x} = O(x^{1/2 − δ})`.
* A one-step argument does not suffice. It uses the largest squared prime `p` (`p²+1` needs a
  large primitive factor absorbed by `σ` of a smaller component), and it gives no power saving:
  powerful numbers whose primes are all `≤ x^{1/4}` already form a positive proportion of
  `√x`.
* A saving needs the full closure condition. Every primitive prime of every `1 + p^e` must be
  absorbed, which is a Pratt-tree condition. It must then be counted with a Ford-type
  "downward-closed prime set" bound, as in the 2026 Subbarao–Warren bounded-box paper. This is
  the next substantial project. It is the right tool for a uniform-in-`k` theorem.

## 24. Solutions at infinity for all `|F|`: the concentrated-weight theorem and the dichotomy

Target `T = 2`, odd primes. For a solution at infinity `(F, S)` with `m = |S| ≥ 1`, define the
**2-adic weight** of `q^f ∈ F` by `w(f) = ν₂(f+1) − 1` for odd `f`, and `w(f) = −1` for even `f`.
Lemma C says

  `Σ_{F} w(f) = 1 + Σ_{S} ν₂(s−1)  (≥ 1 + m)`.

Call `q^f` a **carrier** if `w(f) ≥ 1`, i.e. `f ≡ 3 (mod 4)`.

**Lemma (parity non-degeneracy for any limit set).** Let `L` be a nonempty set of carriers, and
let `E_{F∖L} = #{q^f ∈ F∖L : f even}`. Replace each `p^e ∈ L` by its limit `p/(p−1)`, keep the rest
of `F` exact, and write the resulting target for the `S`-part in lowest terms as `b/a`. Suppose

  `Σ_{q^f ∈ F∖L} max(w(f), 0) < 1 + E_{F∖L} + Σ_{p ∈ L} ν₂(p−1)`   (equivalently `Σ_{F∖L} w(f) < 1 + Σ_L ν₂(p−1)`).   (★)

Then `a` is odd, `b` is even, and every crossing defect `D_k = bΦ_k − aK_k` (for all `k ≥ 0`,
including `D₀ = b − a`) is odd, hence non-zero.

*Proof.* Write the reduced factors as `r(q,f) = σ'_q / B'_q` for odd `f` (with `B'_q` odd and
`ν₂(σ'_q) = max(w(f), 0)`), and `r(q,f) = σ'_q / (2 B'_q)` for even `f` (with both `σ'_q = σ(q^f)`
and `B'_q = (1+q^f)/2` odd). Before cancellation, the numerator of `b/a` has `2`-adic valuation
`1 + E_{F∖L} + Σ_L ν₂(p−1)` while the denominator has `2`-adic valuation `Σ_{F∖L} max(w(f), 0)`.
Strict inequality (★) says `ν₂(denom) < ν₂(numer)`, so after reduction to lowest terms `a` is odd
and `b` is even. Since `K_k` is odd for all `k ≥ 0` and `b` is even, `D_k = bΦ_k − aK_k` is always
odd, hence non-zero (in particular `D₀ = b − a ≠ 0`). ∎

**Theorem (concentrated weight; uniform in `|F|`).** Let `L` satisfy (★). Put
`Π = ∏_{F∖L}(1+q^f)`, `P = ∏_L p`, `p₊ = max_L p`, `h = min_{p^e∈L} p^{e+1}`, and
`t = min_{p^e∈L} ν₂(e+1)`. Then, with an absolute constant `C`,

  `h − 1 < 2|L|(p₊+1)·(C·1.5^{|F|}·P²·Π²)^{2^{m−1}}`,  while  `h ≥ 3^{2^{t}}`.

Hence there is **no** solution at infinity whenever
`2^{t} · log 3 > 2^{m−1} · log(C·1.5^{|F|}P²Π²) + log(2|L|(p₊+1))`.

*Proof.*
* By the Lemma above, `D₀ = b − a` is odd, so `D₀ = 0` is impossible (equivalently, `(F∖L, L)`
  cannot be an exact solution at infinity because (★) violates Lemma C for `(F∖L, L)`).
* The case `D₀ < 0` gives `h − 1 ≤ 2|L|(p₊+1)b` directly.
* The case `D₀ > 0` is the crossing argument. The Lemma above gives non-degeneracy for all `k ≥ 1`,
  and the sharp tail-product lemma bounds `Φ_n` with `B = max(b, 8)` (satisfying `B ≥ 8` and
  `D_k/(bΦ_k) ≥ 1/(BΦ_k)`) and `c₀ ≥ 1/(a+1)`. The upper end uses
  `∏_L(1+η_p) − 1 ≤ 2|L|·max η_p ≤ 2|L|(p₊+1)/(h−1)` (when `|L|·max η_p ≤ 1/2`; otherwise
  `h − 1 < 2|L|(p₊+1)` already holds). ∎

**Corollary (single carrier, every `|F|`).** Suppose `F = {p^e} ∪ F'`, where `p^e` is the only
carrier, and let `E` be the number of even exponents in `F'`. Then `ν₂(e+1) ≥ m + 2 + E`, and there
is no solution at infinity as soon as

  `18 · 1.5^{|F'|} · ∏_{F'}(1+q^f)² ≤ p^{2^{3+E} − 3}`.

This contains the `|F| = 1` theorem and the `|F| = 2` partial theorem of §23. The allowed size of
the rest of `F` grows **doubly exponentially** in the number of its even exponents.

### The dichotomy: why a plain induction on `|F|` cannot close

The total 2-adic weight `1 + Σ_S ν₂(s−1) ≥ 1 + m` must be carried by the carriers in `F`.
* **Concentrated weight.** Some carriers have weight `≳ m`. Their exponents are then
  `≥ 2^{m}`, so they are *near limits*. The theorem above excludes this regime, uniformly in
  `|F|`, because their heights beat the doubly exponential Heath-Brown bound `X^{2^{m−1}}`. This is
  the "limit" mechanism. Its base cases are `|F| = 0` (parity), `|F| = 1` (Gemini), and `|F| = 2`
  with one even exponent (§23).
* **Spread weight.** The weight is spread over many carriers of small weight (for example many
  cubes, `e = 3`, `w = 1`). Then **no exponent is large**. Every component is a genuinely finite
  factor, and the equation is a fixed-shape Lehmer/odd-perfect-type equation in many primes.
  * Heath-Brown's method gives finiteness for each fixed size, but not non-existence.
  * Compactness (Pollack's limit argument) gives the same: limits of spread configurations can
    be genuine solutions, so the induction is circular.
  * This is the **same regime** as the zero-drift counterexample heuristic (exponents in
    `{2, 3}`).

**Conclusion.** The "limit" half of 2a is now settled uniformly in `|F|`: near-limit
configurations are impossible. What remains of 2a is exactly the spread-weight, bounded-exponent
regime. That regime is where the conjecture itself is hardest, and it is where actual
counterexamples, if any, would live. Any further progress there needs a new arithmetic input
(cyclotomic absorption / Zsigmondy counting, §§20–22), not a better limit argument.

## 25. Attempt to construct an odd counterexample in the spread-weight regime (negative so far)

**Setup.** We follow the zero-drift heuristic (`A063880-counterexample-heuristic.md`). Take hits
`(p, 2)` and `(q, 3)` with `p, q` odd primes such that `Φ₄, Φ₃, Φ₆` at the prime are
`B`-smooth. Here `r(p,2) = Φ₃(p)/Φ₄(p)` and `r(q,3) = Φ₄(q)/Φ₆(q)`. We want a 0/1 choice, with at
most one exponent per prime, such that every odd prime's valuation cancels and
`#(e=3) − #(e=2) = 1`. The core `n = ∏ p^e` would then be an odd counterexample, since `R(n)`
does not involve the bases' own valuations.

**What was run.**
* The sieve `a063880_sieve_fast.c` was run on the user's machine and in the cloud.
  * `X = 10⁹`, `B = 25000`: 6753 hits.
  * `X = 2·10¹⁰`, `B = 25000`: 7528 hits.
  * So enlarging `X` adds few columns: smoothness of `p²` becomes rare.
* `scripts/a063880_cex_build_matrix.py` builds the exact valuation matrix and prunes it. It drops
  hits containing a prime that occurs only once, or only with one sign. The result is **7291
  columns × 1983 rows**.
* `scripts/a063880_cex_cpsat.py`: OR-tools CP-SAT with exact equality constraints. **About 30
  minutes on 2 cores found no feasible point** (stopped). Long runs on the user's VM were not
  possible, because background processes are killed when each call ends.

**Structural remarks (rigorous).**
1. *Decoupling modulo 12.* A prime `ℓ` divides some `x²+1` only if `ℓ ≡ 1 (mod 4)`, and divides
   some `x² ± x + 1` only if `ℓ = 3` or `ℓ ≡ 1 (mod 3)`. So the rows split into three groups:
   * `ℓ ≡ 5 (mod 12)`: Gaussian (`Φ₄`) only;
   * `ℓ = 3` and `ℓ ≡ 7 (mod 12)`: Eisenstein (`Φ₃/Φ₆`) only;
   * `ℓ ≡ 1 (mod 12)`: both.

   Primes `ℓ ≡ 11 (mod 12)` never occur. The system is a Gaussian norm equation and an Eisenstein
   norm equation, coupled only through `ℓ ≡ 1 (mod 12)`.
2. *No primitive parametric families.* If `f_j(t)` are polynomials and `∏ r̃(f_j(t), e_j) ≡ 2`
   identically, then as `t → ∞` every non-constant factor tends to `1`, so the constant factors
   alone must already multiply to `2` while the non-constant factors multiply identically to `1`.
   Polynomial identities, such as the telescoping `Φ₃(x) = Φ₆(x+1)` or `Φ₄(t)Φ₄(t+1) = Φ₄(t²+t+1)`,
   can only pad an existing solution with identically-1 blocks. They cannot create one. Moreover,
   every such identity with odd linear arguments is impossible 2-adically: a product of `j ≥ 2`
   Gaussian integers `x + i` with `x` odd is divisible by `2`, but `h + i` with `h` odd is not.
3. *Why generic solvers fail.* The system is a sparse multi-row 0/1 "market split" problem.
   Branch-and-bound and CP-SAT are known to fail on such problems far below this size. Lattice
   methods (Aardal–Lenstra) are the standard tool, but dimension about 7000 is out of reach.

**Status.** No counterexample was found. The heuristic expectation of many solutions at
`B ≈ 25000` remains untested by any method able to find them. A serious attempt would need one
of the following:
* exploiting the Gaussian/Eisenstein structure: building cancellation blocks directly from
  factorisations in `Z[i]` and `Z[ω]` rather than from integer valuations;
* large-prime variation, in which hits with one prime `> B` are paired as in factoring sieves;
* lattice reduction on the `ℓ ≡ 1 (mod 12)` coupling block after solving the decoupled parts.

## 26. Spread regime: cyclotomic absorption and ℓ-adic balances (what can and cannot be counted)

Setting: an odd core `n = ∏ p^e` with `R(n) = 2`, i.e. `∏σ(p^e) = 2∏(1+p^e)`.

**Absorption lemma (rigorous).** Fix a component `p^e` and let its reduced numerator and
denominator be `σ' = σ(p^e)/(p+1)^{e mod 2}` and `B' = (1+p^e)/(p+1)^{e mod 2}` (cancelling the
common factor `Φ₂(p) = p+1` when `e` is odd). For any odd prime `ℓ ∤ 2p` with `d = ord_ℓ(p)`:
* `ℓ | B'` iff `ν₂(d) = ν₂(e)+1`, the odd part of `d` divides `e`, and (when `e` is odd) `d ≠ 2`;
* `ℓ | σ'` (for `ℓ ∤ e+1`) iff `1 < d | e+1` and (when `e` is odd) `d ≠ 2`;
* The same odd prime `ℓ` never divides both `σ'` and `B'`, by the `Φ_m/Φ_n` coprimality used in
  §20 (equivalently `gcd(σ', B') = 1`, via `p B' − (p−1) σ' = 1` for odd `e` and
  `gcd(p^{e+1}−1, p^e+1) = 2` with `σ(p^e)` odd for even `e`).

Hence every odd prime `ℓ` of `B'` must be *absorbed* by `σ'` of some other component, and vice
versa. Zsigmondy's theorem supplies, for each `p^e` (writing `δ = e mod 2`):
* at least `τ(e+1) − 1 − δ` distinct odd primes of `σ'` (orders `d | e+1`, `d ≥ 3` when `e` is odd
  and `d ≥ 2` when `e` is even, with no Zsigmondy exception for `d ≥ 3` and odd `p`);
* at least `τ(2e) − τ(e) − δ` distinct odd primes of `B'` (for odd `e`, this is `τ(e) − 1`,
  matching §20).

Each of these needs a partner.

**ℓ-adic balance identities (rigorous).** For every odd prime `ℓ`, comparing valuations gives
`Σ_p c_ℓ(p,e) = 0`, where `c_ℓ(p,e) = ν_ℓ(σ(p^e)) − ν_ℓ(1+p^e)`. For `ℓ = 3`:
* `p ≡ 1 (mod 3)`: `c₃ = ν₃(e+1)`.
* `p ≡ 2 (mod 3)`, `e` odd: `c₃ = ν₃(e+1) − ν₃(e)`.
* All other cases, including `p = 3`: `c₃ = 0`.

So, together with the 2-adic identity:

  `Σ_{p≡1(3)} ν₃(e+1) + Σ_{p≡2(3), e odd} (ν₃(e+1) − ν₃(e)) = 0`.

The left side is a sum of non-negative terms plus terms that are negative only when `3 | e`
with `e` odd.

*Zero-drift family (exponents in `{2,3}`).* Write `A₁, A₂` for the numbers of components with
`e = 2` and `p ≡ 1, 2 (mod 3)`, and `C₁, C₂` for those with `e = 3`. Count the prime 3 separately.
Then:
* the 2-adic identity gives `C₁ + C₂ − A₁ − A₂ = 1` (prime 3 adjusts this by its own exponent);
* the 3-adic identity gives **`A₁ = C₂`**;
* hence **`C₁ = A₂ + 1`**, up to the prime 3.

These are exact counting laws for any counterexample in the spread regime.

**Why "Zsigmondy counting" does not bound the number of carriers.** The absorption requirement
is about *which* component absorbs each primitive prime, not *how many* components there are. A
single large value `σ(q^f)` or `1+q^f` can contain arbitrarily many primes. So the `τ(·)`-many
Zsigmondy primes of one component can all be absorbed by one partner. Counting by size is
tautological: the equation already balances total logarithms. The local identities above are
linear laws on residue-class counts. Each is satisfied by configurations of any size. So:
* No lower bound on the number of carriers follows from Zsigmondy counting plus `ℓ`-adic
  balances alone. A single carrier of weight `1 + #even` is compatible with all of them. Its
  large-weight version is excluded only by the concentrated-weight theorem (§24), which uses
  archimedean information.
* The only known way to get "at least `k` primes" statements is the factor-chain/branching
  method of Ochem–Rao: start from the forced small primes and follow absorption chains, with a
  computer certificate. Our "odd cores have at least 6 primes" is of this type. Pushing it
  further, to the regime where the concentrated-weight theorem takes over, is the realistic
  continuation. It is computational, as it is for odd perfect numbers.

**Net result of this round.**
* Rigorous: the absorption lemma, the general `ℓ`-adic balance, and the counting laws
  `A₁ = C₂` and `C₁ = A₂ + 1` for the zero-drift family.
* Negative but precise: carrier-count lower bounds cannot come from counting alone.

## 27. Tightening `k = 3` even cores: cross-divisibility, mod-`q_i` congruences, and `592 → 21` (`a ≥ 280`)

We strengthen the exact rational `k = 3` polytope certification (`scripts/a063880_k3_exact.py`) in
two ways (full details in `docs/A063880-explicit-structure.md`):

1. **Cross-divisibility theorem (rigorous).** For every permutation `(i₁, i₂, i₃)` of `{1, 2, 3}`,
   write `K_{i₃} = N A_{i₁} A_{i₂} / B_{i₃} = (N+3) B_{i₁} B_{i₂} / A_{i₃} ∈ Z_{>0}` and
   `c_{i₃} = q_{i₃} B_{i₃} − (q_{i₃}−1) A_{i₃} ∈ {1, q_{i₃}+1}`. Then
   `B_{i₂} Q_{{i₁},{i₃},{i₂}} + q_{i₃} N A_{i₁}(A_{i₂} − B_{i₂}) = K_{i₃} c_{i₃}`.
   Since `B_{i₂} ≡ 1 (mod q_{i₂})` and `q_{i₂} | (A_{i₂} − B_{i₂})`, we obtain
   **`q_{i₂} | (K_{i₃} c_{i₃} − Q_{{i₁},{i₃},{i₂}}) ≠ 0`** unconditionally (equality would force
   `(B_{i₂}−1) K_{i₃} c_{i₃} + q_{i₃} N A_{i₁}(A_{i₂} − B_{i₂}) = 0`, a sum of positive integers).
2. **Mod-`q_i` defect congruence theorem (rigorous).** For any partition `(F, S, L)` and `i ∈ F`,
   `A_i ≡ B_i ≡ 1 (mod q_i)` gives `q_i | (Q_{F,S,L} − Q_{F∖{i},S,L∪{i}})`. This difference is
   unconditionally nonzero in three families:
   * `L = ∅, F ≠ ∅, S ≠ ∅` (equality forces `1 + (A_i−B_i)/(A_i(B_i−1)) = ∏_S (1+α_s)^{-1}`,
     impossible since LHS `> 1 >` RHS);
   * `|F|=|S|=|L|=1` with `e_i ≡ 3 (mod 4)` (parity: `Q_{{i},{s},{ℓ}}` is even while
     `Q_{∅,{s},{i,ℓ}}` is odd);
   * `|F|=|S|=|L|=1` with even `e_i ≥ 4` (equality forces `q_i^{e_i−1} | N`, contradicting
     `q_i ≥ N/3` for all `N ≥ 7`).
3. **Sharp explicit threshold `a ≥ 280`.** For all `a ≥ 13` (`N ≥ 16383`, `q_i ≥ 5461`), every
   prefactor above is `< 6.01 < C₃^{sharp} := 7`, giving `ε < 1/100` for all **`a ≥ 280`**
   (down from `a ≥ 434`). Running `scripts/a063880_k3_exact.py` in pure `Fraction` arithmetic
   excludes **571 of 592** patterns (eliminating `(2,2,15)`, `(2,6,15)`, `(2,7,13)`, `(2,7,17)`,
   `(2,8,15)`, `(2,11,11)` beyond the previous 27), leaving **at most 21** surviving patterns
   (with the same **6 balanced** patterns at `(1, 1, 1)`). At coarser margins: `a ≥ 56` (`ε = 1/20`)
   leaves at most 27 patterns, and `a ≥ 28` (`ε = 1/10`) leaves at most 34 patterns.

## 28. Route 3 (unconditional, all `k`): sub-exponential sparsity of exceptional cores

Full proof in `docs/A063880-sparsity.md`, audited by `scripts/a063880_verify_sparsity.py`.

Let `E(x) = #{n ≤ x : n powerful, R(n) = σ(n)/σ*(n) ∈ Z_{≥2}}` count all powerful cores up to `x`
with any integer ratio `≥ 2` (covering both A063880 and the unified conjecture uniformly in `k`).
Recall there are `∼ (ζ(3/2)/ζ(3)) x^{1/2}` powerful numbers `≤ x`.

* **Theorem 1 (elementary, self-contained).**
  `E(x) ≤ x^{1/2} exp(−(1/2 − o(1)) √(log x log log x))`.
  *Mechanism:* For fixed `e ≥ 2`, `q ↦ r(q,e)` is strictly decreasing (via the exact derivative
  identity `(1+t^e)^2 f_e'(t) = Σ_{k=1}^{e−1} k t^{k−1}(1 − t^{2(e−k)}) > 0`). Hence removing the
  largest prime power `q^e > y` determines `q` uniquely from `(n/q^e, c, e)` (`c ≪ log log x`),
  leaving `≪ (x/y)^{1/2} log x log log x` cores; the remaining cores are `y^{1/2}`-smooth powerful
  numbers. Balancing at `y = exp(√(log x log log x))` gives exponent `1/2`.
* **Theorem 2 (mod-12 decoupling + dimension-2 Selberg sieve upgrade).**
  `E(x) ≤ x^{1/2} exp(−(1/√2 − o(1)) √(log x log log x))`.
  *Mechanism:* Decompose `n = u² m` (`u` odd squarefree, `m` cubefull on odd primes). By quadratic
  reciprocity, `D₅(u) = ∏_{p|u} (p²+1)_{(5)} | σ(m)` and `D₇(u) = ∏_{p|u} (p²+p+1)_{(7)} | c σ*(m)`.
  A dimension-2 Selberg sieve (with Hensel root count `2^{ω(A)+ω(B)}`) bounds the weighted prime
  sum `Σ_{p≤z} p^θ / (p (A_p B_p)^σ) ≪ 1 + z^{θ/2} + z^θ/(θ (log z)²)` uniformly for `σ = 1/24`.
  Inside the sum over `m ≤ z⁶`, the factor `m^{−1/2 + θ/2 + 2σ}` summed over cubefull-odd `m` has
  exponent `−13/12 + o(1) < −1` and converges to `O(1)`. Balancing at `z = exp((1/√2)√(log x log log x))`
  boosts the exponent by `√2×`.
* **Why `O(x^{1/2 − δ})` remains open.** For fixed `k` and `z = x^{1/(2k)}`, products of `k` primes
  `p_i ∈ [z/2, z]` with `(p_i²+1)_{(5)} = (p_i²+p_i+1)_{(7)} = 1` still number `≍ x^{1/2}/(log x)^{2k}`.
  Unlike odd/unitary perfect numbers (where `n | σ(n)` or `n | σ*(n)`), `n` divides neither side of
  `σ(n) = 2σ*(n)`, so a true power saving requires controlling the global `ℓ ≡ 1 (mod 12)` bipartite
  absorption graph across all `k` components.

## 29. Exact elimination of all `k = 3` even cores with `a ≤ 15` (all exponents `≥ 2`)

Full details in `docs/A063880-k3-small-a-and-233.md`; exact zero-floating-point certifier in
`scripts/a063880_k3_small_a.c` (compiled with `-O3 -Wall -Wextra -Werror -fopenmp -lgmp`).

* **Tail-pinning exact certification:** For fixed `N = 2^{a+1} − 1` and `T = (N+3)/N`, any fixed
  `(q₁, e₁, q₂, e₂)` with `P = r(q₁,e₁)r(q₂,e₂) < T` pins `q₃` to the **unique odd integer** in
  `{⌊V/Δ⌋, ⌊V/Δ⌋ + 1}` (`U/V = T/P`, `Δ = U − V`), and resolves all `e₃ ≥ 2` in `O(1)` via the exact
  identity `(q₃ V − (q₃ − 1)U) q₃^{e₃} = (q₃ − 1)U + V`. Recursive branch-and-bound on `(e₁, e₂)`
  refines every infinite tail until `lo ≥ T` or `q₃^max − q₃^min ≤ 2`, resolving every prime candidate
  `q₃` across all `(e₁, e₂, e₃) ∈ Z_{≥2}³` in exact GMP arithmetic.
* **Result:** Self-tested on planted solutions and cross-checked on `a = 2, 3` against
  `scripts/a063880_target.py`. All `a ∈ {2, ..., 12}` (`N ≤ 8191`) finish in **3.6 s**, `a ≤ 14` in
  **23.7 s**, and `a = 15` (`N = 65,535`, 40.7M pairs, 324.3M `u128` nodes, 231,101 GMP fallbacks,
  18.88M tail-pinned triples) in **84.7 s** on 2 cores, with **0 solutions**.
* **Consequence:** Every `k = 3` even core satisfies **`a ≥ 16`** (`N ≥ 131,071`, `q_i ≥ 43,691`),
  making the sharp constant `C₃^{sharp} = 7` of §27 **unconditional** for all `k = 3` even cores.

## 30. Universal second-prime bound and cyclotomic prime-class obstructions for `(2, 3, 3)` and all `k = 3`

Full proofs in `docs/A063880-k3-small-a-and-233.md`, audited by `scripts/a063880_verify_k3_algebraic.py`.

1. **Universal second-prime bound (`q_mid < N(N + 3)`):** For every `k = 3` even core with `a ≥ 4`
   (unconditional by §29), `3 q_i − N ≥ 2` when `e_i = 2` (since for odd `a ≥ 5`,
   `N/3 = (2^m − 1)(2^m + 1)/3` is composite) and `3 q_i − N − 3 ≥ 2` when `e_i ≥ 3`. Hence
   `|Q_{{i},∅,{j,k}}| ≥ 2 q_i^{d_i − 1}` and `min(q_j, q_k) < N(q_i + 1)` for every `i`, giving
   **`q_mid < N(N + 3) ~ N²`** unconditionally and tightening `(2, 3, 3)` from `(N, N³, N^{9/2})`
   to **`(N, N², N^{7/2})`**.
2. **Mod-12 decoupling, 3-adic LTE, and barrier for `(2, 3, 3)`:** The exact reduced equation
   `(2^{a+1}−1)(q₁²+q₁+1)((q₂²+1)/2)((q₃²+1)/2) = (2^a+1)((q₁²+1)/2)(q₂²−q₂+1)(q₃²−q₃+1)` only
   involves `Φ₃, Φ₄, Φ₆`, forcing `(2^{a+1}−1)_{(11)} = (2^a+1)_{(11)} = 1`, exact 5- and 7-mod-12
   decoupling, and (for odd `a`) `9 ∤ a` and `27 ∤ (a + 1)`. This eliminates **72 of 106 values
   (67.9%)** of `a ∈ [15, 120]`, while Mersenne-prime values `a = p − 1` (`M_p ≡ 7 mod 12`,
   `2^{p−1}+1` all `1 mod 4`) show that purely local/cyclotomic prime constraints on `a` cannot
   eliminate `(2, 3, 3)` for every `a`.
3. **First unconditional infinite families of `a` with zero `k = 3` even cores (all exponents):**
   For `a ≥ 280`, every prime `ℓ > 13` with `ℓ ≢ 1 (mod 3, 4, 5, 7, 11, 13)` (12.89% of all primes:
   `47, 59, 83, 107, 167, 179, ...`) is forbidden from dividing `(2^{a+1}−1)(2^a+1)` across **all
   21** surviving `k = 3` patterns simultaneously. Hence no `k = 3` even core exists for any `a ≥ 280`
   in `a ≡ 22 (mod 23)`, `a ≡ 29, 57 (mod 58)`, `a ≡ 41, 81 (mod 82)`, etc. (eliminating **565 of
   1,721 = 32.8%** of `a ∈ [280, 2000]` using only `ℓ ≤ 50,000`, and **42.4%** for all 6 balanced
   patterns via `ℓ = 23` etc.).

