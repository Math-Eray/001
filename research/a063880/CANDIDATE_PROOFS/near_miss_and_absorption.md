# Near-miss elimination and absorption lemmas (session 2026-12-02)

Status: **PAPER_PROOF (self-checked)**; NM was tested numerically on 20,000 random instances (`scripts/nm_check.py`), with
margin `max p^{e−2}/(3AB) ≈ 6·10⁻⁵` on random samples. Targeted cases are much tighter (audit): `(p,e,s) = (3,3,7)`
gives `1/15`, and `(7,5,191)` gives `0.008`. Not yet independently audited, not in Lean.

Notation: `σ_p = σ(p^e) = (p^{e+1}−1)/(p−1)`, `u_p = 1 + p^e`, `r(p,e) = σ_p/u_p`.

Basic fact (F): for odd `e`, `gcd(σ_p, u_p) = p+1`; for even `e`, `gcd(σ_p, u_p) = 1`. In both cases `gcd(σ_p, u_p) | p+1`.
*Proof.* `p^{e+1}−1 = p·u_p − (p+1)`, so `gcd(p^{e+1}−1, u_p) = gcd(p+1, u_p)`, and `σ_p | p^{e+1}−1`. For odd `e`,
`p+1 | u_p` and `p+1 | σ_p`. For even `e`, `σ_p` is odd and `u_p ≡ 2 (mod p+1)`, so `gcd(p+1, u_p) | 2`; the gcd with
`σ_p` is then 1. ∎

## Lemma NM (near-miss elimination for a last pair "exact + Euler")

Let `U = A/B > 1` be in lowest terms. Let `p, s` be distinct primes and `e ≥ 2`, with
  `r(p,e) · s/(s−1) = U`.
Then **`p^{e−2} < 3AB`**. More precisely, `p^e ≤ A(p−1) + B + g(p−1)`, where `g = gcd(A u_p, B σ_p) ≤ AB(p+1)`.

*Proof.* `s/(s−1) = U/r(p,e) = A u_p/(B σ_p)`. Since `s/(s−1)` is in lowest terms,
`A u_p = g s` and `B σ_p = g (s−1)` with `g = gcd(A u_p, B σ_p)`, so `A u_p − B σ_p = g`.

Multiplying by `p−1` and expanding:
  `A(p^e+1)(p−1) − B(p^{e+1}−1) = g(p−1)`.
This rearranges to
  (★) `p^e · L = A(p−1) + B − g(p−1)`, where `L := Bp − A(p−1) = B − D(p−1)` and `D = A − B`.

`L ≠ 0`. Otherwise `U = p/(p−1)` and `s/(s−1) = (p/(p−1))/r(p,e) = 1 + (p+1)/(p^{e+1}−1)`. That forces
`s = p(p^e+1)/(p+1)`, which is divisible by `p` and larger than `p` (as `e ≥ 2`), so it is not prime.

Hence `p^e ≤ |RHS| ≤ A(p−1) + B + g(p−1)`. For the bound on `g`: since `gcd(A,B) = 1`,
`g | gcd(A, σ_p) · gcd(u_p, B σ_p)`, and `gcd(u_p, Bσ_p) ≤ gcd(u_p, B) · gcd(u_p, σ_p) ≤ B(p+1)` by (F). So `g ≤ AB(p+1)`.
Then `p^e ≤ A(p−1) + B + AB(p²−1) < 3ABp²`. ∎

**Why this is a near-miss eliminator.** At a search node whose remaining components are one exact `(p, e ∈ class)` and
one Euler prime, the classical window for the smaller remaining prime has width `≈ 2B/D`. That is enormous exactly
when the residual is extremely close to 1 (`D ≪ B`). NM replaces it, whichever of `p, s` is smaller, by `p < (3AB)^{1/(e−2)}`
with `e ≥ e_min(class)`. For a fixed `p`, the admissible exponents satisfy `e < 2 + log(3AB)/log p`, and then `s` is
determined (`s = A u_p / g`; check `A u_p − Bσ_p = g`). The cost is independent of `D`. It is useful when
`e_min(class) ≥ 4`. For `e ∈ {2,3}` it is weak; use instead the quadratic identities
  `e = 2`: `D p² − B p + (D − G) = 0`,  `e = 3`: `D p² − A p + (D − G) = 0`,  with `G = A u_p − Bσ_p`.
**Here `G` is the cross-gcd of the reduced fractions:** `G = A·d₁ − B·n₁` with `(n₁,d₁) = (p²+p+1, p²+1)` for `e = 2` and
`(p²+1, p²−p+1)` for `e = 3`. Then `G | AB`, as in Lemma A5. With the *unreduced* `σ_p, u_p` the `e = 3` identity is off
by a factor `p+1` (audit item 4). For fixed `G`, `p` is a root of a quadratic.

## Lemma G1 (global Liouville inequality for an exact component)

Let `T = a/b` and suppose `r(p,e) · R = T` with `R = X/Y`, where `X, Y` are positive integers (any representation,
reduced or not). Then
  **`p^e · Λ = bX + aY(p−1)` with an integer `Λ ≥ 1`**, hence `p^{e−1} < 2bX`.

*Proof.* Clearing denominators, `bXσ_p = aY u_p`. Multiply by `p−1` and expand: `p^e(bXp − aY(p−1)) = bX + aY(p−1) > 0`.
So `Λ := bXp − aY(p−1) ≥ 1`. Moreover `R > T(p−1)/p` (since `r(p,e) < p/(p−1)`) gives `aY(p−1) < bXp`, so
`p^e ≤ p^e Λ < bX(p+1) ≤ 2bXp`. ∎

*For F2 with T = 100/91:* `p^{e−1} < 182·σ(q^f)·∏_S s` and `q^{f−1} < 182·σ(p^e)·∏_S s`. The large-exponent prime power is
at most polynomial in the rest of the configuration. This is the quantitative core of the F1 proof, which combines it
with the crossing-index tail bound. The obstruction to extending it to F2 is that `σ(q^f)` sits in `X` (FAILURE_MEMORY F3, F4).

## Lemma L-abs (absorption of the largest Euler prime)

Let `r(p,e) r(q,f) ∏_{s∈S} s/(s−1) = a/b` (distinct primes, `S ≠ ∅`), and let `s* = max S` with `s* ∤ a` (audit item 6: `s* | b` only adds to the left side). Then
  **`s* | (1+p^e)(1+q^f)`**. Moreover, if `s* | 1+p^e` and `s* | σ(p^e)`, then `s* | p+1`.
For `T = 100/91` the lemma applies whenever `s* ≠ 5` (in particular for `s* ∈ {7, 13}`).

*Proof.* Take `v_{s*}` of the cleared equation `b σ_p σ_q ∏ s = a u_p u_q ∏ (s−1)`. On the left, `s*` contributes `1`, plus
`v(σ_p) + v(σ_q) ≥ 0`. On the right, `v(s'−1) = 0` for every `s' ∈ S`, since `0 < s'−1 < s*`. Also `v(a) = 0`, and `v(b) ≥ 0` is on the left.
So `v(u_p) + v(u_q) ≥ 1`. The last claim is (F). ∎

**Consequences.**
* `s*` is a prime factor of `p^e+1` or `q^f+1`. If `s* | p^e+1` (with `s* ∤ p+1`), then `ord_{s*}(p)` divides `2e` but not `e`, so `v₂(ord) = v₂(e) + 1` and
  `s* ≡ 1 (mod 2^{v₂(e)+1})`; for odd `e` this is vacuous.
* Search pruning: once all of `S` is chosen and only `E, F` remain, `p^e ≡ −1` or `q^f ≡ −1 (mod s*)`. This gives
  residue-class restrictions modulo a known prime, possibly a large one.
* Iterating (Track C, absorption chains): the odd part of `σ(p^e)` for `e + 1 = 2^{α+1} m` contains the `α` factors
  `p^{m 2^j} + 1` (`1 ≤ j ≤ α`). Together with the `j = 0` factor `p^m + 1`, their primitive prime divisors are `≡ 1 (mod 2^{j+1})`. **Correction (audit
  item 7):** `σ_p` sits on the same side as `b` in `b σ_p σ_q ∏ s = a u_p u_q ∏(s−1)`, so such an `ℓ` can only be absorbed by
  `a = 100` (only if `ℓ = 5`), by `u_q = 1+q^f`, or by some `s − 1`. It is **never** absorbed by `91`. A prime absorbed into `s−1` forces `s` larger than it, and that `s` must in turn
  be absorbed further up; the chain must end in `1+p^e`, `1+q^f` or `a`. Turning this into a counting contradiction
  for large `α` is **open** (obligation P-B3-5).

## Status of the uniform question (P-B3-1)

No uniform bound on `K` was obtained. What the certificates show (K ≤ 2 at 100/91, K ≤ 4 at T = 2): **no wide-window
(near-miss) node occurred at all**, even with `WCAP = 2·10⁵` (`scripts/open_diag.py`). These classes close by
archimedean pruning alone, so they reveal no arithmetic obstruction that generalises. The near-miss phenomenon starts
at K = 3 for 100/91 (see `COMPUTATION_CERTIFICATES/open_diag_*.txt`); NM, the quadratic identities and L-abs are the
tools aimed at it.

---

# Part II (later the same day): lemmas implemented in `f2_class_search.py`, driven by open-node diagnostics

The diagnostics in `scripts/open_diag.py` record, per node shape `(m, remaining labels, big?)`, the number of windows, their
total width and the open nodes. Output: `COMPUTATION_CERTIFICATES/open_diag_100_91_2_3*.txt`. For class (2,3) at 100/91 (K = 3)
the cost was dominated by:
1. `m=2`, remaining `{S,S}`, with a big component. 2,108 windows of total width `3.2·10⁸`, plus 241 open nodes.
   Example: `13^7 · 71^{≥79} · 12007 · s₁ · s₂`.
2. `m=2`, remaining `{F,S}`, exact, with class exponent `≥ 15`. 330 windows, total width `10⁸`.
3. (After fixing 1–2.) `m=2`, remaining `{S,S}`, exact, but `A` has more than 200 digits, so B1 could not factor it.
   125 open nodes.
4. (Remaining.) `m=2`, remaining `{X,S}` with a big component. 78 open nodes.

## Lemma SS2 (scale separation; two Euler primes remain, ≥ 1 big component)

Node: the chosen exact part and chosen Euler primes give the rational `C₀`. The big components `(p_j, e ≥ e_j)` (`j ∈ L`, `L ≠ ∅`)
contribute `r(p_j, e_j') = (p_j/(p_j−1))/(1+ε_j)` with `ε_j = (p_j+1)/(p_j^{e_j'+1}−1)`. The remaining primes `s₁ < s₂` satisfy `s₁ ≤ M`
(the exact window bound). Put `C := C₀ ∏_L p_j/(p_j−1)`, `V := T/C = v₁/v₂` in lowest terms, and
`ε_max := ∏_L (1 + (p_j+1)/(p_j^{e_j+1}−1)) − 1`.
Then every solution in the node satisfies `E₂ := ∏_{i=1,2} s_i/(s_i−1) = V(1+ε)` with `0 < ε ≤ ε_max`.

**Claim.** If `ε_max·V·v₂·M < 1` and `2·ε_max·V·v₂²·M² < 1`, then `s₁/(s₁−1) = V` exactly. Hence `s₁ = v₁`, which requires
`v₁ − v₂ = 1`; otherwise the node is empty.

*Proof.* Let `E₁ = s₁/(s₁−1) ≤ 2` and `t = 1/(s₂−1) > 0`, so that `E₁(1+t) = V(1+ε)`. Suppose `E₁ ≠ V`. The difference
`E₁ − V` has denominator dividing `v₂(s₁−1)`, so `|E₁ − V| ≥ 1/(v₂M)`.
* If `E₁ > V`: `E₁ − V = Vε − E₁t < Vε_max`, which contradicts the first inequality.
* If `E₁ < V`: `E₁ t = Vε + (V − E₁) > 1/(v₂M)`, so `s₂ − 1 < v₂ M E₁ ≤ 2v₂M`. Now `E₂ ≠ V` because `ε > 0`. The difference
  `E₂ − V` has denominator dividing `v₂(s₁−1)(s₂−1) < 2v₂²M²`, so `Vε_max ≥ Vε = |E₂ − V| > 1/(2v₂²M²)`, which contradicts
  the second inequality. ∎

**Refinement rule (preserves termination).** If SS2's inequalities fail and the window is wide (`> 10⁴`), refine the big
components instead of scanning the window. An exact child that has no big components left has only Euler primes
remaining, so it is decided by B1 or B1-2 below. Along the always-big branch every big exponent `→ ∞`, so `ε_max → 0`, while
`V`, `v₂` and `M` depend only on limits and `hi`, which are fixed. So SS2 applies after finitely many refinements.
Theorem 2's König argument is unchanged.

## Lemma B1-2 (factor-free decoding of two Euler primes)

If `s₁ < s₂` are primes and `s₁s₂/((s₁−1)(s₂−1)) = A/B` in lowest terms, then either
(i) `A = s₁s₂`, `B = (s₁−1)(s₂−1)`, and `s₁, s₂` are the roots of `x² − (A−B+1)x + A`; or
(ii) `s₁ | s₂ − 1`, `A = s₂`, and `s₁ = (A−1)/(A−1−B)`.

*Proof.* `A` divides `s₁s₂`, and `A > 1`. If `s₂ ∤ A`, then `s₂` cancels against `(s₁−1)(s₂−1)`. That requires `s₂ | s₁−1`,
which is impossible since `s₂ > s₁`. So `s₂ | A`. If also `s₁ | A`, there is no cancellation, which is case (i). Otherwise `s₁`
cancels, so `s₁ | s₂−1`, `A = s₂`, and `B = (s₁−1)(s₂−1)/s₁`. Then `A−1−B = (s₂−1)/s₁`, which is case (ii). ∎
Tested: 20,800 planted pairs (`scripts/test_b1_2.py`). It needs no factorisation, so it works for 200+-digit numerators.

## Lemma NM (Part I), in use

Used at `m=2` nodes `{X,S}` with no big component when `e_min(class X) ≥ 4`: enumerate `p ≤ (3AB)^{1/(e_min−2)}`, and for
each `p` only the exponents `e` with `p^{e−2} < 3AB`; `s` is then determined. Every wide `{F,S}` exact window in the
diagnostic was closed this way.

## SKETCH (not a lemma; audit item 10) for the remaining shape `{X,S}` + big (open obligation P-B3-6)

Write the node as `r(x,f)·s/(s−1) = V(1+ε)`, with `V = v₁/v₂` known and `0 < ε ≤ ε_max` coming from the big components.
Set `W₀ := V/r(x,f)` and `N := s·Δ + v₁u_x`, where `Δ := v₂σ_x − v₁u_x`.
Then `N = ε v₁ u_x (s−1) > 0` and `s − 1 ≥ 1/(v₂σ_x W₀ ε)`. Case analysis on the sign of `ε(s−1) − 1`:
* the value `0` is excluded for a single big component (it would make `s = p(p^e+1)/(p+1)` composite);
* both other cases force `x^f ≳ ε^{−1/2}/poly(v₁,v₂)`.

So **the second exact component must have comparable logarithmic size to the big one**. This is a structural constraint,
not a contradiction. Closing this shape needs either a two-scale version of NM with explicit constants or L-abs
(`s* | (1+p^e)(1+x^f)`) combined with this size constraint.

## Soundness bookkeeping

SS2, B1-2 and NM each prune only nodes proved empty, or replace an enumeration by an exact equivalent. Each was checked
against planted solutions, with lemmas on and off (`LEMMAS=0/1`); identical solutions were found in 5 planted
instances. A sixth (K = 3, target ≈ 1.48) timed out in both modes with an earlier code version; see
`COMPUTATION_CERTIFICATES/regression_lemmas.txt` for the rerun and for the K ≤ 2 / K ≤ 4 regression.

## Second independent audit (2026-12-02)

A fresh referee agent checked this file and the code (`REVIEW_REPORTS/audit_near_miss.md`). It found no FATAL issue.
* NM, (F), G1, L-abs, SS2, B1-2 and the e = 2 identity are confirmed.
  * SS2: 766,818 brute-force near-miss solutions, with no counterexample.
  * B1-2: all 79,800 prime pairs below ≈ 2,750.
  * NM: about 37.8k targeted cases.
* The code blocks implement exactly the proved statements.
* Fixes applied above: items 3, 4, 6, 7 and 10.
* Item 12: with two big components, the SS2-refinement path can hit `MAXREF`. Such nodes are reported INCONCLUSIVE, so this
  is never unsound. The König termination argument for the idealised procedure is unaffected.

---

# Part III: the residue of the T = 2, K = 5 runs is a single explicit near-miss

`run_T2_1_5` and `run_T2_2_4` (classes (1,5) and (2,4), `T = 2`, `K = 5`) traversed their whole trees. They left **5 and 4 open
nodes** (`COMPUTATION_CERTIFICATES/open_nodes/T2_1_5.json`, `T2_2_4.json`). Every one of them has the same chosen part:
Euler primes `{3, 19, 103, 1399}` and the prime `5` as an exact component with `e ∈ {31, 63, 95, 191}` or a big class. The
remaining part is either `{x^f exact, s Euler}` or `{s₁, s₂}` together with a big exponent at 5.

**Near-miss identity (exact):**
  `3/2 · 5/4 · 19/18 · 103/102 · 1399/1398 = 13689215/6844608 = 2 − 1/6844608`,
so the limit residual is `U₀ = 13689216/13689215 = 1 + 1/n`, with `n = 13689215 = 3·5·19·103·1399`.

Consequences for any solution inside these nodes (`ε` = slack of the 5-component, which is `> 0`):
* `(1+δ_x)(1 + 1/(s−1)) = (1 + 1/n)(1+ε)`, with `r(x,f) = 1+δ_x` and `δ_x ∈ (1/(x+1), 1/(x−1))`. So `min(x, s) ∈ [≈n, ≈2n]`.
* Liouville at the limit: `r(x,f)·s/(s−1) − (1+1/n) = N/(n(1+x^f)(s−1))`, where `N` is a positive integer. Since this
  difference equals `(1+1/n)ε`, we get `(1+x^f)(s−1) ≥ 1/((n+1)ε)`. A tiny `ε` (large exponent at 5) forces `x^f·s` to be
  correspondingly large.
* 2-adic: the chosen Euler primes already use `Σ v₂(s−1) = 4`, so the last Euler prime has `v₂(s−1) = K − 4 − …` (for
  `K = 5`, `s ≡ 3 (mod 4)` when `{x,s}` remain).
* L-abs (`T = 2`, `a = 2`): the largest Euler prime `s ≥ 1400` divides `(1 + 5^e)(1 + x^f)`.
  For exact `e ∈ {31, 63, 95, 191}`, the case `s | 5^e + 1` is a finite list of primes, each giving one exact check.

**Status:** these 9 nodes are the complete explicit residue of classes (1,5) and (2,4) for `T = 2`. They are preserved as
open (obligation P-B3-8). Closing them by brute force means scanning a window of `≈ 1.7·10⁶` primes per node. That is
feasible, but per the research directive it is deferred in favour of a dedicated "unit-residual near-miss" lemma for
`U₀ = 1 + 1/n`. No claim of completeness is made for these classes.
