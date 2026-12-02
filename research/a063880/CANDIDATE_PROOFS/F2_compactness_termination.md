# F2 solutions at infinity for T = 100/91: compactness finiteness + termination of exact branch-and-bound

Status: **PAPER_PROOF_AUDITED (role-separated self-review, 2026-12-02)**. Not formalised in Lean.
Depends on: Lemma B1 and Lemma B2 (`VERIFIED_LEMMAS/core_lemmas.md`), the Lean theorem
`OeisA63880.no_inf_F1_target_100_91` (repo, axioms checked:
`COMPUTATION_CERTIFICATES/lean_axioms_InfF1.txt`), and an elementary fact Z below.

## Setting

An **F2 solution** (target `T = 100/91`) is a tuple `(p, e, q, f, S)` where `p, q` are primes, `e, f ≥ 2`, `S` is a
non-empty finite set of primes, all primes are `≥ 5` and pairwise distinct (`p ≠ q`, `p, q ∉ S`), and

  (★) `r(p,e) · r(q,f) · ∏_{s∈S} s/(s−1) = 100/91`.

`a(e) := v₂(r(p,e))`, which is `−1` for even `e` and `v₂(e+1) − 1` for odd `e` (Lemma B2). The **class** `(α, β)` is the set
of F2 solutions with `a(e) = α` and `a(f) = β`. Taking `v₂` of (★):
`Σ_{s∈S} v₂(s−1) = α + β − 2 =: K`, so **`1 ≤ |S| ≤ K`** and the class is empty unless `K ≥ 1`.

## Fact Z (no F2 boundary with an empty Euler part)

(Z0) `∏_{s∈S'} s/(s−1) = 100/91` has no solution in primes `≥ 5` (`S'` may be empty). If `S' = ∅` the left side is `1`.
Otherwise Lemma B1 gives `max S' = P⁺(100) = 5` with `v₅(100) = 1`, but `v₅(100) = 2`. (Equivalently: `max S' = 5`
forces `S' = {5}`, and `5/4 ≠ 100/91`.)

(Z1) `r(p,e) = 100/91` has no solution with a prime `p ≥ 5` and `e ≥ 2`. By Lemma B2, `a(e) = v₂(100/91) = 2`, so
`e` is odd with `v₂(e+1) = 3`; hence `e ≡ 7 (mod 8)`, and `e ≥ 7`. For `p ∈ {5, 7}`,
`r(p,e) ≥ r(p,2) ∈ {31/26, 57/50} > 100/91`. For `p = 11`, `r(11,e) ≥ r(11,7) > r(11,3) = 122/111 > 100/91`.
For `p ≥ 13`, `r(p,e) < p/(p−1) ≤ 13/12 < 100/91`. (`r` increases in `e`.) ∎
**(Z1) is FORMALLY_VERIFIED in the repo**: `OeisA63880.ratio_ne_100_91` (`MathProof/A063880.lean:1422`), same statement.

(Z2) F1 boundary: `r(p,e) · ∏_{s∈S'} s/(s−1) = 100/91` with `S'` non-empty, all primes `≥ 5` and distinct, `e ≥ 2`. This is
impossible by the Lean theorem `no_inf_F1_target_100_91`. Its hypotheses: `p.Prime`, `5 ≤ p`, `2 ≤ e`, `S.Nonempty`,
`∀ s ∈ S, s.Prime ∧ s ≠ 2`, `p ∉ S`, and the equation in ℚ with `ratio p e = σ(p^e)/(1+p^e)`. Each is met (`s ≥ 5`
gives `s ≠ 2`). Combined with (Z1), **every configuration with at most one exact component and an arbitrary
(possibly empty) Euler set of primes `≥ 5` is impossible.**

## Theorem 1 (finiteness of each class; non-effective)

For every `(α, β)`, the class `(α, β)` of F2 solutions for `T = 100/91` is **finite**. More generally, for every `N` the set of
F2 solutions with `|S| ≤ N` is finite.

*Proof.* Suppose not. Choose pairwise distinct solutions `x_k = (p_k, e_k, q_k, f_k, S_k)` with `|S_k| ≤ N`. Pass to a
subsequence where `|S_k| = n` is constant, and write `S_k = {s_{k,1} < … < s_{k,n}}`. The tuple has `4 + n` natural-number
coordinates. Every sequence in ℕ has a subsequence that is either eventually constant or tends to `∞`. Applying this to
each coordinate in turn, we may assume each coordinate is eventually constant or tends to `∞`. If all coordinates are
eventually constant, the `x_k` eventually coincide, which contradicts distinctness. So at least one coordinate diverges.

Classify the `n + 2` factors of (★) along the subsequence:
* **(i) constant**: every parameter of the factor is eventually constant.
* **(ii) base → ∞**: an exact component whose prime tends to `∞` (its exponent arbitrary), or an Euler prime tending to
  `∞`. Since `1 < r(p,e) < p/(p−1)` for every `e ≥ 2`, the factor tends to `1` **uniformly in the exponent**.
* **(iii) fixed base, exponent → ∞**: then `r(p, e_k) → p/(p−1)`, and `r(p, e_k) < p/(p−1)` strictly for every `k`.

Let `C` be the eventual value of the product of the type-(i) factors.

*Case: no type-(iii) factor.* Then a type-(ii) factor exists (some coordinate diverges, and it is a prime of type (ii)). The
product `Π_k` of the type-(ii) factors equals `T/C`, which is constant in `k`. But `Π_k → 1`, so `T/C = 1`. Then `Π_k = 1`
for all large `k`, which is impossible for a non-empty product of factors `> 1`. Contradiction.

*Case: some type-(iii) factor.* Let the limit be taken in (★). A product of a bounded number (`n + 2`) of convergent factors
converges to the product of the limits, so
`∏_{(i)} (factor) · ∏_{(iii)} p/(p−1) = 100/91`.
Here type-(i) exact components keep their `(p, e)`, type-(i) Euler primes stay Euler primes, and each type-(iii) base
becomes an Euler prime. Since at least one exact component is of type (iii), at most one exact component survives. All
bases are distinct primes `≥ 5`, because they are eventually-constant coordinates of distinct-prime tuples. This is a
configuration ruled out by Fact Z: (Z0) if no exact component survives, (Z2) if one survives (its Euler set contains the
type-(iii) base, so it is non-empty). Contradiction. ∎

Boundary checks:
* **`S` empty in the limit.** Impossible: a type-(iii) base always enters the limit Euler set. The theorem is about
  `S ≠ ∅`; F2 with `S = ∅` is the actual two-component core equation, excluded by the certified `k ≤ 4` search (R-M3).
* **Both exponents → ∞ with fixed bases.** This gives (Z0) with Euler set `S_fixed ∪ {p, q}`.
* **One exponent → ∞ while the other base → ∞.** The second factor → 1 and drops out, leaving (Z0).
* **Changing bases.** These are absorbed by the subsequence extraction (eventually constant or divergent).
* **Equality with a strict bound.** Not needed: Theorem 1 only uses the limit equation.
* **Where the class matters.** The class (`α, β` fixed) is used only to bound `|S|`. Without a bound on `|S|` the number of
  factors is unbounded and the limit argument fails. **No claim is made about the union over all classes.**

## Theorem 2 (termination of the exact interval branch-and-bound; effective certificates)

Let `BB(α,β)` be the procedure in `scripts/f2_class_search.py` with **all** resource limits removed (`MAXREF`, `TLIMIT`,
`WCAP`, the `m1-wide` cap of 10⁷), and with exact primality and factorisation oracles for all integers (the code's
`is_prime_certain` refuses above 3.3·10²⁴; `euler_decode` may return INCONCLUSIVE and then falls back to
enumeration). Class `(α,β)` and class `(β,α)` are the same set, since labels E/F are assigned to primes in either order;
certificates are therefore listed for unordered pairs (audit item 17). Its
components are of three kinds:
* an exact `(p, e)`;
* a *big class* `(p, ≥ e_i)`, ranging over all class exponents `≥ e_i`, with ratio in `[r(p,e_i), p/(p−1))`;
* an Euler prime.

It chooses primes in increasing order, prunes by exact `lo/hi` bounds, refines big classes, and uses the B1 shortcut.
Then `BB(α,β)` **terminates for every `(α, β)` with `K ≥ 1`**, and it returns exactly the class's solutions.

*Proof.*
(a) **Soundness.** Every pruning rule compares exact rationals, and each is a valid inequality: remaining factors are
`> 1`; a factor with base `≥ y` is `≤ y/(y−1)`, with equality only for an Euler prime equal to `y`. Since bases
are distinct, at most one remaining factor attains it, so for `m ≥ 2` the remaining product is `< (y/(y−1))^m`
(this justifies the non-strict loop break; audit item 10); big-class factors are `< p/(p−1)` strictly; the `m = 1` windows use
`r(y,e) − 1 > 1/(y+1)` and `r(y,e) < y/(y−1)`. The B1 shortcut is exact by Lemma B1; its pre-test uses only that every
prime of the numerator lies in `S`. The `2`-adic budget is the identity `Σ v₂(s−1) = K`.

(b) **Finite branching.** At an `m ≥ 2` node with `hi < T`, the prime loop stops at the first `y` with
`(y/(y−1))^m ≤ T/hi`. This `y` exists because `T/hi > 1`. The `m = 1` windows are finite. Each label has finitely many
kinds (`NEXACT` exact exponents plus one big class).

(c) **No infinite path.** Along any path, "add a component" happens at most `2 + K` times, and turning a big class into an
exact component happens at most twice. An infinite path therefore ends with infinitely many refinements that only
advance big classes. Refinement always splits the big class with the smallest current exponent, so every component that
stays big has exponent → ∞. From some point on, `hi` is constant and `lo ↑ hi`. Let `ℓ` be the number of exact components
and `L` the set of permanently-big bases. Then `hi = ∏_{exact} r · ∏_{L} p/(p−1) · ∏_{S chosen} s/(s−1)`, with `L ≠ ∅`.
* *`m = 0` node.* Refinement continues only while `lo ≤ T < hi`. Since `lo → hi > T`, this fails eventually.
* *`m > 0` node with `hi ≥ T`.* If `hi > T`, then eventually `lo ≥ T` and the node is pruned. `hi = T` cannot occur: it is
  a configuration with `≤ 1` exact component and Euler set `S_chosen ∪ L`, excluded by Fact Z. So **degenerate nodes
  provably never occur**, consistent with `degenerate=0` in every run.
* *`m = 1` node with `hi < T`, refined because the window is wide.* `T/lo → T/hi > 1`, so the window width
  `⌊1/(tlo−1)⌋ − ⌊1/(thi−1)⌋ + 5` tends to at most `6 < 50`. Refinement stops.

A finitely branching tree without an infinite path is finite (König's lemma). ∎

**Effectivity.** Theorem 2 makes each class *decidable by a computation that halts*. Theorem 1 and König's lemma give
**no explicit a priori bound** (the proof of Theorem 2 uses Fact Z directly, not Theorem 1; audit item 15) on the tree size, the largest prime, or the largest exponent. These bounds are non-effective,
since Theorem 1 is a compactness argument. A completed run (verdict `COMPLETE`, no open nodes) is an explicit finite
certificate that the class is empty. A run stopped by `TLIMIT` or `MAXREF` certifies nothing and is reported
`INCONCLUSIVE`. Certificate trust base: Python `Fraction`/int arithmetic, deterministic Miller–Rabin below `3.3·10²⁴`
(`is_prime_certain` raises above that bound), and the reviewed control flow.

## What remains open (proof obligations)

* **P-B3-1.** Classes with large `K`: there are infinitely many classes, so Theorems 1–2 never give all of F2. A uniform
  argument is needed for `K ≥ K₀`, e.g. a Lemma-1-type sharp tail bound in which the component with the larger 2-adic
  weight is forced to a huge exponent `e + 1 ≥ 2^{α+1}`. Route F3 in `FAILURE_MEMORY.json` is a partial attempt.
* **P-B3-2.** The class runs themselves; see `COMPUTATION_CERTIFICATES/f2_class_100_91.txt` and the registry.
* **P-B3-3.** Lean formalisation of Theorem 1. This needs subsequence extraction in ℕ^{4+n} and limits of products. Feasible,
  but nontrivial.
* The same proof works for the targets `2`, `3`, `(N+3)/N` once the analogue of Fact Z (F0 and F1 impossibility in the
  right prime domain) is checked for each. F1 is in the repo's Lean; F0 for `T = 2` with odd primes follows from `v₂`. Not
  yet written up.

## Addendum: target T = 2 (odd-core branch; all primes odd, i.e. ≥ 3)

Fact Z for `T = 2`:
* **(Z0)** For odd primes, `v₂(∏_{S'} s/(s−1)) = −Σ v₂(s−1) ≤ −|S'| < 1 = v₂(2)` when `S' ≠ ∅`. When `S' = ∅` the
  product is `1 ≠ 2`.
* **(Z1)** `r(p,e) < p/(p−1) ≤ 3/2 < 2`.
* **(Z2)** This is the Lean theorem `no_inf_F1_target2`. Its hypotheses are `p.Prime`, `p ≠ 2`, `2 ≤ e`, `S.Nonempty`,
  `∀ s ∈ S, s.Prime ∧ s ≠ 2`. It does not even need `p ∉ S`. Axioms are standard.

The proofs of Theorems 1 and 2 go through verbatim, with `K = α + β − 1` (since `v₂(2) = 1`). Certificates:
`COMPUTATION_CERTIFICATES/f2_class_T2.txt`.

## Implementation note (2026-12-02, later)

The implementation now has a third resource limit, `WCAP` (default `2·10⁶`). An `m ≥ 2` node whose exact smallest-prime
window is wider than `WCAP` is **not pruned**. It is recorded as an explicit open node, and the verdict becomes
`INCONCLUSIVE`. The deadline is now also checked inside the prime loop. The same near-miss phenomenon was seen in
Track A (FAILURE_MEMORY F1): a residual extremely close to 1 forces a window of width about `m/(U−1)`.

Theorem 2 concerns the idealised procedure without limits, so it is unaffected. A run with open nodes certifies the class
only outside those nodes. Every K ≤ 2 certificate for 100/91 and every K ≤ 4 certificate for T = 2 was produced *before*
the cap existed, with complete enumeration, so they remain full certificates.

## Independent audit (2026-12-02)

A fresh agent refereed this file against the Lean sources and the code, without being given these conclusions. Its
report is summarised in `REVIEW_REPORTS/audit_F2_compactness.md`. It found no fatal issue. Its wording fixes (items 10,
14, 15 and 17) are applied above.
