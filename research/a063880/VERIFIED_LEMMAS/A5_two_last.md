# Lemma A5 (two-last-primes reconstruction) — PAPER_PROOF_AUDITED; implementation cross-validated

**Statement.** Let `U = A/B > 1` be in lowest terms, `D = A − B`. Suppose `U = r(p,e)·r(q,f)` with distinct
primes `p, q ≥ 5`, `e, f ∈ {2,3}`. Let `r(p,e) = n₁/d₁` in lowest terms (Lemma A2: `n₁ − d₁ = p`), and
`G := gcd(A d₁, B n₁)`. Then
1. `G = gcd(A, n₁)·gcd(B, d₁)`; hence `G | AB`, `G ≤ n₁ d₁`, and every prime factor of `G` divides
   `n₁(p)` or `d₁(p)` (so obeys Lemma A4's congruence/valuation restrictions).
2. `q = (D·d₁ − B·p)/G`,  `d₂(q) = B n₁/G`,  `n₂(q) = A d₁/G`.
3. Consequently `p` is an integer root of the quartic
   * `f = 2`: `h(p)² + G² − G·B·n₁(p) = 0`,
   * `f = 3`: `h(p)² − G·h(p) + G² − G·B·n₁(p) = 0`,
   where `h(p) = D d₁(p) − B p` and `n₁, d₁` are the type-`e` polynomials.

**Proof.** `r(q,f) = U / r(p,e) = A d₁ /(B n₁)`; the right side reduced is `(A d₁/G)/(B n₁/G)`, and by
Lemma A2 the reduced form of `r(q,f)` is `n₂/d₂`; equality of reduced fractions gives (2) for `n₂, d₂`, and
`q = n₂ − d₂ = (A d₁ − B n₁)/G = (A d₁ − B d₁ − B p)/G`. For (1), for each prime `ℓ` at most one of `v_ℓ(A),
v_ℓ(B)` and at most one of `v_ℓ(n₁), v_ℓ(d₁)` is nonzero; checking the four cases,
`min(v_ℓ(A)+v_ℓ(d₁), v_ℓ(B)+v_ℓ(n₁)) = min(v_ℓ(A),v_ℓ(n₁)) + min(v_ℓ(B),v_ℓ(d₁))`. (3): substitute
`q = h/G` into `d₂(q) = B n₁ / G` and multiply by `G²`. ∎

**Use.** For an `m = 2` node the smaller prime is found either by scanning the window (`'window'`) or by
running over admissible divisors `G` of `AB` and isolating integer roots of the quartic exactly
(Sturm sequences over ℚ; `'divisor'`). `scripts/two_last.py`; `scripts/test_two_last.py` cross-validates
both methods on 120 random instances (planted solutions + perturbed no-solution inputs): identical outputs.

**Limitation (recorded in FAILURE_MEMORY).** A5 removes enumeration only at the last-two level. For the
`|P| = 2, |Q| = 4` family the cost sits one level higher: ~7.7·10⁴ nodes with three primes left, whose
smallest-prime windows total ≈ 8.8·10⁹ integers (float statistics, `scripts/estimate_tree.py 2 4 3`).
