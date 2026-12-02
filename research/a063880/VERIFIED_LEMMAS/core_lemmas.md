# Core lemmas (session 2026-12-02)

Notation: `r(p,e) = σ(p^e)/(1+p^e)`, `B(x)=x²+1`, `C₊(x)=x²+x+1`, `C₋(x)=x²−x+1`.
All proofs below were written out and checked by hand in this session (role-separated self-review,
not an independent multi-model review). Computational sanity checks: `scripts/test_lib.py`
(passes). Lean status is recorded per lemma (`lean/` directory).

---

## Lemma A2 (last-prime recovery) — PAPER_PROOF_AUDITED, exhaustively tested p < 2000

**Statement.** Let `p` be a prime, `e ∈ {2,3}`, and let `A/B` (lowest terms) equal `r(p,e)`. Then
`p = A − B`; moreover `e = 2 ⇔ B = p²+1 ⇔ A = p²+p+1`, and `e = 3 ⇔ A = p²+1, B = p²−p+1`.

**Proof.** `r(p,2) = (p³−1)/((p−1)(p²+1)) = C₊(p)/B(p)`; `r(p,3) = (p+1)(p²+1)/((p+1)(p²−p+1)) = B(p)/C₋(p)`.
`gcd(C₊(p), B(p)) = gcd(p, p²+1) = 1` and `gcd(B(p), C₋(p)) = gcd(p, p²−p+1) = 1`. So both
fractions are already in lowest terms, hence equal `A/B` *as pairs*; in both cases numerator − denominator = `p`.
The two cases are distinguished by `B = p²+1` vs `A = p²+1` (they cannot both hold since `A ≠ B`). ∎

**Use.** In any search with one component remaining, the last prime is computed, never enumerated.
Implemented: `last_prime_reconstruct` in `scripts/a063880lib.py`. Note: false for `e ≥ 4` in general
(e.g. `r(p,5)` is not reduced since `1+p` divides both `σ(p⁵)` and `1+p⁵`).

---

## Lemma A4 (mod-12 separation and valuation conservation) — PAPER_PROOF_AUDITED

**Statement.** For a prime `x ≥ 5`:
1. every odd prime factor of `B(x)` is `≡ 1 (mod 4)`; `3 ∤ B(x)`; `v₂(B(x)) = 1`.
2. every prime factor `ℓ ≠ 3` of `C₊(x)` or `C₋(x)` is `≡ 1 (mod 3)`; `C±(x)` is odd.
3. `v₃(C₊(x)) = 1` if `x ≡ 1 (mod 3)` and `0` otherwise; `v₃(C₋(x)) = 1` if `x ≡ 2 (mod 3)`, else `0`.

Consequently primes `≡ 5 (mod 12)` divide only `B`-values, primes `≡ 7 (mod 12)` only `C`-values,
primes `≡ 11 (mod 12)` neither.

**Proof.** (1) `ℓ | x²+1`, `ℓ` odd ⇒ `−1` is a square mod `ℓ` ⇒ `ℓ ≡ 1 (4)`. Squares mod 3 are 0,1 and
`3 ∤ x`, so `x²+1 ≡ 2 (3)`. `x` odd ⇒ `x² ≡ 1 (8)` ⇒ `x²+1 ≡ 2 (8)`.
(2) `C₊(x)` is odd (`x²+x` even). If `ℓ | C₊(x)`, `ℓ ≠ 3`, then `x³ ≡ 1` and `x ≢ 1` (else `ℓ | 3`), so `x` has
order 3 in `(ℤ/ℓ)^×`, so `3 | ℓ−1`. `C₋(x) = C₊(−x)`, same argument.
(3) `x = 1+3t`: `C₊ = 3 + 9t + 9t²`, `v₃ = 1`. `x ≡ 2 (3)`: `C₊ ≡ 4+2+1 ≡ 1 (3)`. `C₋(x) = C₊(−x)`. ∎

**Corollary (100/91, exponents {2,3}).** With `t = ∏_{p∈P} p² ∏_{q∈Q} q³`, primes ≥ 5 and `R(t) = 100/91`
(`r(p,2) = C₊/B`, `r(q,3) = B/C₋`):
* (2-adic) `|Q| − |P| = 2`, so `ω(t) = 2|P| + 2` is even.
* (3-adic) `#{p ∈ P : p ≡ 1 (3)} = #{q ∈ Q : q ≡ 2 (3)}`.
* (5-adic) `Σ_Q v₅(B(q)) − Σ_P v₅(B(p)) = 2`; in particular some `q ∈ Q` has `q ≡ ±2 (mod 5)`.
* (7-adic) `Σ_Q v₇(C₋(q)) − Σ_P v₇(C₊(p)) = 1`; in particular some `q ∈ Q` has `q ≡ 3, 5 (mod 7)`.
* (13-adic) `Σ_P [v₁₃(C₊(p)) − v₁₃(B(p))] + Σ_Q [v₁₃(B(q)) − v₁₃(C₋(q))] = −1`.
* (ℓ ≡ 5 mod 12, ℓ ≠ 5) `Σ_Q v_ℓ(B(q)) = Σ_P v_ℓ(B(p))`; (ℓ ≡ 7 mod 12, ℓ ≠ 7) `Σ_P v_ℓ(C₊(p)) = Σ_Q v_ℓ(C₋(q))`.
These are necessary conditions only.

---

## Lemma B1 (Euler-ratio uniqueness; greedy decoding) — PAPER_PROOF_AUDITED, tested

**Statement.** Let `U = A/B > 0` in lowest terms. There is at most one finite set `S` of distinct primes with
`U = ∏_{s∈S} s/(s−1)`. If it exists and `U ≠ 1`, then `q := max S = P⁺(A)` and `v_q(A) = 1`, and
`S \ {q}` represents `U(q−1)/q`.

**Proof.** In `∏ s/(s−1)`, `q = max S` divides the numerator exactly once and divides no `s−1` (`s−1 < q` for
`s ≤ q`... and `s − 1 ≥ 1`), so `v_q(U) = 1`, i.e. `q | A`, `v_q(A) = 1`. Every prime factor of `A` divides `∏ s`,
so is `≤ q`. Hence `q = P⁺(A)` is determined by `U`; induct on `|S|` (the remaining set has all elements `< q`). ∎
`U = 1` ⇔ `S = ∅` (the product of factors > 1 is > 1).

**Corollary.** `100/91` is not an Euler ratio (`P⁺(100) = 5`, `v₅(100) = 2`). Implemented with a termination
argument (the allowed maximum strictly decreases) and an `INCONCLUSIVE` exit when a cofactor cannot be
certified prime: `euler_decode` in `scripts/a063880lib.py`.

---

## Lemma B2 (2-adic weight of a local ratio) — PAPER_PROOF_AUDITED

**Statement.** For an odd prime `p` and `e ≥ 2`, `a(e) := v₂(r(p,e)) = −1` if `e` is even and `v₂(e+1) − 1` if `e`
is odd (independent of `p`).

**Proof.** `e` even: `σ(p^e)` is a sum of `e+1` odd terms (odd); `p^e` is an odd square so `p^e ≡ 1 (8)`,
`v₂(1+p^e) = 1`. `e` odd: `1+p^e = (1+p)·(1 − p + … + p^{e−1})`, the second factor is a sum of `e` odd terms, so
`v₂(1+p^e) = v₂(1+p)`; by LTE `v₂(p^{e+1}−1) = v₂(p−1)+v₂(p+1)+v₂(e+1)−1`, so
`v₂(σ(p^e)) = v₂(p+1)+v₂(e+1)−1`. ∎

**Corollary (F2, T = 100/91, primes ≥ 5, S ≠ ∅).** `a(e)+a(f) = 2 + Σ_S v₂(s−1) ≥ 2 + |S| ≥ 3`, so
`|S| ≤ a(e)+a(f)−2`; not both even; if both odd then `e ≡ 7 (8)` or `f ≡ 7 (8)`; if `e` even then `f ≡ 31 (32)`.
For a general target replace `2` by `v₂(T)` (and include `+1` for `s = 2` if 2 is admissible).

---

## Lemma C1 (target-rooted absorption components) — PAPER_PROOF_AUDITED

**Setting.** A finite multiset-free family of factors `x_j = N_j/D_j > 1` (exact components `r(p,e)` and, for
solutions at infinity, Euler factors `s/(s−1)`), with `∏ x_j = T`. Bipartite graph: factor `j` — prime `ℓ`
iff `v_ℓ(x_j) ≠ 0`.

**Statement.** For each connected component `K` containing at least one factor,
`∏_{j∈K} x_j = T_K := ∏_{ℓ∈K} ℓ^{v_ℓ(T)}` and `T_K > 1`. In particular every such component contains a prime
`ℓ` with `v_ℓ(T) > 0`.

**Proof.** For `ℓ ∈ K`, all factors with `v_ℓ ≠ 0` lie in `K`, so `Σ_{j∈K} v_ℓ(x_j) = Σ_j v_ℓ(x_j) = v_ℓ(T)`; for
`ℓ ∉ K`, `Σ_{j∈K} v_ℓ(x_j) = 0`. Hence `∏_{j∈K} x_j = T_K`, and it is `> 1` as a nonempty product of factors `> 1`. ∎

**Corollary (T = 100/91: the absorption graph is connected).** Target primes `2,5` (`+2` each), `7,13` (`−1`
each), and every target prime lies in a component containing a factor (its total valuation is nonzero). A
two-part split needs both parts `> 1`, one part containing 2 and the other 5; the four splits give
`{2,7,13}|{5}: 4/91`, `{2,7}|{5,13}: 4/7`, `{2,13}|{5,7}: 4/13`, `{2}|{5,7,13}: 25/91` — each has a part `< 1`.
More than two parts is impossible (each needs 2 or 5). So all factors lie in **one** component.
(For exponent-{2,3} cores this is also immediate because every factor has `v₂ ≠ 0`; the corollary is
informative for general exponents, where `e ≡ 1 (mod 4)` factors have `v₂ = 0`.)
For `T = 2`: trivially one component. Caveat: partial graphs during a search may be disconnected; only
the final graph is constrained.
