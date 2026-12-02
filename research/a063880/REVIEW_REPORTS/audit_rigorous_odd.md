# Audit: `scripts/a063880_rigorous_odd.py` (repo baseline 4de3aa8)

Claim audited: "odd core with k ≤ 5 primes is impossible" (target 2, odd primes, all exponents ≥ 2).

Checked
1. **Arithmetic**: `fractions.Fraction` throughout; trial-division primality (exact). No floats in decisions.
2. **Component model**: each prime gets exact exponent `2..4` or a large class `[E, ∞)` with ratio in
   `[r(p,E), p/(p−1))` — the upper bound is strict since `r(p,e) < p/(p−1)` for all finite `e`. Correct.
3. **Prime loop break** (`m ≥ 2`): breaks when `(y/(y−1))^m ≤ TARGET/hi`; remaining `m` factors with primes `≥ y`
   are each `< y/(y−1)`; chosen part `< hi` or `= hi` (exact). Valid.
4. **`m = 1` branch**: window `ylo, yhi` derived from `r(y,2) − 1 > 1/(y+1)` and `y/(y−1) > tlo`; both
   inequalities verified. Exact branch loops `g` until `r(y,g) ≥ t` (terminates because `lim(y) > t`).
5. **Refinement** terminates when `hi > TARGET` (lower bound rises to `hi`) and when `hi < TARGET`.
6. **Degenerate branch** (`hi == TARGET` with a large component): the exponent cap `> 40 → return` lives only
   here. It is *not* mathematically justified in general (when `m > 0` remaining components could absorb the
   deficit). **But the counter `degenerate` is 0 for k = 1..5**, so the cap never executed.

Reproduction (this session): k=1:1, k=2:9, k=3:97, k=4:5365, k=5: 2,257,793 nodes, 0 degenerate, 0 solutions,
129.7 s — matches the repo exactly.

Verdict: **COMPUTER_ASSISTED_CERTIFIED (reproduced)** for "no odd core with ≤ 5 primes", conditional only on
correctness of Python's `Fraction` and the reviewed logic. Recommendation: make the script print `INCONCLUSIVE`
(not `COMPLETE`) whenever the cap fires, so future larger runs cannot silently truncate. The 100/91 "≥ 5 primes"
claim (k ≤ 4) used a modified target/prime floor whose script variant is not in the repo; not reproduced with
that program. Independent partial check: `research/a063880/scripts/search_100_91_e23.py` confirms no solution
for exponent-{2,3} configurations `(|P|,|Q|) = (0,2), (1,3), (2,2)`.
