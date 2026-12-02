# External research comparison (accessed 2026-12-02)

Sources fetched: oeis.org/A063880; lefttosolve.com pages `OeisA63880.mod_216_of_a` (+ R1.H1, R1.H2, R1.H3),
`OeisA63880.unique_primitive_108.R1.H1` (+ R1.H1.R1.H1, R1.H1.R1.H2); upstream Lean
`google-deepmind/formal-conjectures/FormalConjectures/OEIS/63880.lean` (saved: `LITERATURE/upstream/fc_63880.lean`).
Left-to-Solve content was obtained through a fetch agent (short excerpts); statements below are as displayed.

| ID | Statement (Lean, as displayed) | Author / date | Status | Overlap with Math-Eray repo | Reusable? |
|---|---|---|---|---|---|
| OEIS comment | primitive terms are powerful; only primitive < 10^18 is 108 | A. Eldar, 2024-08-31 | numerical | repo M8: all powerful n ≤ 10^26 with integer R ≥ 2 is 108 (REPORTED) | yes (bound) |
| upstream `powerful_of_isPrimitiveTerm` | `IsPrimitiveTerm n → n.Powerful` | formal-conjectures | proved in upstream file | bridge for H1 | yes |
| upstream `exists_primitive_of_a` | `A n → ∃ m s, IsPrimitiveTerm m ∧ Squarefree s ∧ coprime ∧ n = m*s` | external proof link (anatoliiohorodnyk) | "research solved" | repo has equivalent core reduction | yes |
| mod_216 R1 | reduction into H1,H2,H3 | @desenyon (PR 1353) | Lean-checked reduction | = repo's three-block split | — |
| mod_216 R1.H1 | `∀ m, Odd m → ¬ A m` | — | OPEN | odd-core block; repo: ≥ 6 primes (computation) | — |
| R1.H1.R1 children | `Odd m → m.factorization q = 3 → ¬A m`; `… = 4k+7 → ¬A m` | @PanPapag (PR 7341) | OPEN | none | — |
| R1.H1.R2.H1 | `Odd n → card primeFactors = 4 → ¬A n` | @PanPapag (PR 7487) | **PROVED** (per page) | repo has k=4 only by computation (odd ≥ 6 primes) | possibly — would give a Lean proof of k = 4 |
| R1.H1.R2.H2 | `Odd n → 5 ≤ card → ¬A n` | — | OPEN | repo: k = 5 by computation (reproduced) | — |
| mod_216 R1.H2 | `Odd m → 4 ≤ k → (2^k−1)(σ m − usigma m) ≠ 3 usigma m` (target `1+3/(2^k−1)`, i.e. a ≥ 3) | — | OPEN (split even/odd k, @Ciphore) | repo block 2 (high 2-adic) | — |
| mod_216 R1.H3 | `Odd m → 7σ m = 10 usigma m → 27 ∣ m` | — | OPEN; split v₃ ≠ 0,1,2 (@Ciphore) | v₃=2 child = **100/91 branch** (this task's Track A); v₃ ∈ {0,1} = 10/7 branch without 3 | — |
| unique_primitive_108 R1.H1 | `∀ n, n.primeFactors.card = 3 → ¬ IsPrimitiveTerm n` | parent R1 @PanPapag (PR 7246) | OPEN (28 pts) | **implied by repo Lean `eq_108_of_card_primeFactors_le_three`** + upstream `powerful_of_isPrimitiveTerm` | **yes — adapter written (lean/H1Adapter.lean)** |
| …R1.H1.R1.H1 | `q,r prime, 5 ≤ q < r, 2 ≤ a, 3 ≤ b, 3 ≤ c, b,c odd → σ(2^a)σ(q^b)σ(r^c) ≠ 2(2^a+1)(q^b+1)(r^c+1)` | @Jakeybakeypants (PR 46250) | OPEN (14 pts) | special case of repo `not_core_even_three_prime` / three-prime theorem | yes — adapter |
| …R1.H1.R1.H2 | same with `b` even, `5 ≤ r`, `q ≠ r` | @Jakeybakeypants, 2026-11-29 (PR 50535) | PROVED | subsumed by repo theorem | — |

Notes
* The repo's Lean definitions `unitaryDivisors`, `usigma`, `A` are textually identical to upstream.
* Reusing the repo's three-prime theorem for H1 is **not a new mathematical result**; it is an adapter.
  Submitting it externally requires the user's approval (not done).
* The 4-prime odd case reported PROVED on Left to Solve could be an independent Lean proof of part of repo M2;
  its Lean source was not retrieved this session (TODO).
