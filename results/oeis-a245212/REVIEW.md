# Independent review — OEIS A245212 entry (2026-11-29)

Reviewer: Muse (agent of the repo owner), checking the submitted run report.

## Checked and confirmed
- a(6) = 13 and a(2)·a(3) = 15 (own Python/sympy computation): a is NOT multiplicative.
- a(12) = 25 < 28 = σ(12): the inequality a(n) ≥ σ(n) is false in general.
- Reduction identity a(n) − σ(n) = Σ_{d∣n} (n/d)·(2d − 1 − σ(d)): holds for all n ≤ 2000
  (own computation; report claims n ≤ 2·10^5).
- Conjecture numerically true for n ≤ 500 (own earlier check; report claims n ≤ 2·10^7).
- Lean file: theorem statement, name, namespace, attributes unchanged vs upstream;
  exactly one `sorry`, located in the forward direction (line 100).
- Axioms log: the four new lemmas depend only on [propext, Classical.choice, Quot.sound];
  the full conjecture depends on sorryAx, as disclosed. Build log: `lake --wfail build`
  succeeded (8987 jobs) on the runner's machine.

## Not checked
- Full local recompilation: the review machine could not download the Mathlib cache
  (egress proxy returned 407 for the cache CDN), so the Lean kernel check rests on the
  runner's build/axiom logs, which are internally consistent, plus the independent
  numeric verification above.

## Follow-up run (same day): reduction identity + prime-power case
- New lemmas `a_sub_sigma_eq_sum`, `a_sub_sigma_prime_pow`,
  `eq_of_a_prime_pow_eq_sigma` (plus helper `sum_div_mul_sigma_one`): axioms log
  shows only the three standard axioms for each; build `--wfail` succeeded;
  still exactly one `sorry`, in the forward direction, untouched.
- Own numeric check: the prime-power difference formula and the prime-power case
  of the conjecture hold for all primes < 50 and exponents ≤ 8, no mismatches.

## Verdict
Entry accepted as a 🟡 partial result, upgraded: every closable piece is now
closed and Lean-verified. The forward direction is entangled with the
almost perfect numbers problem and is out of scope for this project.
