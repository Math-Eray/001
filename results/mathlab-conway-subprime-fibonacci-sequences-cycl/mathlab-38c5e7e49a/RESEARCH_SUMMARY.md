# Conway subprime Fibonacci sequences: cycle verification and classification for starting pairs below 10000

Research ID: res_38c5e7e49a1a45b8
Final state: **PARTIAL_RESULT**
Main result status: **UNPROVEN**

## Original statement

Define s(1)=1, s(m)=m if m is prime, and s(m)=m/lpf(m) if m is composite, where lpf(m) is the least prime factor of m. A subprime Fibonacci sequence is x_0, x_1, ... with x_k = s(x_{k-1} + x_{k-2}) for k>=2. Prove, for every starting pair (x_0, x_1) with 0 < x_0, x_1 < 10000, that the sequence eventually enters a cycle (equivalently, some consecutive pair repeats), and classify the cycles attained, their lengths and first-entry times. The full conjecture, that every starting pair eventually cycles, is NOT the target; the target is the finite verification plus a Lean formalisation of the cycle-detection argument for the bounded range.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript —: none (final-review policy: final:claude must all pass — NOT met; this is not the three-model triple review).
- Evidence labels: UNVERIFIED, EMPIRICALLY_SUPPORTED (5 successful sandboxed computation(s)), PARTIAL_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: not run.

## Open issues

- CRITICAL formal-alignment @ S8a and proofLatex §5(ii), covering L12, L13, L9, and L8: The required Lean soundness theorem is unproved.
- CRITICAL formal-alignment @ S8b and proofLatex §5(ii), at the application of S7-coverage and S7-classification: Lean acceptance of the concrete certificate and the bounded application remain unproved.
- MINOR hidden-assumption @ Assumptions, third bullet, and proofLatex §5(i), `first(i)` in the slot decoder: The assertion that every intermediate arithmetic quantity is exactly representable is false.
- MINOR definition @ L13, L9, and L8, first uses of \(R\) and \(U\): The lemmas use \(R\) and \(U\) before explicitly defining them.

## Next possible directions

- Literature research