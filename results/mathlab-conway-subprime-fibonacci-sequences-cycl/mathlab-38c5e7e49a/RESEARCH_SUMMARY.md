# Conway subprime Fibonacci sequences: cycle verification and classification for starting pairs below 10000

Research ID: res_38c5e7e49a1a45b8
Final state: **PARTIAL_RESULT**
Main result status: **UNPROVEN**

## Original statement

Define s(1)=1, s(m)=m if m is prime, and s(m)=m/lpf(m) if m is composite, where lpf(m) is the least prime factor of m. A subprime Fibonacci sequence is x_0, x_1, ... with x_k = s(x_{k-1} + x_{k-2}) for k>=2. Prove, for every starting pair (x_0, x_1) with 0 < x_0, x_1 < 10000, that the sequence eventually enters a cycle (equivalently, some consecutive pair repeats), and classify the cycles attained, their lengths and first-entry times. The full conjecture, that every starting pair eventually cycles, is NOT the target; the target is the finite verification plus a Lean formalisation of the cycle-detection argument for the bounded range.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript —: none (final-review policy: final:claude must all pass — NOT met; this is not the three-model triple review).
- Evidence labels: UNVERIFIED, EMPIRICALLY_SUPPORTED (12 successful sandboxed computation(s)), PARTIAL_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: not run.

## Open issues

- CRITICAL unproved-lemma @ L9–L10, S3, S7-coverage, proofLatex §1: Full-domain executable acceptance is unproved from the supplied material. The aggregate counts are consistent with the size of the ordered seed domain, but the referee cannot check which rows, splits, or transitions the run accepted.
- MAJOR definition @ S9-definitions, L1–L5, L7-extension, L9–L10: S9-definitions marks the specification complete, although several parameters and predicates used by the argument are missing from the supplied candidate.
- MAJOR unproved-lemma @ S7-classification, proofLatex §§2–3: The concrete per-seed lookup and both directions of catalogue completeness remain unproved. The conditional rank argument establishes what a correctly checked lookup must return.
- CRITICAL formal-alignment @ S8a.1–S8a.3, proofLatex §4: Lean checker soundness and agreement with the frozen recurrence are explicitly unproved.
- CRITICAL formal-alignment @ S8b.1–S8b.4, proofLatex §4: The application of Lean soundness to an actual all-seed certificate is explicitly unproved.
- MINOR definition @ S8a.1: The planned factor-checking lemma uses 'proper divisor' without specifying that the divisor must be greater than one.

## Next possible directions

- Literature research