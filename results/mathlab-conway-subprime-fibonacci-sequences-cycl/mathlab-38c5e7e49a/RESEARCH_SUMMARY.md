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

- CRITICAL unproved-lemma @ S7 and proofLatex §5(i), acceptance record and per-seed lookup: The exhaustive coverage claim is unproved. The supplied §5(i) contains a reported acceptance record and refers to executable code in the same section, but that code and the checked certificate are absent. The record cannot establish that every ordered seed reached the listed cycle set.
- MAJOR unproved-lemma @ S7a, sieve implementation and exact arithmetic: The least-divisor argument justifies a correctly implemented sieve. The stated transition and storage checks remain unverified without the implementation.
- MINOR missing-hypothesis @ L9, statement and positive-height induction step: The induction requires acceptance of the return slot. Acceptance of the starting slot alone, together with a read of the stored return label, does not justify invoking the induction hypothesis at that slot.
- MAJOR formal-alignment @ L10, S8a-orientation, S8a and proofLatex §5(ii): The generic Lean formalisation is missing. The equality-orientation observation is correct for its displayed types, while the actual Lean branch and declarations remain unproved.
- CRITICAL formal-alignment @ L10, S8b and proofLatex §5(ii), concrete bounded application: The required bounded Lean application is unproved. Even if the reported ECMAScript run were independently reproduced, it would leave the concrete Lean acceptance obligation open under the stated formalisation requirement.
- MINOR definition @ proofLatex §5(i), acceptance record: The record leaves `outside`, `maxReturn`, and `maxSum` undefined.

## Next possible directions

- Literature research