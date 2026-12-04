# Curling Number Conjecture for binary 2-3 starting sequences

Research ID: res_2c5b530de8104e7e
Final state: **PARTIAL_RESULT**
Main result status: **UNPROVEN**

## Original statement

For a finite nonempty sequence S of integers, write S = X Y^k with Y nonempty and k maximal; k is the curling number cn(S). Starting from any finite S0, define S_{m+1} = S_m followed by cn(S_m). The Curling Number Conjecture asserts that cn(S_t) = 1 for some t >= 0, i.e. the process eventually reaches 1. Scoped medium version for this attempt: prove the conjecture for all starting sequences consisting only of 2s and 3s, or, failing a full proof, prove a rigorous upper bound on the tail length tau(S0) for such sequences of length n <= 80 and rigorously verify the conjectured maximal values Omega(n) = max tau(S0) over 2-3 sequences of length n (OEIS A094004) for as many n as feasible, replacing the currently unrigorous search assumptions for n >= 49.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript —: none (final-review policy: final:claude must all pass — NOT met; this is not the three-model triple review).
- Evidence labels: UNVERIFIED, EMPIRICALLY_SUPPORTED (27 successful sandboxed computation(s)), PARTIAL_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: not run.

## Open issues

- MAJOR unproved-lemma @ S7(1), L12a, following L7–L8 and L10: Clause A lacks a termination argument for seeds with \(r_0(S_0)>\lfloor(n-1)/2\rfloor\). In this candidate S6 is the conditional certificate theorem. The termination gap identified in the researcher guidance is now recorded at S7(1).
- MAJOR unproved-lemma @ S7(2), L12b, application of S6(3): Clause B1 lacks explicit certified all-seed bounds for the full range \(1\le n\le80\).
- MAJOR unproved-lemma @ S7(3), L12c, application of L11c(3): Clause B2 supplies no certified exact maximum and leaves the intended comparison with A094004 unaudited.
- MINOR edge-case @ L10(iv), final inference about strictly-tail blocks, carried into S5(iv): The inference omits the case of a 2-run that begins in the seed and closes after the seed.
- MINOR definition @ L10(iv), S5 and proofLatex, references to D3–D4: The term “left-relaxed suffix power” is used without a standalone definition in the supplied artifact.

## Next possible directions

- Literature research