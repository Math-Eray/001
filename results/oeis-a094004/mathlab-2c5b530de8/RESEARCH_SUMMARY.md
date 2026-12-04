# Curling Number Conjecture for binary 2-3 starting sequences

Research ID: res_2c5b530de8104e7e
Final state: **PARTIAL_RESULT**
Main result status: **UNPROVEN**

## Original statement

For a finite nonempty sequence S of integers, write S = X Y^k with Y nonempty and k maximal; k is the curling number cn(S). Starting from any finite S0, define S_{m+1} = S_m followed by cn(S_m). The Curling Number Conjecture asserts that cn(S_t) = 1 for some t >= 0, i.e. the process eventually reaches 1. Scoped medium version for this attempt: prove the conjecture for all starting sequences consisting only of 2s and 3s, or, failing a full proof, prove a rigorous upper bound on the tail length tau(S0) for such sequences of length n <= 80 and rigorously verify the conjectured maximal values Omega(n) = max tau(S0) over 2-3 sequences of length n (OEIS A094004) for as many n as feasible, replacing the currently unrigorous search assumptions for n >= 49.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript —: none (final-review policy: final:claude must all pass — NOT met; this is not the three-model triple review).
- Evidence labels: UNVERIFIED, EMPIRICALLY_SUPPORTED (12 successful sandboxed computation(s)), PARTIAL_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: not run.

## Open issues

- MAJOR unproved-lemma @ S6, following L7–L8: Universal termination for seeds over \(\{2,3\}\) remains unproved.
- MAJOR unproved-lemma @ S7(1), L10(6), and proofLatex Section 6: The finite fallback lacks explicit all-seed bounds for \(13\le n\le 80\). The artifact's open-obligation range is also stale.
- MAJOR unverifiable-citation @ A3, S7(2), and proofLatex Section 6: The comparison with OEIS A094004 and the replacement of earlier pruning assumptions remain unverified.
- MINOR definition @ L9(c), statement, final non-necessity example: The example uses iterate notation for letter positions.
- MINOR quantifier @ L10(1)(b), consistency of the projected state: The consistency check is written inside the direction that starts with a completing seed, while the consistency conclusion applies whenever ForcePower returns a state.
- MINOR formal-alignment @ S7 justification and proofLatex Section 6, search_rec and enum_completions: The Python implementation has a recursion-depth restriction absent from the abstract termination theorem.

## Next possible directions

- Literature research