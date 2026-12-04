# Curling Number Conjecture for binary 2-3 starting sequences

Research ID: res_2c5b530de8104e7e
Final state: **PARTIAL_RESULT**
Main result status: **UNPROVEN**

## Original statement

For a finite nonempty sequence S of integers, write S = X Y^k with Y nonempty and k maximal; k is the curling number cn(S). Starting from any finite S0, define S_{m+1} = S_m followed by cn(S_m). The Curling Number Conjecture asserts that cn(S_t) = 1 for some t >= 0, i.e. the process eventually reaches 1. Scoped medium version for this attempt: prove the conjecture for all starting sequences consisting only of 2s and 3s, or, failing a full proof, prove a rigorous upper bound on the tail length tau(S0) for such sequences of length n <= 80 and rigorously verify the conjectured maximal values Omega(n) = max tau(S0) over 2-3 sequences of length n (OEIS A094004) for as many n as feasible, replacing the currently unrigorous search assumptions for n >= 49.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript —: none (final-review policy: final:claude must all pass — NOT met; this is not the three-model triple review).
- Evidence labels: UNVERIFIED, EMPIRICALLY_SUPPORTED (16 successful sandboxed computation(s)), PARTIAL_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: not run.

## Open issues

- MAJOR unproved-lemma @ S6, following L7, L8, and L8b: Clause A remains unproved. L8 gives necessary conditions for an infinite trajectory. The case analysis in L8b only excludes such trajectories for $222$-free seeds with at most seven occurrences of $22$.
- MAJOR unproved-lemma @ S7(1), use of L10(3) and L10(6): Clause B1 lacks explicit certified upper bounds for $13\le n\le80$.
- MAJOR unverifiable-citation @ S7(2) and A3: Clause B2 remains unproved as a verification of OEIS A094004 and the historical maximal-tail claims.
- MINOR definition @ L10 definition, Clauses (i)–(ii), and L10(3), (5)(i), (6): The decision procedure leaves some of its inputs and operations implicit.
- MINOR edge-case @ L9(a), proofLatex, final-divergence case $m=t$: The compressed proof refers to $u_{t-1}$ when $t=0$, where that term is undefined.

## Next possible directions

- Literature research