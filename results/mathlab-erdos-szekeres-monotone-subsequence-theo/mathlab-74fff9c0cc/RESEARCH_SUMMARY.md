# Erdos-Szekeres monotone subsequence theorem for 5 terms

Research ID: res_74fff9c0cc104269
Final state: **NOVELTY_AUDIT**
Main result status: **REVIEWED_UNFORMALIZED**

## Original statement

Prove that every sequence of 5 distinct real numbers contains an increasing subsequence of length 3 or a decreasing subsequence of length 3.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript 23dee2e120a945d1: final:claude=PASS (final-review policy: final:claude must all pass — met; this is not the three-model triple review).
- Evidence labels: AI_REVIEWED, EMPIRICALLY_SUPPORTED (1 successful sandboxed computation(s)), KNOWN_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: Theorem-1-five-term-Erdos-Szekeres:KNOWN, Proof-method-endpoint-labelling-and-pigeonhole:KNOWN → reclassified as EDUCATIONAL_RESULT.

## Open issues

- MINOR exposition @ L4, Cases 1–3, each “Otherwise” clause: Each fallback requires both preceding tests in its case to fail. Its placement immediately after the second test makes that scope ambiguous.
- MINOR formal-alignment @ S3, dependsOn: The dependency list omits the step that introduces the map used in the claim.
- MINOR exposition @ Theorem 1, proof, Step 4, sole sentence: The wording attributes the assignment of labels to the pigeonhole principle. The endpoint map already assigns the labels, and the principle guarantees a repetition.

## Next possible directions

- Literature research