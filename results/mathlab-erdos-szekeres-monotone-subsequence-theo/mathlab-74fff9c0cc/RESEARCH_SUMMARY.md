# Erdos-Szekeres monotone subsequence theorem for 5 terms

Research ID: res_74fff9c0cc104269
Final state: **MANUSCRIPT_GENERATION**
Main result status: **REVIEWED_UNFORMALIZED**

## Original statement

Prove that every sequence of 5 distinct real numbers contains an increasing subsequence of length 3 or a decreasing subsequence of length 3.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript a08b1f79795ee85c: final:claude=PASS (final-review policy: final:claude must all pass — met; this is not the three-model triple review).
- Evidence labels: AI_REVIEWED, EMPIRICALLY_SUPPORTED (1 successful sandboxed computation(s)), KNOWN_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: Theorem 1: monotone subsequence of length 3 in 5 distinct real numbers:IMPLIED_BY_KNOWN_RESULT → reclassified as EDUCATIONAL_RESULT.

## Open issues

- MINOR exposition @ L4, Cases 1–3, each “Otherwise” clause: Each fallback requires both preceding tests in its case to fail. Its placement immediately after the second test makes that scope ambiguous.
- MINOR formal-alignment @ S3, dependsOn: The dependency list omits the step that introduces the map used in the claim.
- MINOR unverifiable-citation @ Paragraph immediately before Theorem 1, first sentence, and the external bibliography declaration at the end of the manuscript: The Erdős–Szekeres attribution is cited, but the cited bibliography entry is absent from the supplied review material, so its identity and support for the attribution remain unverified.

## Next possible directions

- Literature research