# Erdos-Szekeres monotone subsequence theorem for 5 terms

Research ID: res_74fff9c0cc104269
Final state: **NOVELTY_AUDIT**
Main result status: **REVIEWED_UNFORMALIZED**

## Original statement

Prove that every sequence of 5 distinct real numbers contains an increasing subsequence of length 3 or a decreasing subsequence of length 3.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript f1626d29e3cb90b5: final:claude=PASS (final-review policy: final:claude must all pass — met; this is not the three-model triple review).
- Evidence labels: AI_REVIEWED, EMPIRICALLY_SUPPORTED (1 successful sandboxed computation(s)), KNOWN_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: Theorem 1: monotone subsequence of length 3 among 5 distinct real numbers:IMPLIED_BY_KNOWN_RESULT, Existence of endpoint labels I_j and D_j:KNOWN, Injectivity of Phi(j)=(I_j,D_j):KNOWN, Bounds under no-monotone-triple assumption and pigeonhole contradiction:KNOWN → reclassified as EDUCATIONAL_RESULT.

## Open issues

- MINOR exposition @ L4, Cases 1–3, each “Otherwise” clause: Each fallback requires both preceding tests in its case to fail. Its placement immediately after the second test makes that scope ambiguous.
- MINOR formal-alignment @ S3, dependsOn: The dependency list omits the step that introduces the map used in the claim.
- MINOR exposition @ Limitations paragraph, final sentence ending with “the result is UNFORMALIZED”: The final sentence lacks terminal punctuation.

## Next possible directions

- Literature research