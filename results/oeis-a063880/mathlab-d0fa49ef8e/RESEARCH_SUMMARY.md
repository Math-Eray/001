# [A063880] Continue the overall conjecture

Research ID: res_d0fa49ef8edd47c4
Final state: **PARTIAL_RESULT**
Main result status: **UNPROVEN**

## Original statement

$\sigma(n) = 2\cdot\mathrm{usigma}(n) \implies n \equiv 108 \pmod{216}$

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript —: none (final-review policy: final:claude must all pass — NOT met; this is not the three-model triple review).
- Evidence labels: UNVERIFIED, EMPIRICALLY_SUPPORTED (18 successful sandboxed computation(s)), PARTIAL_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: not run.

## Open issues

- CRITICAL unproved-lemma @ S7 / overall conclusion: The frozen statement is not proved. Even powerful cores with ω≥3, odd cores with ω≥5, and the remaining odd 4-prime tuples are all untreated. L1–L7 give only finite-case results and a reformulation (L2). No argument covers arbitrary ω(c).
- MAJOR unproved-lemma @ Researcher goal ω≥6 for odd cores; L7(iii), S6: The requested ω≥6 for odd cores is not obtained. Only ω≥4 is proved, plus ω≥7 when 3∤c. The odd 4-prime cores with p_3∈{11,13,17,19,23,29} are only bounded in p_4, not eliminated. Odd 5-prime cores are untouched.
- MINOR unverifiable-citation @ L7 (ii) and (iii), numerical verification: The long hand-computed fractions and inequalities in L7 (for example 671587247/436059080, 3325886395301/2161800000000, and the (ii-B) p_4=19 chains) rest on hand arithmetic. The sandbox audit returned ok=false with empty output, so there is no machine confirmation. I could not fully recheck every numeric claim.
- MINOR formal-alignment @ Lean requirement: There is no Lean proof of mathlab_main, and the partial theorems A–D are not formalized either.

## Next possible directions

- Literature research