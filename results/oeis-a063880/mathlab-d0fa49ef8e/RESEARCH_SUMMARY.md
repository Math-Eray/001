# [A063880] Continue the overall conjecture

Research ID: res_d0fa49ef8edd47c4
Final state: **PARTIAL_RESULT**
Main result status: **UNPROVEN**

## Original statement

$\sigma(n) = 2\cdot\mathrm{usigma}(n) \implies n \equiv 108 \pmod{216}$

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript —: none (final-review policy: final:claude must all pass — NOT met; this is not the three-model triple review).
- Evidence labels: UNVERIFIED, EMPIRICALLY_SUPPORTED (12 successful sandboxed computation(s)), PARTIAL_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: not run.

## Open issues

- CRITICAL unproved-lemma @ S7, S8, S9; unresolvedObligations[0]: The candidate does not prove the original statement. It reduces the statement to two open claims: S7 (no even 3-prime core with a>=4, q>=13, b>=5, e>=3) and S8 (no powerful c with omega(c)>=4 other than 108). Both are marked unproved, and S9 depends on them. The candidate says this openly. As a referee I still have to record that the task is unmet. No proof of the frozen statement or of the locked Lean theorem mathlab_main is given.
- MAJOR unproved-lemma @ L7, L8 (and S5, S6): The statements for odd cores with at most 3 primes (L7) and for the structural bounds on even 3-prime cores (L8) rest on unformalized case analyses, so they are unproved. L8 supplies only a sketch, and its inequalities (for example A(p,k)<(5/4)p^delta(k), the 10-pair enumeration) are not shown. L7 gives only an outline, and the elimination of cells by mod-5 congruences and prime divisibility is asserted without detail. Neither lemma contributes to the target conclusion.
- MINOR exposition @ S7 dependsOn: S7 assumes the bounds a>=4, q>=13, b>=5, e>=3, which come from the unproved L8. Its dependsOn list contains only S3, so the dependency graph is misleading. The 'balanced regimes survive' claim is also not demonstrated.
- MINOR exposition @ L2 / S2 scoping: I checked the proved lemmas and found no errors. The relevant results are the CRT step and the equality case in L2; the 2-adic computation in L3; the defect identity in L4; the gcd computation in L5; the b=2 case (6*2^a=33) and the q|3 step in L6; and the product 323323/165888<2 in L9. The remaining problem is that the L2 equivalence (original statement iff 108 is the unique powerful solution) is only a reformulation. It adds no progress toward proving the statement, and the candidate should not present it as progress.

## Next possible directions

- Literature research