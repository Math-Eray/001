# An explicit Erdős-Straus family inside the uncovered class 121 mod 840

Research ID: res_d66a2481d5ec413f
Final state: **MANUSCRIPT_GENERATION**
Main result status: **REVIEWED_UNFORMALIZED**

## Original statement

For every integer x >= 1, let a(x) = 4 p2(x, 120, 89) + 1 = 170520x - 42719, where p2(x, y, z) = x(4yz - z - 1) - yz. Then a(x) ≡ 121 (mod 840) and there exist positive integers b(x), c(x), d(x), given by Ghermoul's explicit solution for the p2 family, such that 4/a(x) = 1/b(x) + 1/c(x) + 1/d(x).

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript e06c749a09be0b4d: final:claude=PASS (final-review policy: final:claude must all pass — met; this is not the three-model triple review).
- Evidence labels: AI_REVIEWED, EMPIRICALLY_SUPPORTED (7 successful sandboxed computation(s)) — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: not run.

## Open issues

- MAJOR unverifiable-citation @ L5 / S6 / Step 5: The frozen statement requires b, c, d to be the ones given by Ghermoul's explicit p2 solution. The candidate never checks that its (b, c, d) = (zA, zAB, aAB) is Ghermoul's formula. L5 and S6 are marked unproved, and the unresolved obligation says so. The mathematical core is therefore a proof of a related statement: for every x >= 1, some positive integers b, c, d exist that solve the equation. It is not a proof of the frozen statement's clause 'given by Ghermoul's explicit solution'. The candidate is honest about this gap.
- MINOR hidden-assumption @ L3 / S5 / L5 justification: The uniqueness lemma L3 is offered as 'strong structural evidence' that the formula is Ghermoul's. It does not show this. L3 only covers polynomial pairs {b, c} with multiplier 4y-1 and d = aAB. Ghermoul's published solution may have a different shape, for example a different d, rational rather than polynomial entries, or a different multiplier. The sandbox 'Type II' obstruction checks are also irrelevant to what the paper states.
- MINOR exposition @ L5 statement: L5 mixes a bibliographic identification with the claim that the paper has no extra domain restrictions 'that fail at (120, 89)'. This is vague. Moreover, the candidate's own formulas are valid for all x, y, z >= 1, so any restriction in the paper is irrelevant to the candidate's own proof. It matters only for the identification.
- MINOR unverifiable-citation @ L5 / Step 5 / S6: The excerpt of Ghermoul supplied to me prints eqs. (26)-(28) in full. Eq. (29) is cut off right after the formula for d_2, so its number is not visible. The proof's remark that eq. (28) reproduces '22 terms' and that substituting into eq. (9) gives the same three denominators are not shown in the text. The proof does not depend on any of these remarks.
- MINOR exposition @ L3 / S5 / Step 3: The uniqueness lemma on 'Type I' solutions is never used to prove the frozen statement. 'Type I' is not defined. The primitivity and irreducibility claims for A and B are stated with little justification. Including L3 and S5 makes the proof look as if it needs them.
- MINOR exposition @ L2 / Step 2: The proof shows a>z but only uses it for the ordering c<d. The statement does not require distinctness or ordering, so the extra claim is harmless. The bound B>=3z-1 is used implicitly in a-z=(4x-1)B-2z.
- MINOR unverifiable-citation @ Section 1, paragraph 'Ghermoul's p_2 solution (cited)'; Limitations item 1; AI usage disclosure: The original statement requires that b,c,d be 'given by Ghermoul's explicit solution'. This attribution rests only on a researcher-supplied HTML excerpt of arXiv:2508.07383v1. The harness reports 0 of 1 citations verified, and the section and equation numbers (Sec. 3.1 eqs. (9)-(12), Sec. 3.2 Case 2 eqs. (26)-(29)) were not independently checked. The mathematical content is proved independently, and the manuscript discloses the limitation honestly.
- MINOR exposition @ Section 'Verification status and limitations', second paragraph: The text says exact symbolic computations confirm that c_2 agrees with the expanded polynomial in Ghermoul's eq. (28). Neither that polynomial nor the comparison appears in the manuscript, so the reader cannot check the claim.
- MINOR exposition @ Section 'Verification status and limitations', second paragraph, first sentence: The sentence says the proof 'uses' symbolic computations, but the next sentence says they are not part of the proof. It also refers to an internal pipeline item ('the proof candidate') that the reader cannot see.
- MINOR exposition @ Bibliography (\bibliography{references}): The bibliography file is not part of the frozen manuscript, so the entry for ghermoul2025 cannot be checked.

## Next possible directions

- Literature research