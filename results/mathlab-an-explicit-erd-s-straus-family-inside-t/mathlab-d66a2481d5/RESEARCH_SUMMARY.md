# An explicit Erdős-Straus family inside the uncovered class 121 mod 840

Research ID: res_d66a2481d5ec413f
Final state: **COMPLETED**
Main result status: **REVIEWED_UNFORMALIZED**

## Original statement

For every integer x >= 1, let a(x) = 4 p2(x, 120, 89) + 1 = 170520x - 42719, where p2(x, y, z) = x(4yz - z - 1) - yz. Then a(x) ≡ 121 (mod 840) and there exist positive integers b(x), c(x), d(x), given by Ghermoul's explicit solution for the p2 family, such that 4/a(x) = 1/b(x) + 1/c(x) + 1/d(x).

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript 3f2508e584cf8e9f: final:claude=PASS (final-review policy: final:claude must all pass — met; this is not the three-model triple review).
- Evidence labels: AI_REVIEWED, EMPIRICALLY_SUPPORTED (7 successful sandboxed computation(s)), HUMAN_REVIEWED — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: Theorem 1 - main representation on a(x) = 170520x - 42719:IMPLIED_BY_KNOWN_RESULT, Lemma general - representation for all x,y,z >= 1 in the p2 family:IMPLIED_BY_KNOWN_RESULT, Residue computation - a(x) congruent to 121 mod 840:IMPLIED_BY_KNOWN_RESULT, Proposition uniqueness - polynomial split with largest denominator aAB is unique:POSSIBLY_NOVEL → reclassified as ALTERNATIVE_PROOF.

## Open issues

- MAJOR unverifiable-citation @ L5 / S6 / Step 5: The frozen statement requires b, c, d to be the ones given by Ghermoul's explicit p2 solution. The candidate never checks that its (b, c, d) = (zA, zAB, aAB) is Ghermoul's formula. L5 and S6 are marked unproved, and the unresolved obligation says so. The mathematical core is therefore a proof of a related statement: for every x >= 1, some positive integers b, c, d exist that solve the equation. It is not a proof of the frozen statement's clause 'given by Ghermoul's explicit solution'. The candidate is honest about this gap.
- MINOR hidden-assumption @ L3 / S5 / L5 justification: The uniqueness lemma L3 is offered as 'strong structural evidence' that the formula is Ghermoul's. It does not show this. L3 only covers polynomial pairs {b, c} with multiplier 4y-1 and d = aAB. Ghermoul's published solution may have a different shape, for example a different d, rational rather than polynomial entries, or a different multiplier. The sandbox 'Type II' obstruction checks are also irrelevant to what the paper states.
- MINOR exposition @ L5 statement: L5 mixes a bibliographic identification with the claim that the paper has no extra domain restrictions 'that fail at (120, 89)'. This is vague. Moreover, the candidate's own formulas are valid for all x, y, z >= 1, so any restriction in the paper is irrelevant to the candidate's own proof. It matters only for the identification.
- MINOR unverifiable-citation @ L5 / Step 5 / S6: The excerpt of Ghermoul supplied to me prints eqs. (26)-(28) in full. Eq. (29) is cut off right after the formula for d_2, so its number is not visible. The proof's remark that eq. (28) reproduces '22 terms' and that substituting into eq. (9) gives the same three denominators are not shown in the text. The proof does not depend on any of these remarks.
- MINOR exposition @ L3 / S5 / Step 3: The uniqueness lemma on 'Type I' solutions is never used to prove the frozen statement. 'Type I' is not defined. The primitivity and irreducibility claims for A and B are stated with little justification. Including L3 and S5 makes the proof look as if it needs them.
- MINOR exposition @ L2 / Step 2: The proof shows a>z but only uses it for the ordering c<d. The statement does not require distinctness or ordering, so the extra claim is harmless. The bound B>=3z-1 is used implicitly in a-z=(4x-1)B-2z.
- MINOR exposition @ Section 'Verification status and limitations', Limitations item (1); Abstract; 'Research contribution' section: Proposition 7 (uniqueness of the split with one denominator aAB) is a result proved here that is not part of Ghermoul's specialization. However, Limitation (1) lists the new content as only the mod-840 computation and the self-contained proof, and the Research-contribution section withdraws all originality claims. The disclosure does not mention or classify the uniqueness remark.
- MINOR exposition @ Abstract, sentence on uniqueness: The abstract says the result holds among splits with *largest* denominator aAB. Proposition 7 assumes only that one denominator equals aAB, with b,d in Z[x,y,z]\{0}, which is a stronger statement. The abstract's paraphrase is weaker than the proposition and does not match its hypotheses.
- MINOR exposition @ Title: The title uses set inclusion for a polynomial, which is an abuse of notation.
- MINOR exposition @ Section 'Verification status and limitations', Status, first bullet: The manuscript makes a claim about its own review process ('the review raised only minor issues, which are addressed above') that readers cannot verify. It could be mistaken for peer review.

## Next possible directions

- Literature research