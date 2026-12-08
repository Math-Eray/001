# An explicit Erdős-Straus family inside the uncovered class 121 mod 840

Research ID: res_d66a2481d5ec413f
Final state: **NOVELTY_AUDIT**
Main result status: **FORMALLY_VERIFIED**

## Contribution & Significance Assessment (成果含金量评估)

- **Rating / 评级**: B 级 · 新证法 / 局部新命题（短注或技术报告级） (Tier B · Alternative Proof / Narrow New Proposition)
- **Summary / 一句话定位**: 主体结论已由前人覆盖（3 条已知），但给出了更清晰的自洽证法及 1 条局部潜在新命题
- **Caliber / 大致水平**: 大致相当于：本科科研/课程项目报告、技术短注（Note）、或冲击更大开放问题前的热身引理；通常不足以单独投主流原创期刊。
- **Basis / 评估依据**: 证明已通过 Lean 4 验证，逻辑可靠性很高，但因为主体定理已被前人涵盖，原创度主要集中在局部命题或证法本身。
- **How to raise impact / 提升建议**: 如果想大幅提高含金量，不要停留在前人定理的特例上，可以沿着这条工具去攻克前人尚未覆盖的剩余类/开放情形，并加上 Lean 4 形式化。

### Claim-by-claim novelty breakdown (逐条结论原创度)

- **Theorem 1 - main representation on a(x) = 170520x - 42719** — `IMPLIED_BY_KNOWN_RESULT` · Low. The manuscript gives a self-contained verification through the polynomial identity (4y - 1)a + 1 = 4AB and elementary lower bounds for A and B. That is an alternative verification of already stated formulas, not a new method for producing Erdős-Straus decompositions.
- **Lemma general - representation for all x,y,z >= 1 in the p2 family** — `IMPLIED_BY_KNOWN_RESULT` · Low. The proof uses only polynomial expansion and elementary inequalities. It is a clean alternative proof of a known identity, not a new construction or technique.
- **Residue computation - a(x) congruent to 121 mod 840** — `IMPLIED_BY_KNOWN_RESULT` · None. The residue is obtained by one division with remainder. The observation that the chosen (120,89) specialization lands in the 121 mod 840 class is a routine check, not a new method.
- **Proposition uniqueness - polynomial split with largest denominator aAB is unique** — `POSSIBLY_NOVEL` · Low to modest. The proof is a standard divisor argument in the UFD Z[x,y,z]: clearing denominators, factoring A and B as irreducible linear polynomials, and evaluating at y = 1/4 to restrict the divisor D = (4y - 1)b - AB to A or AB^2. The argument is elementary and the technique is standard; any novelty, if present, would lie in the narrow statement itself, not in the method.

## Original statement

For every integer x >= 1, let a(x) = 4 p2(x, 120, 89) + 1 = 170520x - 42719, where p2(x, y, z) = x(4yz - z - 1) - yz. Then a(x) ≡ 121 (mod 840) and there exist positive integers b(x), c(x), d(x), given by Ghermoul's explicit solution for the p2 family, such that 4/a(x) = 1/b(x) + 1/c(x) + 1/d(x).

## What was established

- Lean 4 kernel-checked proof of the locked statement `def mathlab_p2 (x y z : Int) : Int :=
  x * (4 * y * z - z - 1) - y * z

def mathlab_p2_a (x : Int) : Int :=
  4 * mathlab_p2 x 120 89 + 1

def mathlab_p2_factor (x : Int) : Int :=
  4 * x * 120 - x - 120

def mathlab_p2_coefficient : Int :=
  (4 * 120 - 1) * 89 - 1

theorem mathlab_main (x : Int) (hx : 1 ≤ x) :
    mathlab_p2_a x = 170520 * x - 42719 ∧
    mathlab_p2_a x % 840 = 121 ∧
    (∃ b c d : Int,
      b = 89 * mathlab_p2_factor x ∧
      c = mathlab_p2_factor x * mathlab_p2_coefficient * mathlab_p2_a x ∧
      d = 89 * mathlab_p2_factor x * mathlab_p2_coefficient ∧
      0 < b ∧ 0 < c ∧ 0 < d ∧
      4 * b * c * d = mathlab_p2_a x * (c * d + b * d + b * c))`.
- Independent final reviews on manuscript 0366c0e075f0d0db: final:claude=PASS (final-review policy: final:claude must all pass — met; this is not the three-model triple review).
- Evidence labels: FORMALLY_VERIFIED (formal ↔ natural-language alignment checked by an AI reviewer only), AI_REVIEWED, EMPIRICALLY_SUPPORTED (22 successful sandboxed computation(s)), HUMAN_REVIEWED — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: Theorem 1 - main representation on a(x) = 170520x - 42719:IMPLIED_BY_KNOWN_RESULT, Lemma general - representation for all x,y,z >= 1 in the p2 family:IMPLIED_BY_KNOWN_RESULT, Residue computation - a(x) congruent to 121 mod 840:IMPLIED_BY_KNOWN_RESULT, Proposition uniqueness - polynomial split with largest denominator aAB is unique:POSSIBLY_NOVEL → reclassified as ALTERNATIVE_PROOF.

## Open issues

- MAJOR unverifiable-citation @ L5 / S6 / Step 5: The frozen statement requires b, c, d to be the ones given by Ghermoul's explicit p2 solution. The candidate never checks that its (b, c, d) = (zA, zAB, aAB) is Ghermoul's formula. L5 and S6 are marked unproved, and the unresolved obligation says so. The mathematical core is therefore a proof of a related statement: for every x >= 1, some positive integers b, c, d exist that solve the equation. It is not a proof of the frozen statement's clause 'given by Ghermoul's explicit solution'. The candidate is honest about this gap.
- MINOR hidden-assumption @ L3 / S5 / L5 justification: The uniqueness lemma L3 is offered as 'strong structural evidence' that the formula is Ghermoul's. It does not show this. L3 only covers polynomial pairs {b, c} with multiplier 4y-1 and d = aAB. Ghermoul's published solution may have a different shape, for example a different d, rational rather than polynomial entries, or a different multiplier. The sandbox 'Type II' obstruction checks are also irrelevant to what the paper states.
- MINOR exposition @ L5 statement: L5 mixes a bibliographic identification with the claim that the paper has no extra domain restrictions 'that fail at (120, 89)'. This is vague. Moreover, the candidate's own formulas are valid for all x, y, z >= 1, so any restriction in the paper is irrelevant to the candidate's own proof. It matters only for the identification.
- MINOR unverifiable-citation @ L5 / Step 5 / S6: The excerpt of Ghermoul supplied to me prints eqs. (26)-(28) in full. Eq. (29) is cut off right after the formula for d_2, so its number is not visible. The proof's remark that eq. (28) reproduces '22 terms' and that substituting into eq. (9) gives the same three denominators are not shown in the text. The proof does not depend on any of these remarks.
- MINOR exposition @ L3 / S5 / Step 3: The uniqueness lemma on 'Type I' solutions is never used to prove the frozen statement. 'Type I' is not defined. The primitivity and irreducibility claims for A and B are stated with little justification. Including L3 and S5 makes the proof look as if it needs them.
- MINOR exposition @ L2 / Step 2: The proof shows a>z but only uses it for the ordering c<d. The statement does not require distinctness or ordering, so the extra claim is harmless. The bound B>=3z-1 is used implicitly in a-z=(4x-1)B-2z.
- MINOR unverifiable-citation @ L5 / Step 5 / S6: L5 calls the cited text 'verbatim', but the supplied excerpt is elided in places. Eq. (9) is shown only from its middle. The label of the d_2 formula is cut off, and the eq. (28) expansion is partly truncated. The candidate's claims about eq. (29) and about 'all 22 terms' go slightly beyond what the pasted text shows.
- MINOR exposition @ S5 / L3: S5 says the pair {zA, zAB} is unique 'among Type I solutions with d = aAB'. L3 only treats pairs {b,c} with 1/b + 1/c = (4y-1)/(AB), and does not treat d. The result is also not used anywhere in the proof of the frozen statement.
- MINOR formal-alignment @ S7 (Lean script) and S3/L2 naming: The Lean tactic script is described but was not compiled. The 'ring' step for hid needs 479*a+1 = 4*k*f as an explicit lemma, because mathlab_p2_a is a def. Separately, L2 names c = zAB and d = aAB, while the locked Lean statement and Ghermoul use c = aAB and d = zAB. S6 reconciles this by swapping, but the naming is confusing. The statement is symmetric in (b,c,d), so correctness is unaffected.
- MINOR unverifiable-citation @ L5 / S6 / Step 5: L5 and Step 5 call the match with Ghermoul 'verbatim' and cite eq. (29) and the numbering 3.1 (9)-(12) and 3.2 (26)-(29). The supplied excerpt is truncated. It shows eqs. (9)-(12), (22)-(28) and the start of d_2, but it cuts off before the end of d_2 and before any (29) label. The explicit printed form of p_2 is not in the excerpt. It is only reconstructed from eq. (12) and the relabeling. The claim that the 22-term expansion in (28) was checked term by term rests on a sandbox script whose input is not shown.
- MINOR exposition @ S4 vs S6 vs L6 / Lean statement: The labelling of (b,c,d) is inconsistent. S4 takes c = zAB and d = aAB. S6 swaps these, so c_2 = aAB and d_2 = zAB. The locked Lean statement uses c = f*k*a, which is aAB, and d = 89*f*k, which is zAB. The ordering claims (c<d in S4, d_2<c_2 in S6) are each correct for their own labelling. The reader must track the swap to see that the Lean triple is the S6 triple.
- MINOR formal-alignment @ S7 / Step 6 (Lean proof): The Lean 4 proof is marked 'proved', but no compilation result is given. The sandbox runs only checked the statement symbolically in Python. The tactic steps (omega on goals with the multiplication x*(literal expression), the rw chain with ← Int.mul_add, and the final AC simp) look plausible to me, but they were not machine-checked in the evidence. The Lean proof is not needed for the mathematical claim, since L6 proves the identity by hand.
- MINOR exposition @ L3 / S5 / Step 3: The uniqueness lemma (Type I split) is not used in the proof of the frozen statement, and 'Type I' is never defined. The argument is sound (primitive irreducibles A and B, evaluation at y=1/4), but it adds length and could be mistaken for a needed step.
- MINOR unverifiable-citation @ L5 / Step 5 / S6: L5 is labelled "proved" and its proof says the Ghermoul text is "verbatim". It cites the paper's eqs. (8), (9)–(12) and (26)–(29) and says eq. (29) gives d_2. The supplied excerpt is truncated with "[…]". Eq. (8) is not visible. For d_2 the excerpt shows the formula z(4xy-x-y)((4y-1)z-1) but cuts off before the equation number. The claim that the paper imposes no side conditions on the domain rests on the abstract (x,y,z>=1) and the elided text. The paper's x,y,z are relabelled (s,gamma,kappa), which L5 handles correctly.
- MINOR formal-alignment @ S7 / L6 / Step 6: The Lean proof is marked "proved" and described as complete, with zero sorry. No Lean compile result is reported. The sandbox only checked the statement symbolically in Z[x]. The tactic script (omega with constant products, generalize, rw [← Int.mul_add], AC simp only) was not run. It looks plausible, but its status should be "unchecked by a compiler". The Lean statement is the locked one and matches the mathematics, with c and d swapped relative to the paper's naming.
- MINOR exposition @ L3 / S5 / Step 3: The uniqueness lemma (Type I polynomial pairs) is not needed for the frozen statement. Its scope is limited to polynomial pairs {b,c} with a fixed multiplier. The sandbox "Type II counterexample" output is not used in the proof. The argument itself is sound: A and B are primitive irreducible and non-associate, and the evaluation at y=1/4 is valid.
- MINOR unverifiable-citation @ Proof of Lemma 3 (Agreement with Ghermoul's printed formulas), sentence 'Ghermoul imposes no side conditions on $x,y,z$ beyond $x,y,z\ge 1$.': This is a claim about what the source contains. By the manuscript's own account, the excerpt it used breaks off at the label of eq. (29), so it cannot show that no side conditions come later in the paper. The mathematics does not depend on this claim, because Lemma 2 proves the representation for all $x,y,z\ge1$. The claim only affects the attribution.
- MINOR overgeneralization @ Section 'Limitations', item 3 (Scope), last sentence: The 'Mordell–Schinzel obstruction' is stated loosely and without a citation. Schinzel's result concerns polynomial identities in the progression parameter, with conditions on the leading coefficients. 'A single polynomial identity cannot cover a whole class' paraphrases it imprecisely, and the conclusion 'so only proper subprogressions ... can be covered in this way' depends on that paraphrase. The text labels this as background only and the main result does not use it, so the severity is minor.
- MINOR unverifiable-citation @ Section 1, paragraph 'Background (not used logically)': The claim about Mordell's identities, that the conjecture holds outside the six classes modulo 840, has no citation. The claim is correct and is not used in any proof.
- MINOR formal-alignment @ Remark after the proof of Theorem 1; Lean theorem mathlab_main: The Lean statement establishes (i), (ii), the explicit forms, positivity and the cleared-denominator identity. It does not formalize the ordering $b_2<d_2<c_2$ or pairwise distinctness, which Theorem 1(iii) and the abstract assert. The original statement does not require the ordering, and the Remark correctly lists what is formalized. Still, readers should know that the ordering is proved only on paper. I checked that the Lean definitions match the paper: mathlab_p2_factor $=479x-120=A$ and mathlab_p2_coefficient $=42630=B$. Since $b,c,d>0$ and $a(x)>0$, the cleared form is equivalent to the reciprocal identity.

## Next possible directions

- Literature research