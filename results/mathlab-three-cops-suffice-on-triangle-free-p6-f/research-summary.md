# Three cops suffice on triangle-free P6-free graphs, and this is tight

Research ID: res_cc3d69e681ee4c22
Final state: **COMPLETED**
Main result status: **REVIEWED_UNFORMALIZED**

## Contribution & Significance Assessment (成果含金量评估)

- **Rating / 评级**: C 级 · 已知结果复现 / 文献核验级 (Tier C · Replication / Exposition of Known Result)
- **Summary / 一句话定位**: 主要结论均已被现有文献涵盖，属于复现、特化或整理性工作
- **Caliber / 大致水平**: 大致相当于：高质量学习复现笔记 / 文献验证记录，不适合作为原创研究论文投稿。
- **Basis / 评估依据**: 结论已由前人给出且未形式化，主要价值在于把细节补全、验证无误，作为自己后续研究的可靠基石。
- **How to raise impact / 提升建议**: 把这份已验证的结论沉淀到经验库，以此为基础转向真正尚未解决的开放子问题。

### Claim-by-claim novelty breakdown (逐条结论原创度)

- **thm:main-upper-c-le-3** — `IMPLIED_BY_KNOWN_RESULT` · Low: the nested-component / Gyarfas-path confinement argument ($H_1 \supseteq H_2 \supseteq H_3$) is the standard method used for the $P_t$-free bound and for the Liu result; no distinct method is demonstrated for the cop-number bound itself.
- **thm:upper-capture-by-6-cop-turns** — `INCONCLUSIVE` · Inconclusive: the explicit six-move strategy using $H_1, H_2, H_3$, Lemma lem:singleton and Lemma lem:D1 is concrete, but without a capture-time comparison in the literature its novelty cannot be assessed; the underlying confinement method is standard, as noted above.
- **thm:clebsch-structure-SRG-16-5-0-2-P6-free** — `KNOWN` · Low: the $\mathbb{F}_2^5 / \langle \mathbf{1} \rangle$ and subset-of-[5] models and the case analysis by $S_5$ symmetry are standard presentations of the folded 5-cube.
- **thm:clebsch-cop-number-3** — `INCONCLUSIVE` · Inconclusive: the counting argument using $|N[r] \cap N[c]| = 2$ from $\lambda=0$ and $\mu=2$ is elementary and standard in form for strongly regular graphs, but no prior application to the Clebsch graph was located, so novelty cannot be assessed; do not treat this as evidence of originality.

## Original statement

Theorem. Let G be a finite connected graph containing no induced P_6 (path on 6 vertices) and no triangle. Then c(G) <= 3. Moreover, the bound is attained: the Clebsch graph (the folded 5-cube, strongly regular with parameters (16,5,0,2)) is triangle-free, contains no induced P_6, and has cop number exactly 3.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript 0bbdd43312a67768: final:claude=PASS (final-review policy: final:claude must all pass — met; this is not the three-model triple review).
- Evidence labels: AI_REVIEWED, EMPIRICALLY_SUPPORTED (2 successful sandboxed computation(s)), HUMAN_REVIEWED — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: thm:main-upper-c-le-3:IMPLIED_BY_KNOWN_RESULT, thm:upper-capture-by-6-cop-turns:INCONCLUSIVE, thm:clebsch-structure-SRG-16-5-0-2-P6-free:KNOWN, thm:clebsch-cop-number-3:INCONCLUSIVE → reclassified as REPLICATION_STUDY.

## Open issues

- MINOR formal-alignment @ Whole proof vs. locked Lean statement: The proof is informal. Round and capture timing is not tied to the Lean `Captures` definition, which uses history-dependent strategies and an explicit capture condition. Both players' strategies in the proof are in fact positional or time-indexed, so they fit the Lean model. This is not argued, and no Lean proof is supplied.
- MINOR exposition @ L1 and S1: Lemma L1 (diameter at most 4, no induced C_k for k >= 7, induced C_5 in non-bipartite members) is never used in the proof of c(G) <= 3 or in the Clebsch part. S1 and the stated dependencies are padding. Also, 'at most 6 cop turns' in L4 is only loosely tallied. Both cases do give capture by Turn 6.
- MINOR exposition @ L4, Case B, robber moves to x_1': Several uses of earlier facts are left implicit. They are all correct: x_1' is not in N[x_1] by triangle-freeness through r; x_1' is not in N[v_2] or N[v_3] by definition of D_1; v_1 lies in N(x_1) so L3 covers the robber moving to v_1; and a robber move to r and back is also covered.
- MINOR exposition @ Section 5, Remarks and Limitations, item 3 (Role of the hypotheses), first sentence: The sentence says the strategy places cops only after the robber has chosen a start. That is false. In the proof of Theorem 1.2, all three cops are placed at $v_1$ before the robber chooses $r^{(0)}$. Only the later choices ($v_2,v_3,v_4,x_1$) depend on where the robber is. The proof itself is correct; only this description of it is wrong.
- MINOR exposition @ Lemma 2.4 (lem:basic), title and closing annotation: The lemma is titled 'Hereditary closure and odd cycles', but its statement and proof never mention odd cycles; they cover diameter. The annotation 'not used in the proof of the main theorem beyond context' is also awkwardly worded.

## Next possible directions

- Literature research