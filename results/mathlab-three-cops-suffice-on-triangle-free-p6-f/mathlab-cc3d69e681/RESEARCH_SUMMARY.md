# Three cops suffice on triangle-free P6-free graphs, and this is tight

Research ID: res_cc3d69e681ee4c22
Final state: **PARTIAL_RESULT**
Main result status: **UNPROVEN**

## Contribution & Significance Assessment (成果含金量评估)

- **Rating / 评级**: D 级 · 主定理未证出（仅有阶段性部分成果） (Tier D · Main Theorem Unproved (Partial Progress Only))
- **Summary / 一句话定位**: 主命题尚未证出，但已证出 6 条局部引理/充分条件，并定位了 1 处关键障碍
- **Caliber / 大致水平**: 能不能发表：目前不能直接发表（主定理未证出，且局部引理未做独立原创性核查与 Lean 验证）。适合先存 Git 作为科研笔记或下一步收窄命题的跳板。
- **Basis / 评估依据**: 不能作为原猜想的完整证明发表；已证出的局部引理与障碍分析可作为科研笔记存档，本身通常不足以直接投稿，除非从中提炼出一个独立且前人未覆盖的子定理重新立项。
- **How to raise impact / 提升建议**: 如果已经连续多轮卡在主定理核心，不建议继续盲目点拆小目标烧额度；建议先存 Git 止损，再挑一条有价值的局部条件或子类另开新研究（把新命题设为可完整证完的定理）。

### Partial results proved so far (目前已证出的阶段性引理)

- **L1**: The class of (P_6, K_3)-free graphs is closed under taking induced subgraphs. Moreover: (i) every connected induced-P_6-free graph has diameter at most 4; (ii) every induced-P_6-free graph contains no induced cycle C_k with k >= 7; (iii) every non-bipartite (P
- **L2**: Let G be a connected (P_6, K_3)-free graph. Let v_1 \in V(G), let H_1 be a connected component of G - N[v_1], let v_2 \in N(v_1) have a neighbor in H_1, let H_2 be a connected component of H_1 - N[v_2], let v_3 \in N(v_2) \cap V(H_1) have a neighbor in H_2, an
- **L3**: Under the hypotheses and notation of L2, let D_1 = (N(r) \cap N(v_1)) \setminus (N(v_2) \cup N(v_3)). For any two distinct vertices x_1, x_1' \in D_1, we have N(x_1') \subseteq N(x_1) \cup N(v_2).
- **L4**: Every finite connected (P_6, K_3)-free graph G satisfies c(G) <= 3 (in fact, 3 cops can guarantee capture in at most 6 cop turns).
- **L5**: The Clebsch graph Cl (on GF(2)^4 with connection set S = {e_1, e_2, e_3, e_4, (1,1,1,1)}) is isomorphic to the folded 5-cube on GF(2)^5 / <(1,1,1,1,1)>, is connected, is strongly regular with parameters (16, 5, 0, 2) (hence triangle-free), and is induced-P_6-f
- **L6**: The Clebsch graph Cl has cop number c(Cl) = 3.

### Discovered mathematical barriers (已探明的主要障碍)

- Proved that every vertex is at distance <= 2 from any induced C_5, N_2(C_5) is an independent set with neighbors only in the degree-2 attachment classes A_i, and B_4 \cup B_5 \cup N_2(C_5) is an independent set undominat

## Original statement

Theorem. Let G be a finite connected graph containing no induced P_6 (path on 6 vertices) and no triangle. Then c(G) <= 3. Moreover, the bound is attained: the Clebsch graph (the folded 5-cube, strongly regular with parameters (16,5,0,2)) is triangle-free, contains no induced P_6, and has cop number exactly 3.

## What was established

- No formal (Lean) verification was completed.
- Independent final reviews on manuscript —: none (final-review policy: final:claude must all pass — NOT met; this is not the three-model triple review).
- Evidence labels: AI_REVIEWED, EMPIRICALLY_SUPPORTED (2 successful sandboxed computation(s)), PARTIAL_RESULT — meanings and the full trace in evidence-ledger.json.
- Solver strategy: escalate (switches: 0).
- Novelty audit: not run.

## Open issues

- MINOR formal-alignment @ Whole proof vs. locked Lean statement: The proof is informal. Round and capture timing is not tied to the Lean `Captures` definition, which uses history-dependent strategies and an explicit capture condition. Both players' strategies in the proof are in fact positional or time-indexed, so they fit the Lean model. This is not argued, and no Lean proof is supplied.
- MINOR exposition @ L1 and S1: Lemma L1 (diameter at most 4, no induced C_k for k >= 7, induced C_5 in non-bipartite members) is never used in the proof of c(G) <= 3 or in the Clebsch part. S1 and the stated dependencies are padding. Also, 'at most 6 cop turns' in L4 is only loosely tallied. Both cases do give capture by Turn 6.
- MINOR exposition @ L4, Case B, robber moves to x_1': Several uses of earlier facts are left implicit. They are all correct: x_1' is not in N[x_1] by triangle-freeness through r; x_1' is not in N[v_2] or N[v_3] by definition of D_1; v_1 lies in N(x_1) so L3 covers the robber moving to v_1; and a robber move to r and back is also covered.

## Next possible directions

- Literature research