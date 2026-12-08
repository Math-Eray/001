# three-cops-suffice-on-triangle-free-p6-f

**Original conjecture.** Theorem. Let G be a finite connected graph containing no induced P_6 (path on 6 vertices) and no triangle. Then c(G) <= 3. Moreover, the bound is attained: the Clebsch graph (the folded 5-cube, strong

**Current status.** PARTIAL — partial results; full conjecture open (DRAFT/PARTIAL: not a proof of the full conjecture).

## Results

| Result | Evidence |
|---|---|
| Theorem. Let G be a finite connected graph containing no induced P_6 (path on 6 vertices) and no triangle. Then c(G) <= 3. Moreover, the bound is attained: the Clebsch graph (the folded 5-cube, strongly regular with parameters (16,5,0,2)) is triangle-free, contains no induced P_6, and has cop number | 🟨 AI_REVIEWED, EMPIRICALLY_SUPPORTED, PARTIAL_RESULT |
| The class of (P_6, K_3)-free graphs is closed under taking induced subgraphs. Moreover: (i) every connected induced-P_6-free graph has diameter at most 4; (ii) every induced-P_6-free graph contains no induced cycle C_k with k >= 7; (iii) every non-bipartite (P_6, K_3)-free graph contains an induced  | 🟨 AI_REVIEWED |
| Let G be a connected (P_6, K_3)-free graph. Let v_1 \in V(G), let H_1 be a connected component of G - N[v_1], let v_2 \in N(v_1) have a neighbor in H_1, let H_2 be a connected component of H_1 - N[v_2], let v_3 \in N(v_2) \cap V(H_1) have a neighbor in H_2, and let H_3 be a connected component of H_ | 🟨 AI_REVIEWED |
| Under the hypotheses and notation of L2, let D_1 = (N(r) \cap N(v_1)) \setminus (N(v_2) \cup N(v_3)). For any two distinct vertices x_1, x_1' \in D_1, we have N(x_1') \subseteq N(x_1) \cup N(v_2). | 🟨 AI_REVIEWED |
| Every finite connected (P_6, K_3)-free graph G satisfies c(G) <= 3 (in fact, 3 cops can guarantee capture in at most 6 cop turns). | 🟨 AI_REVIEWED |
| The Clebsch graph Cl (on GF(2)^4 with connection set S = {e_1, e_2, e_3, e_4, (1,1,1,1)}) is isomorphic to the folded 5-cube on GF(2)^5 / <(1,1,1,1,1)>, is connected, is strongly regular with parameters (16, 5, 0, 2) (hence triangle-free), and is induced-P_6-free. | 🟨 AI_REVIEWED |
| The Clebsch graph Cl has cop number c(Cl) = 3. | 🟨 AI_REVIEWED |

## Open problems

- S0: Fix conventions as in the definitions and record that the hypothesis class is closed under induced subgraphs. Elementary facts to prove: (i) a connected induced
- S1: Literature sanity check (cite, do not re-prove). Find and check the exact statements and hypotheses of: (a) the Joret–Kamiński–Theis bound c <= t-2 for induced-
- S2: (B1) Prove that Cl is triangle-free: the sum of any two generators in {e1,e2,e3,e4,1111} is never a generator, so lambda = 0. Also check that mu = 2. This is a 
- S3: (B2) Show that Cl has no induced P_6. Plan: an exhaustive computer check over induced paths (16 vertices, so this is small), plus a human proof if possible. One
- S4: (B3) Prove c(Cl) >= 3. Sketch, to be written out in full: the robber is at v, and both cops are at positions not adjacent to v after the robber's move (the robb
- S5: (B4) Show c(Cl) <= 3 independently of (A). Solve the 3-cop game on Cl exactly by retrograde analysis (about 16^4 states times the player to move, with symmetry 
- S6: Reduction lemmas for a minimal counterexample (to be proved): (a) Twin blow-up: no induced P_6 contains two false twins, since no two vertices of P_6 have equal
- S7: Bipartite case: show c(G) <= 3 (ideally <= 2) for connected induced-P_6-free bipartite graphs. Possible tools: the van 't Hof–Paulusma dominating complete bipar

## Files

- [Proof](PROOF.md)
- [Limitations](LIMITATIONS.md)

## Reproduce

```sh
# no formal proof in this package
```

## Authors and contributions

Prepared with MathLab Studio for the repository owner; see AI_USAGE_DISCLOSURE.md. Cite other researchers' work as listed in References.

## References

- A cop-robber game on metric graphs (arXiv:2512.18468)
- Cops and robber on subclasses of $P_5$-free graphs (arXiv:2111.06079)
- Capture-time Extremal Cop-Win Graphs (arXiv:1703.04427)
- A study of cops and robbers in oriented graphs (arXiv:1811.06155)
- Cops and robbers pebbling in graphs (arXiv:2301.00434)
- Cops and robber on subclasses of \(P_5\)-free graphs (doi:10.1016/j.disc.2023.113353)
- The Cops and Robber game on graphs with forbidden (induced) subgraphs (doi:10.11575/cdm.v5i2.62032)
- A note on the Cops & Robber game on graphs embedded in non-orientable surfaces (doi:10.1007/s00373-012-1246-z)

_Last meaningful update: 2026-12-08_
