# Open obligations (updated 2026-12-02)

| id | obligation | track | status / next step |
|---|---|---|---|
| O1 | 100/91 exponent-{2,3}, `(|P|,|Q|)=(2,4)` exact exclusion | A3 | OPEN. Needs m=3 reconstruction or absorption branching + C implementation (FAILURE_MEMORY F1) |
| O2 | 100/91, ≥5 primes, general exponents | A | OPEN (k ≤ 4 certified) |
| O3 | F2 solutions at infinity, T=100/91 | B3 | PARTIAL (MAJOR PROGRESS): Master exponent bound `max(e,f) < 16·2^|S| − 1`, ALL infinitely many even–odd classes `(-1, K+3)` (K ≥ 1), and ALL 2-adic excess classes `|S| ≤ max(α,β) − 3` FORMALLY VERIFIED in Lean 4 (`MathProof/A063880InfF2.lean`); odd–odd zero-excess classes (`K ≥ 3`, e.g. `(0,5),(1,4),(2,3)`) remain OPEN |
| O4 | Lean formalisation of A5, B1, B2(general), C1 | 10.1 | A2 DONE (`A063880LastPrime.lean`), G1 + NM + Theorem U / U-skip + F2 uniform DONE (`A063880InfF2.lean`); A5/B1/B2/C1 NOT STARTED |
| O5 | Diff H1 adapter statements against upstream PR sources (PR 7246, 46250) before any external submission (needs user approval) | P0 | TODO |
| O6 | Retrieve Lean proof of Left-to-Solve odd 4-prime step (PR 7487) and compare with repo M2 | P0 | TODO |
| O7 | Sparsity audit (Track E: `asymp` claim, Wirsing remark) | E | NOT STARTED |
| O8 | 6 balanced exponent patterns (Track D) | D | NOT STARTED |
| O9 | Print axioms for `no_inf_F1_*` | audit | DONE: standard axioms (COMPUTATION_CERTIFICATES/lean_axioms_InfF1.txt) |
| O10 | 10/7 branch without 3; odd block k ≥ 6; a ≥ 3 block | — | OPEN (repo-level) |
| P-B3-1 | F2 for T=100/91: uniform argument for all classes with K ≥ K₀ | B3 | PARTIALLY RESOLVED (Lean 4): `A063880InfF2.lean` eliminates ALL even–odd classes `(-1, K+3)` and ALL 2-adic excess classes `|S| ≤ max(α,β) − 3` uniformly for all `K ≥ 1` via Theorem U / U-skip + Two-Stage Nested Crossing-Index + `stage2_NM_r`. Remaining gap: odd–odd zero-excess classes (`|S| = K > max(α,β) − 3`) |
| P-B3-2 | Run class certificates K=3 (and K=4) | B3 | `(-1, 6)` now eliminated unconditionally in Lean 4; odd–odd `(0,5),(1,4),(2,3)` remain INCONCLUSIVE in `COMPUTATION_CERTIFICATES/run_100_91_*.txt` |
| P-B3-3 | Lean formalisation of F2 Theorem 1 (compactness) / Fact Z1 | 10.1 | NOT STARTED |
| P-B3-4 | Transfer Theorems 1–2 to T = 2, 3, (N+3)/N (check Fact Z analogues per domain) | B | NOT STARTED |
| P-B3-5 | Absorption-chain counting for large α: the α primitive divisors ℓ_j ≡ 1 mod 2^{j+1} of p^{m2^j}+1 must be absorbed by 1+q^f or by s−1; no contradiction yet (one s−1 can absorb several ℓ_j) | B3/C | OPEN |
| P-B3-6 | Close node shape `{X,S}` + big component (two-scale NM; partial: x^f ≳ ε^{-1/2}) | B3 | OPEN — this is the only open-node shape remaining in the class-(2,3) diagnostic |
| P-B3-7 | Independent audit of near_miss_and_absorption.md | review | DONE: no FATAL; fixes applied (REVIEW_REPORTS/audit_near_miss.md) |
| P-B3-8 | T=2, K=5 classes (1,5),(2,4): 9 explicit open nodes, all from near-miss {3,5,19,103,1399} (∏ = 2 − 1/6844608); dedicated unit-residual lemma or certified finite scan | B3 | OPEN (open_nodes/T2_1_5.json, T2_2_4.json) |
