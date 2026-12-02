# Open obligations (updated 2026-12-02)

| id | obligation | track | status / next step |
|---|---|---|---|
| O1 | 100/91 exponent-{2,3}, `(|P|,|Q|)=(2,4)` exact exclusion | A3 | OPEN. Needs m=3 reconstruction or absorption branching + C implementation (FAILURE_MEMORY F1) |
| O2 | 100/91, ≥5 primes, general exponents | A | OPEN (k ≤ 4 certified) |
| O3 | F2 solutions at infinity, T=100/91 | B3 | PARTIAL: classes K≤2 excluded (certificates); per-class finiteness + B&B termination proved (CANDIDATE_PROOFS/F2_compactness_termination.md) |
| O4 | Lean formalisation of A5, B1, B2(general), C1 | 10.1 | A2 DONE (MathProof/A063880LastPrime.lean); rest NOT STARTED |
| O5 | Diff H1 adapter statements against upstream PR sources (PR 7246, 46250) before any external submission (needs user approval) | P0 | TODO |
| O6 | Retrieve Lean proof of Left-to-Solve odd 4-prime step (PR 7487) and compare with repo M2 | P0 | TODO |
| O7 | Sparsity audit (Track E: `asymp` claim, Wirsing remark) | E | NOT STARTED |
| O8 | 6 balanced exponent patterns (Track D) | D | NOT STARTED |
| O9 | Print axioms for `no_inf_F1_*` | audit | DONE: standard axioms (COMPUTATION_CERTIFICATES/lean_axioms_InfF1.txt) |
| O10 | 10/7 branch without 3; odd block k ≥ 6; a ≥ 3 block | — | OPEN (repo-level) |
| P-B3-1 | F2 for T=100/91: uniform argument for all classes with K ≥ K₀ (infinitely many classes; Theorem 1/2 handle one class at a time) | B3 | OPEN — main gap |
| P-B3-2 | Run class certificates K=3 (and K=4) | B3 | running; see COMPUTATION_CERTIFICATES/f2_class_100_91.txt |
| P-B3-3 | Lean formalisation of F2 Theorem 1 (compactness) / Fact Z1 | 10.1 | NOT STARTED |
| P-B3-4 | Transfer Theorems 1–2 to T = 2, 3, (N+3)/N (check Fact Z analogues per domain) | B | NOT STARTED |
| P-B3-5 | Absorption-chain counting for large α: the α primitive divisors ℓ_j ≡ 1 mod 2^{j+1} of p^{m2^j}+1 must be absorbed by 1+q^f or by s−1; no contradiction yet (one s−1 can absorb several ℓ_j) | B3/C | OPEN |
| P-B3-6 | Close node shape `{X,S}` + big component (two-scale NM; partial: x^f ≳ ε^{-1/2}) | B3 | OPEN — this is the only open-node shape remaining in the class-(2,3) diagnostic |
| P-B3-7 | Independent audit of near_miss_and_absorption.md | review | DONE: no FATAL; fixes applied (REVIEW_REPORTS/audit_near_miss.md) |
| P-B3-8 | T=2, K=5 classes (1,5),(2,4): 9 explicit open nodes, all from near-miss {3,5,19,103,1399} (∏ = 2 − 1/6844608); dedicated unit-residual lemma or certified finite scan | B3 | OPEN (open_nodes/T2_1_5.json, T2_2_4.json) |
