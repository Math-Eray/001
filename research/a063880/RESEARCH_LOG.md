# Research log

## 2026-12-02 — session 1 (Claude Opus 5.5, single model; any "review" is role-separated self-review)

1. Cloned Math-Eray/001 @ 4de3aa8; local branch `research/a063880-session1`. Installed elan, Lean 4.33.1, and the Mathlib
   cache. The repo's A063880 modules build.
2. External: fetched OEIS, the Left-to-Solve tree, and the upstream `63880.lean` (EXTERNAL_RESEARCH_COMPARISON.md).
3. Audit: reproduced the odd search for k ≤ 5 (2,257,793 nodes) and the 100/91 search for k ≤ 4 (1,342,391 nodes), both with
   0 degenerate nodes. The cap at exponent 40 never fires (REVIEW_REPORTS/audit_rigorous_odd.md).
4. Lean, new files (local only, not pushed):
   * `MathProof/A063880H1Adapter.lean`: closes the Left-to-Solve steps `unique_primitive_108.R1.H1` and
     `…R1.H1.R1.H1` by reusing repo M1 (adapter only, not new math). Axioms are standard.
   * `MathProof/A063880LastPrime.lean`: Lemma A2. Axioms are standard.
   * Axioms of `no_inf_F1_*` printed; standard.
5. New lemmas on paper: A2, A4 (with 3-, 5-, 7- and 13-adic conservation), A5 (two-last-primes quartic), B1, B2, C1
   (+ "the 100/91 absorption graph is connected").
6. Track A: exact {2,3}-exponent search with A2. `(|P|,|Q|) = (0,2), (1,3), (2,2)` have no solution. The first open case,
   `(2,4)`, is too expensive in Python: ≈ 8.8·10⁹ window integers at the 3-remaining level (FAILURE_MEMORY F1).
7. Track B:
   * Bounded-exponent F2 search: COMPLETE for exponent pairs (3,7), (7,11), (7,7), (3,15), (5,15), (9,15), (11,15),
     (13,15). The pair (7,15) was left INCONCLUSIVE with 123 open nodes that have only Euler primes left; the B1
     shortcut later added to the class search handles such nodes.
   * **Theorem 1 (compactness finiteness of each 2-adic class)** and **Theorem 2 (termination of the exact interval B&B)**,
     written up in CANDIDATE_PROOFS/F2_compactness_termination.md. Both are non-effective a priori, but every completed
     run is an explicit certificate.
   * Class runs, T = 100/91: all K = 1 and K = 2 classes are COMPLETE with no solutions. K = 3 is in progress
     (COMPUTATION_CERTIFICATES/f2_class_100_91.txt).

## 2026-12-02 (continued): user redirected toward uniform theorems and near-miss lemmas

* Independent audit of the F2 compactness/termination theorems: no FATAL issue. Wording fixes applied.
* Diagnostics (`open_diag.py`) located the K = 3 cost in specific `m = 2` node shapes. New lemmas, all proved, implemented
  and independently audited with no FATAL issue: NM (`p^{e−2} < 3AB`), SS2 (scale separation), B1-2 (factor-free
  two-Euler decode), G1 (Liouville inequality), L-abs (largest Euler prime absorption), and the e ∈ {2,3} quadratics.
* Regression: all earlier certificates were reproduced with the lemma code (fewer nodes; identical verdicts).
* New certificates: T = 2 classes with K ≤ 4 (14 classes) COMPLETE.
* K = 3 (100/91) and K = 5 (T = 2): runs at the 1 h limit were INCONCLUSIVE. Every open node is preserved in
  `COMPUTATION_CERTIFICATES/open_nodes/`. For T = 2 the classes (1,5) and (2,4) traversed the whole tree, and their entire
  residue is 9 nodes from one near-miss: `3·5·19·103·1399` with `∏ s/(s−1) = 2 − 1/6844608`.
* WCAP and the deadlines were **not** raised (per the directive). Old pre-lemma run outputs are preserved as
  `*_prelemma.txt`.
* Uniform-in-K: no theorem. The absorption-chain idea (primitive divisors of `p^{m2^j}+1`) is recorded as P-B3-5. The
  audit corrected a side error in its first write-up.

## 2026-12-02 — session 2 (Breakthrough: Universal Monotone Euler-Product Bounds & Uniform-in-K |F|=2 Impossibility in Lean 4)

* Invented and completely formalized in Lean 4.33.1 (`MathProof/A063880InfF2.lean`, 3,557 lines, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. **Theorem U** (`abstract_theorem_U`, `euler_prefix_bound`, constant `c_U = 8`) & **Theorem U-skip** (`abstract_theorem_U_skip`, `euler_prefix_skip_bound`, constant `c_skip = 16`): dyadic-pigeonhole (`w_s = 2^{-s}`) monotone Euler-product bounds that completely eliminate length/`K`-dependence from Sylvester-type prefix bounds.
  2. **Lean formalization of `lemma_G1` and `lemma_NM`** + **Two-Stage Nested Crossing-Index (`stage2_NM_r`)** using `no_inf_F1_target_100_91` and `ratio_ne_100_91` for Stage-2 non-degeneracy, directly overcoming the `F3`/`F4` barriers.
  3. **Master Exponent Bound** (`inf_F2_100_91_exp_bound` & `inf_F2_100_91_exp_bound_left`): for every `|F|=2` solution at infinity at `T = 100/91`, `max(e, f) < 16 · 2^|S| − 1` (upgrading per-class finiteness from non-effective compactness to an explicit closed-form bound).
  4. **Uniform-in-`K` Even–Odd Impossibility** (`no_inf_F2_100_91_even_odd`): simultaneously eliminates ALL infinitely many even–odd classes `(-1, K+3)` for every `K = 1, 2, 3, …` with zero search (subsuming `(-1, 6)`, which previously timed out after 1 h and `1.08 × 10^7` nodes).
  5. **Uniform-in-`K` 2-Adic Excess Impossibility** (`no_inf_F2_100_91_of_two_adic_dvd`): eliminates every `|F|=2` solution at `T = 100/91` whenever `2^(|S|+4) ∣ (f+1)` (all classes with `|S| ≤ max(α, β) − 3`).
* Paper write-up: `docs/A063880-F2-uniform.md`. Independent exact Python verification: `scripts/a063880_verify_f2_uniform.py` (PASS).
* Honest scope: odd–odd zero-excess `|F|=2` classes (`|S| = K > max(α,β) − 3`) and finite powerful cores with arbitrarily many small-exponent primes remain open.
