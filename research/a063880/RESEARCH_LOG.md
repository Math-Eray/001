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
