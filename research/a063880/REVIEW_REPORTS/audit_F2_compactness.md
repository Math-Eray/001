# Independent audit of CANDIDATE_PROOFS/F2_compactness_termination.md (2026-12-02)

The reviewer was a separate agent session of the same base model, so this is not an independent multi-model review.
It received the file paths only, not the author's conclusions.

Verdict: **no FATAL issue**. Theorem 1, Theorem 2 and the T = 2 addendum hold as stated.

Confirmed:
* the subsequence extraction and the case split (i), (ii), (iii);
* Fact Z (Z0 via B1; Z1 numerics; Lean `ratio_ne_100_91`);
* the hypotheses of the Lean `no_inf_F1_target_100_91` and `no_inf_F1_target2`, checked against the actual signatures,
  and that `ratio` is r;
* that `cls_exp` enumerates exactly {e ≥ 2 : a(e) = α} (brute force, α = −1..6, first 60 terms);
* every pruning rule, including the 2-adic budget;
* the soundness of the B1 shortcut and pre-test;
* finite branching, absence of infinite paths, and that degenerate nodes are impossible (consistent with
  `degenerate=0` in every run);
* the m=1 window analysis.

Issues and how each was handled:
* (7, MINOR) The `S = ∅` remark relies on R-M3. It is a side remark; R-M3 was reproduced in this session (registry).
* (10, MINOR) "Base ≥ y gives a factor < y/(y−1)" is false for an Euler prime equal to y; strictness for m ≥ 2 comes
  from distinctness. Fixed in the text.
* (14, GAP, wording) The idealised procedure must remove *all* caps (WCAP, m1-wide) and assume exact primality and
  factoring oracles. In the code, the `ArithmeticError` from `is_prime_certain` was uncaught. Text fixed; code now
  records such nodes as open (see the script).
* (15, MINOR) Effectivity was attributed to Theorem 1; Theorem 2 uses Fact Z directly. Fixed.
* (17, MINOR) Class symmetry (α,β) ≡ (β,α) was not stated. Fixed.
* The T = 2 file contained a `TIMEOUT` line for (−1,7) with K = 5, from a run that was later killed. No claim was made
  about it.
