# Independent audit of CANDIDATE_PROOFS/near_miss_and_absorption.md + f2_class_search.py lemma blocks (2026-12-02)

The reviewer was a fresh agent session of the same base model. It received the file paths only, not the author's
conclusions. Its test scripts were in the session scratchpad (`t1.py`–`t5.py`), which is not persistent.

Verdict: **no FATAL issue.**

OK-confirmed:
* (F): the gcd claim, for 60 primes and e = 2..13.
* NM:
  * algebra, including L ≠ 0 (s = p(p^e+1)/(p+1) is composite, and for even e it is not even an integer);
  * g ≤ AB(p+1);
  * about 37.8k targeted cases (s < p; s | u_p or σ_p; s−1 | σ_p(p+1)u_p).
* G1: 20,000 random cases with unreduced X/Y.
* L-abs: 122 non-trivial cases.
* SS2: proof checked; brute force over v₂ < 40 and M ∈ {10, 30, 100, 300} with ε_max just under the threshold gave
  766,818 solutions, and every one had s₁ = v₁.
* B1-2: complete; all 79,800 prime pairs below ≈ 2,750, including 729 pairs with s₁ | s₂−1.
* Code:
  * SS2 block: ε_max is a valid upper bound; the window M is valid; the child conditions are necessary; distinctness holds.
  * Refinement: the split is exact; it terminates via MAXREF and is sound beyond it.
  * NM block: the p range, the exponent cutoff, recovery of s, and the fallback.
  * B1-2 block and pre-cut.
* Planted end-to-end: 6 planted solutions (several with big components) were all recovered with the lemmas on.

Fixed in the document:
* (3) The NM margin was overstated. The targeted worst ratio is 1/15 at (3,3,7).
* (4) The e = 3 quadratic needs the reduced cross-gcd G.
* (6) L-abs holds under the weaker hypothesis s* ∤ a.
* (7) Absorption-chain side error: ℓ | σ_p cannot be absorbed by 91; the j = 0 factor was missing.
* (10) The "partial result" for {X,S}+big is a sketch, not a lemma.

Noted:
* (8) The notation v₂ is overloaded (denominator of V vs 2-adic valuation).
* (12) With two big components, SS2 refinement may hit MAXREF. Such nodes are INCONCLUSIVE, never unsound.
