# A094004 — Curling Number Conjecture for binary 2-3 starting sequences

**Original conjecture.** For a finite nonempty sequence S of integers, write S = X Y^k with Y nonempty and k maximal; k is the curling number cn(S). Starting from any finite S0, define S_{m+1} = S_m followed by cn(S_m). The C

**Current status.** PARTIAL — partial results; full conjecture open (DRAFT/PARTIAL: not a proof of the full conjecture).

## Results

| Result | Evidence |
|---|---|

## Open problems

- cn(S) <= |S| and cn(S) >= 1 for nonempty: cn(S) <= |S| and cn(S) >= 1 for nonempty S (already in FormalConjectures).
- If a suffix of S is a repetition Y^k wit: If a suffix of S is a repetition Y^k with k >= 2 then the next appended term is at least 2; characterize when cn drops to 1.
- For 2-3 sequences, classify short forbid: For 2-3 sequences, classify short forbidden patterns that force a repeated suffix.
- Monotonicity / prefix lemmas for the ite: Monotonicity / prefix lemmas for the iteration S_m: length grows by exactly 1 per step.
- Main statement: For a finite nonempty sequence S of integers, write S = X Y^k with Y nonempty and k maximal; k is the curling number cn(S). Starting from any finite S0, define 
- P1: Pin down conventions. Fix the exact definitions of cn and τ, and the offset of A094004, against arXiv:1212.6102 and OEIS. Reproduce small Ω(n) by plain brute fo
- P2: Lookback/locality lemma. If, while computing cn(S_0), …, cn(S_t), no comparison ever reaches position |S_0| − d or further left, then every seed with the same l
- P3: Design a sound search. Enumerate seed suffixes from right to left (a suffix tree over {2,3}). At each node, simulate while tracking lookback depth. Close a bran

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

- The Curling Number Conjecture (doi:10.48550/arxiv.0912.2382)
- The Curling Number Conjecture (arXiv:0912.2382): A Uniform Bound Under an Arithmetic-Progression Condition (doi:10.5281/zenodo.24711963)
- The Curling Number Conjecture (arXiv:0912.2382): A Logarithmic Termination Bound for Seeds with at Most One \(22\) (doi:10.5281/zenodo.24711952)
- The Curling Number Conjecture (Chaffin--Sloane; OEIS A094004) for Seeds with at Most One Adjacent Pair 22: Termination within N/2+18 Steps (doi:10.5281/zenodo.24703427)
- On the Curling Number of Certain Graphs (doi:10.48550/arxiv.1506.00813)
- On curling numbers of integer sequences
- Adjoint motives of modular forms and the Tamagawa number conjecture (arXiv:2512.02348)
- The Caccetta-Haggkvist conjecture and additive number theory (arXiv:math/0603469)

_Last meaningful update: 2026-12-04_
