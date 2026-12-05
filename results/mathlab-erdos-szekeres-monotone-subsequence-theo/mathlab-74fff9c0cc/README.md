# erdos-szekeres-monotone-subsequence-theo

**Original conjecture.** Prove that every sequence of 5 distinct real numbers contains an increasing subsequence of length 3 or a decreasing subsequence of length 3.

**Current status.** PARTIAL — partial results; full conjecture open (DRAFT/PARTIAL: not a proof of the full conjecture).

## Results

| Result | Evidence |
|---|---|
| Prove that every sequence of 5 distinct real numbers contains an increasing subsequence of length 3 or a decreasing subsequence of length 3. | 🟨 AI_REVIEWED, EMPIRICALLY_SUPPORTED, KNOWN_RESULT |
| For every sequence (a_1, a_2, a_3, a_4, a_5) \in \mathbb{R}^5 of pairwise distinct real numbers and every j \in \{1,2,3,4,5\}, both sets \mathcal{L}_j^+ and \mathcal{L}_j^- are nonempty finite subsets of \{1, \dots, j\}. Consequently, both endpoint maxima I_j := \max \mathcal{L}_j^+ and D_j := \max  | 🟨 AI_REVIEWED |
| Under the hypotheses of Lemma L1, the endpoint-label map \Phi : \{1,2,3,4,5\} \to \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\ge 1} defined by \Phi(j) = (I_j, D_j) is injective. | 🟨 AI_REVIEWED |
| Under the hypotheses of Lemma L1, there exist indices 1 \le i < j < k \le 5 such that (a_i < a_j < a_k) \lor (a_i > a_j > a_k) if and only if there exists r \in \{1,2,3,4,5\} such that I_r \ge 3 or D_r \ge 3. | 🟨 AI_REVIEWED |
| (Independent direct proof via pivot comparison on a_1) For every sequence (a_1, a_2, a_3, a_4, a_5) \in \mathbb{R}^5 of pairwise distinct real numbers, there exist 1 \le i < j < k \le 5 with a_i < a_j < a_k or a_i > a_j > a_k. | 🟨 AI_REVIEWED |

## Open problems

- Seidenberg label injectivity: distinct p: Seidenberg label injectivity: distinct positions get distinct (x, y) labels.
- S1: Unproved in this plan. Establish that both endpoint maxima exist because the singleton subsequence is available and all lengths lie between 1 and the endpoint i
- S2: Unproved in this plan. Assume neither requested triple exists. Show that every label lies in \(\{1,2\}\times\{1,2\}\), since the first three terms of any monoto
- S3: Unproved in this plan. For every \(i<j\), use distinctness and trichotomy. If \(a_i<a_j\), appending \(a_j\) gives \(I_j\ge I_i+1\). If \(a_i>a_j\), it gives \(
- S4: Unproved in this plan. Apply the pigeonhole principle to rule out five distinct labels in a set of four and discharge the assumption that neither triple exists.

## Files

- [Proof](PROOF.md)
- [Limitations](LIMITATIONS.md)
- [Paper (PDF)](paper/paper-en.pdf)

## Reproduce

```sh
# no formal proof in this package
```

## Authors and contributions

Prepared with MathLab Studio for the repository owner; see AI_USAGE_DISCLOSURE.md. Cite other researchers' work as listed in References.

## References

- On a theorem of Erdös and Szekeres (doi:10.1016/0097-3165(73)90081-2)
- Higher-order Erdős–Szekeres theorems (doi:10.1016/j.aim.2013.04.020)
- Erdős–Szekeres theorem for multidimensional arrays (doi:10.4171/jems/1262)
- A Positive Fraction Erdős–Szekeres Theorem and Its Applications (doi:10.1007/s00454-023-00510-3)
- Monotone subsequences in high-dimensional permutations (doi:10.1017/S0963548317000517)
- On the number of monotone sequences (doi:10.1016/j.jctb.2015.05.008)
- On an Erdős-Szekeres game (doi:10.46298/dmtcs.14855)
- Ramsey Theory, integer partitions and a new proof of the Erdős–Szekeres Theorem (doi:10.1016/j.aim.2014.06.008)

_Last meaningful update: 2026-12-05_
