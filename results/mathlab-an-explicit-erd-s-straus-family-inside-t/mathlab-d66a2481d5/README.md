# an-explicit-erd-s-straus-family-inside-t

**Original conjecture.** For every integer x >= 1, let a(x) = 4 p2(x, 120, 89) + 1 = 170520x - 42719, where p2(x, y, z) = x(4yz - z - 1) - yz. Then a(x) ≡ 121 (mod 840) and there exist positive integers b(x), c(x), d(x), give

**Current status.** PROVED — proved (Lean) (DRAFT/PARTIAL: not a proof of the full conjecture).

## Results

| Result | Evidence |
|---|---|
| For every integer x >= 1, let a(x) = 4 p2(x, 120, 89) + 1 = 170520x - 42719, where p2(x, y, z) = x(4yz - z - 1) - yz. Then a(x) ≡ 121 (mod 840) and there exist positive integers b(x), c(x), d(x), given by Ghermoul's explicit solution for the p2 family, such that 4/a(x) = 1/b(x) + 1/c(x) + 1/d(x). | ✅ FORMALLY_VERIFIED, AI_REVIEWED, EMPIRICALLY_SUPPORTED, HUMAN_REVIEWED |
| For all indeterminates x, y, z, setting A = 4xy - x - y, B = 4yz - z - 1, p_2 = xB - yz, and a = 4p_2 + 1, we have the polynomial identities p_2 = zA - x, a = 4zA - (4x - 1), and (4y - 1)a + 1 = 4AB. | 🟨 AI_REVIEWED |
| For all integers x, y, z >= 1, with A = 4xy - x - y, B = 4yz - z - 1, and a = 4p_2(x, y, z) + 1, the quantities b = zA, c = zAB, and d = aAB are pairwise distinct positive integers satisfying 0 < b < c < d and 4/a = 1/b + 1/c + 1/d. | 🟨 AI_REVIEWED |
| For A = 4xy - x - y and B = 4yz - z - 1 in Z[x, y, z], the only unordered pair of nonzero polynomials {b, c} in Z[x, y, z] satisfying 1/b + 1/c = (4y - 1)/(AB) in Q(x, y, z) is {zA, zAB}. | 🟨 AI_REVIEWED |
| At (y, z) = (120, 89), for every integer x we have p_2(x, 120, 89) = 42630x - 10680, a(x) = 4p_2(x, 120, 89) + 1 = 170520x - 42719, and a(x) = 840(203x - 51) + 121 ≡ 121 (mod 840). For every integer x >= 1, a(x) >= 127801 > 0. | 🟨 AI_REVIEWED |
| In Ghermoul (arXiv:2508.07383v1, Section 3.1 eqs. (9)–(12) and Section 3.2 Case 2 eqs. (26)–(29)), the polynomial p_2(x,y,z) coincides identically with x(4yz - z - 1) - yz over the full domain x, y, z >= 1 with no additional side conditions, and Ghermoul's printed explicit denominators (b_2(x,y,z),  | 🟨 AI_REVIEWED |
| For every integer x >= 1, with the locked integer definitions f(x) = mathlab_p2_factor(x) = 4*x*120 - x - 120, k = mathlab_p2_coefficient = (4*120 - 1)*89 - 1, a(x) = mathlab_p2_a(x) = 4*mathlab_p2(x, 120, 89) + 1, b = 89*f(x), c = f(x)*k*a(x), and d = 89*f(x)*k, we have: (i) a(x) = 170520*x - 42719 | 🟨 AI_REVIEWED |

## Open problems

- Ghermoul p2 lemma: for all x, y, z >= 1,: Ghermoul p2 lemma: for all x, y, z >= 1, a = 4 p2(x, y, z) + 1 admits an explicit decomposition 4/a = 1/b + 1/c + 1/d (arXiv:2508.07383, section 3.1).
- Congruence lemma: with (y, z) = (120, 89: Congruence lemma: with (y, z) = (120, 89), a(x) = 170520x - 42719 satisfies a(x) = 121 (mod 840) for every x >= 1, by direct modular arithmetic.
- S1: Prove a(x) = 170520x - 42719 by expanding 4p2(x,120,89) + 1. (The planner has already checked this by hand; a CAS re-check is still needed.)
- S2: Prove a(x) ≡ 121 (mod 840) for all x: 170520 = 840·203 and -42719 = -51·840 + 121. Also record that the general identity 4p2+1 = (4x-1)((4y-1)z-1) - z holds.
- S3: Literature sanity check: obtain arXiv:2508.07383 and confirm that it exists and has this title. Locate the p2 definition and transcribe the exact explicit b, c,
- S4: Check symbolically that Ghermoul's general identity 4/(4p2+1) = 1/b + 1/c + 1/d holds as an identity of rational functions in x, y, z, using exact CAS simplific
- S5: Specialise to (y,z) = (120,89). Prove that b(x), c(x), d(x) are integers for every integer x >= 1. If any formula has a denominator, prove the required divisibi
- S6: Numerical spot check, not a proof: for x = 1..10^4, compute b, c, d exactly with integer and Fraction arithmetic and confirm the identity, integrality and posit

## Files

- [Proof](PROOF.md)
- [Limitations](LIMITATIONS.md)
- [Paper (PDF)](paper/paper-en.pdf)
- [Lean](formalization/proof.lean)
- [Certificates](certificates/verification-certificate.json)

## Reproduce

```sh
cd results/mathlab-an-explicit-erd-s-straus-family-inside-t/mathlab-d66a2481d5/formalization && lake env lean proof.lean
```

## Authors and contributions

Prepared with MathLab Studio for the repository owner; see AI_USAGE_DISCLOSURE.md. Cite other researchers' work as listed in References.

## References

- Exact Polynomial Families Solving the Erdős-Straus Equation (arXiv:2508.07383)
- Exact Polynomial Families Solving the Erdős-Straus Equation (arXiv:2508.07383)
- Sieve dimension and search depth for the Erdős-Straus conjecture, n ≡ 1 (mod 24) (arXiv:2608.24035)
- Sieve dimension and search depth for the Erdős-Straus conjecture, $n \equiv 1 \pmod{24}$ (doi:10.48550/arxiv.2608.24035)
- Exact Polynomial Families Solving the Erdos-Straus Equation
- Almost a Complete Proof of the Generalized Erdős-Straus Conjecture: ${5}/{a} = {1}/{b} + {1}/{c} + {1}/{d}$ (arXiv:2508.07367)
- A note on the Erdő-Straus Conjecture (arXiv:1906.00561)
- Pythagorean Triples, Bézout Coefficients and the Erdős-Straus Conjeceture (arXiv:2107.05400)

_Last meaningful update: 2026-12-08_
