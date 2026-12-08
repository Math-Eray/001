# Math-Eray 001 — Math Conjecture Research

AI-assisted work on math conjectures: Lean 4 formal verification and public write-ups.

> Legend: ✅ Proved · 🔢 Proved with finite exact computation · 🟨 Partial / Conditional / Non-rigorous · ⬜ Open
> Last updated: 2026-12-01

## Overview

| Project | Conjecture | Status |
|---|---|---|
| [A245212](#a245212) | $a(n) = \sigma(n) \iff n = 2^k$ | 🟨 Partial results (converse, prime powers); forward direction open |
| [A228993](#a228993) | $L(x) = L(\pi)$ on $(3,4)$ | 🟨 Conditional results ($\Leftarrow$ D″ + E); unconditional proof open |
| [A063880](#a063880) | $\sigma(n) = 2\cdot\mathrm{usigma}(n) \implies n \equiv 108 \pmod{216}$ | 🟨 Small-core cases proved; full conjecture open |
| [A370630](#a370630) | Greedy sequence whose consecutive terms share exactly 1 Zeckendorf summand is a permutation of $\mathbb{Z}_{>0}$ | ✅ Proved (zero-`sorry` Lean 4 formalization + papers); asymptotics & variants open |
| [Erdős–Straus](#erdos-straus) | $4/n = 1/x + 1/y + 1/z$ — new factorization-free Type I ($B \ge 2$) Gauss-composition parametric families | ✅ New infinite families & obstructions proved (zero-`sorry` Lean 4 formalization + audit of 2025–2026 preprints); full conjecture open |
| [A094004](#a094004) | For a finite nonempty sequence S of integers, write S = X Y^k with Y nonempty and k maximal; k is the curling number cn(S). Starting from any finite S0, define S_{m+1} = S_m followed by cn(S_m). The C | 🟨 partial results; full conjecture open |
| [conway-subprime-fibonacci-sequences-cycl](#conway-subprime-fibonacci-sequences-cycl) | Define s(1)=1, s(m)=m if m is prime, and s(m)=m/lpf(m) if m is composite, where lpf(m) is the least prime factor of m. A subprime Fibonacci sequence is x_0, x_1, ... with x_k = s(x_{k-1} + x_{k-2}) fo | 🟨 partial results; full conjecture open |
| [erdos-szekeres-monotone-subsequence-theo](#erdos-szekeres-monotone-subsequence-theo) | Prove that every sequence of 5 distinct real numbers contains an increasing subsequence of length 3 or a decreasing subsequence of length 3. | 🟨 partial results; full conjecture open |
| [an-explicit-erd-s-straus-family-inside-t](#an-explicit-erd-s-straus-family-inside-t) | For every integer x >= 1, let a(x) = 4 p2(x, 120, 89) + 1 = 170520x - 42719, where p2(x, y, z) = x(4yz - z - 1) - yz. Then a(x) ≡ 121 (mod 840) and there exist positive integers b(x), c(x), d(x), give | 🟨 partial results; full conjecture open |
| [three-cops-suffice-on-triangle-free-p6-f](#three-cops-suffice-on-triangle-free-p6-f) | Theorem. Let G be a finite connected graph containing no induced P_6 (path on 6 vertices) and no triangle. Then c(G) <= 3. Moreover, the bound is attained: the Clebsch graph (the folded 5-cube, strong | 🟨 partial results; full conjecture open |

---

<a id="a245212"></a>
## OEIS A245212 — $a(n) = \sigma(n) \iff n$ is a power of $2$

| Item | Status |
|---|---|
| Converse: $n = 2^k \implies a(n) = \sigma(n)$ (`a_eq_sigma_of_eq_two_pow`, Lean) | ✅ |
| Reduction identity $a(n) - \sigma(n) = \sum (n/d)(2d - 1 - \sigma(d))$ (`a_sub_sigma_eq_sum`, Lean) | ✅ |
| Prime-power case (`eq_of_a_prime_pow_eq_sigma`, Lean) | ✅ |
| Numerical verification: no counterexample for $n \le 2\cdot 10^7$ | 🔢 |
| Paper — [English PDF](results/oeis-a245212/paper/A245212-en.pdf) · [Chinese PDF (optional)](results/oeis-a245212/paper/A245212-zh.pdf); preprint doi:10.5281/zenodo.24670719; submitted to JIS (2026-11-29) | ✅ |
| **Forward direction** $a(n) = \sigma(n) \implies n = 2^k$ (one `sorry` remains in `OeisA245212.conjecture`) | ⬜ Open |

Files: [docs/A245212.md](docs/A245212.md) · [MathProof/A245212.lean](MathProof/A245212.lean)

---

<a id="a228993"></a>
## OEIS A228993 — Universality of the convergent-CF map on $(3,4)$

**Conjecture**: For every irrational $x \in (3,4)$, the iterated limit $L(x) = L(\pi) = 3.27650338501442\ldots$

| Item | Status |
|---|---|
| Lemma A (cylinder contraction), Lemma B (one-sided limits), Lemma C ($f^2(X) \subset I(3,3,1)$) | ✅ |
| Theorem T\*: Conjecture $\Leftarrow$ D + E | ✅ (conditional) |
| Theorem R / R′: D can be replaced by the weaker D″; E is not needed for orbits that stay irrational | ✅ (conditional) |
| Chain condition: $f^8(x)$ lands in a depth-245 cylinder of diameter $\le 3.4\times 10^{-267}$ | 🔢 |
| Finite part of E: $f(X)$ contains no rational with denominator $\le 300$ | 🔢 |
| Condition D″ (growth of partial quotients of the limit $L$; verified numerically for $k < 156$) | ⬜ Open |
| Condition E ($f(X)$ contains no rationals) | ⬜ Open |

Files: [README](results/oeis-a228993/README.md) · [PROOF.md](results/oeis-a228993/PROOF.md) · [PROOF12.md](results/oeis-a228993/PROOF12.md) · [NOTES.md](results/oeis-a228993/NOTES.md)

---

<a id="a063880"></a>
## OEIS A063880 — $\sigma(n) = 2\cdot\mathrm{usigma}(n) \implies n \equiv 108 \pmod{216}$

**In one sentence**: The conjecture itself **remains open**. Proved so far: it is equivalent to "the only core (powerful part of $n$) with ratio $\sigma/\sigma^* = 2$ is $108$"; the only core with at most $3$ prime factors is indeed $108$; any counterexample core must exceed $10^{26}$ (covering all integer ratios $R \ge 2$, surpassing A. Eldar's 2024 OEIS lower bound of $10^{18}$ for $R = 2$).

Paper (author: Eric Zuo): [English PDF](results/oeis-a063880/paper/A063880-en.pdf) · [Chinese PDF (optional)](results/oeis-a063880/paper/A063880-zh.pdf) (source: [main.tex](results/oeis-a063880/paper/main.tex) · [main-zh.tex](results/oeis-a063880/paper/main-zh.tex)) · Reports: [Breakthroughs & Barriers](docs/A063880-breakthroughs-and-barriers.md) · [Honest Summary](docs/A063880-summary.md) · [Chinese PDF Report (optional)](docs/report/A063880_report_zh.pdf) · [Progress Report (§1–§30)](docs/A063880-progress-report.md) · [Overview](docs/A063880-status.md)

### Proved Results

| Result | Status |
|---|---|
| Reduction: Conjecture $\iff$ unique core is $108$ $\iff$ `4 ∣ n` and `27 ∣ n` (`mod_216_iff_exponentPinning`, etc.) | ✅ Lean |
| 2-adic / 3-adic identities, local congruences, squarefree numbers are not in the sequence | ✅ Lean |
| **The only core with at most 3 primes is 108** (`eq_108_of_card_primeFactors_le_three`) | ✅ Lean |
| Even three-prime cores $2^a q^b s^c$ do not exist for **any** $a$ (`not_core_even_three_prime`) | ✅ Lean |
| Non-vanishing tools: parity T1, sign T2/T3 ([A063880Structure.lean](MathProof/A063880Structure.lean)) | ✅ Lean |
| Radical bound: $\mathrm{core} < (2\cdot\mathrm{rad})^{2^{2k-1}}$ | ✅ Paper proof |
| Even-core structure theorem (all $k$): bounded primes $\implies$ bounded exponents; for $k = 3$ primes are bounded too (explicit constants $N_0(k) = \lceil 36 k^2 (26/25)^{2k}\rceil$ and $X_k$, [Proof](docs/A063880-explicit-structure.md) · [Audit](scripts/a063880_verify_structure.py)) | ✅ Paper proof |
| Absorption theorem for $|F| = 1$ solutions at infinity: $(1+p^e)/(p+1)$ is squarefree, all its prime factors lie in $S$, and $\tau(e) \le v_2(e+1) - 1$ | ✅ Paper proof |
| **Complete impossibility of $|F| = 1$ solutions at infinity** ($T = 2, 3, 100/91$, and $(N+3)/N$ for all odd $N \ge 7$; `prod_lemma_sharp` + `no_inf_F1_target*`, zero `sorry`, [Lean 4](MathProof/A063880InfF1.lean) · [Proof](docs/A063880-F1-impossibility.md)) | ✅ Lean |
| **Uniform-in-$K$ impossibility & master exponent bound for $|F| = 2$ solutions at infinity ($T = 100/91$)** (`abstract_theorem_U`, `abstract_theorem_U_skip`, `lemma_G1`, `lemma_NM`, `inf_F2_100_91_exp_bound`: $\max(e,f) < 16 \cdot 2^{|S|} - 1$; eliminates **all** infinitely many even–odd classes $(-1, K+3)$ and all 2-adic excess classes $|S| \le \max(\alpha,\beta) - 3$ simultaneously with zero search, zero `sorry`, [Lean 4](MathProof/A063880InfF2.lean) · [Proof](docs/A063880-F2-uniform.md) · [Audit](scripts/a063880_verify_f2_uniform.py)) | ✅ Lean |
| **Unconditional all-$k$ sparsity theorem (Route 3)**: for every integer $R = \sigma/\sigma^* \ge 2$, the core count satisfies $E(x) \le x^{1/2} \exp(-(1/\sqrt{2} - o(1))\sqrt{\log x \log\log x})$ (elementary monotonicity gives $1/2$; mod-12 decoupling + 2-dimensional Selberg sieve improves to $1/\sqrt{2}$, [Proof](docs/A063880-sparsity.md) · [Audit](scripts/a063880_verify_sparsity.py)) | ✅ Paper proof |

### Results with Finite Exact Computation

| Result | Status |
|---|---|
| **Any counterexample core $> 10^{26}$** (covering all integer ratios $R \ge 2$ in the unified conjecture; $10^8\times$ beyond A. Eldar's 2024 OEIS bound of $10^{18}$ for $R = 2$; 8-thread exact 128-bit pruned C search in 13.58s, [powerful_survey_fast.c](scripts/a063880_powerful_survey_fast.c)) | 🔢 |
| Any odd core has at least 6 prime factors (arbitrary exponents) ([rigorous_odd](scripts/a063880_rigorous_odd.py)) | 🔢 |
| The $100/91$ branch requires at least 5 prime factors (arbitrary exponents) | 🔢 |
| Solutions at infinity: no solution with $\le 5$ components for target $2$, or $\le 4$ components for target $100/91$ | 🔢 |
| **Unified conjecture ($\sigma/\sigma^* \in \mathbb{Z} \implies \sigma/\sigma^* \in \{1, 2\}$) holds for cores with at most 3 primes**; in particular $\sigma = 3\sigma^*$ has no solution in this range ([sister_c3](scripts/sister_c3_three_primes.py)) | 🔢 Paper reduction + congruence sieve + finite check |
| **Deep tightening for $k = 3$ even cores**: (1) C+GMP exact tail-locking eliminates all **`a ≤ 15`** (all exponents, making $a \ge 16$ and $C_3^{\mathrm{sharp}} = 7$ unconditional, [k3_small_a.c](scripts/a063880_k3_small_a.c)); (2) unconditional middle-prime bound $q_{\mathrm{mid}} < N(N+3)$ (compressing $(2,3,3)$ to $(N, N^2, N^{7/2})$); (3) for $a \ge 280$ at most **21** exponent tuples remain (6 balanced, [k3_exact.py](scripts/a063880_k3_exact.py)); (4) cyclotomic forbidden-prime obstruction unconditionally rules out **all** $k = 3$ even cores on infinitely many arithmetic progressions ($a \ge 280$ with $a \equiv 22 \pmod{23}$, $29, 57 \pmod{58}$, etc., covering 32.8% of $[280, 2000]$) and rules out 67.9% of $[15, 120]$ for $(2,3,3)$ ([Proof](docs/A063880-k3-small-a-and-233.md) · [Audit](scripts/a063880_verify_k3_algebraic.py)) | 🔢 Exact certification + paper proof |

### Open Problems

| Bottleneck | Status |
|---|---|
| Solutions at infinity (2a): whether $\prod_F r \cdot \prod_S q/(q-1) = 2$ (or $(N+3)/N$) has solutions with $|F| \ge 2$ ($|F| = 1$ is completely ruled out) | ⬜ Open |
| Balanced exponent tuples (e.g., the 6 surviving $k = 3$ tuples: $(2,3,3), (2,5,7), (3,3,4), (3,5,5), (4,5,7), (4,7,9)$) | ⬜ Open |
| Odd $e \in \{2, 3\}$ zero-drift heuristic and counterexample search (LP / finite-field feasible; 4-billion C sieve + Markowitz shows a phase transition around $B \approx 1.6\times 10^4\text{--}2\times 10^4$ and a ~2900-bit subset-sum barrier; see [analysis](docs/A063880-counterexample-heuristic.md)) | 🟨 Heuristic / Engineering |
| Lean certification of computational results | ⬜ |
| Full conjecture | ⬜ Open |

> Similarity to Lehmer's totient problem and odd perfect numbers is **purely formal**; no equivalence or implication has been proved.

Files: [MathProof/A063880.lean](MathProof/A063880.lean) · [A063880Even3.lean](MathProof/A063880Even3.lean) · [A063880Bounds.lean](MathProof/A063880Bounds.lean) · [A063880Structure.lean](MathProof/A063880Structure.lean) · [A063880InfF1.lean](MathProof/A063880InfF1.lean) · [A063880InfF2.lean](MathProof/A063880InfF2.lean) · [docs/A063880.md](docs/A063880.md) · [docs/A063880-F2-uniform.md](docs/A063880-F2-uniform.md) · [Literature](docs/A063880-literature.md)

<!-- mathlab:begin A063880 -->
#### MathLab results (DRAFT)

Original conjecture status: **PARTIAL** — partial results; full conjecture open. Updated 2026-12-04 from MathLab study `res_d0fa49ef8edd47c4`.

_No established results yet._

Open problems:

- ⬜ A063880 1: Reduction: Conjecture $\iff$ unique core is $108$ $\iff$ `4 ∣ n` and `27 ∣ n` (`mod_216_iff_exponentPinning`, etc.)
- ⬜ A063880 2: 2-adic / 3-adic identities, local congruences, squarefree numbers are not in the sequence
- ⬜ A063880 3: **The only core with at most 3 primes is 108** (`eq_108_of_card_primeFactors_le_three`)
- ⬜ A063880 4: Even three-prime cores $2^a q^b s^c$ do not exist for **any** $a$ (`not_core_even_three_prime`)
- ⬜ A063880 5: Non-vanishing tools: parity T1, sign T2/T3 ([A063880Structure.lean](MathProof/A063880Structure.lean))
- ⬜ A063880 6: Radical bound: $\mathrm{core} < (2\cdot\mathrm{rad})^{2^{2k-1}}$
- ⬜ A063880 7: Even-core structure theorem (all $k$): bounded primes $\implies$ bounded exponents; for $k = 3$ primes are bounded too (explicit constants N_0(k) = \lceil 36 k
- ⬜ A063880 8: Absorption theorem for $ | F | = 1$ solutions at infinity: $(1+p^e)/(p+1)$ is squarefree, all its prime factors lie in $S$, and $\tau(e) \le v_2(e+1) - 1$

Files: [Proof](results/oeis-a063880/mathlab-d0fa49ef8e/PROOF.md) · [Limitations](results/oeis-a063880/mathlab-d0fa49ef8e/LIMITATIONS.md)

References:

- Combined Reduced-Rank Transform (doi:10.3842/SIGMA.2006.039)
- Q-Curvature, Spectral Invariants, and Representation Theory (doi:10.3842/SIGMA.2007.090)
- The Fibonacci Sequence via the sigma transform (arXiv:1401.0243)
- Effect of sigma(600)-Production in pp_bar to 3pi0 at rest (doi:10.1016/S0375-9474(00)00253-0)
- Summary talk at the conference on the sigma resonance (arXiv:hep-ph/0008135)
- Parametrized stochastic multi-armed bandits with binary rewards (doi:10.1109/acc.2011.5991289)
- Finite mixture regression models and applications (doi:10.7282/t3s75fd9)
- rjd3highfreq: Seasonal Adjustment of High Frequency Data with 'JDemetra+ 3.x' (doi:10.32614/cran.package.rjd3highfreq)

<!-- mathlab:end A063880 -->

---

<a id="a370630"></a>
## OEIS A370630 — Permutation Conjecture for Consecutive Terms Sharing Exactly 1 Zeckendorf Summand

**Conjecture** (Rémy Sigrist, 2024): The lexicographically earliest sequence $a(n)$ of distinct positive integers such that consecutive terms share exactly one summand in their Zeckendorf representations ($1, 4, 3, 11, 8, 9, 6, 5, 7, 2, 10, 12, \dots$) is a permutation of the positive integers. **Completely proved and machine-verified in Lean 4 (zero `sorry`, standard axioms only).**

| Item | Status |
|---|---|
| Lemmas 1–2: Zeckendorf existence/uniqueness, top-bit characterization, Fibbinary order preservation, and jump bound $K_{n+1} \le K_n + 2$ (`maxBit_eq_iff`, `fibbin_strictMono`, `maxBitUpTo_succ_le`, Lean) | ✅ Lean |
| **Main Theorem (Permutation Conjecture)**: A370630 and all variants starting from any positive integer $x_0 \ge 1$ are permutations of $\mathbb{Z}_{>0}$ (`seqFrom_surjective`, `a370630_bijective`, with `a370630_1/2/3 = 1, 4, 3` checked, Lean) | ✅ Lean |
| Abstract generalization: covers arbitrary $d$-bonacci (no `1^d`) and $g$-sparse Zeckendorf representations (`BoundedRunFamily.greedy_surjective`, Lean); pinpoints the exact obstructions for A226077 and $r \ge 2$ variants | ✅ Lean |
| Explicit effective upper bound: $a^{-1}(M) \le F_{s_{\max} + 2M + 3 + 3M \cdot 2^M}$ (`a370630_effective_bound`, Lean) | ✅ Lean |
| Numerical exploration (up to $N = 10^6$): first 67 terms match OEIS; discovered Fibonacci-shell self-similar scaling ($a^{-1}(F_k)/F_k \to 1.02704\dots$, $\min a(n)/n \to 0.88586\dots$); all orbits starting in $1..10^5$ close into 280 finite cycles | 🔢 |
| Paper — [English PDF](results/oeis-a370630/paper/A370630-en.pdf) · [Chinese PDF (optional)](results/oeis-a370630/paper/A370630-zh.pdf) (source: [main.tex](results/oeis-a370630/paper/main.tex) · [main-zh.tex](results/oeis-a370630/paper/main-zh.tex)) | ✅ |
| Asymptotic scaling ($a(n) = \Theta(n)$, existence of shell limits), infinitude of cycles/fixed points, initial-value coalescence, A226077 and $r \ge 2$ variants | ⬜ Open |

Files: [MathProof/A370630.lean](MathProof/A370630.lean) · [docs/A370630.md](docs/A370630.md) · [scripts/a370630_explore.c](scripts/a370630_explore.c) · [scripts/a370630_verify_variants.py](scripts/a370630_verify_variants.py)

---

<a id="erdos-straus"></a>
## Erdős–Straus Conjecture — Gauss-Composition Type I ($B \ge 2$) Parametric Families

**Goal:** Construct and prove a genuinely new, factorization-free elementary infinite parametric family for $4/n = 1/x + 1/y + 1/z$ covering primes $p \equiv 1 \pmod{24}$ (penetrating Mordell's 6 hard residue classes mod $840$, Salez's mod-$9240$ surviving classes, Dahan's $c=7$ blind spot, and Xu/Dahan's 14 wild primes), accompanied by a critical audit of the 2025–2026 preprints (Mballa, Ghermoul, Bello-Hernández et al., Dahan, Pomerance–Weingartner).

| Item | Status |
|---|---|
| Literature audit of 2025–2026 preprints: identifies Mballa's forward-equivalence counterexamples & zero-prime limitation; Ghermoul $p_2 \equiv$ Bello-Hernández $P$ ($B=1$ Type I); Dahan's $c=7$ obstruction & Type I factorization bottleneck ([Literature Audit](docs/ErdosStraus-literature.md)) | ✅ |
| **Theorem 1 (Master Gauss-Composition Type I Identity):** Conjugate binary quadratic forms $Q(x,y) = rx^2+2kxy+ty^2$ and $\overline{Q}(u,v)$ of discriminant $-4D$ produce factorization-free $F E = 4 B^2 D + 1$ and explicit Type I solutions (`gauss_composition_identity`, `typeI_master_es`, `typeI_master_is_typeI`, `gauss_composition_es`, Lean) | ✅ Lean |
| **Theorem 2 (Explicit Polynomial Families & Unique Universality of $B = 2$):** Non-principal $B$-lifted family $\mathcal{F}_{\mathrm{NP}}(B, k, \varepsilon, t, C)$ (`fnp_es`), uniquely residue-universal $B = 2$ cubic slice $P_2(k, t, C) = 8C((4k-1)t-k^2)-(4k-1)$ (`p2_es`), unconstrained $1 \pmod 8$ cubic slice $P_2^+(m, s, C)$ (`p2_plus_es`), and even-$D$ principal imaginary-quadratic family $\mathcal{F}_{\mathrm{IQ}}$ (`fiq_evenD_es`) | ✅ Lean |
| **Theorem 3 (Unconditional Prime Infinitude in Every Admissible Residue Class):** Explicit CRT witness + Dirichlet's theorem proves $P_2$ contains infinitely many primes $p \equiv r \pmod M$ for **every** $M \ge 1$ and coprime $r \equiv 1 \pmod 4$ (and $P_2^+$ for all $r \equiv 1 \pmod 8$), covering all 6 Mordell hard classes mod $840$, all 34 Salez classes mod $9240$, and all Schinzel-forbidden square classes (`p2_plus_infinitely_many_primes`, `p2_infinitely_many_primes`, Lean) | ✅ Lean |
| **Theorem 4 (Universal Type I Square-Freeness):** No Type I representation ($B \ge 1$, $F \equiv 3 \pmod 4$, $F \mid 4B^2D+1$) ever yields a perfect square, generalizing Bello-Hernández ($B = 1$) to all $B \ge 1$ (`typeI_not_square`, Lean) | ✅ Lean |
| **Theorem 5 (Non-Split Quadratic Obstruction):** Any irreducible quadratic $P(x,y)$ with $b^2-4ac \neq \square$ admitting a polynomial 3-Egyptian identity collapses into a single Salez linear congruence class; total degree $3$ is optimal ([Proof](docs/ErdosStraus.md#6-theorem-5-non-split-quadratic-obstruction-optimality-of-degree-3)) | ✅ Paper proof |
| **Separation & Wild Primes:** Strict separation from Ghermoul $p_2$ ($B=1$) via $n = 2929 = 29 \cdot 101$ (`n2929_in_p2_and_not_ghermoul_p2`, Lean); 14/14 wild primes covered by $\mathcal{F}_{\mathrm{NP}}$ with $B \in \{2, 3, 4\}, k \le 6$ (`wild_primes_14_covered`, Lean); 100% of Mordell-hard (1246/1246), Triple-blind (551/551), and mod-$9240$ non-square (82/82) primes $\le 5 \times 10^5$ covered by $2 \le B \le 10, k \le 50$ | ✅ Lean + 🔢 |
| Paper — [English PDF](results/erdos-straus/paper/ErdosStraus-en.pdf) · [Chinese PDF (optional)](results/erdos-straus/paper/ErdosStraus-zh.pdf) (source: [main.tex](results/erdos-straus/paper/main.tex) · [main-zh.tex](results/erdos-straus/paper/main-zh.tex)) | ✅ |
| Full Erdős–Straus conjecture | ⬜ Open |

Files: [MathProof/ErdosStraus.lean](MathProof/ErdosStraus.lean) · [docs/ErdosStraus.md](docs/ErdosStraus.md) · [docs/ErdosStraus-literature.md](docs/ErdosStraus-literature.md) · [scripts/es_verify_theorems.py](scripts/es_verify_theorems.py) · [scripts/es_tables.py](scripts/es_tables.py)

---

## Build

```
lake build
lake env lean Axioms.lean
```

Lean 4.33.1, with the same Mathlib version as `google-deepmind/formal-conjectures` (`0df444a3`).

---

<a id="a094004"></a>
## A094004 — Curling Number Conjecture for binary 2-3 starting sequences

**Conjecture**: For a finite nonempty sequence S of integers, write S = X Y^k with Y nonempty and k maximal; k is the curling number cn(S). Starting from any finite S0, define S_{m+1} = S_m followed by cn(S_m). The C

<!-- mathlab:begin A094004 -->
#### MathLab results (DRAFT)

Original conjecture status: **PARTIAL** — partial results; full conjecture open. Updated 2026-12-04 from MathLab study `res_2c5b530de8104e7e`.

_No established results yet._

Open problems:

- ⬜ cn(S) <= |S| and cn(S) >= 1 for nonempty: cn(S) <= |S| and cn(S) >= 1 for nonempty S (already in FormalConjectures).
- ⬜ If a suffix of S is a repetition Y^k wit: If a suffix of S is a repetition Y^k with k >= 2 then the next appended term is at least 2; characterize when cn drops to 1.
- ⬜ For 2-3 sequences, classify short forbid: For 2-3 sequences, classify short forbidden patterns that force a repeated suffix.
- ⬜ Monotonicity / prefix lemmas for the ite: Monotonicity / prefix lemmas for the iteration S_m: length grows by exactly 1 per step.
- ⬜ Main statement: For a finite nonempty sequence S of integers, write S = X Y^k with Y nonempty and k maximal; k is the curling number cn(S). Starting from any finite S0, define 
- ⬜ P1: Pin down conventions. Fix the exact definitions of cn and τ, and the offset of A094004, against arXiv:1212.6102 and OEIS. Reproduce small Ω(n) by plain brute fo
- ⬜ P2: Lookback/locality lemma. If, while computing cn(S_0), …, cn(S_t), no comparison ever reaches position |S_0| − d or further left, then every seed with the same l
- ⬜ P3: Design a sound search. Enumerate seed suffixes from right to left (a suffix tree over {2,3}). At each node, simulate while tracking lookback depth. Close a bran

Files: [Proof](results/oeis-a094004/mathlab-2c5b530de8/PROOF.md) · [Limitations](results/oeis-a094004/mathlab-2c5b530de8/LIMITATIONS.md)

References:

- The Curling Number Conjecture (doi:10.48550/arxiv.0912.2382)
- The Curling Number Conjecture (arXiv:0912.2382): A Uniform Bound Under an Arithmetic-Progression Condition (doi:10.5281/zenodo.24711963)
- The Curling Number Conjecture (arXiv:0912.2382): A Logarithmic Termination Bound for Seeds with at Most One \(22\) (doi:10.5281/zenodo.24711952)
- The Curling Number Conjecture (Chaffin--Sloane; OEIS A094004) for Seeds with at Most One Adjacent Pair 22: Termination within N/2+18 Steps (doi:10.5281/zenodo.24703427)
- On the Curling Number of Certain Graphs (doi:10.48550/arxiv.1506.00813)
- On curling numbers of integer sequences
- Adjoint motives of modular forms and the Tamagawa number conjecture (arXiv:2512.02348)
- The Caccetta-Haggkvist conjecture and additive number theory (arXiv:math/0603469)

<!-- mathlab:end A094004 -->

---

<a id="conway-subprime-fibonacci-sequences-cycl"></a>
## conway-subprime-fibonacci-sequences-cycl

**Conjecture**: Define s(1)=1, s(m)=m if m is prime, and s(m)=m/lpf(m) if m is composite, where lpf(m) is the least prime factor of m. A subprime Fibonacci sequence is x_0, x_1, ... with x_k = s(x_{k-1} + x_{k-2}) fo

<!-- mathlab:begin conway-subprime-fibonacci-sequences-cycl -->
#### MathLab results (DRAFT)

Original conjecture status: **PARTIAL** — partial results; full conjecture open. Updated 2026-12-05 from MathLab study `res_38c5e7e49a1a45b8`.

_No established results yet._

Open problems:

- ⬜ If (x_k, x_{k+1}) = (x_j, x_{j+1}) for j: If (x_k, x_{k+1}) = (x_j, x_{j+1}) for j < k then the sequence is eventually periodic from j.
- ⬜ s(m) <= m for all m, with equality only : s(m) <= m for all m, with equality only for m = 1 or m prime.
- ⬜ For a bounded starting range, the set of: For a bounded starting range, the set of attainable consecutive pairs is finite, so either a pair repeats or the sequence leaves the bound; record which occurs.
- ⬜ Main statement: Define s(1)=1, s(m)=m if m is prime, and s(m)=m/lpf(m) if m is composite, where lpf(m) is the least prime factor of m. A subprime Fibonacci sequence is x_0, x_1
- ⬜ pair-dynamics: Proved at the mathematical planning level. Positivity follows because \(s(m)\) is positive on positive inputs. If \(P_i=P_j\) with \(i<j\), determinism gives \(
- ⬜ exact-transition: Unproved. Implement and verify the exact transition, including the value at 1 and the agreement between the least-prime-factor calculation and the mathematical 
- ⬜ certificate-spec: Certificate criterion proved at the mathematical planning level. Give each certified state a unique record. At rank zero, verify that its transition is the next
- ⬜ finite-verification: Unproved. Explore the allowed starts with exact transitions, detecting repeated pair states on the active path and reusing already classified states. Generate a

Files: [Proof](results/mathlab-conway-subprime-fibonacci-sequences-cycl/mathlab-38c5e7e49a/PROOF.md) · [Limitations](results/mathlab-conway-subprime-fibonacci-sequences-cycl/mathlab-38c5e7e49a/LIMITATIONS.md)

References:

- Conway’s subprime Fibonacci sequences (arXiv:1207.5099)
- Conway’s subprime Fibonacci sequences (arXiv:1207.5099)
- Conway's Subprime Fibonacci Sequences (doi:10.4169/math.mag.87.5.323)
- Non-Existence of Non-Trivial 2-Run Cycles in Subprime Fibonacci Sequences up to Length 80, with Non-Degeneracy of the Bilinear Casework (doi:10.5281/zenodo.22330524)
- A tame cycle of period 15 in a subprime Tribonacci sequence (doi:10.5281/zenodo.23640622)
- A Note on Prime Fibonacci Sequences (doi:10.1080/00150517.2016.12427839)
- Conway's potential function via the Gassner representation (arXiv:1709.03479)
- A new combinatorial interpretation of the Fibonacci numbers squared (arXiv:1907.06517)

<!-- mathlab:end conway-subprime-fibonacci-sequences-cycl -->

---

<a id="erdos-szekeres-monotone-subsequence-theo"></a>
## erdos-szekeres-monotone-subsequence-theo

**Conjecture**: Prove that every sequence of 5 distinct real numbers contains an increasing subsequence of length 3 or a decreasing subsequence of length 3.

<!-- mathlab:begin erdos-szekeres-monotone-subsequence-theo -->
#### MathLab results

Original conjecture status: **PARTIAL** — partial results; full conjecture open. Updated 2026-12-05 from MathLab study `res_74fff9c0cc104269`.

| Result | Status |
|---|---|
| Prove that every sequence of 5 distinct real numbers contains an increasing subsequence of length 3 or a decreasing subsequence of length 3. | 🟨 AI_REVIEWED, EMPIRICALLY_SUPPORTED, HUMAN_REVIEWED, KNOWN_RESULT |
| For every sequence (a_1, a_2, a_3, a_4, a_5) \in \mathbb{R}^5 of pairwise distinct real numbers and every j \in \{1,2,3,4,5\}, both sets \mathcal{L}_j^+ and \mathcal{L}_j^- are nonempty finite subsets of \{1, \dots, j\}. Consequently, both endpoint maxima I_j := \max \mathcal{L}_j^+ and D_j := \max  | 🟨 AI_REVIEWED |
| Under the hypotheses of Lemma L1, the endpoint-label map \Phi : \{1,2,3,4,5\} \to \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\ge 1} defined by \Phi(j) = (I_j, D_j) is injective. | 🟨 AI_REVIEWED |
| Under the hypotheses of Lemma L1, there exist indices 1 \le i < j < k \le 5 such that (a_i < a_j < a_k) \lor (a_i > a_j > a_k) if and only if there exists r \in \{1,2,3,4,5\} such that I_r \ge 3 or D_r \ge 3. | 🟨 AI_REVIEWED |
| (Independent direct proof via pivot comparison on a_1) For every sequence (a_1, a_2, a_3, a_4, a_5) \in \mathbb{R}^5 of pairwise distinct real numbers, there exist 1 \le i < j < k \le 5 with a_i < a_j < a_k or a_i > a_j > a_k. | 🟨 AI_REVIEWED |

Open problems:

- ⬜ Seidenberg label injectivity: distinct p: Seidenberg label injectivity: distinct positions get distinct (x, y) labels.
- ⬜ S1: Unproved in this plan. Establish that both endpoint maxima exist because the singleton subsequence is available and all lengths lie between 1 and the endpoint i
- ⬜ S2: Unproved in this plan. Assume neither requested triple exists. Show that every label lies in \(\{1,2\}\times\{1,2\}\), since the first three terms of any monoto
- ⬜ S3: Unproved in this plan. For every \(i<j\), use distinctness and trichotomy. If \(a_i<a_j\), appending \(a_j\) gives \(I_j\ge I_i+1\). If \(a_i>a_j\), it gives \(
- ⬜ S4: Unproved in this plan. Apply the pigeonhole principle to rule out five distinct labels in a set of four and discharge the assumption that neither triple exists.

Files: [Proof](results/mathlab-erdos-szekeres-monotone-subsequence-theo/mathlab-74fff9c0cc/PROOF.md) · [Limitations](results/mathlab-erdos-szekeres-monotone-subsequence-theo/mathlab-74fff9c0cc/LIMITATIONS.md) · [Paper (PDF)](results/mathlab-erdos-szekeres-monotone-subsequence-theo/mathlab-74fff9c0cc/paper/paper-en.pdf)

References:

- On a theorem of Erdös and Szekeres (doi:10.1016/0097-3165(73)90081-2)
- Higher-order Erdős–Szekeres theorems (doi:10.1016/j.aim.2013.04.020)
- Erdős–Szekeres theorem for multidimensional arrays (doi:10.4171/jems/1262)
- A Positive Fraction Erdős–Szekeres Theorem and Its Applications (doi:10.1007/s00454-023-00510-3)
- Monotone subsequences in high-dimensional permutations (doi:10.1017/S0963548317000517)
- On the number of monotone sequences (doi:10.1016/j.jctb.2015.05.008)
- On an Erdős-Szekeres game (doi:10.46298/dmtcs.14855)
- Ramsey Theory, integer partitions and a new proof of the Erdős–Szekeres Theorem (doi:10.1016/j.aim.2014.06.008)

<!-- mathlab:end erdos-szekeres-monotone-subsequence-theo -->

---

<a id="an-explicit-erd-s-straus-family-inside-t"></a>
## an-explicit-erd-s-straus-family-inside-t

**Conjecture**: For every integer x >= 1, let a(x) = 4 p2(x, 120, 89) + 1 = 170520x - 42719, where p2(x, y, z) = x(4yz - z - 1) - yz. Then a(x) ≡ 121 (mod 840) and there exist positive integers b(x), c(x), d(x), give

<!-- mathlab:begin an-explicit-erd-s-straus-family-inside-t -->
#### MathLab results

Original conjecture status: **PROVED** — proved (Lean). Updated 2026-12-08 from MathLab study `res_d66a2481d5ec413f`.

| Result | Status |
|---|---|
| For every integer x >= 1, let a(x) = 4 p2(x, 120, 89) + 1 = 170520x - 42719, where p2(x, y, z) = x(4yz - z - 1) - yz. Then a(x) ≡ 121 (mod 840) and there exist positive integers b(x), c(x), d(x), given by Ghermoul's explicit solution for the p2 family, such that 4/a(x) = 1/b(x) + 1/c(x) + 1/d(x). (`mathlab_main`) | ✅ FORMALLY_VERIFIED, AI_REVIEWED, EMPIRICALLY_SUPPORTED, HUMAN_REVIEWED |
| For all indeterminates x, y, z, setting A = 4xy - x - y, B = 4yz - z - 1, p_2 = xB - yz, and a = 4p_2 + 1, we have the polynomial identities p_2 = zA - x, a = 4zA - (4x - 1), and (4y - 1)a + 1 = 4AB. | 🟨 AI_REVIEWED |
| For all integers x, y, z >= 1, with A = 4xy - x - y, B = 4yz - z - 1, and a = 4p_2(x, y, z) + 1, the quantities b = zA, c = zAB, and d = aAB are pairwise distinct positive integers satisfying 0 < b < c < d and 4/a = 1/b + 1/c + 1/d. | 🟨 AI_REVIEWED |
| For A = 4xy - x - y and B = 4yz - z - 1 in Z[x, y, z], the only unordered pair of nonzero polynomials {b, c} in Z[x, y, z] satisfying 1/b + 1/c = (4y - 1)/(AB) in Q(x, y, z) is {zA, zAB}. | 🟨 AI_REVIEWED |
| At (y, z) = (120, 89), for every integer x we have p_2(x, 120, 89) = 42630x - 10680, a(x) = 4p_2(x, 120, 89) + 1 = 170520x - 42719, and a(x) = 840(203x - 51) + 121 ≡ 121 (mod 840). For every integer x >= 1, a(x) >= 127801 > 0. | 🟨 AI_REVIEWED |
| In Ghermoul (arXiv:2508.07383v1, Section 3.1 eqs. (9)–(12) and Section 3.2 Case 2 eqs. (26)–(29)), the polynomial p_2(x,y,z) coincides identically with x(4yz - z - 1) - yz over the full domain x, y, z >= 1 with no additional side conditions, and Ghermoul's printed explicit denominators (b_2(x,y,z),  | 🟨 AI_REVIEWED |
| For every integer x >= 1, with the locked integer definitions f(x) = mathlab_p2_factor(x) = 4*x*120 - x - 120, k = mathlab_p2_coefficient = (4*120 - 1)*89 - 1, a(x) = mathlab_p2_a(x) = 4*mathlab_p2(x, 120, 89) + 1, b = 89*f(x), c = f(x)*k*a(x), and d = 89*f(x)*k, we have: (i) a(x) = 170520*x - 42719 | 🟨 AI_REVIEWED |

Open problems:

- ⬜ Ghermoul p2 lemma: for all x, y, z >= 1,: Ghermoul p2 lemma: for all x, y, z >= 1, a = 4 p2(x, y, z) + 1 admits an explicit decomposition 4/a = 1/b + 1/c + 1/d (arXiv:2508.07383, section 3.1).
- ⬜ Congruence lemma: with (y, z) = (120, 89: Congruence lemma: with (y, z) = (120, 89), a(x) = 170520x - 42719 satisfies a(x) = 121 (mod 840) for every x >= 1, by direct modular arithmetic.
- ⬜ S1: Prove a(x) = 170520x - 42719 by expanding 4p2(x,120,89) + 1. (The planner has already checked this by hand; a CAS re-check is still needed.)
- ⬜ S2: Prove a(x) ≡ 121 (mod 840) for all x: 170520 = 840·203 and -42719 = -51·840 + 121. Also record that the general identity 4p2+1 = (4x-1)((4y-1)z-1) - z holds.
- ⬜ S3: Literature sanity check: obtain arXiv:2508.07383 and confirm that it exists and has this title. Locate the p2 definition and transcribe the exact explicit b, c,
- ⬜ S4: Check symbolically that Ghermoul's general identity 4/(4p2+1) = 1/b + 1/c + 1/d holds as an identity of rational functions in x, y, z, using exact CAS simplific
- ⬜ S5: Specialise to (y,z) = (120,89). Prove that b(x), c(x), d(x) are integers for every integer x >= 1. If any formula has a denominator, prove the required divisibi
- ⬜ S6: Numerical spot check, not a proof: for x = 1..10^4, compute b, c, d exactly with integer and Fraction arithmetic and confirm the identity, integrality and posit

Files: [Proof](results/mathlab-an-explicit-erd-s-straus-family-inside-t/mathlab-d66a2481d5/PROOF.md) · [Limitations](results/mathlab-an-explicit-erd-s-straus-family-inside-t/mathlab-d66a2481d5/LIMITATIONS.md) · [Paper (PDF)](results/mathlab-an-explicit-erd-s-straus-family-inside-t/mathlab-d66a2481d5/paper/paper-en.pdf) · [Lean](results/mathlab-an-explicit-erd-s-straus-family-inside-t/mathlab-d66a2481d5/formalization/proof.lean) · [Certificates](results/mathlab-an-explicit-erd-s-straus-family-inside-t/mathlab-d66a2481d5/certificates/verification-certificate.json)

Reproduce:

```sh
cd results/mathlab-an-explicit-erd-s-straus-family-inside-t/mathlab-d66a2481d5/formalization && lake env lean proof.lean
```

References:

- Exact Polynomial Families Solving the Erdős-Straus Equation (arXiv:2508.07383)
- Exact Polynomial Families Solving the Erdős-Straus Equation (arXiv:2508.07383)
- Sieve dimension and search depth for the Erdős-Straus conjecture, n ≡ 1 (mod 24) (arXiv:2608.24035)
- Sieve dimension and search depth for the Erdős-Straus conjecture, $n \equiv 1 \pmod{24}$ (doi:10.48550/arxiv.2608.24035)
- Exact Polynomial Families Solving the Erdos-Straus Equation
- Almost a Complete Proof of the Generalized Erdős-Straus Conjecture: ${5}/{a} = {1}/{b} + {1}/{c} + {1}/{d}$ (arXiv:2508.07367)
- A note on the Erdő-Straus Conjecture (arXiv:1906.00561)
- Pythagorean Triples, Bézout Coefficients and the Erdős-Straus Conjeceture (arXiv:2107.05400)

<!-- mathlab:end an-explicit-erd-s-straus-family-inside-t -->

---

<a id="three-cops-suffice-on-triangle-free-p6-f"></a>
## three-cops-suffice-on-triangle-free-p6-f

**Conjecture**: Theorem. Let G be a finite connected graph containing no induced P_6 (path on 6 vertices) and no triangle. Then c(G) <= 3. Moreover, the bound is attained: the Clebsch graph (the folded 5-cube, strong

<!-- mathlab:begin three-cops-suffice-on-triangle-free-p6-f -->
#### MathLab results (DRAFT)

Original conjecture status: **PARTIAL** — partial results; full conjecture open. Updated 2026-12-08 from MathLab study `res_cc3d69e681ee4c22`.

| Result | Status |
|---|---|
| Theorem. Let G be a finite connected graph containing no induced P_6 (path on 6 vertices) and no triangle. Then c(G) <= 3. Moreover, the bound is attained: the Clebsch graph (the folded 5-cube, strongly regular with parameters (16,5,0,2)) is triangle-free, contains no induced P_6, and has cop number | 🟨 AI_REVIEWED, EMPIRICALLY_SUPPORTED, PARTIAL_RESULT |
| The class of (P_6, K_3)-free graphs is closed under taking induced subgraphs. Moreover: (i) every connected induced-P_6-free graph has diameter at most 4; (ii) every induced-P_6-free graph contains no induced cycle C_k with k >= 7; (iii) every non-bipartite (P_6, K_3)-free graph contains an induced  | 🟨 AI_REVIEWED |
| Let G be a connected (P_6, K_3)-free graph. Let v_1 \in V(G), let H_1 be a connected component of G - N[v_1], let v_2 \in N(v_1) have a neighbor in H_1, let H_2 be a connected component of H_1 - N[v_2], let v_3 \in N(v_2) \cap V(H_1) have a neighbor in H_2, and let H_3 be a connected component of H_ | 🟨 AI_REVIEWED |
| Under the hypotheses and notation of L2, let D_1 = (N(r) \cap N(v_1)) \setminus (N(v_2) \cup N(v_3)). For any two distinct vertices x_1, x_1' \in D_1, we have N(x_1') \subseteq N(x_1) \cup N(v_2). | 🟨 AI_REVIEWED |
| Every finite connected (P_6, K_3)-free graph G satisfies c(G) <= 3 (in fact, 3 cops can guarantee capture in at most 6 cop turns). | 🟨 AI_REVIEWED |
| The Clebsch graph Cl (on GF(2)^4 with connection set S = {e_1, e_2, e_3, e_4, (1,1,1,1)}) is isomorphic to the folded 5-cube on GF(2)^5 / <(1,1,1,1,1)>, is connected, is strongly regular with parameters (16, 5, 0, 2) (hence triangle-free), and is induced-P_6-free. | 🟨 AI_REVIEWED |
| The Clebsch graph Cl has cop number c(Cl) = 3. | 🟨 AI_REVIEWED |

Open problems:

- ⬜ S0: Fix conventions as in the definitions and record that the hypothesis class is closed under induced subgraphs. Elementary facts to prove: (i) a connected induced
- ⬜ S1: Literature sanity check (cite, do not re-prove). Find and check the exact statements and hypotheses of: (a) the Joret–Kamiński–Theis bound c <= t-2 for induced-
- ⬜ S2: (B1) Prove that Cl is triangle-free: the sum of any two generators in {e1,e2,e3,e4,1111} is never a generator, so lambda = 0. Also check that mu = 2. This is a 
- ⬜ S3: (B2) Show that Cl has no induced P_6. Plan: an exhaustive computer check over induced paths (16 vertices, so this is small), plus a human proof if possible. One
- ⬜ S4: (B3) Prove c(Cl) >= 3. Sketch, to be written out in full: the robber is at v, and both cops are at positions not adjacent to v after the robber's move (the robb
- ⬜ S5: (B4) Show c(Cl) <= 3 independently of (A). Solve the 3-cop game on Cl exactly by retrograde analysis (about 16^4 states times the player to move, with symmetry 
- ⬜ S6: Reduction lemmas for a minimal counterexample (to be proved): (a) Twin blow-up: no induced P_6 contains two false twins, since no two vertices of P_6 have equal
- ⬜ S7: Bipartite case: show c(G) <= 3 (ideally <= 2) for connected induced-P_6-free bipartite graphs. Possible tools: the van 't Hof–Paulusma dominating complete bipar

Files: [Proof](results/mathlab-three-cops-suffice-on-triangle-free-p6-f/mathlab-cc3d69e681/PROOF.md) · [Limitations](results/mathlab-three-cops-suffice-on-triangle-free-p6-f/mathlab-cc3d69e681/LIMITATIONS.md)

References:

- A cop-robber game on metric graphs (arXiv:2512.18468)
- Cops and robber on subclasses of $P_5$-free graphs (arXiv:2111.06079)
- Capture-time Extremal Cop-Win Graphs (arXiv:1703.04427)
- A study of cops and robbers in oriented graphs (arXiv:1811.06155)
- Cops and robbers pebbling in graphs (arXiv:2301.00434)
- Cops and robber on subclasses of \(P_5\)-free graphs (doi:10.1016/j.disc.2023.113353)
- The Cops and Robber game on graphs with forbidden (induced) subgraphs (doi:10.11575/cdm.v5i2.62032)
- A note on the Cops & Robber game on graphs embedded in non-orientable surfaces (doi:10.1007/s00373-012-1246-z)

<!-- mathlab:end three-cops-suffice-on-triangle-free-p6-f -->
