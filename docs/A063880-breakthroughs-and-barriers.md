# OEIS A063880: Milestone Results, Methodological Breakthroughs, and Essential Barriers

**Last updated:** 2026-11-30  
**Subject:** The OEIS A063880 conjecture ($\sigma(n) = 2\sigma^*(n) \implies n \equiv 108 \pmod{216}$) and its generalized **Unified Conjecture** ($R(n) := \sigma(n)/\sigma^*(n) \in \mathbb{Z} \implies R(n) \in \{1, 2\}$, with $R(n) = 2$ only when the core is $108$).

> **Honesty statement:** Both conjectures **remain open**. This document systematically summarizes the rigorously proved results across 5 main lines of attack, **4 transferable methodological breakthroughs** applicable to other number-theoretic and formalization problems, and **5 rigorously located and characterized essential barriers**, for direct reference by future work and peers.

---

## 1. Overview of Milestone Results Across Five Main Lines

| Line | Core Results | Certification Level | Key Docs & Code |
|---|---|---|---|
| **1. Equivalent Reductions, Small Cores, and Unified Conjecture** | Conjecture $\iff$ unique core is `108` $\iff$ `4 \| n` and `27 \| n`; the only core with $\le 3$ prime factors is `108`; even three-prime cores $2^a q^b s^c$ ($k=2$) have no solution for **any** $a$; any odd core has at least **6** prime factors and the $100/91$ branch has at least **5**; the **Unified Conjecture** holds for cores with $\le 3$ prime factors ($\sigma = 3\sigma^*$ has no solution) | ✅ Lean 4 (zero `sorry`) + 🔢 Exact computation | [`A063880.lean`](../MathProof/A063880.lean), [`A063880Even3.lean`](../MathProof/A063880Even3.lean), [`a063880_rigorous_odd.py`](../scripts/a063880_rigorous_odd.py), [`sister_c3_three_primes.py`](../scripts/sister_c3_three_primes.py) |
| **2. Large Computational Lower Bounds and Obstruction Diagnostics** | Among all powerful numbers $\le 10^{26}$, `108` is the only one with $R(n) \in \mathbb{Z}_{\ge 2}$ ($10^8\times$ beyond A. Eldar's 2024 bound of $10^{18}$ for $R = 2$, simultaneously covering all $R \ge 3$); constructed composite/negative-base spoof solutions and classified prime coincidences $\Phi_m(a) = \Phi_n(b)$ of degree $\le 4$ (only $7, 13, 31$) | 🔢 Exact 128-bit C (13.6 s) + ✅ Paper proof | [`a063880_powerful_survey_fast.c`](../scripts/a063880_powerful_survey_fast.c), [`A063880-counterexample-heuristic.md`](A063880-counterexample-heuristic.md) |
| **3. Even-Core Structure Theory and Deep Tightening for $k = 3$** | All-$k$ explicit structure theorem ($N_0(k) = \lceil 36k^2(26/25)^{2k}\rceil$ and explicit upper bound $X_k$); $k = 3$ all-exponent sweep eliminates all **$a \le 15$** (making $a \ge 16$ and the sharp constant $C_3^{\mathrm{sharp}} = 7$ unconditional); universal middle-prime bound $q_{\mathrm{mid}} < N(N+3)$; $a \ge 280$ compressed to **$\le 21$** exponent tuples (6 balanced); cyclotomic forbidden-prime theorem unconditionally eliminates **all** $k = 3$ even cores on infinitely many arithmetic progressions (32.8% of $[280, 2000]$) and 67.9% of $[15, 120]$ for `(2,3,3)` | ✅ Paper + Lean 4 (T1–T3) + 🔢 Zero-float C+GMP & `Fraction` | [`A063880-explicit-structure.md`](A063880-explicit-structure.md), [`A063880-k3-small-a-and-233.md`](A063880-k3-small-a-and-233.md), [`a063880_k3_small_a.c`](../scripts/a063880_k3_small_a.c), [`a063880_k3_exact.py`](../scripts/a063880_k3_exact.py), [`a063880_verify_k3_algebraic.py`](../scripts/a063880_verify_k3_algebraic.py) |
| **4. Solutions at Infinity (Lehmer-Type Limit Equations)** | Proved the $|F| = 1$ absorption theorem; in Lean 4 using pure rationals (zero `Real.log`), completely ruled out all $|F| = 1$ solutions at infinity for $T = 2, 3, 100/91$ and $T = (N+3)/N$ for every odd $N \ge 7$; concentrated-weight regime uniformly ruled out for all $|F|$ | ✅ Lean 4 (zero `sorry`) + ✅ Paper proof | [`A063880InfF1.lean`](../MathProof/A063880InfF1.lean), [`A063880-F1-impossibility.md`](A063880-F1-impossibility.md) |
| **5. Unconditional All-$k$ Sparsity (Route 3)** | For all $k \ge 1$ and every integer $R(n) \ge 2$, proved the subexponential zero-density upper bound $E(x) \le x^{1/2}\exp\bigl(-(\frac{1}{\sqrt{2}} - o(1))\sqrt{\log x\log\log x}\bigr)$ (elementary monotonicity gives $1/2$; mod-12 decoupling + 2-dimensional Selberg sieve improves it to $1/\sqrt{2}$) | ✅ Paper proof + audit script | [`A063880-sparsity.md`](A063880-sparsity.md), [`a063880_verify_sparsity.py`](../scripts/a063880_verify_sparsity.py) |

---

## 2. Four Transferable Methodological Breakthroughs

The following four techniques not only advanced A063880, but also possess clean general structures that can be transferred directly to other multiplicative number theory equations and Lean 4 formalization projects:

### Breakthrough 1: "Log-Polytope + Exact Rational Half-Plane Cutting" for Degenerate Product Equations
* **Classical pain point addressed**: Dickson / Nielsen / Heath-Brown style finiteness arguments rely on the target staying bounded away from $1$; once inside a **degenerate parameter regime** (such as $N = 2^{a+1} - 1 \to \infty$, product target $(N+3)/N \to 1^+$, forcing all odd prime factors $q_i \ge N/3$ to diverge with $N$), standard enumeration and size pruning break down completely.
* **Core method**:
  1. Project prime scales into log space $x_i = \log q_i / \log N$, construct integer cluster defects $Q_{F, S, L}$ via tripartitions $(F, S, L)$, and combine reduced coprime divisibility $B_i \mid N\prod_{j\neq i} A_j$, **cross-divisibility** $q_{i_2} \mid (K_{i_3} c_{i_3} - Q_{\{i_1\},\{i_3\},\{i_2\}}) \neq 0$, and **mod-$q_i$ defect congruence** $q_i \mid (Q_{F,S,L} - Q_{F\setminus\{i\},S,L\cup\{i\}}) \neq 0$ to turn a highly nonlinear product equation into finite-dimensional linear inequalities (a convex polytope);
  2. Perform exact 2D half-plane cutting with pure `Fraction` arithmetic (zero floating-point error, explicit slack $\varepsilon = \log C_3^{\mathrm{sharp}} / \log N$), automatically compressing 592 tuples down to 21 (of which only 6 survive at the balanced point $(1,1,1)$);
  3. Sweep small $a$ ($a \le 15$) with an exact $O(1)$ unique-odd-$q_3$ tail-locking algorithm ([`a063880_k3_small_a.c`](../scripts/a063880_k3_small_a.c)), upgrading the sharp constant $C_3^{\mathrm{sharp}} = 7$ (which previously required the side condition $a \ge 13$) to **unconditional validity across the entire range**.
* **Transferable domains**: Any degenerate multiplicative arithmetic equation of the form $\prod_{i=1}^k f(q_i, e_i) = 1 + c/N$ ($N \to \infty$) (multi-unitary perfect numbers, bi-unitary / infinitary divisor-function ratios, etc.).

### Breakthrough 2: Mod-12 Decoupling + 2D Selberg Sieve Sparsity When "$n$ Divides Neither Side"
* **Classical pain point addressed**: The Hornfeck–Wirsing $O(x^\varepsilon)$ sparsity proofs for odd perfect numbers ($\sigma(n) = 2n$) and unitary perfect numbers ($\sigma^*(n) = 2n$) rely heavily on **$n$ itself dividing one side of the equation** (forming a downward-closed prime-factor tree). In $\sigma(n) = c\,\sigma^*(n)$ and many general ratio equations $f(n) = c\,g(n)$, **$n$ divides neither side**, so the Wirsing framework cannot be applied at all.
* **Core method**:
  1. Uniquely factor any powerful number as $n = u^2 m$ ($u$ odd squarefree, $m$ with odd part cubefull), and use quadratic reciprocity to observe that the prime factors of $\sigma(u^2) = \prod(p^2+p+1)$ and $\sigma^*(u^2) = \prod(p^2+1)$ **naturally decouple mod 12**, yielding $D_5(u) \mid \sigma(m)$ and $D_7(u) \mid c\,\sigma^*(m)$ (combined with $\sigma^*(m) \ll m$ for powerful $m$, giving $D_5(u)D_7(u) \ll m^2(\log\log x)^2$), forcibly pushing prime factors of unknown large primes onto the much smaller cubefull part $m$;
  2. Combine Hensel root counts $2^{\omega(A)+\omega(B)}$, a 2-dimensional Selberg sieve, a double-weighted Rankin trick, and a convergent cubefull series (exponent $-13/12 < -1$) to improve the unconditional all-$k$ sparsity exponent by a factor of $\sqrt{2}$, from the elementary monotonicity value $1/2$ to $1/\sqrt{2}$.
* **Transferable domains**: Any arithmetic-function ratio equation where $f(p^2)$ and $g(p^2)$ satisfy disjoint quadratic reciprocity laws on residue classes modulo some $M$ (e.g., $\sigma_k/\sigma_k^*$, $\sigma/\psi$, etc.).

### Breakthrough 3: Pure-Rational $\mathbb{Q}$ Proof of $|F| = 1$ Impossibility at Infinity (Lean 4, Zero `sorry`)
* **Classical pain point addressed**: Lehmer / Egyptian-fraction type limit equations $r(q, e)\prod_{s\in S}\frac{p_s}{p_s-1} = T$ (with arbitrarily many limit primes $|S|$) typically rely on logarithmic expansions and real-analytic estimates, which are hard to make explicit and painful to formalize in a proof assistant.
* **Core method**: Prove a minimal pure-rational sharp product lemma `prod_lemma_sharp` (avoiding `Real.log` and real analysis altogether), closing 4 families of targets at once in [`A063880InfF1.lean`](../MathProof/A063880InfF1.lean) with zero `sorry` and zero `native_decide` (including the degenerate family $(N+3)/N$ for all odd $N \ge 7$).
* **Transferable domains**: Multiplicative number theory problems approximating rational targets by $\prod p/(p-1)$, and Lean 4 / Mathlib formalizations seeking exact rational bounds without real logarithms.

### Breakthrough 4: Turning Finite Pattern Sets into "Cyclotomic Forbidden-Prime Classes" (Unconditionally Eliminating Infinitely Many Arithmetic Progressions)
* **Core method**: Once surviving exponents for a fixed $k$ (e.g., $k = 3, a \ge 280$) are compressed into a finite set $E$, the cyclotomic polynomial indices $d \ge 3$ appearing on either side are likewise restricted to a finite set $D(E)$. Consequently, every prime $\ell > \max_{d\in D(E)} P^+(d)$ satisfying $\forall d \in D(E),\; \ell \not\equiv 1 \pmod d$ is **simultaneously forbidden** from dividing $(2^{a+1}-1)(2^a+1)$.
* **Impact**: This single observation yields a positive Dirichlet density (12.89%) set of forbidden primes $\mathcal{F}_{21} = \{47, 59, 83, 107, 167, \dots\}$ for $k = 3, a \ge 280$, for the first time **unconditionally ruling out all $k = 3$ even cores on infinitely many explicit arithmetic progressions** (covering 32.8% of $[280, 2000]$); for `(2,3,3)` it gives the 25%-density forbidden class $\ell \equiv 11 \pmod{12}$. Meanwhile, for $k = 2$, the `w-trick` integer sandwich eliminates the unbounded parameter $N$ directly ([`A063880Even3.lean`](../MathProof/A063880Even3.lean)), removing all "sufficiently large $a$" assumptions.

---

## 3. Five Rigorously Characterized Essential Barriers

Rather than saying vaguely that "the conjecture is hard", we have quantitatively and algebraically characterized the **five barriers that actually block a complete proof**, preventing future effort or compute from being wasted on dead ends:

### Barrier 1: Unavoidable Primality Barrier (Spoof Solutions and Telescoping Identity)
* **Proved fact**: Allowing composite or negative bases produces abundant "spoof solutions" satisfying the exact same multiplicative algebraic equation, driven by the telescoping identity $\Phi_3(x) = \Phi_6(x + 1)$ (the same identity that explains the unique specialness of $108 = 2^2 \cdot 3^3$).
* **Implication**: Any argument using only the multiplicative algebraic form of $r(p, e)$ without deeply invoking **primality** of the bases cannot prove the conjecture.

### Barrier 2: Ineffectiveness of Pure Local Congruences
* **Proved fact**: Systematic checks of unit characters mod $16, 9, 25$ and $p$-adic valuations show that no pure local congruence contradiction works for arbitrarily large $k$.
* **Implication**: One cannot hope for a single "all-$k$ congruence sieve" knock-out; any effective advance must combine Archimedean scale estimates with exact integer arithmetic (or global prime-factor coupling).

### Barrier 3: Mersenne-Prime / Higher-Dimensional Diophantine Surface Barrier for $k = 3$ Balanced Tuples
* **Proved fact**:
  1. On the 6 surviving $k = 3$ balanced patterns `(2,3,3), (2,5,7), (3,3,4), (3,5,5), (4,5,7), (4,7,9)`, all linear inequalities derived from scales, defect integers, reduced divisibility, cross-divisibility, and mod-$q_i$ defect congruences degenerate at the balanced point $(x_1, x_2, x_3) = (1, 1, 1)$;
  2. Even for the simplest of them, `(2, 3, 3)`, although mod-12 decoupling and 3-adic LTE eliminate 67.9% of $[15, 120]$, **whenever $M_p = 2^p - 1$ is a Mersenne prime, taking even $a = p - 1$ automatically passes every local and cyclotomic prime-factor check** ($2^{a+1}-1 = M_p \equiv 7 \pmod{12}$, $2^a + 1 = (2^{(p-1)/2})^2 + 1$ has all prime factors $\equiv 1 \pmod 4$, and $v_3 = 0$), while the real surface $\frac{1}{q_1}+\frac{1}{q_2}+\frac{1}{q_3} = \frac{3}{N} - \Theta(N^{-2})$ contains $\Theta(N^2)$ lattice points with no Archimedean contradiction.
* **Implication**: Completely eliminating these 6 balanced tuples (and the $16 \le a < 280$ range) cannot be done via local congruences or simple scale inequalities; it requires **global Diophantine surface methods** (e.g., Baker's linear forms in logarithms exploiting $N + 1 = 2^{a+1}$, or global arithmetic/descent on specific quadratic cyclotomic surfaces).

### Barrier 4: Dispersed-Weight $|F| \ge 2$ Solutions at Infinity
* **Proved fact**: All $|F| = 1$ solutions at infinity are completely ruled out in Lean 4, and the concentrated-weight regime is ruled out for all $|F|$; what currently blocks the even-core structure theorem for $k \ge 4$ and finiteness of odd cores is **dispersed-weight, bounded-exponent $|F| \ge 2$ solutions at infinity**:
  $$\prod_{q \in F} r(q, e_q) \prod_{s \in S} \frac{s}{s - 1} = T \qquad (|F| \ge 2,\; S \neq \emptyset,\; T \in \{2,\, 100/91,\, (N+3)/N\}).$$
* **Honest boundary**: This problem formally resembles Lehmer's totient problem, but we have **not** proved any equivalence or implication between the two ("no solutions at infinity" is only a sufficient condition for our structure theorem, not a necessary condition for the original conjecture).

### Barrier 5: All-$k$ Power-Saving Sparsity $O(x^{1/2-\delta})$ and Finiteness Barrier
* **Proved fact**:
  1. Within the Route 3 mod-12 framework, for any fixed $k \ge 1$, the number of $k$-prime products $u = p_1\cdots p_k \le x^{1/2}$ satisfying $(p_i^2+1)_{(5)} = (p_i^2+p_i+1)_{(7)} = 1$ is still $\asymp x^{1/2} / (\log x)^{2k}$ — a logarithmic saving rather than a power saving;
  2. The root cause is that in $\sigma(n) = 2\sigma^*(n)$, **$n$ divides neither side** (each $p \mid n$ is coprime to both $\sigma(p^e)$ and $1 + p^e$), so primes couple only indirectly through $\ell \equiv 1 \pmod{12}$ prime factors. Breaking through to $O(x^{1/2-\delta})$ or bounding $k$ requires global control of the **bipartite absorption graph** of $\ell \equiv 1 \pmod{12}$ primes across all $k$ components;
  3. On the other hand, our heuristic counterexample search for the odd-core $e \in \{2, 3\}$ family ([`A063880-counterexample-heuristic.md`](A063880-counterexample-heuristic.md)) shows zero prime-exponent drift and passes LP and $\mathbb{F}_2/\mathbb{F}_3/\mathbb{F}_5/\mathbb{F}_7$ feasibility, but after lossless Markowitz reduction hits a ~2900-bit subset-sum computational phase-transition barrier around $B \approx 1.6\times 10^4\text{--}2\times 10^4$ (heuristic evidence, not a disproof).

---

## 4. Concrete Next Directions

If this project is continued, we recommend choosing from the following four paths in priority order:

1. **Journal submission of the finalized paper**: The bilingual paper is finalized and compiled ([English PDF](../results/oeis-a063880/paper/A063880-en.pdf) · [Chinese PDF (optional)](../results/oeis-a063880/paper/A063880-zh.pdf), source [`main.tex`](../results/oeis-a063880/paper/main.tex) · [`main-zh.tex`](../results/oeis-a063880/paper/main-zh.tex)), incorporating all 5 main lines; the next step is selecting a journal for submission.
2. **Push prime-factor lower bounds for M3 ($100/91$ branch) and M2 (odd cores)**: Use a 128-bit+GMP exact tail-locking C program of the same caliber as [`a063880_k3_small_a.c`](../scripts/a063880_k3_small_a.c) to push M3 from $\ge 5$ to $\ge 6$ (or even $\ge 7$) prime factors, and M2 from $\ge 6$ to $\ge 7$.
3. **Attack $|F| = 2, |S| = 1$ solutions at infinity for the $k = 4$ even-core structure theorem**: Advance unconditional M6 from $k = 3$ to $k = 4$.
4. **Advance the Unified Conjecture M9 ($R(n) \ge 3$) to 4 prime factors**, and formalize further key lemmas from M2/M3/M11 in Lean 4.
