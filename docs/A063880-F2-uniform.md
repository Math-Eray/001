# A063880: Universal Monotone Euler-Product Bounds & Uniform-in-$K$ Impossibility for $|F| = 2$ Solutions at Infinity

## Summary

We introduce a new elementary method—**Dyadic-Pigeonhole Monotone Euler-Product Induction** (`Theorem U` and `Theorem U-skip`), combined with **Two-Stage Nested Crossing-Index Reduction** and **Multi-Step Near-Miss Elimination (`Lemma NM-r`)**—that completely removes the length/class-size dependence from Sylvester/Egyptian-fraction upper bounds on Euler products.

Using this method together with our previously formalized $|F|=1$ impossibility theorem (`OeisA63880.no_inf_F1_target_100_91`), we establish the first **uniform-in-$K$** (covering infinitely many 2-adic exponent classes simultaneously, with zero computer search) impossibility theorems for $|F| = 2$ solutions at infinity at target $T = 100/91$:

1. **Master Exponent Bound (`inf_F2_100_91_exp_bound`)**: For any distinct primes $p, q \ge 5$, exponents $e, f \ge 2$, and nonempty finite set $S$ of distinct primes $\ge 5$ disjoint from $\{p, q\}$, if
   $$r(p, e) \cdot r(q, f) \cdot \prod_{s \in S} \frac{s}{s - 1} = \frac{100}{91},$$
   then
   $$\max(e, f) < 16 \cdot 2^{|S|} - 1.$$
2. **Uniform-in-$K$ Even–Odd Impossibility (`no_inf_F2_100_91_even_odd`)**: No $|F| = 2$ solution at infinity for $T = 100/91$ exists when one exponent is even and the other is odd—**simultaneously eliminating all infinitely many 2-adic classes $(-1, K+3)$ for every $K = 1, 2, 3, \dots$** (including $(-1, 6)$, which previously timed out after 1 hour and $1.08 \times 10^7$ nodes in `research/a063880/COMPUTATION_CERTIFICATES/run_100_91_-1_6.txt`).
3. **Uniform-in-$K$ 2-Adic Excess Impossibility (`no_inf_F2_100_91_of_two_adic_dvd`)**: No $|F| = 2$ solution at infinity for $T = 100/91$ exists whenever $2^{|S|+4} \mid (e+1)$ or $2^{|S|+4} \mid (f+1)$—equivalently, whenever $|S| \le \max(\alpha, \beta) - 3$, i.e. whenever the 2-adic excess $\sum_{s \in S}(v_2(s-1)-1) \ge \min(\alpha, \beta) + 1$.
4. **Effective Finiteness per Class**: Upgrades the non-effective compactness theorem (`research/a063880/CANDIDATE_PROOFS/F2_compactness_termination.md`) to an explicit closed-form bound on $(p, e, q, f, S)$ in every 2-adic class $(\alpha, \beta)$.

All core theorems are formally verified in Lean 4 in `MathProof/A063880InfF2.lean` with zero `sorry` and only standard axioms (`[propext, Classical.choice, Quot.sound]`), and independently cross-checked by `scripts/a063880_verify_f2_uniform.py`.

---

## 1. Universal Monotone Euler-Product Bounds (`Theorem U` & `Theorem U-skip`)

### Motivation: Breaking the $m$-Dependence Barrier

In classical branch-and-bound / Sylvester-type bounds on a crossing prefix $2 \le v_0 \le v_1 \le \dots \le v_{m-1}$ satisfying
$$\prod_{i=0}^{m-2} \frac{v_i}{v_i - 1} < \frac{A}{B} < \prod_{i=0}^{m-1} \frac{v_i}{v_i - 1},$$
estimating $v_j$ via $(v_j/(v_j-1))^{m-j} > (A/B)/P_j$ introduces a factor of $m - j$ at each step, causing the double-exponential base to grow with $m$ (and hence with $K$). That $K$-growth prevented any uniform-in-$K$ bound in `FAILURE_MEMORY F4`.

### Abstract Real-Analytic Formulation

Let $y_i := \log\!\left(\frac{v_i}{v_i - 1}\right) \in (0, 1)$ and $R_0 := \log(A/B)$. Since $v_i$ is non-decreasing, $y_0 \ge y_1 \ge \dots \ge y_{m-1} > 0$, $\sum_{i < m} y_i > R_0$, and for every $1 \le j < m$, using $\log(1+x) \ge \frac{x}{1+x}$ and $y_i < \frac{1}{v_i - 1}$:
$$R_j := R_0 - \sum_{i < j} y_i = \log\!\left(\frac{A Y_j}{B X_j}\right) \ge \frac{A Y_j - B X_j}{A Y_j} \ge \frac{1}{A Y_j} > \frac{1}{A} \prod_{i < j} y_i,$$
where $Y_j = \prod_{i < j}(v_i - 1)$.

#### Lemma (Dyadic Pigeonhole)
If $\sum_{i=0}^{m-1} y_i > R_0 > 0$, then since $\sum_{i=0}^{m-1} 2^{-(i+1)} < 1$, there exists $s_0 < m$ with $y_{s_0} \ge R_0 / 2^{s_0 + 1}$.

#### Theorem U (`abstract_theorem_U`, `c_U = 8`)
Under the conditions above ($m \ge 1$, $A \ge 1$, $0 < R_0 \le A$):
$$\prod_{i=0}^{m-1} y_i \ge A \cdot \left(\frac{R_0}{8 A}\right)^{2^{m - 1}}, \qquad \text{hence} \qquad \prod_{i=0}^{m-1} (v_i - 1) < \frac{1}{A} \cdot \left(\frac{8 A}{\log(A/B)}\right)^{2^{m - 1}}.$$
Moreover, for $m \ge 2$ (`abstract_theorem_U_init`), the first $m - 1$ factors satisfy:
$$\prod_{i=0}^{m-2} y_i \ge A \cdot \left(\frac{R_0}{8 A}\right)^{2^{m - 2}}.$$

*Proof sketch (strong induction on $m$).* For $m = 1$, $y_0 > R_0 > R_0/8$. For $m \ge 2$, Dyadic Pigeonhole gives $s = s_0 + 1 \in \{1, \dots, m\}$ with $y_{s-1} \ge R_0 / 2^s$, so by monotonicity $Y_s = \prod_{i < s} y_i \ge (R_0 / 2^s)^s$.
- If $s = m$: $(R_0/2^m)^m \ge A(R_0/(8A))^{2^{m-1}}$ follows from $m^2 \le 3 \cdot 2^{m-1}$ and $R_0 \le A$.
- If $1 \le s < m$: shift by $s$ with $R_0' = R_s \ge Y_s / A$ and $A' = A / Y_s > A \ge 1$. The induction hypothesis yields $\prod_{i < m} y_i \ge A \cdot (R_s Y_s / (8 A))^{2^{m - s - 1}}$, and $R_s Y_s / (8 A) \ge Y_s^2 / (8 A^2) \ge (R_0/(8A))^{2^s}$ follows from $2 s^2 \le 3(2^s - 1)$. $\blacksquare$

#### Theorem U-skip (`abstract_theorem_U_skip`, `c_skip = 16`)
Assume additionally $m \ge 3$, $k < m - 1$, and $1/A \le R_0 \le A$. Then:
$$\prod_{\substack{0 \le i < m - 1 \\ i \neq k}} y_i \ge A \cdot \frac{y_k^{2^{m - 2 - k}}}{y_k} \cdot \left(\frac{1}{16 A^2}\right)^{2^{m - 3}},$$
and consequently (using $y_k \ge 1 / v_k$):
$$\prod_{\substack{0 \le i < m - 1 \\ i \neq k}} (v_i - 1) < \frac{1}{A} \cdot v_k^{2^{m - 2 - k} - 1} \cdot \left(16 A^2\right)^{2^{m - 3}}.$$

*Proof sketch.* Strong induction on $m \ge 3$ with base case $m = 3$ checked directly for $k = 0, 1$. For $m \ge 4$, Dyadic Pigeonhole yields $s = s_0 + 1$:
- Case A ($1 \le s \le k$): peel $s$ terms before $k$ and apply the induction hypothesis (or directly if $m - s = 2$).
- Case B ($s = k + 1$): apply `abstract_theorem_U_init` to the remaining $m - s$ terms (or directly if $k = m - 2$), using $3 + 2 s(s-1) \le 4 \cdot 2^{s-1}$.
- Case C1 ($k + 2 \le s \le m - 2$): factor $y_k$ out of $Y_s$, apply `abstract_theorem_U_init` to the remaining $m - s$ terms, and use $y_k^{2^{m-2-k}} \le y_k^{2^{m-s-1}}$ (since $y_k < 1$).
- Case C2 ($s \in \{m - 1, m\}$): every factor in the product is $\ge 1/(2^m A)$, using $m(m-2) \le 4 \cdot 2^{m-3}$. $\blacksquare$

---

## 2. Two-Stage Nested Crossing-Index + Multi-Step `Lemma NM-r`

Let $r(p, e) \cdot r(q, f) \cdot \prod_{s \in S} \frac{s}{s - 1} = \frac{100}{91}$ with distinct primes $p, q \ge 5$, $e, f \ge 2$, $S \neq \emptyset$ of primes $\ge 5$ disjoint from $\{p, q\}$. Assume for contradiction that $f \ge 16 \cdot 2^{|S|} - 1$ (so $f \ge 31$, forcing $q \ge 13$, while every $s \in S$ also satisfies $s \ge 13$ since $11/10 > 100/91$).

Sort $S^* := S \cup \{p, q\}$ as $u_0 < u_1 < \dots < u_{|S|+1}$. Because no subset of $S^*$ has Euler product equal to $100/91$ (by $v_5(100) = 2 > 1$), there is a unique crossing index $n \in \{1, \dots, |S| + 2\}$ where $P_{n-1} < 100/91 < P_n$.

- **Case 1** ($p, q \notin \{u_0, \dots, u_{n-1}\}$): Impossible, since $\prod_{s \in S} \frac{s}{s-1} \ge P_n > 100/91$.
- **Stage 2 Reduction (`stage2_NM_r`)**: Whenever we fix the Stage-1 prefix (containing one exact component $p^e$ and some Euler primes from $S$), the remaining equation
  $$r(q, f) \cdot \prod_{s \in S_{\text{tail}}} \frac{s}{s - 1} = \frac{A_2}{B_2}$$
  has **no Euler-product subset equal to $A_2/B_2$**, because any such equality would yield an $|F| = 1$ solution at infinity (or $r(p,e) = 100/91$), both already proved impossible in Lean (`no_inf_F1_target_100_91`, `ratio_ne_100_91`).
  Applying `euler_prefix_bound` if the Stage-2 crossing index $m_2 \le r := |S_{\text{tail}}|$, `lemma_G1` if $r = 0$, or `euler_prefix_skip_bound` + `lemma_NM` ($q^{f-2} < 3 A_{\text{rem}} B_{\text{rem}}$) if $m_2 = r + 1$, yields the unified bound for all $r \ge 0$ (with $2^r \le f$):
  $$q^{f - 2^r} < 3 \cdot \left(\frac{13}{12}\right)^r \cdot (4 A_2)^{2^r}.$$
- **Closing all remaining cases with $\log(100/91) \ge 9/100$ (`M = 80000/9`)**:
  - **Case 2a** ($p$ in prefix, $q$ outside): Either $n = 1, p = 11, e = 2$ (fixed residual $A_2/B_2 = 12200/12103$), or $n \ge 2, p \ge 13$ with $q > p^e/2$ and $4 A_2 < \frac{2}{3} p^e M^{2^{n-1}}$, reducing to $(84^{14})^{2^{|S|}} < (6 M)^{2^{|S|}}$.
  - **Case 2b** ($q$ in prefix, $p$ outside) & **Case 3b** ($p, q$ in prefix, $q^f < p^e$): Killed directly by Stage 1 (`euler_prefix_bound`), reducing to $13^{16} < 4 M$ and $13^{16} < 7 M^2$.
  - **Case 3a** ($p, q$ in prefix, $p^e \le q^f$, $n \ge 2$, $n + r = |S| + 2$): Stage 1 gives $1 + p^e < \frac{2600}{11} Y_n$, hence $4 A_2 < \frac{2}{25} M^{2^n}$. Plugging into `stage2_NM_r` gives $3 (13/12)^r (2/25)^{2^r} \le \frac{6}{25}$ for all $r \ge 0$, reducing the entire contradiction to
    $$13^{15 \cdot 2^{|S|}} < \left(2 M^4\right)^{2^{|S|}},$$
    which contradicts $2 \cdot (80000/9)^4 < 13^{15}$ for every $|S| \ge 1$!

---

## 3. Scope, Limitations, and What Remains Open

- **Scope**: These theorems are **unconditional** for $|F| = 2$ solutions at infinity at target $T = 100/91$.
- **Limitations**:
  - Odd–odd $|F| = 2$ classes with no 2-adic excess ($|S| = K > \max(\alpha, \beta) - 3$, e.g. $(0, K+2)$ with all $s \equiv 3 \pmod 4$) are not eliminated by this pure size bound alone (their asymptotic margin is $\approx 0.5\text{--}0.65$).
  - Eliminating $|F| = 2$ solutions at infinity does **not** resolve the full A063880 conjecture, whose main obstruction remains finite powerful cores with arbitrarily many small-exponent prime factors.
