# Explicit Constants $N_0(k)$ for the Even-Core Structure Theorem

**Status:** ✅ Complete paper proof with explicit constants (audited by [`scripts/a063880_verify_structure.py`](../scripts/a063880_verify_structure.py)).

## Setting

Let $n = 2^a \prod_{i=1}^k q_i^{e_i}$ be an even core of A063880 with $3 \nmid n$ ($a \ge 2$, $k \ge 1$ distinct odd primes $q_i \ge 5$, exponents $e_i \ge 2$). Set $N := 2^{a+1} - 1 \ge 7$, so

$$\prod_{i=1}^{k} r(q_i, e_i) = \frac{N + 3}{N}, \qquad r(q_i, e_i) = \frac{A_i}{B_i},$$

where $A_i = \sigma(q_i^{e_i}) / (q_i + 1)^{e_i \bmod 2}$ and $B_i = (1 + q_i^{e_i}) / (q_i + 1)^{e_i \bmod 2}$ are coprime integers of degree $d_i := e_i - (e_i \bmod 2)$. Write $x_i := \log q_i / \log N$ and $h_i := e_i x_i$.

---

## Proposition 1 (Explicit Constant $C_k$ and Size Bounds)

Define

$$C_k := 6 k \left(\frac{26}{25}\right)^k, \qquad \varepsilon_k(N) := \frac{\log C_k}{\log N}.$$

Suppose $N \ge \max(7, 4k)$. Then:

1. **(Prime size floor & minimum prime ceiling)** Every prime satisfies $q_i \ge N / 3$, and $q_{\min} < k N$. Hence
   $$x_i > 1 - \varepsilon_k(N) \quad (\forall\, i), \qquad x_{\min} < 1 + \varepsilon_k(N).$$

2. **(Explicit cluster-defect bound)** For every partition $(F, S, L)$ of $\{1, \dots, k\}$ with $F \cup S \neq \emptyset$ and $S \cup L \neq \emptyset$, define the integer
   $$Q_{F, S, L} := N \prod_{i \in F} A_i \prod_{i \in S} q_i - (N + 3) \prod_{i \in F} B_i \prod_{i \in S} (q_i - 1).$$
   Whenever $Q_{F, S, L} \neq 0$,
   $$\min\Big(\min_{i \in S} e_i x_i,\; \min_{i \in L} x_i\Big) \le 1 + \sum_{i \in F} d_i x_i + \sum_{i \in S} x_i + \varepsilon_k(N).$$

3. **(Explicit reduced divisibility bound)** Since $\gcd(A_i, B_i) = 1$ identically (for even $e_i$, $\sigma(q^e)$ is odd and $\gcd(q^{e+1}-1, q^e+1) = 2$; for odd $e_i$, $q B_i - (q-1) A_i = 1$), we have $B_i \mid N \prod_{j \neq i} A_j$ for every $i$, giving
   $$d_i x_i \le 1 + \sum_{j \neq i} d_j x_j + \varepsilon_k(N).$$

### Proof

1. **Lower bound $q_i \ge N/3$:** Since $r(q_i, e_i) \ge r(q_i, 2) = 1 + \frac{q_i}{q_i^2 + 1}$ and $r(q_i, e_i) < \frac{N+3}{N} = 1 + \frac{3}{N}$, we get $N q_i < 3 q_i^2 + 3$, i.e. $N < 3 q_i + 3/q_i \le 3 q_i + 3/5$ (as $q_i \ge 5$). Since $N$ and $3 q_i$ are integers, $N \le 3 q_i$, so $x_i \ge 1 - \frac{\log 3}{\log N} > 1 - \varepsilon_k(N)$ because $C_k > 6 > 3$.
   **Upper bound $q_{\min} < k N$:** From $\left(\frac{q_{\min}}{q_{\min}-1}\right)^k > 1 + \frac{3}{N}$, taking logs and using $\log(1 + u) < u$ and $\log(1 + v) > \frac{v}{1+v}$ gives $\frac{k}{q_{\min}-1} > \frac{3}{N+3}$, hence $q_{\min} < \frac{k(N+3)}{3} + 1 \le \frac{13}{21} k N < k N$ (for $N \ge 7, k \ge 1$). Since $C_k > k$, $x_{\min} < 1 + \varepsilon_k(N)$.

2. **Cluster defect $Q_{F, S, L}$:** Dividing by $(N+3)\prod_F B_i \prod_S (q_i - 1)$ yields
   $$\frac{|Q_{F, S, L}|}{(N+3)\prod_F B_i \prod_S (q_i - 1)} = \left|\prod_{i \in S} (1 + \alpha_i) \prod_{i \in L} (1 - \beta_i) - 1\right|,$$
   where $\alpha_i := \frac{q_i + 1}{q_i^{e_i + 1} - 1} \le \frac{5}{4} q_i^{-e_i}$ (for $q_i \ge 5, e_i \ge 2$) and $\beta_i := 1 - \frac{1}{r(q_i, e_i)} < \frac{1}{q_i - 1} \le \frac{5}{4} q_i^{-1}$.
   Let $M := \max(\{\alpha_i : S\} \cup \{\beta_i : L\}) \le \frac{5}{4} \max(\{q_i^{-e_i} : S\} \cup \{q_i^{-1} : L\})$. Since $q_i \ge N/3$ and $N \ge 4k$, $q_i - 1 \ge \frac{4}{5} q_i \ge \frac{4N}{15} \ge \frac{16k}{15}$, so $k M \le \frac{15}{16} < 1$. Therefore:
   - $\prod_S (1 + \alpha_i) \prod_L (1 - \beta_i) - 1 \le (1 + M)^k - 1 \le e^{k M} - 1 \le (e - 1) k M$;
   - $1 - \prod_S (1 + \alpha_i) \prod_L (1 - \beta_i) \le 1 - (1 - M)^k \le k M < (e - 1) k M$.
   Also $N + 3 \le \frac{10}{7} N$ (for $N \ge 7$), $B_i \le \frac{26}{25} q_i^{d_i}$ (exact equality of upper bound at $q_i = 5, e_i = 2$; for odd $e_i$, $B_i = \frac{q_i^{e_i}+1}{q_i+1} \le q_i^{e_i-1}$), and $q_i - 1 < q_i$. Combining these gives
   $$1 \le |Q_{F, S, L}| \le \frac{10}{7} \cdot \frac{5(e - 1)}{4} k \left(\frac{26}{25}\right)^k N \prod_{i \in F} q_i^{d_i} \prod_{i \in S} q_i \cdot \max\Big(\{q_i^{-e_i} : S\} \cup \{q_i^{-1} : L\}\Big).$$
   Since $\frac{50(e - 1)}{28} \approx 3.068 < 6$, taking $\log_N$ yields claim (2).

3. **Reduced divisibility:** For every $j$,
   $$A_j = \frac{q_j^{e_j+1}-1}{(q_j-1)(q_j+1)^{e_j \bmod 2}} \le \frac{q_j}{q_j-1} q_j^{d_j} \le \left(1 + \frac{15}{4N}\right) q_j^{d_j},$$
   and $B_i \ge (1 - 3/N) q_i^{d_i}$ (since $q_i \ge N/3$, and for odd $e_i$, $B_i = (q_i^{e_i}+1)/(q_i+1) \ge (1 - 1/q_i) q_i^{d_i}$; for even $e_i$, $B_i = q_i^{d_i} + 1 > q_i^{d_i}$). Hence $B_i \le N \prod_{j \neq i} A_j$ gives
   $$q_i^{d_i} \le \frac{1}{1 - 3/N}\left(1 + \frac{15}{4N}\right)^{k-1} N \prod_{j \neq i} q_j^{d_j}.$$
   For $k \ge 2$ and $N \ge 4k$, we have $\frac{1}{1 - 3/N}\left(1 + \frac{15}{4N}\right)^{k-1} \le 4 \cdot e^{15/16} < 10.3 < C_k$ (and at $k = 1$, $B_1 \le N$ gives $q_1^{d_1} \le \frac{6}{5} N < C_1 N$). Thus (3) holds with the same constant $C_k$ for every $k \ge 1$. $\blacksquare$

---

## Theorem A (Explicit Unconditional Exponent Bound, All $k \ge 1$)

Let $N_0(k) := \lceil C_k^2 \rceil = \left\lceil 36 k^2 \left(\frac{26}{25}\right)^{2k} \right\rceil$. Note $N_0(k) \ge \max(39, 4k)$ and $\varepsilon_k(N) \le \frac{1}{2}$ for all $N \ge N_0(k)$.

If $N \ge N_0(k)$ and all primes satisfy $q_i \le N^X$ (i.e., $x_i \le X$), then every exponent satisfies

$$h_i \le 2^{k - 1}\left(k X + \frac{3}{2}\right), \qquad e_i < 2^k\left(k X + \frac{3}{2}\right).$$

*Proof.* Order the heights $h_{(1)} \le \dots \le h_{(k)}$. Applying T1 ($F = \emptyset, S = \{1, \dots, k\}, L = \emptyset$) gives $h_{(1)} \le 1 + k X + \varepsilon \le k X + \frac{3}{2}$. For each $1 \le m \le k - 1$, applying T3 ($F = \{(1), \dots, (m)\}, S = \{(m+1), \dots, (k)\}, L = \emptyset$) gives $h_{(m+1)} \le k X + \frac{3}{2} + \sum_{j=1}^m h_{(j)}$. Induction gives $h_{(m)} \le 2^{m-1}(k X + \frac{3}{2})$. Finally $x_i > 1 - \varepsilon \ge \frac{1}{2}$ gives $e_i = h_i / x_i < 2 h_i \le 2^k(k X + \frac{3}{2})$. $\blacksquare$

---

## Theorem B (Explicit Size Bound & $|F| = 1$ Upgrade, All $k \ge 1$)

Define the explicit sequence

$$X_1 := \frac{3}{2}, \qquad X_{j+1} := 2^j \left(j X_j + \frac{3}{2}\right) \quad (j \ge 1).$$

For every $k \ge 1$ and every $N \ge N_0(k) := \left\lceil 36 k^2 \left(\frac{26}{25}\right)^{2k} \right\rceil$, every even core $2^a \prod_{i=1}^k q_i^{e_i}$ ($3 \nmid n$) satisfies **at least one** of:

1. **Explicit polynomial size & exponent bounds:**
   $$q_i \le N^{X_k} \quad \text{and} \quad e_i < 2^k\left(k X_k + \frac{3}{2}\right) \qquad (\forall\, i = 1, \dots, k);$$
2. **Even solution at infinity with $|F| \ge 2$:** Some proper subcluster $F \cup S \subseteq \{1, \dots, k\}$ with $|F| \ge 2$, $|S| \ge 1$, $|F| + |S| \le k - 1$, and $W(F) > |S|$ satisfies
   $$\prod_{i \in F} r(q_i, e_i) \cdot \prod_{i \in S} \frac{q_i}{q_i - 1} = \frac{N + 3}{N}.$$

*Proof.* Order $x_1 \le \dots \le x_k$. For $N \ge N_0(k)$, $\varepsilon_k(N) \le \frac{1}{2}$, so $x_1 < 1 + \varepsilon \le \frac{3}{2} = X_1$. Assuming $x_1, \dots, x_j \le X_j$, apply T1 to $S = \{1, \dots, j\}, L = \{j+1, \dots, k\}$ to get $\min(x_{j+1}, \min_{i \le j} h_i) \le j X_j + \frac{3}{2} =: M_0$. If $x_{j+1} > M_0$, peel bounded-height primes into $F$ one by one:
- At $|F| = 1$: by Theorem 2 Case 4 of [`A063880-F1-impossibility.md`](A063880-F1-impossibility.md), $Q_{F, S, L} \neq 0$ **unconditionally** for every odd $N \ge 7$.
- At $|F| = r \in \{2, \dots, j - 1\}$: unless alternative (2) occurs, $Q_{F, S, L} \neq 0$, giving $\min(x_{j+1}, \min_{i \in S} h_i) \le M_0 + \sum_{i \in F} h_i \le 2^r M_0$ by induction on $r$.
- At $r = j$ ($S = \emptyset$): T2 gives $x_{j+1} \le 1 + \varepsilon + \sum_{i=1}^j h_i \le 2^j M_0 = X_{j+1}$.
Combining $x_i \le X_k$ with Theorem A completes the proof. $\blacksquare$

### Explicit Numerical Table

| $k$ (odd primes) | Explicit $N_0(k)$ | Min $a$ ($N = 2^{a+1}-1$) | Explicit $X_k$ | First possible infinity failure |
|---:|---:|---:|---:|---|
| $3$ | $410$ | $8$ | $X_3 = 54$ *(§13 refines to $13$)* | **None (unconditional)** |
| $4$ | $789$ | $9$ | $X_4 = 1{,}308$ | $|F| = 2, |S| = 1$ only *(all $|F|=1$ eliminated)* |
| $5$ | $1{,}333$ | $10$ | $X_5 = 83{,}736$ | $|F| \ge 2, |F| + |S| \le 4$ |

### Corollary for $k = 3$ (Unconditional $a \ge 16$, Sharp Constant $C_3^{\mathrm{sharp}} = 7$, 21 Patterns, and Cyclotomic Elimination)

By the exact zero-floating-point C+GMP certification [`scripts/a063880_k3_small_a.c`](../scripts/a063880_k3_small_a.c) (see [`A063880-k3-small-a-and-233.md`](A063880-k3-small-a-and-233.md)), **no $k = 3$ even core exists for any $a \in \{2, \dots, 15\}$** ($N \le 65{,}535$, all exponents $e_1, e_2, e_3 \ge 2$). Hence **every** $k = 3$ even core satisfies **$a \ge 16$** ($N = 2^{a+1} - 1 \ge 131{,}071$, every odd prime $q_i \ge 43{,}691$), making the sharp constant below **unconditional** for all $k = 3$ even cores:

Repeating the Proposition 1 estimates at $a \ge 13$ ($q_i \ge 5{,}461$; even tighter at $a \ge 16, q_i \ge 43{,}691$) sharpens the defect constant from $C_3 = 20.25$ to $c_Q < 3.01$ and the reduced-divisibility constant to $c_K < 1.01$. Moreover, we obtain two unconditional mod-$q_i$ algebraic constraints:

1. **Cross-divisibility:** For every permutation $(i_1, i_2, i_3)$ of $\{1, 2, 3\}$, setting $K_{i_3} = N A_{i_1} A_{i_2} / B_{i_3} \ge 1$ and $c_{i_3} = q_{i_3} B_{i_3} - (q_{i_3} - 1) A_{i_3} \in \{1, q_{i_3} + 1\}$, the exact identity $B_{i_2} Q_{\{i_1\},\{i_3\},\{i_2\}} + q_{i_3} N A_{i_1}(A_{i_2} - B_{i_2}) = K_{i_3} c_{i_3}$ implies $q_{i_2} \mid (K_{i_3} c_{i_3} - Q_{\{i_1\},\{i_3\},\{i_2\}}) \neq 0$, with explicit prefactor $c_{\mathrm{cross}} = c_K(1 + 1/5461) + c_Q < 4.01$.
2. **Mod-$q_i$ defect congruence:** Since $A_i \equiv B_i \equiv 1 \pmod{q_i}$, we have $q_i \mid (Q_{F,S,L} - Q_{F\setminus\{i\},S,L\cup\{i\}})$, which is unconditionally nonzero whenever (i) $L = \emptyset, F \neq \emptyset, S \neq \emptyset$ (equality forces $1 + \frac{A_i - B_i}{A_i(B_i - 1)} = \prod_S (1 + \alpha_s)^{-1}$, impossible since LHS $> 1 >$ RHS), (ii) $|F|=|S|=|L|=1$ with $e_i \equiv 3 \pmod 4$ (parity), or (iii) $|F|=|S|=|L|=1$ with even $e_i \ge 4$ (equality forces $q_i^{e_i - 1} \mid N$, contradicting $q_i \ge N/3$). The explicit prefactor is $c_{\mathrm{mod}\,q} = 2 c_Q < 6.01$.

All four prefactors are strictly below $C_3^{\mathrm{sharp}} := 7$. Since $\log 7 \approx 1.9459 < 1.95$:
- For every **$a \ge 280$** ($N \ge e^{195}$), $\varepsilon_3^{\mathrm{sharp}}(N) < 1/100$, and [`scripts/a063880_k3_exact.py`](../scripts/a063880_k3_exact.py) certifies in pure `Fraction` arithmetic (zero floating point) that **571 of the 592** admissible patterns are empty, leaving **at most 21** surviving patterns (**6** balanced at $(1, 1, 1)$: `(2,3,3), (2,5,7), (3,3,4), (3,5,5), (4,5,7), (4,7,9)`), eliminating `(2,2,15), (2,6,15), (2,7,13), (2,7,17), (2,8,15), (2,11,11)` beyond the previous 27.
- At coarser margins: $a \ge 56$ ($\varepsilon < 1/20$) leaves at most **27** patterns, and $a \ge 28$ ($\varepsilon < 1/10$) leaves at most **34** patterns.
- Furthermore, as proved in [`A063880-k3-small-a-and-233.md`](A063880-k3-small-a-and-233.md): (i) unconditionally $q_{\mathrm{mid}} < N(N + 3)$ for every $k = 3$ even core (shrinking `(2, 3, 3)` to $(N, N^2, N^{7/2})$), and (ii) cyclotomic prime-class obstructions eliminate **all** $k = 3$ even cores for every $a \ge 280$ such that $(2^{a+1}-1)(2^a+1)$ has a prime factor $\ell > 13$ with $\ell \not\equiv 1 \pmod{3, 4, 5, 7, 11, 13}$ (density $12.89\%$ of primes: $\ell = 47, 59, 83, 107, 167, \dots$; e.g. all $a \equiv 22 \pmod{23}$), and eliminate `(2, 3, 3)` for every $a$ where $(2^{a+1}-1)(2^a+1)$ has a prime factor $\ell \equiv 11 \pmod{12}$ or odd $a$ with $9 \mid a$ or $27 \mid (a + 1)$.
