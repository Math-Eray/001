# $k = 3$ Even Cores: Exact Small-$a$ Certification ($a \le 15$), Universal Second-Prime Bound, and Cyclotomic Obstructions for `(2, 3, 3)` and All $k = 3$

**Status:** ✅ Complete proofs & exact zero-floating-point certifications (audited by [`scripts/a063880_k3_small_a.c`](../scripts/a063880_k3_small_a.c) and [`scripts/a063880_verify_k3_algebraic.py`](../scripts/a063880_verify_k3_algebraic.py)).

## Setting

Let $n = 2^a q_1^{e_1} q_2^{e_2} q_3^{e_3}$ ($3 \nmid n$, $a \ge 2$, distinct odd primes $q_i \ge 5$, arbitrary exponents $e_i \ge 2$) be a $k = 3$ even core of OEIS A063880. With $N := 2^{a+1} - 1$, the core equation is
$$r(q_1, e_1)\, r(q_2, e_2)\, r(q_3, e_3) = \frac{N + 3}{N} = \frac{2(2^a + 1)}{2^{a+1} - 1},$$
or in reduced coprime integer factors $A_i = \sigma(q_i^{e_i})/(q_i+1)^{e_i \bmod 2}$ and $B_i = (1 + q_i^{e_i})/(q_i+1)^{e_i \bmod 2}$,
$$(2^{a+1} - 1)\, A_1 A_2 A_3 = 2(2^a + 1)\, B_1 B_2 B_3.$$

---

## 1. Exact Elimination of All $a \le 15$ (All Exponents $e_1, e_2, e_3 \ge 2$)

### Theorem 1 (No $k = 3$ Even Core with $a \le 15$)
For every integer $a \in \{2, 3, \dots, 15\}$ ($N = 2^{a+1} - 1 \le 65{,}535$), there is **no** solution to $r(q_1, e_1) r(q_2, e_2) r(q_3, e_3) = (N + 3)/N$ in odd primes $5 \le q_1 < q_2 < q_3$ and arbitrary integers $e_1, e_2, e_3 \ge 2$.

*Method & Certification.* Implemented in [`scripts/a063880_k3_small_a.c`](../scripts/a063880_k3_small_a.c) using **zero floating-point decisions** (fast overflow-checked `__uint128_t` path + exact GMP `mpz_t` arbitrary-precision fallback + deterministic 12-base 64-bit Miller–Rabin):
1. **Unique odd $q_3$ and $O(1)$ exponent solver:** For any fixed $(q_1, e_1, q_2, e_2)$ with $P = r(q_1, e_1) r(q_2, e_2) < T$, setting $U/V = T/P$ and $\Delta = U - V > 0$, the exact inequality $\frac{1}{q_3 + 1} < \frac{q_3}{q_3^2 + 1} \le \frac{\Delta}{V} < \frac{1}{q_3 - 1}$ pins $q_3$ to the **unique odd integer** in $\{\lfloor V/\Delta \rfloor, \lfloor V/\Delta \rfloor + 1\}$. When prime, $(q_3 V - (q_3 - 1)U)\, q_3^{e_3} = (q_3 - 1)U + V$ resolves all $e_3 \ge 2$ in $O(1)$ without looping.
2. **Exact tail-pinning recursion:** For every prime pair $(q_1, q_2)$ with $r(q_1, 2) r(q_2, 2) < T$, recursive branch-and-bound on $(e_1, e_2)$ refines any infinite tail until either $\mathrm{lo} \ge T$ (pruned) or $\mathrm{hi} < T$ with $q_3^{\max} - q_3^{\min} \le 2$ (pinning the entire infinite tail to at most two odd integers $q_3$, each solved exhaustively over all $(e_1, e_2, e_3) \in \mathbb{Z}_{\ge 2}^3$ in exact GMP arithmetic whenever prime). Termination is guaranteed unconditionally (using parity for $|F|=0, |S|=2$ and M10 `no_inf_F1_target_even` for $|F|=1, |S|=1$, both asserted at runtime).
3. **Runtime & verification:** Self-tested on planted solutions (`5^2 7^3 11^4`, `7^2 11^5 19^3`, `13^3 17^2 29^6`) and independently cross-checked on $a = 2, 3$ against [`scripts/a063880_target.py`](../scripts/a063880_target.py). Full certification of $a = 2, \dots, 12$ completes in **3.6 s**, $a = 2, \dots, 14$ in **23.7 s**, and $a = 15$ ($N = 65{,}535$; 40.7M pairs, 324.3M `u128` nodes, 231,101 GMP fallbacks, 18.88M tail-pinned triples) in **84.7 s** on 2 cores, finding **0 solutions**.

### Corollary 1 (Unconditional Sharp Constant $C_3^{\mathrm{sharp}} = 7$)
Every $k = 3$ even core satisfies **$a \ge 16$** ($N \ge 131{,}071$, every odd prime $q_i \ge 43{,}691$). In particular, the sharp constant $C_3^{\mathrm{sharp}} = 7$ of [`A063880-explicit-structure.md`](A063880-explicit-structure.md) (which only requires $a \ge 13$) holds **unconditionally for every $k = 3$ even core**.

---

## 2. Universal Second-Prime Bound for All $k = 3$ Even Cores

### Theorem 2 (Exact Defect Floor $|Q_{\{i\}, \emptyset, \{j, k\}}| \ge 2 q_i^{d_i - 1}$ and $q_{\mathrm{mid}} < N(N + 3)$)
For every $k = 3$ even core $n = 2^a q_1^{e_1} q_2^{e_2} q_3^{e_3}$ ($3 \nmid n$, $a \ge 4$, hence unconditionally by Theorem 1):
1. For every $i \in \{1, 2, 3\}$,
   $$3 q_i - N \ge 2 \quad (\text{if } e_i = 2), \qquad 3 q_i - N - 3 \ge 2 \quad (\text{if } e_i \ge 3).$$
2. For every $i \in \{1, 2, 3\}$ and every $e_i \ge 2$, letting $\{j, k\} = \{1, 2, 3\} \setminus \{i\}$,
   $$-Q_{\{i\}, \emptyset, \{j, k\}} = (N + 3) B_i - N A_i \ge 2 q_i^{d_i - 1}, \qquad \text{and hence} \qquad \min(q_j, q_k) < N(q_i + 1).$$
3. In particular, ordering $q_{\min} < q_{\mathrm{mid}} < q_{\max}$, since $q_{\min} < N + 2$ we obtain unconditionally
   $$q_{\mathrm{mid}} < N(N + 3) \sim N^2.$$

*Proof.*
- If $e_i \ge 3$, then $r(q_i, 3) \le r(q_i, e_i) < \frac{N+3}{N}$, so $0 < (N+3)(q_i^2 - q_i + 1) - N(q_i^2 + 1) = (3 q_i - N - 3) q_i + 3$. If $3 q_i \le N + 2$, the RHS is $\le -q_i + 3 < 0$, impossible. Moreover $3 q_i = N + 3$ is impossible for odd $q_i$ because when $3 \mid N$, $N/3 = (2^{a+1} - 1)/3$ is odd, making $N/3 + 1$ even. Hence $3 q_i - N - 3 \ge 2$ (specifically $\ge 2$ when $a$ is even and $\ge 3$ when $a$ is odd). Using $q_i B_i - (q_i - 1) A_i = c_i \in \{1, q_i + 1\}$, the exact identity
  $$(q_i - 1)\bigl((N + 3) B_i - N A_i\bigr) = (3 q_i - N - 3) B_i + N c_i$$
  gives $-Q_{\{i\}, \emptyset, \{j, k\}} > \frac{2 B_i}{q_i - 1} \ge 2 q_i^{d_i - 1}$, and directly $T / r(q_i, e_i) > T / \frac{q_i}{q_i - 1} = 1 + \frac{3 q_i - N - 3}{N q_i} \ge 1 + \frac{2}{N q_i}$, forcing $\frac{2}{\min(q_j, q_k) - 1} > \frac{2}{N q_i}$, i.e. $\min(q_j, q_k) \le N q_i$.
- If $e_i = 2$, then $-Q_{\{i\}, \emptyset, \{j, k\}} = (3 q_i - N) q_i + 3 > 0$, so $3 q_i \ge N$. For even $a$, $N \equiv 1 \pmod 3$, so $3 q_i \ge N + 2$. For odd $a \ge 5$, write $a + 1 = 2m$ ($m \ge 3$); then $N / 3 = \frac{(2^m - 1)(2^m + 1)}{3}$ is a product of two integers $\ge 3$, hence **composite** and cannot equal the prime $q_i$, so $3 q_i \ge N + 6 > N + 2$. Thus $-Q_{\{i\}, \emptyset, \{j, k\}} \ge 2 q_i + 3$ and $T / r(q_i, 2) = 1 + \frac{(3 q_i - N) q_i + 3}{N(q_i^2 + q_i + 1)} > 1 + \frac{2}{N(q_i + 1)}$, forcing $\min(q_j, q_k) < N(q_i + 1)$. $\blacksquare$

### Corollary 2 (Tightened Size Box for `(2, 3, 3)`)
For the balanced pattern `(2, 3, 3)` ($n = 2^a q_1^2 q_2^3 q_3^3$), reduced divisibility $B_{\max} \mid N A_{\min} A_{\mathrm{mid}}$ combined with Theorem 2 tightens the size bounds from $(N, N^3, N^{9/2})$ to
$$q_{\min} < N + 2, \qquad q_{\mathrm{mid}} < N(N + 3), \qquad q_{\max} \le (1 + o(1))\, N^{7/2}.$$

---

## 3. Cyclotomic Prime-Class Obstructions for `(2, 3, 3)` and All $k = 3$ Even Cores

For any exponent $e \ge 2$ and odd prime $q \ge 5$, the reduced coprime integers $A = \sigma(q^e)/(q+1)^{e \bmod 2}$ and $B = (1 + q^e)/(q+1)^{e \bmod 2}$ factor into cyclotomic polynomials of index $d \ge 3$:
$$A = \prod_{\substack{d \mid (e + 1) \\ d > 2}} \Phi_d(q), \qquad B = \prod_{\substack{d \mid 2e \\ d \nmid e,\; d > 2}} \Phi_d(q).$$
Every prime divisor $\ell \mid \Phi_d(q)$ satisfies either $\ell \mid d$ or $\ell \equiv 1 \pmod d$. Moreover, $\gcd(2^{a+1} - 1,\; 2(2^a + 1)) \in \{1, 3\}$ since $2(2^a + 1) - (2^{a+1} - 1) = 3$.

### Theorem 3 (Algebraic & Cyclotomic Analysis of `(2, 3, 3)`)
Suppose $n = 2^a q_1^2 q_2^3 q_3^3$ ($3 \nmid n$, $a \ge 2$, distinct odd primes $q_1, q_2, q_3 \ge 5$) is a $k = 3$ even core. Then:

1. **Exact reduced cyclotomic equation:**
   $$(2^{a+1} - 1)\,(q_1^2 + q_1 + 1)\,\frac{q_2^2 + 1}{2}\,\frac{q_3^2 + 1}{2} = (2^a + 1)\,\frac{q_1^2 + 1}{2}\,(q_2^2 - q_2 + 1)\,(q_3^2 - q_3 + 1).$$
2. **Mod-12 decoupling & forbidden primes:** The only cyclotomic indices appearing are $d \in \{3, 4, 6\}$. Hence **no prime $\ell \equiv 11 \pmod{12}$** (25% of all primes) divides any $q_i$-factor, so
   $$(2^{a+1} - 1)_{(11)} = (2^a + 1)_{(11)} = 1,$$
   and the $5$- and $7$-mod-$12$ parts decouple completely:
   $$(2^{a+1} - 1)_{(5)} \;\Big|\; (q_1^2 + 1)_{(5)}, \qquad (2^a + 1)_{(5)} \;\Big|\; (q_2^2 + 1)_{(5)}(q_3^2 + 1)_{(5)},$$
   $$(2^a + 1)_{(7)} \;\Big|\; (q_1^2 + q_1 + 1)_{(7)}, \qquad (2^{a+1} - 1)_{(7)} \;\Big|\; (q_2^2 - q_2 + 1)_{(7)}(q_3^2 - q_3 + 1)_{(7)}.$$
   In particular, `(2, 3, 3)` has **no solution** for every $a$ in infinitely many explicit congruence classes, beginning with $a \equiv 5, 9 \pmod{10}$ ($\ell = 11$), $a \equiv 10, 21 \pmod{22}$ ($\ell = 23$), and $a \equiv 29, 57 \pmod{58}$ ($\ell = 59$).
3. **3-adic LTE obstruction (odd $a$):** For any odd prime $q \ge 5$, $v_3(q^2 + 1) = 0$, $v_3(q^2 + q + 1) = \mathbf{1}_{q \equiv 1 \pmod 3}$, and $v_3(q^2 - q + 1) = \mathbf{1}_{q \equiv 2 \pmod 3}$. By Lifting the Exponent, when $a$ is odd,
   $$v_3(a) - v_3(a + 1) = v_3(2^a + 1) - v_3(2^{a+1} - 1) = v_3(q_1^2 + q_1 + 1) - v_3(q_2^2 - q_2 + 1) - v_3(q_3^2 - q_3 + 1) \in \{-2, -1, 0, +1\},$$
   so **$9 \nmid a$ and $27 \nmid (a + 1)$**.
4. **Empirical reach & honest barrier:** Together, (2) and (3) eliminate **72 of the 106 values (67.9%)** of $a \in [15, 120]$ for `(2, 3, 3)`. However, **purely local/cyclotomic prime constraints on $a$ cannot eliminate `(2, 3, 3)` for all $a$**: whenever $M_p = 2^p - 1$ is a Mersenne prime ($p \ge 5$), setting $a = p - 1$ (even) yields $2^{a+1} - 1 = M_p \equiv 7 \pmod{12}$ and $2^a + 1 = (2^{(p-1)/2})^2 + 1$ (all prime factors $\equiv 1 \pmod 4$, hence none $\equiv 11 \pmod{12}$), with $v_3 = 0$; and on the real surface $\frac{1}{q_1} + \frac{1}{q_2} + \frac{1}{q_3} = \frac{3}{N} - \Theta(N^{-2})$ there is no archimedean contradiction. Eliminating all remaining $a$ (e.g. Mersenne-prime values $a = 16, 18, 30, 60, \dots$) requires genuinely global Diophantine surface methods.

### Theorem 4 (First Unconditional Infinite Families of $a$ with Zero $k = 3$ Even Cores, All Exponents)
For every $a \ge 280$, by the exact rational certification of [`scripts/a063880_k3_exact.py`](../scripts/a063880_k3_exact.py), every $k = 3$ even core has exponent triple among the 21 surviving patterns, all of whose exponents lie in $\{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15\}$. Every cyclotomic index $d > 2$ arising from these 12 exponents is divisible by at least one modulus in $\{3, 4, 5, 7, 11, 13\}$, and has largest prime divisor $\le 13$.

Consequently, let $\mathcal{F}_{21}$ be the set of primes $\ell > 13$ satisfying
$$\ell \not\equiv 1 \pmod 3,\quad \ell \not\equiv 1 \pmod 4,\quad \ell \not\equiv 1 \pmod 5,\quad \ell \not\equiv 1 \pmod 7,\quad \ell \not\equiv 1 \pmod{11},\quad \ell \not\equiv 1 \pmod{13}$$
(a Dirichlet-density $\frac{1}{2}\cdot\frac{1}{2}\cdot\frac{3}{4}\cdot\frac{5}{6}\cdot\frac{9}{10}\cdot\frac{11}{12} = 12.89\%$ set of primes: $\ell = 47, 59, 83, 107, 167, 179, 227, 263, \dots$). Then:

- **For every $a \ge 280$ such that $(2^{a+1} - 1)(2^a + 1)$ is divisible by any prime $\ell \in \mathcal{F}_{21}$, there is NO $k = 3$ even core $2^a q_1^{e_1} q_2^{e_2} q_3^{e_3}$ ($3 \nmid n$) for ANY exponents $e_1, e_2, e_3 \ge 2$ and ANY primes $q_1, q_2, q_3$.**

In particular, there is **no** $k = 3$ even core for any $a \ge 280$ satisfying any of:
$$a \equiv 22 \pmod{23}\;(\ell=47),\qquad a \equiv 29, 57 \pmod{58}\;(\ell=59),\qquad a \equiv 41, 81 \pmod{82}\;(\ell=83),$$
$$a \equiv 53, 105 \pmod{106}\;(\ell=107),\qquad a \equiv 82 \pmod{83}\;(\ell=167),\qquad a \equiv 89, 177 \pmod{178}\;(\ell=179),\dots$$
Using only primes $\ell \in \mathcal{F}_{21}$ with $\ell \le 50{,}000$ already eliminates **565 of the 1,721 values (32.8%)** of $a \in [280, 2000]$ unconditionally across all $k = 3$ even cores. For the **6 balanced patterns** alone, the forbidden prime set expands to $\ell > 13$ with $\ell \not\equiv 1 \pmod{3, 4, 5, 7}$ (density $15.63\%$, starting at $\ell = 23$, which eliminates every $a \equiv 10 \pmod{11}$, and eliminating **42.4%** of $a \in [280, 2000]$ using primes $\le 20{,}000$). $\blacksquare$
