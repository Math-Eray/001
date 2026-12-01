# Complete Impossibility of $|F| = 1$ Solutions at Infinity for A063880

**Status:** ✅ Formally verified in Lean 4.33.1 with zero `sorry` and only standard axioms ([`MathProof/A063880InfF1.lean`](../MathProof/A063880InfF1.lean); audited numerically by [`scripts/a063880_verify_f1.py`](../scripts/a063880_verify_f1.py)).

## Overview

In the structure theory for OEIS A063880 ($\sigma(n) = 2\sigma^*(n)$) and its unified generalization ($\sigma(n) = c\,\sigma^*(n)$), a **solution at infinity** with target $T \in \mathbb{Q}_{>1}$ consists of a finite set $F$ of odd prime powers $p^e$ ($e \ge 2$) and a finite set $S$ of odd primes disjoint from $F$ such that

$$\prod_{(p,e) \in F} r(p, e) \cdot \prod_{s \in S} \frac{s}{s - 1} = T, \qquad r(p, e) := \frac{\sigma(p^e)}{\sigma^*(p^e)} = \frac{p^{e+1} - 1}{(p - 1)(p^e + 1)}.$$

Previously, only the absorption lemma ($\tau(e) \le v_2(e+1) - 1$) and finite small-$|S|$ checks were known for $|F| = 1$. Here we give a complete, computer-free proof eliminating **all** $|F| = 1$ solutions at infinity (for arbitrary $|S| \ge 1$, arbitrary odd prime $p$, and arbitrary exponent $e \ge 2$) across all four targets arising in the A063880 program:

1. **$T = 2$** (odd-core branch, all odd primes $p \ge 3$);
2. **$T = 3$** (unified conjecture $\sigma(n) = 3\sigma^*(n)$, all odd primes $p \ge 3$);
3. **$T = 100/91$** (the $v_3 = 2$ branch, all odd primes $p \ge 5$);
4. **$T = (N + 3)/N$** (even-core branch, all odd $N \ge 7$ — in particular $N = 2^{a+1} - 1$ for $a \ge 2$ — and all odd primes $p \ge 3$).

The key ingredient is a **Sharp Tail-Product Bound (Lemma 1)** that removes the extra $n$-factor from Nielsen's product lemma (`prod_lemma` in `MathProof/A063880Bounds.lean`) by replacing equal-splitting pigeonhole with harmonic splitting $\sum_{i=1}^n \frac{1}{i(i+1)} < 1$. Combined with the $2$-adic exponential lower bound on $e + 1$ and exact non-degeneracy of the crossing defect $D_k$, the lower bound $p^{e+1} - 1$ dominates the doubly exponential upper bound on $\Phi_n$ for every $n \ge 1$.

---

## Lemma 1 (Sharp Tail-Product Bound)

Let $A, B_0$ be positive reals with either $(A, B_0) = (4, 8)$ or $(A, B_0) = (5, 4)$. Suppose $n \ge 1$, $B \ge B_0$, $0 < c_0 \le 1$, and real numbers $1 \le z_1 \le z_2 \le \dots \le z_n$ satisfy:

1. $\displaystyle \sum_{i=1}^{n} \frac{1}{z_i} > c_0$, and
2. For every $1 \le k \le n - 1$, $\displaystyle \sum_{i=k+1}^{n} \frac{1}{z_i} > \frac{1}{B \prod_{i=1}^{k} z_i}$.

Then

$$\prod_{i=1}^{n} z_i < \frac{1}{B} \left(\frac{A B}{c_0}\right)^{2^{n-1}}.$$

### Proof

We proceed by strong induction on $n \ge 1$.

- **Base case ($n = 1$).** Hypothesis (1) gives $1/z_1 > c_0$, hence $z_1 < 1/c_0 < A/c_0 = \frac{1}{B}(AB/c_0)^{2^0}$ since $A \ge 4 > 1$.

- **Inductive step ($n \ge 2$).** Because $\sum_{i=1}^n \frac{1}{i(i+1)} = 1 - \frac{1}{n+1} < 1$, hypothesis (1) implies there exists an index $k \in \{1, \dots, n\}$ such that
  $$\frac{1}{z_k} > \frac{c_0}{k(k+1)} \implies z_k < \frac{k(k+1)}{c_0}.$$
  Since $z_1 \le \dots \le z_k$, setting $P_k := \prod_{i=1}^k z_i$ gives
  $$P_k < \left(\frac{k(k+1)}{c_0}\right)^k.$$

  - **Case A ($k = n$).** We need $\left(\frac{n(n+1)}{c_0}\right)^n \le \frac{1}{B}\left(\frac{AB}{c_0}\right)^{2^{n-1}}$. Since $0 < c_0 \le 1$ and $2^{n-1} \ge n$ for all $n \ge 2$, we have $c_0^{-n} \le c_0^{-2^{n-1}}$, so it suffices that
    $$(n(n+1))^n \le A^{2^{n-1}} B_0^{2^{n-1} - 1} \qquad (\forall\, n \ge 2).$$
    For $(A, B_0) = (4, 8)$: at $n = 2$, $6^2 = 36 \le 4^2 \cdot 8 = 128$; at $n = 3$, $12^3 = 1728 \le 4^4 \cdot 8^3 = 131{,}072$; and for $n \ge 3$ the RHS grows by a factor of at least $(4 \cdot 8)^{2^{n-1}} = 32^{2^{n-1}}$ while the LHS grows by less than $((n+2)^2)^2$.
    For $(A, B_0) = (5, 4)$: at $n = 2$, $6^2 = 36 \le 5^2 \cdot 4 = 100$; at $n = 3$, $12^3 = 1728 \le 5^4 \cdot 4^3 = 40{,}000$; and the RHS grows by $20^{2^{n-1}}$ thereafter.

  - **Case B ($1 \le k \le n - 1$).** Apply the strong induction hypothesis to the tail $(z_{k+1}, \dots, z_n)$ of length $n - k < n$ with parameters
    $$B' := B P_k \ge B \ge B_0, \qquad c'_0 := \frac{1}{B P_k} \le \frac{1}{B_0} < 1.$$
    Hypothesis (2) at index $k$ yields $\sum_{i=k+1}^n \frac{1}{z_i} > c'_0$, and hypothesis (2) at $k + j$ ($1 \le j \le n - k - 1$) yields $\sum_{i=k+j+1}^n \frac{1}{z_i} > \frac{1}{B' \prod_{i=k+1}^{k+j} z_i}$. By strong induction,
    $$\prod_{i=k+1}^n z_i < \frac{1}{B'} \left(\frac{A B'}{c'_0}\right)^{2^{n-k-1}} = \frac{1}{B P_k} \left(A B^2 P_k^2\right)^{2^{n-k-1}}.$$
    Multiplying by $P_k$ gives $\prod_{i=1}^n z_i < \frac{1}{B} (A B^2 P_k^2)^{2^{n-k-1}}$. Taking $2^{n-k-1}$-th roots, it suffices that
    $$A B^2 P_k^2 \le \left(\frac{A B}{c_0}\right)^{2^k} \iff P_k^2 \le A^{2^k - 1} B^{2^k - 2} c_0^{-2^k}.$$
    Using $P_k^2 < (k(k+1)/c_0)^{2k}$, $c_0 \le 1$, and $2^k \ge 2k$ for all $k \ge 1$, it suffices that
    $$(k(k+1))^{2k} \le A^{2^k - 1} B_0^{2^k - 2} \qquad (\forall\, k \ge 1).$$
    For $(A, B_0) = (4, 8)$: at $k = 1$, $2^2 = 4 \le 4^1 \cdot 8^0 = 4$ (and the bound on $P_1^2$ is strict); at $k = 2$, $6^4 = 1296 \le 4^3 \cdot 8^2 = 4096$; at $k = 3$, $12^6 = 2{,}985{,}984 \le 4^7 \cdot 8^6 = 4{,}294{,}967{,}296$; and the RHS outstrips the LHS rapidly for all $k \ge 3$.
    For $(A, B_0) = (5, 4)$: at $k = 1$, $4 \le 5$; at $k = 2$, $1296 \le 5^3 \cdot 4^2 = 2000$; at $k = 3$, $2{,}985{,}984 \le 5^7 \cdot 4^6 = 320{,}000{,}000$; and similarly for all $k \ge 3$. $\blacksquare$

---

## General Reduction Framework for $|F| = 1$

Suppose $r(p, e) \cdot \frac{K}{\phi(K)} = T = \frac{u}{v}$ in lowest terms ($u > v \ge 1$, $\gcd(u, v) = 1$), where $p$ is an odd prime, $e \ge 2$, and $K = \prod_{i=1}^m s_i$ is a nonempty product of distinct odd primes $s_1 < s_2 < \dots < s_m$ with $p \notin S$.

### Step 1: 2-adic Exponential Lower Bound on $e + 1$

For odd $p$, $v_2(r(p, e)) = -1$ if $e$ is even, and $v_2(r(p, e)) = v_2(e + 1) - 1$ if $e$ is odd. Since $v_2(K / \phi(K)) = -\sum_{i=1}^m v_2(s_i - 1) \le -m$, comparing $v_2$ of both sides yields:
- If $v_2(u/v) \ge 0$ (which holds for all four targets since $v$ is odd in every case), then $e$ cannot be even (else LHS has $v_2 \le -1 < 0 \le v_2(u/v)$).
- Therefore $e$ is odd and
  $$v_2(e + 1) = 1 + v_2(u) + \sum_{i=1}^{m} v_2(s_i - 1) \ge m + 1 + v_2(u) \implies e + 1 \ge 2^{m + 1 + v_2(u)}.$$

### Step 2: Crossing Index & Defect Inequality

Write $b := u(p - 1)$ and $a := v p$, and assume $b > a$ (equivalently $T > p / (p - 1)$). For each $0 \le k \le m$, define the prefix products
$$K_k := \prod_{i=1}^{k} s_i, \qquad \Phi_k := \prod_{i=1}^{k} (s_i - 1), \qquad D_k := b \Phi_k - a K_k \in \mathbb{Z}.$$

Note that $D_0 = b - a > 0$, while $K_m / \Phi_m = K / \phi(K) = \frac{T}{r(p,e)} > \frac{T}{p/(p-1)} = \frac{b}{a}$ implies $D_m < 0$.

Assume we have proved **non-degeneracy**: $D_k \neq 0$ for all $1 \le k \le m$. Let $n \in \{1, \dots, m\}$ be the unique **crossing index** such that $D_k \ge 1$ for all $0 \le k \le n - 1$ and $D_n \le -1$.

1. **Verification of Lemma 1 hypotheses** for $z_i := s_i - 1$ ($1 \le i \le n$), $B := b = u(p - 1)$, and $c_0 := \min(1, \log(b/a))$:
   - At $k = 0$: $\sum_{i=1}^n \frac{1}{z_i} > \sum_{i=1}^n \log\left(1 + \frac{1}{z_i}\right) = \log\frac{K_n}{\Phi_n} > \log\frac{b}{a} \ge c_0$.
   - For $1 \le k \le n - 1$: $D_k \ge 1$ gives $1 - \frac{K_k/\Phi_k}{b/a} = \frac{D_k}{b\Phi_k} \ge \frac{1}{B \Phi_k}$, hence
     $$\sum_{i=k+1}^n \frac{1}{z_i} > \log\frac{K_n/\Phi_n}{K_k/\Phi_k} > \log\frac{b/a}{K_k/\Phi_k} = -\log\left(1 - \frac{D_k}{b\Phi_k}\right) > \frac{1}{B \prod_{i=1}^k z_i}.$$
   - Thus Lemma 1 yields $\Phi_n < \frac{1}{B}\left(\frac{A B}{c_0}\right)^{2^{n-1}}$.

2. **Upper bound on $p^{e+1} - 1$:** Since $D_n \le -1$, we have $\frac{K_n}{\Phi_n} - \frac{b}{a} \ge \frac{1}{a \Phi_n}$. On the other hand,
   $$\frac{K_n}{\Phi_n} - \frac{b}{a} \le \frac{K}{\phi(K)} - \frac{u(p-1)}{vp} = \frac{u(p-1)}{v}\left(\frac{p^e+1}{p^{e+1}-1} - \frac{1}{p}\right) = \frac{u(p-1)(p+1)}{vp(p^{e+1}-1)} = \frac{B(p+1)}{a(p^{e+1}-1)}.$$
   Cancelling $a$ and substituting Lemma 1 gives the master inequality
   $$p^{2^{n + 1 + v_2(u)}} - 1 \le p^{e+1} - 1 \le B(p + 1)\Phi_n < (p + 1)\left(\frac{A B}{c_0}\right)^{2^{n-1}},$$
   where we used $m \ge n$ so $e + 1 \ge 2^{m + 1 + v_2(u)} \ge 2^{n + 1 + v_2(u)} = 2^{2 + v_2(u)} \cdot 2^{n-1}$.

---

## Theorem 2 (Elimination of All Four Targets)

There is **no** $|F| = 1$ solution at infinity for any of the following four targets:

### Case 1: Target $T = 2$ (all odd primes $p \ge 3$)

- Here $u = 2, v = 1$, $v_2(u) = 1$, so $e + 1 \ge 8 \cdot 2^{n-1}$.
- $b = 2(p-1)$, $a = p$. Since $p \ge 3$, $b/a = 2(p-1)/p \in [4/3, 2)$, so $c_0 = \log(2(p-1)/p) \in [\log(4/3), \log 2) \subset (0, 1)$.
- **Non-degeneracy (1-line parity):** $D_k = 2(p-1)\Phi_k - p K_k$ is always **odd** (as $p, K_k$ are odd), hence $D_k \neq 0$.
- **Contradiction:**
  - For $p = 3$: $B = 4$, apply Lemma 1 with $(A, B_0) = (5, 4)$. Then $AB/c_0 = 20/\log(4/3) < 69.6$, while LHS base is $3^8 = 6561$. For all $n \ge 1$, $6561^{2^{n-1}} - 1 > 4 \cdot 69.6^{2^{n-1}}$ (at $n = 1$: $6560 > 278.4$).
  - For $p \ge 5$: $B = 2(p-1) \ge 8$, apply Lemma 1 with $(A, B_0) = (4, 8)$. Since $c_0 \ge \log(8/5) > 0.47$, $AB/c_0 = 8(p-1)/c_0 < 17.1\,p < p^3$. Thus for all $n \ge 1$, $(p+1)(p^3)^{2^{n-1}} < p^{8 \cdot 2^{n-1}} - 1$ (at $n = 1$: $(p+1)p^3 < p^8 - 1$). $\blacksquare$

### Case 2: Target $T = 3$ (all odd primes $p \ge 3$)

- Here $u = 3, v = 1$, $v_2(u) = 0$, so $e + 1 \ge 4 \cdot 2^{n-1}$.
- $b = 3(p-1)$, $a = p$, so $b/a = 3(p-1)/p \ge 2$ for all $p \ge 3$.
- **Non-degeneracy (1-line parity):** $D_k = 3(p-1)\Phi_k - p K_k$ is always **odd**, hence $D_k \neq 0$.
- **Minimum crossing index $n$:**
  - For $p = 3$: $b/a = 2$ and $3 \notin S$, so $\prod_{i=1}^n \frac{s_i}{s_i-1} > 2$ requires $s_i \ge 5$. Since $\frac{5}{4}\cdot\frac{7}{6}\cdot\frac{11}{10}\cdot\frac{13}{12} = \frac{1001}{576} < 2$ and even through $s_6 = 19$ the product is $\frac{5}{4}\frac{7}{6}\frac{11}{10}\frac{13}{12}\frac{17}{16}\frac{19}{18} < 2$, we have $n \ge 7$ (even $n \ge 3$ already suffices). With $(A, B_0) = (5, 4)$ and $B = 6$, $AB/c_0 = 30/\log 2 < 43.3 < 81 = 3^4$, and $81^4 - 1 > 4 \cdot 43.3^4$.
  - For $p \ge 5$: $b/a \ge 12/5 = 2.4$. Since $\frac{3}{2}\cdot\frac{5}{4}\cdot\frac{7}{6} = 2.1875 < 2.4$, we have $n \ge 4$ (so $2^{n-1} \ge 8$). With $(A, B_0) = (4, 8)$, $B = 3(p-1) \ge 12$, and $c_0 = \min(1, \log(3(p-1)/p)) \ge \log(12/5) > 0.875$, we get $AB/c_0 < 13.8\,p < p^3$, hence $(p+1)(13.8\,p)^{2^{n-1}} < p^{4 \cdot 2^{n-1}} - 1$ for all $p \ge 5, n \ge 4$. $\blacksquare$

### Case 3: Target $T = 100/91$ (all odd primes $p \ge 5$)

- Here $u = 100, v = 91$, $v_2(u) = 2$, so $e + 1 \ge 16 \cdot 2^{n-1}$ (in particular $e \ge 15$).
- **Small primes $p \in \{5, 7, 11\}$:** For $p \in \{5, 7\}$, $r(p, e) \ge r(p, 2) > 100/91$; for $p = 11$ and $e \ge 15$, $r(11, e) > r(11, 3) = 1464/1332 > 100/91$. Hence $p \ge 13$.
- For $p \ge 13$: $b = 100(p-1) \ge 1200$, $a = 91 p$, and $b/a = \frac{100(p-1)}{91p} \in [\frac{1200}{1183}, \frac{100}{91}) \subset (1, e)$, so $c_0 = \log(b/a) \in (0, 1)$.
- **Non-degeneracy ($p$-adic):** Cross-multiplying $r(p, e) K / \phi(K) = 100/91$ gives $91\,\sigma(p^e) K = 100\,(1 + p^e)\phi(K)$. Note $p \nmid \sigma(p^e)$, $p \nmid (1 + p^e)$, $p \nmid K$, and $p \nmid 100$.
  - If $p \ge 17$: $p \nmid 91 \implies p \nmid \phi(K)$. If $D_k = 100(p-1)\Phi_k - 91 p K_k = 0$, then $p \mid \Phi_k \mid \phi(K)$, contradiction.
  - If $p = 13$: $v_{13}(91) = 1 \implies v_{13}(\phi(K)) = 1$. If $D_k = 1200\Phi_k - 1183 K_k = 1200\Phi_k - 7 \cdot 13^2 K_k = 0$, then $13^2 \mid \Phi_k \mid \phi(K)$, contradiction.
- **Contradiction:** Using Lemma 1 with $(A, B_0) = (4, 8)$, $c_0 = \log\left(1 + \frac{9p-100}{91p}\right) > \frac{9p-100}{100p} \ge \frac{17}{1300}$ for $p \ge 13$, so $AB/c_0 = 400(p-1)/c_0 < 31{,}000\,p < p^6$ (at $p = 13$, $400 \cdot 12 / \log(1200/1183) \approx 3.36 \times 10^5 \ll 13^{16} \approx 6.65 \times 10^{17}$). Hence $(p+1)(AB/c_0)^{2^{n-1}} < p^{16 \cdot 2^{n-1}} - 1$ for all $p \ge 13, n \ge 1$. $\blacksquare$

### Case 4: Target $T = (N + 3)/N$ (all odd $N \ge 7$, all odd primes $p \ge 3$)

- Since $N$ is odd, $N + 3$ is even, so $v_2(N + 3) \ge 1$. (Note $\gcd(N, N+3) \in \{1, 3\}$ is odd, so $v_2(u) = v_2(N + 3) \ge 1$ in lowest terms.) Hence $e + 1 \ge 8 \cdot 2^{n-1}$ (in particular $e \ge 7$).
- **$p = 3$:** For $N \ge 7$ and $e \ge 7$, $r(3, e) > r(3, 3) = 10/7 \ge (N+3)/N$, impossible. Thus $p \ge 5$.
- **Reduction to $N \le 3p - 4$:** Since $e \ge 7$ and $p \ge 5$, $p^e > p^2 + p - 1 \implies r(p, e) > 1 + 1/p$. From $1 + 3/N > r(p, e) > 1 + 1/p$ we get $N < 3p$. If $N > 3(p-1) = 3p - 3$, then since $N$ is odd and $3(p-1)$ is even, $N - 3(p-1) \ge 1$, so
  $$\frac{1}{N(p-1)} \le \frac{p}{p-1} - \frac{N+3}{N} < \frac{p}{p-1} - r(p, e) = \frac{p+1}{(p-1)(p^e+1)} \implies p^e + 1 < N(p+1) < 3p(p+1),$$
  contradicting $p^7 + 1 > 3p(p+1)$ for all $p \ge 5$. Since $N$ is odd, we conclude $N \le 3p - 4$.
- Thus $b := (N+3)(p-1) > Np =: a$, $B := b \ge 10 \cdot 4 = 40 \ge 8$, and $b/a = \frac{N+3}{N}\frac{p-1}{p} < \frac{10}{7} < 2$, so $c_0 = \log(b/a) \in (0, \log 2) \subset (0, 1)$.
  *(Note: we keep the unreduced pair $(b, a) = ((N+3)(p-1), Np)$ in $D_k = b\Phi_k - a K_k$; the only effect of $\gcd(N, N+3) = 3$ is that $B$ is a factor of $3$ larger than the reduced numerator, which is harmless and still gives $B \ge 40$.)*
- **Non-degeneracy ($p$-adic):** Cross-multiplying gives $N\,\sigma(p^e) K = (N+3)(1 + p^e)\phi(K)$, so $v_p(N) = v_p(N+3) + v_p(\phi(K))$. Since $\gcd(N, N+3) \mid 3$ and $p \ge 5$, at most one of $N, N+3$ is divisible by $p$:
  - If $p \nmid N$: then $p \nmid (N+3)$ and $p \nmid \phi(K)$. If $D_k = (N+3)(p-1)\Phi_k - Np K_k = 0$, then $p \mid \Phi_k \mid \phi(K)$, contradiction.
  - If $p \mid N$: since $N$ is odd and $N \le 3p - 4$, necessarily $N = p$. Then $v_p(N) = 1$, $p \nmid (p+3)$, and $v_p(\phi(K)) = 1$. If $D_k = (p+3)(p-1)\Phi_k - p^2 K_k = 0$, then $p^2 \mid \Phi_k \mid \phi(K)$, contradiction.
- **Uniform contradiction:** Since $N \le 3p - 4$, we have $B = (N+3)(p-1) < 3p^2$ and $b - a = 3(p-1) - N \ge 1$, so
  $$c_0 = \log\left(1 + \frac{b-a}{Np}\right) \ge \log\left(1 + \frac{1}{Np}\right) > \frac{1}{Np + 1} > \frac{1}{3p^2}.$$
  Hence $\frac{4B}{c_0} < 4 \cdot 3p^2 \cdot 3p^2 = 36 p^4$. By Lemma 1 with $(A, B_0) = (4, 8)$,
  $$p^{8 \cdot 2^{n-1}} - 1 \le p^{e+1} - 1 < (p + 1)(36 p^4)^{2^{n-1}},$$
  which is impossible for every $p \ge 5$ and $n \ge 1$ (since $36 p^4 < p^7$ for $p \ge 5$, and at $n = 1$, $(p+1)\cdot 36 p^4 \le 6 \cdot 36 \cdot 625 = 135{,}000 < 390{,}624 = 5^8 - 1$). $\blacksquare$

---

## Structural Consequences

1. **Open Problem 9.1 ($|F| = 1$ case settled):** All four infinite-limit targets for $|F| = 1$ are unconditionally empty. The Lehmer-like equation $\phi(K)/K = r(p, e)/T$ has **no** solutions for any of the A063880 targets; only $|F| \ge 2$ solutions at infinity remain open.
2. **Even-Core Structure Theorem (Theorem 5.2):** Every mixed defect $Q_{\{i\}, S, L}$ with $|F| = 1$ is now unconditionally nonzero for **all** $k$. In particular, for $k = 4$ even cores, the only remaining unverified infinite-limit pattern is $|F| = 2, |S| = 1$.

---

## Lean 4 Formalization Blueprint

Lemma 1 directly strengthens `prod_lemma` in [`MathProof/A063880Bounds.lean`](../MathProof/A063880Bounds.lean):

```lean
theorem prod_lemma_sharp {n : ℕ} (hn : 1 ≤ n)
    {A B B0 c0 : ℝ}
    (hAB : (A = 4 ∧ B0 = 8) ∨ (A = 5 ∧ B0 = 4))
    (hB : B0 ≤ B) (hc0_pos : 0 < c0) (hc0_le : c0 ≤ 1)
    {z : Fin n → ℝ} (hz_ge : ∀ i, 1 ≤ z i) (hz_mono : Monotone z)
    (hsum0 : c0 < ∑ i, 1 / z i)
    (hsumk : ∀ k : ℕ, 1 ≤ k → k < n →
      1 / (B * ∏ i : Fin n with i.1 < k, z i) < ∑ i : Fin n with k ≤ i.1, 1 / z i) :
    ∏ i, z i < (1 / B) * (A * B / c0) ^ (2 ^ (n - 1))
```

All supporting inequalities in the proof above are independently audited in exact arithmetic by [`scripts/a063880_verify_f1.py`](../scripts/a063880_verify_f1.py).
