# Route 3: Unconditional Full-$k$ Sparsity Theorems for A063880 and Integer Values of $\sigma/\sigma^*$

**Status:** ✅ Complete paper proofs (all supporting algebraic & numerical lemmas audited by [`scripts/a063880_verify_sparsity.py`](../scripts/a063880_verify_sparsity.py)).

## Overview

For $x \ge 2$, let
$$E(x) := \#\bigl\{n \le x : n \text{ is powerful},\; R(n) := \sigma(n)/\sigma^*(n) \in \mathbb{Z}_{\ge 2}\bigr\}$$
count all powerful cores up to $x$ attaining **any** integer ratio $R(n) \ge 2$ (covering both OEIS A063880 at $R(n) = 2$ and the unified conjecture $R(n) \in \{1, 2\}$, uniformly over **all** numbers of prime factors $k \ge 1$, **all** parities, and **all** exponents).

Recall that the total number of powerful numbers up to $x$ satisfies
$$P(x) := \#\{n \le x : n \text{ is powerful}\} \sim \frac{\zeta(3/2)}{\zeta(3)}\, x^{1/2} \approx 2.173\, x^{1/2}.$$

We prove two unconditional zero-density theorems showing that $E(x)$ is **sub-exponentially sparser** than $P(x)$:

- **Theorem 1 (Elementary, self-contained):**
  $$E(x) \le x^{1/2} \exp\left(-\left(\frac{1}{2} - o(1)\right)\sqrt{\log x \log\log x}\right).$$
- **Theorem 2 (Mod-12 Decoupling + Dimension-2 Selberg Sieve upgrade, $\sqrt{2}\times$ sharper exponent):**
  $$E(x) \le x^{1/2} \exp\left(-\left(\frac{1}{\sqrt{2}} - o(1)\right)\sqrt{\log x \log\log x}\right).$$

Both theorems are the first **uniform-in-$k$** unconditional bounds for A063880 and the unified conjecture. In Section 4 we also explain precisely why a power saving $O(x^{1/2 - \delta})$ does not follow from largest-prime-power removal or mod-12 decoupling alone.

---

## 1. Preliminaries

### Lemma 1 (Strict Monotonicity of $q \mapsto r(q, e)$)
For every fixed integer $e \ge 2$, the function
$$r(q, e) = \frac{\sigma(q^e)}{1 + q^e} = \frac{1 + q + \dots + q^e}{1 + q^e}$$
is **strictly decreasing** on the real half-line $q > 1$. In particular, given any rational $\beta > 1$ and integer $e \ge 2$, the equation $r(q, e) = \beta$ has **at most one** prime solution $q$.

*Proof.* Set $t := 1/q \in (0, 1)$. Dividing numerator and denominator by $q^e$ gives
$$r(q, e) - 1 = \frac{t + t^2 + \dots + t^{e-1}}{1 + t^e} =: f_e(t).$$
Differentiating with respect to $t$:
$$(1 + t^e)^2 f_e'(t) = (1 + t^e)\sum_{k=1}^{e-1} k t^{k-1} - e t^{e-1}\sum_{m=1}^{e-1} t^m = \sum_{k=1}^{e-1} k t^{k-1} - \sum_{r=0}^{e-2} (e - r - 1) t^{e + r}.$$
Substituting $k = e - r - 1$ in the second sum yields the exact identity
$$(1 + t^e)^2 f_e'(t) = \sum_{k=1}^{e-1} k\, t^{k-1} \bigl(1 - t^{2(e - k)}\bigr) > 0 \qquad (\forall\, t \in (0, 1)).$$
Hence $f_e(t)$ is strictly increasing on $(0, 1)$, so $q \mapsto r(q, e)$ is strictly decreasing on $(1, \infty)$. $\blacksquare$

### Lemma 2 (Upper Bound on $R(n)$ and Cubefull Counts)
1. For every integer $n \le x$ ($x \ge 16$), $R(n) < \prod_{p \mid n} \frac{p}{p - 1} \ll \log\log x$.
2. Let $\mathcal{M}$ denote the set of all positive integers $m = 2^a m_{\mathrm{odd}}$ where $a \in \{0\} \cup \mathbb{Z}_{\ge 2}$ and $m_{\mathrm{odd}}$ is odd and cubefull (every prime $p \mid m_{\mathrm{odd}}$ satisfies $p^3 \mid m_{\mathrm{odd}}$). Then for all $M \ge 1$,
   $$\#\{m \in \mathcal{M} : m \le M\} \ll M^{1/3}.$$

*Proof.*
(1) Split the primes dividing $n$ at $\log x$:
$$\prod_{p \mid n} \frac{p}{p - 1} \le \prod_{p \le \log x} \frac{p}{p - 1} \cdot \prod_{\substack{p \mid n \\ p > \log x}} \left(1 + \frac{1}{p - 1}\right).$$
By Mertens' theorem the first product is $\ll \log\log x$. Since $n \le x$, at most $\frac{\log x}{\log\log x}$ primes $p > \log x$ divide $n$, so the second product is at most $\bigl(1 + \frac{1}{\log x - 1}\bigr)^{\log x / \log\log x} = 1 + o(1)$.

(2) Every odd cubefull integer $m_{\mathrm{odd}} \le T$ can be written as $r^3 s^4 t^5$ ($s, t$ squarefree), so $\#\{m_{\mathrm{odd}} \le T : m_{\mathrm{odd}} \text{ cubefull}\} \ll T^{1/3}$. Summing over $a \in \{0\} \cup \mathbb{Z}_{\ge 2}$ gives
$$\#\{m \in \mathcal{M} : m \le M\} \ll \sum_{a = 0}^{\infty} \left(\frac{M}{2^a}\right)^{1/3} = \frac{M^{1/3}}{1 - 2^{-1/3}} \ll M^{1/3}. \qquad \blacksquare$$

---

## 2. Theorem 1 (Elementary Sub-exponential Sparsity)

**Theorem 1.** As $x \to \infty$,
$$E(x) \le x^{1/2} \exp\left(-\left(\frac{1}{2} - o(1)\right)\sqrt{\log x \log\log x}\right).$$

*Proof.* Fix $x$ sufficiently large and set $y := \exp\bigl(\sqrt{\log x \log\log x}\bigr)$. Partition the powerful cores $n \le x$ with $R(n) = c \in \mathbb{Z}_{\ge 2}$ into two classes:

**Class I (Large prime power: $\exists\, q^e \parallel n$ with $q^e > y$).**
Write $n = n' \cdot q^e$, where $q^e > y$ is the largest prime power exactly dividing $n$. Then $n'$ is powerful (note $n' > 1$ since $r(q, e) < 2$), $\gcd(n', q) = 1$, and $n' \le x / y$.
- There are $\ll (x/y)^{1/2}$ choices for the powerful integer $n' \le x/y$.
- By Lemma 2(1), there are $\ll \log\log x$ choices for the integer $c = R(n) \ge 2$.
- Since $2^e \le q^e \le x$, there are at most $\log_2 x$ choices for $e \ge 2$.
- Once $(n', c, e)$ is fixed, $r(q, e) = c / R(n')$ has at most one prime solution $q$ by Lemma 1.

Hence
$$\#\text{Class I} \ll \left(\frac{x}{y}\right)^{1/2} \log x \log\log x = x^{1/2} \exp\left(-\left(\frac{1}{2} - o(1)\right)\sqrt{\log x \log\log x}\right).$$

**Class II (All prime powers $q^e \parallel n$ satisfy $q^e \le y$).**
Since $e \ge 2$, every prime factor $q \mid n$ satisfies $q \le z := y^{1/2}$, so $n$ is a $z$-smooth powerful number. Write $n = a^2 b^3$ with $b$ squarefree; then $a$ and $b$ are both $z$-smooth, and $a \le \sqrt{x/b^3}$. Set $\eta := 1 / \log\log x$:
- For $b > x^{\eta}$, the trivial sum is $\sum_{b > x^{\eta}} \sqrt{x/b^3} \ll x^{1/2 - \eta/2} = x^{1/2}\exp\bigl(-\frac{\log x}{2\log\log x}\bigr)$.
- For $b \le x^{\eta}$, we have $X_b := \sqrt{x/b^3} \ge x^{1/2 - 3\eta/2}$, so
  $$u_b := \frac{\log X_b}{\log z} = \frac{(1/2 - o(1))\log x}{\frac{1}{2}\sqrt{\log x \log\log x}} = (1 - o(1))\sqrt{\frac{\log x}{\log\log x}}.$$
  By Rankin's / de Bruijn's smooth-number bound $\Psi(X, z) \le X \exp\bigl(-(1 - o(1)) u \log u\bigr)$ (with $u = \frac{\log X}{\log z}$ and $u \log u = \bigl(\frac{1}{2} - o(1)\bigr)\sqrt{\log x \log\log x}$),
  $$\sum_{b \le x^{\eta}} \Psi(X_b, z) \le x^{1/2} \exp\left(-\left(\frac{1}{2} - o(1)\right)\sqrt{\log x \log\log x}\right) \sum_{b \ge 1} b^{-3/2}.$$

Combining Class I and Class II completes the proof. $\blacksquare$

---

## 3. Theorem 2 (Mod-12 Decoupling + Selberg Sieve Upgrade)

Every powerful integer $n \le x$ decomposes uniquely as
$$n = u^2 m, \qquad \gcd(u, m) = 1,$$
where $u$ is **odd and squarefree** (consisting of all odd primes with $v_p(n) = 2$) and $m \in \mathcal{M}$ (all odd primes dividing $m$ have exponent $\ge 3$, and $2^a \parallel m$ has $a = 0$ or $a \ge 2$).

For any positive integer $k$ and $r \in \{5, 7\}$, define its $r$-mod-12 part
$$k_{(r)} := \prod_{\substack{\ell^a \parallel k \\ \ell \equiv r \pmod{12}}} \ell^a.$$

### Lemma 3 (Mod-12 Decoupling Divisibility)
If $n = u^2 m$ satisfies $\sigma(n) = c\,\sigma^*(n)$ for an integer $c \ge 2$, then
$$D_5(u) := \prod_{p \mid u} (p^2 + 1)_{(5)} \;\Big|\; \sigma(m) \qquad \text{and} \qquad D_7(u) := \prod_{p \mid u} (p^2 + p + 1)_{(7)} \;\Big|\; c\,\sigma^*(m),$$
and consequently
$$D_5(u)\, D_7(u) \le c\,\sigma(m)\sigma^*(m) \ll m^2 (\log\log x)^2.$$

*Proof.* For any odd prime $q$:
- If an odd prime $\ell \mid q^2 + q + 1$, then $(2q + 1)^2 \equiv -3 \pmod \ell$, so $\ell = 3$ or $\left(\frac{-3}{\ell}\right) = \left(\frac{\ell}{3}\right) = +1$, i.e. $\ell \equiv 1 \pmod 3$. Thus no prime $\ell \equiv 5 \pmod{12}$ divides $\sigma(u^2) = \prod_{q \mid u} (q^2 + q + 1)$.
- If an odd prime $\ell \mid q^2 + 1$, then $q^2 \equiv -1 \pmod \ell$, so $\ell \equiv 1 \pmod 4$. Thus no prime $\ell \equiv 7 \pmod{12}$ divides $\sigma^*(u^2) = \prod_{q \mid u} (q^2 + 1)$.

In the integer identity $\sigma(u^2)\sigma(m) = c\,\sigma^*(u^2)\sigma^*(m)$, every prime power $\ell^a \parallel \sigma^*(u^2)$ with $\ell \equiv 5 \pmod{12}$ is coprime to $\sigma(u^2)$ and must therefore divide $\sigma(m)$, giving $D_5(u) \mid \sigma(m)$. Likewise, every prime power $\ell^a \parallel \sigma(u^2)$ with $\ell \equiv 7 \pmod{12}$ is coprime to $\sigma^*(u^2)$ and must divide $c\,\sigma^*(m)$, giving $D_7(u) \mid c\,\sigma^*(m)$.

Finally, since $m$ is powerful, $\sigma^*(m)/m = \prod_{p^e \parallel m}(1 + p^{-e}) \le \prod_p(1 + p^{-2}) = \zeta(2)/\zeta(4) < 2$, so $\sigma^*(m) \ll m$. Combined with Gronwall's bound $\sigma(m) \ll m \log\log x$ and Lemma 2(1) ($c \ll \log\log x$), we obtain $D_5(u)\,D_7(u) \le c\,\sigma(m)\sigma^*(m) \ll m^2 (\log\log x)^2$. $\blacksquare$

### Lemma 4 (Dimension-2 Selberg Sieve Bound for Mod-12 Parts)
Let $A, B \ge 1$ be integers all of whose prime factors satisfy $\ell \equiv 5 \pmod{12}$ (for $A$) and $\ell \equiv 7 \pmod{12}$ (for $B$), respectively. For all $T \ge 4$ with $AB \le T^{1/2}$,
$$N(T; A, B) := \#\bigl\{p \le T \text{ odd prime} : (p^2 + 1)_{(5)} = A,\; (p^2 + p + 1)_{(7)} = B\bigr\} \ll \frac{2^{\omega(A)+\omega(B)} \prod_{\ell \mid AB}(1 + 3/\ell)}{AB} \cdot \frac{T}{(\log T)^2}.$$

*Proof.* Since every prime $\ell \mid A$ is $\equiv 5 \pmod{12}$ (odd) and every prime $\ell \mid B$ is $\equiv 7 \pmod{12}$ (odd, $\neq 3$), we have $\gcd(A, B) = 1$. By Hensel's lemma (the derivatives $2x$ and $2x + 1$ do not vanish modulo $\ell$ at roots of $x^2 + 1 \equiv 0$ and $x^2 + x + 1 \equiv 0$ respectively), the simultaneous congruences $n^2 + 1 \equiv 0 \pmod A$ and $n^2 + n + 1 \equiv 0 \pmod B$ have exactly $2^{\omega(A)+\omega(B)}$ residue classes $r \pmod{AB}$.

For each such class $r \bmod{AB}$, sift the progression $\{n \le T : n \equiv r \pmod{AB}\}$ by all primes $\ell \le D := (T / AB)^{1/3}$ with $\ell \nmid 6AB$, removing:
- $1$ class ($n \equiv 0$) for $\ell \equiv 1, 11 \pmod{12}$;
- $3$ classes ($n \equiv 0$ and $n^2 + 1 \equiv 0$) for $\ell \equiv 5 \pmod{12}$;
- $3$ classes ($n \equiv 0$ and $n^2 + n + 1 \equiv 0$) for $\ell \equiv 7 \pmod{12}$.

By Dirichlet's theorem in arithmetic progressions mod $12$, the average sifting density is $\frac{1}{4}(1 + 1 + 3 + 3) = 2$ (sieve dimension $\kappa = 2$). Since $AB \le T^{1/2}$, we have $T / AB \ge T^{1/2}$, so $\log D \ge \frac{1}{6} \log T$ and the remainder term $O(D^2 (\log D)^3) = O\bigl((T/AB)^{2/3}(\log T)^3\bigr)$ is negligible relative to the main term. Selberg's upper bound sieve (Halberstam–Richert, *Sieve Methods*, Theorem 5.1) therefore yields
$$N(T; A, B) \ll 2^{\omega(A)+\omega(B)} \cdot \frac{T}{AB} \cdot \frac{\prod_{\ell \mid AB}(1 + 3/\ell)}{(\log D)^2} \ll \frac{2^{\omega(A)+\omega(B)}\prod_{\ell \mid AB}(1 + 3/\ell)}{AB} \cdot \frac{T}{(\log T)^2}. \qquad \blacksquare$$

### Lemma 5 (Weighted Prime Sum Bound)
Fix $\sigma \in (0, 1/4)$. For all sufficiently large $z$ and all $0 < \theta \le \sigma / 4$,
$$S(z; \theta, \sigma) := \sum_{3 \le p \le z} \frac{p^{\theta}}{p \cdot \bigl((p^2 + 1)_{(5)}(p^2 + p + 1)_{(7)}\bigr)^{\sigma}} \ll_\sigma 1 + z^{\theta/2} + \frac{z^{\theta}}{\theta (\log z)^2}.$$

*Proof.* Split the primes $3 \le p \le z$ into two parts:
1. **Large mod-12 part ($A_p B_p > p^{1/2}$):** Here $(A_p B_p)^{-\sigma} < p^{-\sigma/2}$, so since $\theta \le \sigma/4$,
   $$\sum_{\substack{3 \le p \le z \\ A_p B_p > p^{1/2}}} \frac{p^{\theta}}{p (A_p B_p)^{\sigma}} \le \sum_{p \ge 3} p^{-1 - \sigma/4} = O_\sigma(1).$$
2. **Small mod-12 part ($A_p B_p \le p^{1/2}$):** Group into dyadic intervals $T < p \le 2T$ ($T = 2^j \le z$). Applying Lemma 4 on each interval gives
   $$\sum_{\substack{T < p \le 2T \\ A_p B_p \le (2T)^{1/2}}} \frac{p^{\theta}}{p (A_p B_p)^{\sigma}} \ll \frac{T^{\theta}}{T} \sum_{A B \le (2T)^{1/2}} \frac{N(2T; A, B)}{(AB)^{\sigma}} \ll \frac{T^{\theta}}{(\log T)^2} \sum_{A, B} \frac{2^{\omega(A)+\omega(B)}\prod_{\ell \mid AB}(1 + 3/\ell)}{(AB)^{1 + \sigma}} \ll_\sigma \frac{T^{\theta}}{(\log T)^2},$$
   because the Euler product over $\ell \equiv 5, 7 \pmod{12}$ converges absolutely for every $\sigma > 0$.
   Finally, sum $(2^j)^{\theta} / j^2$ over $1 \le j \le \log_2 z$: splitting at $j_0 = \lfloor \frac{1}{2}\log_2 z \rfloor$ gives
   $$\sum_{j \le j_0} \frac{2^{j\theta}}{j^2} \le z^{\theta/2} \sum_{j \ge 1} \frac{1}{j^2} \ll z^{\theta/2}, \qquad \sum_{j_0 < j \le \log_2 z} \frac{2^{j\theta}}{j^2} \ll \frac{1}{(\log z)^2} \cdot \frac{z^{\theta}}{2^{\theta} - 1} \ll \frac{z^{\theta}}{\theta (\log z)^2}. \qquad \blacksquare$$

---

### Theorem 2 (Unconditional Mod-12 Sparsity Bound)

**Theorem 2.** As $x \to \infty$,
$$E(x) \le x^{1/2} \exp\left(-\left(\frac{1}{\sqrt{2}} - o(1)\right)\sqrt{\log x \log\log x}\right).$$

*Proof.* Set $z := \exp\bigl(\frac{1}{\sqrt{2}} \sqrt{\log x \log\log x}\bigr)$ and $y := z^2$. Decompose every powerful $n \le x$ with $R(n) = c \in \mathbb{Z}_{\ge 2}$ as $n = u^2 m$ ($u$ odd squarefree, $m \in \mathcal{M}$, $\gcd(u, m) = 1$) and split into three classes:

- **Class I ($\exists\, q^e \parallel n$ with $q^e > z^2$):** Exactly as in Theorem 1,
  $$\#\text{Class I} \ll \frac{x^{1/2}}{z} \log x \log\log x = x^{1/2} \exp\left(-\left(\frac{1}{\sqrt{2}} - o(1)\right)\sqrt{\log x \log\log x}\right).$$

- **Class II ($m > z^6$):** Then $u \le (x / m)^{1/2} < x^{1/2} / z^3$. By Lemma 2(2),
  $$\#\text{Class II} \le \sum_{u \le x^{1/2}/z^3} \#\bigl\{m \in \mathcal{M} : m \le x/u^2\bigr\} \ll x^{1/3} \sum_{u \le x^{1/2}/z^3} u^{-2/3} \ll x^{1/3} \left(\frac{x^{1/2}}{z^3}\right)^{1/3} = \frac{x^{1/2}}{z}.$$

- **Class III (all $q^e \parallel n$ satisfy $q^e \le z^2$, so $P^+(u) \le z$, and $m \le z^6$):**
  Fix $\sigma := 1/24$ and any $\varepsilon \in (0, 1/2)$, and set
  $$\theta := \frac{(1 - \varepsilon)\log\log x}{\log z}.$$
  For $x$ sufficiently large, $\theta < \sigma / 4$. For each fixed $m \in \mathcal{M}$ with $m \le z^6$, set $X_m := \sqrt{x / m} \ge x^{1/2} / z^3$. By Lemma 3, every valid $u \le X_m$ satisfies $P^+(u) \le z$ and $D_5(u) D_7(u) \le C_0\, m^2 (\log\log x)^2$ (taking $c \ll \log\log x$ by Lemma 2(1)). Applying Rankin's trick with exponents $1 - \theta$ on $u$ and $\sigma$ on $D_5(u) D_7(u)$:
  $$\#\{u \le X_m \text{ valid}\} \le X_m^{1 - \theta} \bigl(C_0 m^2 (\log\log x)^2\bigr)^{\sigma} \prod_{3 \le p \le z} \left(1 + \frac{1}{p^{1 - \theta} \bigl((p^2+1)_{(5)}(p^2+p+1)_{(7)}\bigr)^{\sigma}}\right).$$
  Using $1 + t \le e^t$ and Lemma 5, the Euler product is at most $\exp\bigl(O(1 + z^{\theta/2} + \frac{z^{\theta}}{\theta (\log z)^2})\bigr)$. Since $\theta \log z = (1 - \varepsilon)\log\log x$, we have
  $$z^{\theta/2} = (\log x)^{(1-\varepsilon)/2} = o\bigl(\sqrt{\log x \log\log x}\bigr), \qquad \frac{z^{\theta}}{\theta (\log z)^2} \ll \frac{(\log x)^{1/2 - \varepsilon}}{(\log\log x)^{3/2}} = o\bigl(\sqrt{\log x \log\log x}\bigr).$$
  Summing the prefactor over all $m \in \mathcal{M}$ with $m \le z^6$:
  $$\sum_{\substack{m \in \mathcal{M} \\ m \le z^6}} X_m^{1 - \theta} m^{2\sigma} = x^{\frac{1-\theta}{2}} \sum_{\substack{m \in \mathcal{M} \\ m \le z^6}} m^{-\frac{1}{2} + \frac{\theta}{2} + \frac{1}{12}}.$$
  By Lemma 2(2) and partial summation, since $-\frac{1}{2} + \frac{\theta}{2} + \frac{1}{12} + \frac{1}{3} - 1 = -\frac{13}{12} + \frac{\theta}{2} < -1$ for large $x$, the sum over $m$ converges to $O(1)$!

  Hence
  $$\#\text{Class III} \ll x^{\frac{1-\theta}{2}} (\log\log x)^{1/12} \exp\bigl(o(\sqrt{\log x \log\log x})\bigr) = x^{1/2} \exp\left(-\left(\frac{1 - \varepsilon}{\sqrt{2}} - o(1)\right)\sqrt{\log x \log\log x}\right).$$

Since $\varepsilon > 0$ is arbitrary, combining Classes I, II, and III yields Theorem 2. $\blacksquare$

---

## 4. Why a Power Saving $O(x^{1/2 - \delta})$ Is Structurally Harder

It is instructive to pinpoint why neither Theorem 1 nor Theorem 2 reaches a power saving $O(x^{1/2 - \delta})$:

1. **Mod-12 obstruction family:** For any fixed integer $k \ge 1$ and $z = x^{1/(2k)}$, the dimension-2 sieve leaves $\asymp z / (\log z)^2$ primes $p \in [z/2, z]$ with $(p^2 + 1)_{(5)} = (p^2 + p + 1)_{(7)} = 1$. Products $u = p_1 \cdots p_k \le x^{1/2}$ of $k$ such primes already number $\asymp x^{1/2} / (\log x)^{2k}$—a polylogarithmic saving, not a power saving.
2. **Comparison with odd perfect and unitary perfect numbers:** For $\sigma(n) = 2n$ (Hornfeck–Wirsing 1957, Wirsing 1959) and $\sigma^*(n) = 2n$ (Subbarao–Warren), the number $n$ itself divides $\sigma(n)$ or $\sigma^*(n)$, which enforces a downward-closed prime-factor graph on $n$ and enables Pratt-tree / Wirsing-type bounds $O(x^{\varepsilon})$. In $\sigma(n) = 2\sigma^*(n)$, **$n$ divides neither side**: every prime $p \mid n$ is coprime to both $\sigma(p^e)$ and $1 + p^e$, so primes of $n$ only couple indirectly through the $\ell \equiv 1 \pmod{12}$ factors of $p^2 + 1$ and $q^2 + q + 1$.
3. **What a power saving needs:** Ruling out the $\asymp x^{1/2} / (\log x)^{2k}$ family above requires tracking the full bipartite **absorption graph** on $\ell \equiv 1 \pmod{12}$ primes between $p_i^2 + 1$ and $p_j^2 + p_j + 1$ simultaneously across all $k$ components—a genuinely global multi-prime cancellation problem.
