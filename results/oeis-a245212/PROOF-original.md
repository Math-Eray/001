# OEIS A245212: proof status

## Statement

Let $\tau(n)$ be the number of divisors of $n$ and $\sigma(n)$ their sum. Define

$$a(n) = n\,\tau(n) - \sum_{d \mid n,\ d < n} d\,\tau(d).$$

Conjecture (`OeisA245212.conjecture`): for $n \ge 1$, $a(n) = \sigma(n)$ if and only if $n$ is a power of $2$.

## Result

The conjecture is **not fully proved**.

- The direction "$n = 2^k \Rightarrow a(n) = \sigma(n)$" is proved in Lean. It has no `sorry`.
- The direction "$a(n) = \sigma(n) \Rightarrow n = 2^k$" is still open. The theorem still uses one `sorry` for it.
- The reduction identity below is formalized, and the prime-power case is fully settled in Lean.
- A brute-force search found no counterexample for $n \le 2 \cdot 10^7$.

## Why the suggested roadmap fails

The roadmap says that $a = 2f - F$ is multiplicative, where $f(n) = n\tau(n)$ and $F = f * 1$. This is false.
$f$ and $F$ are multiplicative, but a difference of multiplicative functions usually is not:

$$a(6) = 6 \cdot 4 - (1 + 2\cdot 2 + 3\cdot 2) = 13, \qquad a(2)\,a(3) = 3 \cdot 5 = 15.$$

Lean checks this as `a_six_ne_mul : a 6 ≠ a 2 * a 3` (by `decide`).

Step 4 also fails. The difference $a(n) - \sigma(n)$ can be negative, for example $a(12) = 25 < 28 = \sigma(12)$.
So the inequality $a(n) \ge \sigma(n)$ does not hold for all $n$.

The prime-power formula in Step 3 is correct:

$$a(p^e) - \sigma(p^e) = (p - 2) \sum_{k=0}^{e-1} (k+1)\,p^k.$$

But without multiplicativity it only settles the case where $n$ is a prime power. That case is now formalized (see below).

## A correct reduction

Write $\mathrm{id}(n) = n$ and $\mathbf 1(n) = 1$. Then $f = \mathrm{id} * \mathrm{id}$ and $\sigma = \mathrm{id} * \mathbf 1$. Let $g(1) = 1$ and $g(d) = -1$ for $d > 1$, so that $a = f * g$. Since $(\mathrm{id} * g)(n) = 2n - \sigma(n)$:

$$a(n) - \sigma(n) = \sum_{d \mid n} \frac{n}{d}\, h(d), \qquad h(d) = 2d - 1 - \sigma(d).$$

This identity is formalized as `a_sub_sigma_eq_sum`. It was also checked numerically for all $n \le 2 \cdot 10^5$.

We have $h(d) = 0$ exactly when $\sigma(d) = 2d - 1$. Such $d$ are the *almost perfect numbers*. It is a famous open problem whether powers of $2$ are the only ones.
Here $h(2^j) = 0$, $h(d) > 0$ for deficient $d$ other than powers of $2$, and $h(d) < 0$ for abundant $d$. So the sum can cancel.

Write $n = 2^k m$ with $m$ odd and $m > 1$. Let

$$P = \sum_{d \mid m,\ d < m} d\,\tau(d) > 0, \qquad Q = \sum_{d \mid m} (m - d) > 0.$$

The reduction gives

$$a(n) = \sigma(n) \iff P\,(1 + k\,2^{k+1}) = Q\,(2^{k+1} - 1) \iff \frac{Q}{P} = k + \frac{k+1}{2^{k+1} - 1}.$$

So the open direction says that, for odd $m > 1$, $Q/P$ never takes one of these values. The value is $1$ when $k = 0$, and it lies strictly between $k$ and $k+1$ when $k \ge 1$.
This is easy when $m$ is prime, because then $Q/P = m - 1$ is an integer $\ge 2$. I found no argument for general odd $m$, in particular when $m$ has abundant divisors.

## What is formalized

All of the following are in `FormalConjectures/OEIS/245212.lean`. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.

| Lemma | Content |
|---|---|
| `a_six_ne_mul` | $a(6) \ne a(2)\,a(3)$, so $a$ is not multiplicative |
| `a_eq` | $a(n) = 2n\tau(n) - \sum_{d \mid n} d\,\tau(d)$ for $n \ne 0$ |
| `a_two_pow` | $a(2^k) = \sigma(2^k)$, by induction on $k$ |
| `a_eq_sigma_of_eq_two_pow` | the reverse direction of the conjecture |
| `sum_div_mul_sigma_one` | $\sum_{d \mid n} (n/d)\,\sigma(d) = \sum_{d \mid n} d\,\tau(d)$ |
| `a_sub_sigma_eq_sum` | the reduction identity $a(n) - \sigma(n) = \sum_{d \mid n} (n/d)(2d - 1 - \sigma(d))$ for $n > 0$ |
| `a_sub_sigma_prime_pow` | $a(p^e) - \sigma(p^e) = (p - 2) \sum_{k<e} (k+1)p^k$ for prime $p$ |
| `eq_of_a_prime_pow_eq_sigma` | if $a(p^e) = \sigma(p^e)$, then $e = 0$ or $p = 2$ |

`a_two_pow` uses the identity $\sum_{i<k} (i+1)2^i = (k-1)2^k + 1$. The proof does induction on $k$ and closes each step with `linear_combination`.

## Update: reduction identity and prime-power case

The reduction identity $a(n) - \sigma(n) = \sum_{d \mid n} (n/d)(2d - 1 - \sigma(d))$ is now formalized as `a_sub_sigma_eq_sum`. It is no longer only a numerical observation.
The proof first shows $\sum_{d \mid n} (n/d)\,\sigma(d) = \sum_{d \mid n} d\,\tau(d)$ (`sum_div_mul_sigma_one`). It does this with Mathlib's Dirichlet convolution: both sides equal $(\mathrm{id} * \mathrm{id} * \zeta)(n)$. The rest follows from `a_eq`.
The prime-power case is also fully settled. `a_sub_sigma_prime_pow` proves $a(p^e) - \sigma(p^e) = (p - 2) \sum_{k<e} (k+1)p^k$ by induction on $e$. `eq_of_a_prime_pow_eq_sigma` concludes that $a(p^e) = \sigma(p^e)$ forces $e = 0$ or $p = 2$. When $p$ is odd and $e \ge 1$, both factors are positive.
Each new lemma depends only on `propext`, `Classical.choice` and `Quot.sound`. The single `sorry` in the forward direction of `conjecture` is unchanged.
