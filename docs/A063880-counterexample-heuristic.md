# Odd Counterexample Heuristic & Computational Hardness Analysis for A063880

**Status:** 🟨 Heuristic & computational analysis (NOT a proof that A063880 is false; no explicit counterexample has been constructed).

## 1. Motivation: Zero-Drift Family of Odd Prime Powers

For odd primes $p, q$, consider the two lowest-exponent odd components:

$$r(p, 2) = \frac{p^2 + p + 1}{p^2 + 1}, \qquad r(q, 3) = \frac{q^2 + 1}{q^2 - q + 1}.$$

Notice their exact $2$-adic and odd-prime structure:
- $v_2(r(p, 2)) = -1$ and $v_2(r(q, 3)) = +1$.
- For every odd prime $\ell \equiv 1 \pmod 4$, $\ell \mid (x^2 + 1)$ has $2$ roots mod $\ell$; it appears in the **denominator** of $r(p, 2)$ and the **numerator** of $r(q, 3)$ with identical density.
- For $\ell = 3$ (1 root) and every prime $\ell \equiv 1 \pmod 6$ (2 roots), $\ell \mid (x^2 + x + 1)$ and $\ell \mid (x^2 - x + 1)$ appear in the **numerator** of $r(p, 2)$ and the **denominator** of $r(q, 3)$ with identical density.

Consequently, when we restrict to $B$-smooth hits $(p, 2)$ and $(q, 3)$ (all odd prime factors of $p^2+1$ and $p^2 \pm p + 1$ at most $B$), the prime-exponent incidence matrix $A \in \mathbb{Z}^{(M+1) \times N}$ for the exact target $\sigma(n)/\sigma^*(n) = 2$ (i.e., $Ax = e_2$, $x \in \{0, 1\}^N$) has **strictly zero expected drift** on every odd prime row!

## 2. Linear-Algebraic & LP Feasibility (No Local or Convex Obstruction)

Computational checks on the odd $\{2, 3\}$-exponent smooth pool confirm there is **no** continuous or modular obstruction:

1. **LP relaxation ($B = 10{,}000$, $M = 497$ primes, $N = 826$ hits):** Strictly interior feasible, with $\|Ax^* - b\|_2 = 3.43 \times 10^{-14}$, $\max_j x_j^* \approx 0.61$, and $\prod r_j^{x_j^*} = 2.0000000000$.
2. **Modular rank ($B = 25{,}000$, $M = 1{,}730$ odd primes, $N = 4{,}627$ hits):**
   - Over $\mathbb{F}_2$: rank $1{,}730 / 1{,}731$, target $e_2$ lies in the column space (**feasible**).
   - Over $\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7$: full rank $1{,}731 / 1{,}731$ (**feasible**).
3. **Exhaustive small-$B$ infeasibility (CP-SAT, exact):**
   - $B \le 2{,}200$, $X \le 10^7$: **0** pairwise-coprime odd spoofs (`INFEASIBLE` in 6.1s).
   - $B \le 800$: **0** arbitrary odd spoofs (`INFEASIBLE` in 0.12s).

## 3. High-Speed 4-Billion C Sieve & Gaussian Phase Transition

We implemented an 8-thread C log-sieve with exact deterministic 64-bit Miller–Rabin primality testing and exact trial division ([`scripts/a063880_sieve_fast.c`](../scripts/a063880_sieve_fast.c)):

- $X = 4 \times 10^9, B = 50{,}000$: **20,512** exact smooth prime hits in **2.55 s** (Apple M1 Pro, 8 threads).
- $X = 4 \times 10^9, B = 100{,}000$: **52,335** exact smooth prime hits in **2.84 s**.
- $X = 4 \times 10^9, B = 200{,}000$: **122,720** exact smooth prime hits in **3.18 s**.
- $X = 4 \times 10^9, B = 500{,}000$: **329,373** exact smooth prime hits in **3.38 s**.

Under a standard Gaussian local-CLT lattice-volume heuristic (comparing subset entropy $N$ bits against constraint entropy $H = \sum_i \frac{1}{2}\log_2(2\pi e \sigma_i^2)$ bits after $2$-core pruning on the $X = 4 \times 10^9$ pool), we observe a sharp phase transition between $B = 15{,}000$ and $B = 20{,}000$:

| $B$ ($X = 4\times 10^9$) | $2$-core Primes $M$ | $2$-core Hits $N$ | Ratio $N/M$ | Constraint Entropy $H$ (bits) | Surplus $N - H$ (bits) | Heuristic $\log_{10} E$ |
|---:|---:|---:|---:|---:|---:|---:|
| $5{,}000$ | $0$ | $0$ | — | — | — | empty $2$-core |
| $7{,}500$ | $515$ | $917$ | $1.78$ | $1{,}277.4$ | $-360.4$ | $-108.5$ |
| $10{,}000$ | $767$ | $1{,}661$ | $2.17$ | $2{,}001.8$ | $-340.8$ | $-102.6$ |
| $15{,}000$ | $1{,}175$ | $3{,}172$ | $2.70$ | $3{,}239.2$ | $-67.2$ | $-20.2$ |
| $20{,}000$ | $1{,}582$ | $5{,}113$ | $3.23$ | $4{,}555.4$ | $+557.6$ | $+167.8$ |
| $25{,}000$ | $1{,}980$ | $7{,}257$ | $3.67$ | $5{,}848.3$ | $+1{,}408.7$ | $+424.1$ |
| $35{,}000$ | $2{,}728$ | $11{,}969$ | $4.39$ | $8{,}357.8$ | $+3{,}611.2$ | $+1{,}087.1$ |
| $50{,}000$ | $3{,}796$ | $20{,}329$ | $5.36$ | $12{,}119.1$ | $+8{,}209.9$ | $+2{,}471.4$ |

## 4. Strictly-Disjoint Markowitz Reduction & Cryptographic Hardness Barrier

We also implemented a multi-threaded C strictly-disjoint Markowitz reducer ([`scripts/a063880_markowitz_fast.c`](../scripts/a063880_markowitz_fast.c)) that eliminates primes while preserving 100% pairwise base-prime disjointness across all merged blocks (reducing 319,838 hits at $B = 500{,}000$ in **2.2 s**):

| Stop threshold `stop_p` | Remaining Primes $M$ | Surviving Disjoint Blocks $N$ | Ratio $N/M$ | Entropy $H$ (bits) | Surplus $N - H$ (bits) |
|---:|---:|---:|---:|---:|---:|
| $1{,}200$ | $1{,}200$ | $5{,}264$ | $4.39$ | $4{,}330.5$ | $+933.5$ |
| $800$ | $800$ | $2{,}540$ | $3.17$ | $2{,}683.5$ | $-143.5$ |
| $500$ | $500$ | $1{,}089$ | $2.18$ | $1{,}543.0$ | $-454.0$ |
| $300$ | $300$ | $437$ | $1.46$ | $793.3$ | $-356.3$ |
| $200$ | $200$ | $210$ | $1.05$ | $463.5$ | $-253.5$ |
| $150$ | $150$ | $97$ | $0.65$ | $265.4$ | $-168.4$ |

**Exact explanation of the Markowitz bottleneck:** Eliminating a prime with $(\text{deg}_+, \text{deg}_-)$ via 1-to-1 disjoint pairing consumes $\max(\text{deg}_+, \text{deg}_-)$ bits of subset entropy while removing only $\approx \frac{1}{2}\log_2(2\pi e \cdot (\text{deg}_+ + \text{deg}_-)/4)$ bits of constraint entropy. Thus pairwise elimination *increases* $N - H$ when $\max(\text{deg}_+, \text{deg}_-) \le 2$, breaks even around $2$, and *bleeds* surplus for all denser primes ($\ge 3$).

**Implications for OEIS A063880:**
1. **Why small searches see no counterexample:** Below $B \approx 16{,}000$, even searching up to $p \le 4 \times 10^9$ leaves $E \ll 1$. Above the phase transition ($B \approx 20{,}000$), a typical solution combines $\sim 2{,}500$ odd primes $p_i \sim 10^7\text{--}10^9$ with exponents $2$ or $3$, producing a predicted smallest odd counterexample around **$n \sim 10^{30{,}000\text{--}50{,}000}$**.
2. **Why direct construction is cryptographically hard:** Even after lossless Markowitz reduction, the smallest positive-surplus system has $M \approx 860$ active primes and **$H \approx 2{,}900$ bits** of exact integer constraints (with density $N / H \approx 1.2\text{--}1.7$), placing explicit construction well beyond generic MILP/CP-SAT, Wagner $k$-tree, or LLL attacks on commodity hardware.
3. **Open status:** This analysis does **not** prove A063880 is false (a hidden global arithmetic constraint could still obstruct all $0/1$ solutions), but it provides strong quantitative caution against assuming an easy unconditional proof of the odd branch without a genuinely new global mechanism.
