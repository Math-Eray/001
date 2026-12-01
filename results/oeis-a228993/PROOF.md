# OEIS A228993: Universality on $(3,4)$ — Proof Skeleton

**Status (2026-11-30, Round 3)**: **Open.** Rigorously proved are Lemmas A, B, C, and the conditional Theorem T*:
if Lemmas D and E hold, then the conjecture holds.
E is a technical question expected to hold but not yet proved; **D is the genuine obstruction** (see §5).

Status lines (read by `run.sh`):

```
STATUS Lemma0: PROVED
STATUS LemmaA: PROVED
STATUS LemmaB: PROVED
STATUS LemmaC: PROVED (by hand, uses C0; confirmed by verify_rigorous.py)
STATUS TheoremA1: PROVED (computer-assisted, chain_rigorous.py) — for orbits whose first n-1 iterates are irrational: f^n(x) ∈ C_{d_n}, d_8 = 245, diam ≤ 3.4e-267
STATUS LemmaD: OPEN — genuine obstacle (infinite Diophantine condition on the limit)
STATUS LemmaE: OPEN — partial: E-loc PROVED, f(X) has measure 0 PROVED, no rational with q≤200 in f(X) PROVED (computer-assisted)
STATUS TheoremT*: PROVED (conditional on D, E)
STATUS TheoremR: PROVED (conditional on the explicit conditions D_0 + D_R/D″ of §6.7; E NOT needed for orbits that stay irrational — Round 9)
STATUS LemmaD″: OPEN — weaker than D (9^-2s instead of 9^-s), still an infinite Diophantine condition
STATUS PropositionC1: PROVED (if L=f(L)∈X exists: a_{s+1}(L) is determined by the explicit number f(r_s^σ) up to relative error 9^-s/3)
STATUS PropositionG: PROVED (a ghost one-sided fixed point ρ cannot coexist with an irrational fixed point L ∈ I(b_σ(ρ)))
STATUS PropInjective: PROVED (f is strictly injective on X=(3,4)\Q => Theorem R' holds for all but countably many x in (3,4), full measure 1, without E)
STATUS LemmaG3: PROVED (universal sign bias: f(x) < f(ρ^σ) strictly for every ρ ∈ (3,4)∩Q, every side σ, and every x ∈ I(b_σ)∩X)
STATUS TheoremG4: PROVED (every left ghost f(ρ^-)=ρ must lie in C_{245}, hence q >= q_{245} > 8.2e132)
STATUS LemmaD_0 (no ghosts): OPEN — left ghosts excluded for q < 8.2e132 (Theorem G4); right ghosts open (0 ghosts among 56.7M candidates for t<=10000)
STATUS Conjecture: OPEN
```

---

## 0. Notation

- $X = (3,4)\setminus\mathbb Q$. For $x \in X$: partial quotients $a_i = a_i(x)$, convergents $c_i = p_i/q_i$.
- Generalized continued fraction $G(t_0, t_1, \dots) = t_0 + \cfrac{1}{t_1 + \cfrac{1}{t_2 + \cdots}}$; $f(x) = G(c_0, c_1, c_2, \dots)$.
- Cylinder $I(a_0, \dots, a_k)$: closure of the set of reals with first $k+1$ partial quotients $a_0, \dots, a_k$, of length
  $|I_k| = \dfrac{1}{q_k(q_k + q_{k-1})} \le q_k^{-2}$.
- Tails $T_i(x) = G(c_i, c_{i+1}, \dots)$, satisfying $T_i = c_i + 1/T_{i+1}$ and $f(x) = T_0$.

## Lemma 0 (Well-Definedness) — **PROVED**

For $x \in X$, all $c_i \in [3,4]$, so $T_i$ converges and $T_i \in [3,\, 4 + \tfrac13]$.

*Proof.* $c_0 = 3$; for $i \ge 1$, $c_i = [3; a_1, \dots, a_i] \in [3,4]$. The partial denominators are $\ge 3 > 0$, partial numerators are $1$,
and $\sum c_i = \infty$, so the generalized continued fraction converges by the Seidel–Stern theorem. Since $T_{i+1} \ge 3$,
$T_i = c_i + 1/T_{i+1} \in [3, 4 + 1/3]$. ∎

## Lemma A (Cylinder Contraction) — **PROVED**, `verify.py` §4

If $x, y \in X$ share $a_0, \dots, a_k$, then
$$|f(x) - f(y)| \;\le\; \tfrac98\,9^{-(k+1)}\,|I_k| \;=:\; \varepsilon_k.$$

*Proof.* The convergents $c_0, \dots, c_k$ depend only on $a_0, \dots, a_k$, so $\Delta c_i := c_i(x) - c_i(y) = 0$ ($i \le k$).
For $j \ge k$, both $c_j(x)$ and $c_j(y)$ are rationals starting with $a_0, \dots, a_k$ and hence lie in the closed cylinder $I_k$, so $|\Delta c_j| \le |I_k|$.
From $T_i = c_i + 1/T_{i+1}$,
$$\Delta T_i = \Delta c_i - \frac{\Delta T_{i+1}}{T_{i+1}(x)\,T_{i+1}(y)},\qquad \Big|\frac{1}{T_{i+1}(x)T_{i+1}(y)}\Big| \le \frac{1}{9}.$$
Propagating up $k+1$ levels from $k+1$ gives $|\Delta T_0| \le 9^{-(k+1)}|\Delta T_{k+1}|$.
Expanding downward (truncation error also decays as $9^{-n}$):
$|\Delta T_{k+1}| \le \sum_{j \ge 0} 9^{-j}|\Delta c_{k+1+j}| \le \tfrac98 |I_k|$. ∎

*Remark.* Numerically the worst ratio is ~0.545. Inside $C_2 = I(3,3,1)$ we have $c_i \ge 3.25$ ($i \ge 1$), so the factor $9$ can be improved to ~10.5.

**Corollary A1.** $f$ is continuous at every irrational point $z \in (3,4)$ (as a function on $(3,4)$).

For irrational $x$, apply Lemma A directly. For rational $y = [a_0; \dots, a_m]$ ($m > k$), the same derivation picks up an extra term
$1/T_{m+1}(x) \le 1/3$ at level $m$, giving
$$|f(x) - f(y)| \le \varepsilon_k + \tfrac13\,9^{-m}. \tag{A$'$}$$
As $y \to z$, $m \to \infty$, so this also tends to 0. ∎

## Lemma B (One-Sided Limits at Rationals) — **PROVED**, `verify.py` §3

Let $r \in (3,4)\cap\mathbb Q$, and let $[b_0; \dots, b_m]$ be the continued-fraction representation approaching $r$ from side $\sigma$, with convergents $c_0, \dots, c_m = r$. Then
$$f(r^\sigma) = \lim_{x\to r^\sigma,\, x\in X} f(x) = G\big(c_0, \dots, c_{m-1},\, T_r\big),\qquad T_r = \frac{r + \sqrt{r^2 + 4}}{2}.$$

*Proof.* As $x \to r^\sigma$, $x$ starts with $[b_0; \dots, b_m]$ and $a_{m+1}(x) \to \infty$;
all convergents with $j > m$ lie in a cylinder of length $\le 1/(a_{m+1}q_m^2) \to 0$ and hence tend to $r$.
By the tail contraction from the proof of Lemma A, $T_{m+1}(x) \to G(r, r, \dots) = T_r$, whence $T_m \to r + 1/T_r = T_r$. ∎

**Correction (Round 5).** Earlier I claimed $f(r^\pm)$ is always a quadratic irrational; that is false. When $r^2 + 4$ is a rational square, $T_r$ is rational
and hence $f(r^\pm)$ is rational as well. Such $r = p/q$ correspond to Pythagorean triples $(p, 2q, m)$. For example:
- $r = 15/4$: $T_r = 4$, $f(r^\pm) = 55/17,\ 647/200$;
- $r = 91/30$: $T_r = 10/3$, one-sided limit $33/10$.

In general, $f(r)$ itself (the finite generalized CF) equals neither one-sided limit. For instance $f(7/2) = 23/7 \approx 3.2857$,
whereas $f(7/2^-) = 3.26556$ and $f(7/2^+) = 3.23444$.
In $(1,2)$, $f(3/2^-) = 3/2$ and $f(3/2^+) = 7/5$: $3/2$ is trapped between its two one-sided images and iteration stalls there —
this is the mechanism behind $L(\varphi) = 3/2$ (`NOTES.md` §3).

## Lemma C (Finite Entry) — **PROVED** (by hand; independently verified via interval arithmetic in `verify_rigorous.py`)

$$f^2(X) \subset \Big[\tfrac{465}{142},\, \tfrac{2643}{805}\Big] = [3.274647\ldots,\; 3.283229\ldots] \subset C_2^\circ,\qquad C_2 = I(3,3,1) = [13/4,\, 23/7] = [3.25,\, 3.28571\ldots].$$

*Proof.* Using the same notation plus two facts:
for a rational $y = [a_0; \dots, a_m]$, $T_m = c_m$; for any point, $T_i \ge c_i$.

**Step 1: $f(X) \subset [3 + 3/13,\; 3 + 13/42] = [3.2308, 3.3095]$.**
$f(x) = 3 + 1/T_1$, $T_1 = c_1 + 1/T_2$ with $c_1 \in (3, 4]$ and $T_2 \in [3, 13/3]$ (Lemma 0).
Hence $T_1 \in (3 + 3/13,\; 4 + 1/3]$ and $f(x) \in [3 + 3/13,\; 3 + 13/42)$.
Since $3 + 1/5 < 3 + 3/13$ and $3 + 13/42 < 10/3$, we have $f(X) \subset I(3,3) \cup I(3,4)$ and $10/3 \notin f(X)$.

**Step 2: For $y \in (I(3,3) \cup I(3,4)) \setminus \{13/4, 10/3\}$ (both rational and irrational), $f(y) \in [465/142,\, 2643/805]$.**
Such $y$ has depth $\ge 2$, so $T_2(y)$ is defined and $T_2 \in [\ell,\; h + 1/\ell]$, where $[\ell, h]$ is the cylinder.
($T_2 \ge c_2 \ge \ell$; if depth $> 2$, $T_2 = c_2 + 1/T_3 \le h + 1/\ell$; if depth $= 2$, $T_2 = c_2 \le h$.)

- Prefix $[3;3]$: $[\ell, h] = [13/4, 10/3]$, $T_2 \in [13/4,\, 142/39]$,
  $T_1 = 10/3 + 1/T_2 \in [10/3 + 39/142,\; 10/3 + 4/13] = [3.60798, 3.64103]$,
  so $f(y) = 3 + 1/T_1 \in [465/142,\, 3.27716] = [3.274647,\, 3.27716]$.
- Prefix $[3;4]$: $[\ell, h] = [16/5, 13/4]$, $T_2 \in [16/5,\, 57/16]$,
  $T_1 = 13/4 + 1/T_2 \in [13/4 + 16/57,\; 13/4 + 5/16] = [3.53070, 3.56250]$,
  so $f(y) = 3 + 1/T_1 \in [3.28070,\, 2643/805] = [3.28070,\, 3.28323]$.

**Step 3.** By Step 1, $f(X)$ could only fall outside Step 2 at the two special points $13/4$ and $10/3$.
$10/3 \notin f(X)$ is already established in Step 1; $13/4 \notin f(X)$ follows from Proposition C0 (or directly: $T_1$ lies in
$[4 + 3/13,\, 13/3]$ for $a_1 = 1$ or $\le 7/2 + 1/3$ for $a_1 \ge 2$, so $f(X)$ is disjoint from $(3.2364,\, 3.2609)$).
Step 2 then yields the claim. ∎

This proof **does not depend on Lemma E**: Step 2 holds equally for any rationals in $f(X)$.

`verify_rigorous.py` independently confirms this in 0.8 s using `mpmath.iv` interval arithmetic:
- outer enclosure of $f(X)$: 763 intervals, convex hull $[3.23439, 3.30279]$;
- enclosure of $f^2(X)$ lies inside $[3.274647, 3.283230]$;
- no special rational point in the enclosure of $f(X)$ needs separate exclusion.

(In Round 2 I said "$13/4$ has image points on both sides so interval arithmetic must exclude $13/4 \in f(X)$ first." In fact $f(X)$ has a gap $(3.2364, 3.2609)$ around $13/4$, so no separate exclusion is needed. Proposition C0 is kept as a step of the hand proof.)

### Proposition C0 — **PROVED**

$13/4 \notin f(X)$ and $23/7 \notin f(X)$.

*Proof.* For $x \in X$, $T_i \in [3, 13/3]$, so $T_i - c_i = 1/T_{i+1} \in [3/13, 1/3]$.
If $f(x) = 13/4$, then $T_1 = 4$; for $c_1 = 4$ ($a_1 = 1$) this requires $1/T_2 = 0$, contradiction; for $c_1 \le 7/2$, $1/T_2 \ge 1/2 > 1/3$, contradiction.
If $f(x) = 23/7$, then $T_1 = 7/2$:
- $a_1 = 1$: $c_1 > T_1$;
- $a_1 = 2$: $1/T_2 = 0$;
- $a_1 = 3$: $1/T_2 = 1/6 < 3/13$;
- $a_1 = 4$: $T_2 = 4$, while $c_2 \in [3.2, 3.25)$, so $1/T_3 > 0.75$;
- $a_1 = 5$: $c_1 = 16/5$, $T_2 = 10/3$, while $c_2 = [3; 5, a_2] \in [19/6, 16/5)$, so $1/T_3 = 10/3 - c_2 \in (2/15, 1/6] < 3/13$;
- $a_1 \ge 6$: $1/T_2 = 7/2 - c_1 \ge 7/2 - 19/6 = 1/3$, with equality only at $a_1 = 6, T_2 = 3$, impossible since $T_2 > c_2 \ge 3$.

Every case yields a contradiction. ∎

## Lemma D (Chain Condition) — **OPEN, Genuine Obstruction**

Define the chain $C_2 = I(3,3,1)$. If $C_k$ is defined and $\operatorname{hull} f(C_k \cap X)$
(of length $\le \varepsilon_k$ by Lemma A) contains no depth-$(k+1)$ sub-cylinder boundary point of $C_k$,
define $C_{k+1}$ to be the sub-cylinder containing $f(C_k \cap X)$.

**Lemma D**: This condition holds for all $k \ge 2$, so the chain continues indefinitely.

- Numerically: testing $\varepsilon_k < \rho_{k+1}(L^*)$ (where $\rho$ is the distance from $L^*$ to $\partial I_{k+1}(L^*)$)
  succeeds for all $1 \le k < 120$, with margin growing from $8\times$ at $k = 1$ to $10^{95}\times$ at $k = 100$. Only $k = 0$ fails, bypassed by Lemma C.
- A partial-quotient-only sufficient condition (for the eventual limit $z$):
  $$(a_{k+1}+1)^2(a_{k+2}+2)(a_{k+3}+1) < 4\cdot 9^k. \tag{D*}$$
  Derivation: $\rho_{k+1} \ge \big(2q_{k+1}^2(a_{k+2}+2)(a_{k+3}+1)\big)^{-1}$, $q_{k+1} \le (a_{k+1}+1)q_k$, $|I_k| \le q_k^{-2}$.
  Holds numerically for $2 \le k < 156$ (`verify.py` §6).

See §5 for why this stalls.

## Lemma E (Irrationality Preservation) — **OPEN**

$f(X) \subset X$, i.e., the image of every irrational is irrational.

This is needed because the extra term $\tfrac13 9^{-m}$ in (A$'$) does not shrink with the cylinder, decaying only as $9^{-k}$,
whereas the cylinder margin is $\approx q_k^{-2} \approx \gamma^{-2k}$ with $\gamma^2 \approx 7$, not far from $9$.
`verify.py` shows that starting at $k = 16, 35, 36, \dots$, the extra term exceeds the margin.
Thus if an irrational orbit ever lands on a rational, the chain argument no longer covers it.

Idea: $f(x)$ is an infinite generalized CF with distinct rational entries approximating $x$ at rate $q_k^{-2}$.
One might try a Tietze/Brouncker irrationality criterion (Tietze requires $b_n \ge a_n + 1$; here $a_n = 1, b_n = c_n \ge 3$ formally,
but Tietze requires integer entries), or clear denominators to an integer generalized CF with partial numerators $\sim q_i q_{i+1}$
and check Pringsheim's condition $|b_n| \ge |a_n| + 1$. *(Note: tested in Round 6 and found not to apply.)*

### Round 2 Progress on Lemma E

- **Numerics**: Exact orbits of rational starting points ($7/2, 22/7, 39/10, 301/100, 355/113$) also converge super-exponentially to $L$
  (`verify.py` §7). Rationals along the orbit have long continued fractions: at step 4, $7/2$ is within $6.9\times 10^{-19}$ of $L$, with 118 partial quotients and a 54-digit denominator.
  So the conjecture likely holds for **all** numbers in $(3,4)$; proving that would remove the need for E.
- **Why the worst-case bound of (A$'$) fails**: For a depth-$m$ rational, the extra term is $\approx \prod_{i \le m} T_i^{-2} \approx L^{-2m}$,
  while the cylinder margin is $\approx q_m^{-2} \approx \gamma_L^{-2m}$, ratio $(\gamma_L/L)^{2m}$.
  Numerically $\gamma_L = q_k^{1/k} \approx 3.29$ ($k = 290$), Lévy's constant is $3.2758$, and $L = 3.2765$: **right at criticality**.
  Hence worst-case hull bounds cannot handle rationals in principle; one would need the fact that actual orbit rationals have huge depth ($m \gg \log q / \log\gamma$).

### Round 5 Progress on Lemma E

E is equivalent to $f(X) \cap \mathbb Q = \varnothing$. Proved so far:

**E-meas (PROVED).** $f(X)$ has Lebesgue measure 0.

*Proof.* Cover $X$ by all depth-$k$ cylinders. By Lemma A, each cylinder's image lies in an interval of length $\le \varepsilon_k = \frac98 9^{-(k+1)}|I_k|$.
Thus the outer measure of $f(X)$ is $\le \frac98 9^{-(k+1)}\sum |I_k| = \frac98 9^{-(k+1)} \to 0$. ∎

A rough estimate also gives Hausdorff dimension $\le 0.75$ (constants not fully checked). Thus $f(X)$ is a thin Cantor-like set; E asks whether it contains any rationals.

**E-loc (PROVED).** Let $\rho = [b_0; \dots, b_m]$ be rational, and let $x \in X$ start with $b_0, \dots, b_m$ with $a_{m+1}(x) = N$. Then $f(x) \ne f(\rho^\sigma)$,
where $\sigma$ is the side on which $x$ lies.

*Proof.* Let $\Phi(t) = G(c_0, \dots, c_{m-1}, t)$, an injective Möbius map. Since $T_\rho = \rho + 1/T_\rho$,
$f(x) = \Phi(\rho + 1/T_{m+1}(x))$ and $f(\rho^\sigma) = \Phi(\rho + 1/T_\rho)$, so it suffices to show $T_{m+1}(x) \ne T_\rho$.
Set $\delta_i = T_i(x) - T_\rho$ ($i > m$); then $\delta_i = (c_i - \rho) - \delta_{i+1}/(T_{i+1}T_\rho)$ with $1/(T_{i+1}T_\rho) \le 1/9$.
All $c_j$ ($j > m$) lie in the cylinder $I(b, N)$ with endpoints $[b, N] = c_{m+1}$ and $[b, N+1]$, both on the same side of $\rho$,
with $[b, N+1]$ between $[b, N]$ and $\rho$, so $|c_j - \rho| \le |c_{m+1} - \rho|$.
Hence $|\delta_{m+2}| \le \frac98 |c_{m+1} - \rho|$, giving
$|\delta_{m+1}| \ge |c_{m+1} - \rho| - \frac19\cdot\frac98 |c_{m+1} - \rho| = \frac78 |c_{m+1} - \rho| > 0$. ∎

The role of E-loc: when $f(\rho^\sigma)$ is rational (Pythagorean $\rho$), that rational is a limit point of $f(X)$, so naive interval subdivision never terminates;
E-loc prunes that branch immediately.

**E-fin (PROVED, computer-assisted, `verify_rigorous.py` Step 4).** No rational with denominator $\le 200$ lies in $f(X)$.
Inside the rigorous outer enclosure of $f(X)$, there are 33 such rationals, of which $33/10, 55/17, 360/109, 647/200$ invoke E-loc; all others outside the enclosure are excluded by Step 1.
A separate run also excluded all 66 candidates with $q \le 300$.

**Why full E is hard.**
- Any individual rational $r$ is decidable: $\overline{f(X)}$ adds only the one-sided limits $f(\rho^\pm)$ to $f(X)$.
  So either $r \notin \overline{f(X)}$ (subdivision finishes in finitely many steps by compactness), or $r$ is a one-sided limit (pruned by E-loc), or $r \in f(X)$.
  For $q \le 300$, the third case never occurs.
- But this is only a per-point semi-decision procedure. A uniform proof must show that a measure-zero Cantor-like set generated by a non-arithmetic "digit system" contains no rationals.
  Standard irrationality criteria fail: in integer generalized-CF form, partial numerators are $q_{n-1}q_n$ and partial denominators are $p_n$,
  so Tietze/Pringsheim ($b_n \ge a_n + 1$) fails; convergent-approximation criteria also fail since denominators $\sim \prod q_i^2$ grow much faster than the error $L^{-2n}$ decays.
- I have found no uniform argument, and am not even certain E holds for all irrationals: $f(X)$ is uncountable, and Cantor-like sets often contain rationals (e.g., $1/4$ in the middle-thirds Cantor set).

**Can we bypass E?** If some $f(x) = y$ is rational, it suffices to prove $L(y) = L$. Rational orbits converge numerically (§7), but a rigorous proof requires CF depth along rational orbits to grow fast enough.
The worst-case growth ratio is $\log L / \log\gamma_L \approx 1$, again right at criticality, matching §E Round 2.

## Theorem T* (Conditional) — **PROVED (assuming D, E)**

If Lemmas D and E hold, then there exists an irrational $z \in (3,4)$ such that $f^n(x) \to z$ for all $x \in X$ and $f(z) = z$.
In particular, $L(x) = L(\pi)$.

*Proof.* By Lemma C, $f^2(X) \subset C_2$; by Lemma E, $f^2(X) \subset C_2 \cap X$.
By Lemma D, the chain $C_2 \supset C_3 \supset \cdots$ continues indefinitely with $f(C_k \cap X) \subset C_{k+1}$.
By induction using Lemma E, $f^n(X) \subset C_n \cap X$ for all $n \ge 2$.
$|C_k| \le q_k^{-2} \le F_k^{-2} \to 0$, so $\bigcap C_k = \{z\}$. Since $z$ has an infinite continued fraction, $z$ is irrational.
Hence $f^n(x) \to z$ uniformly for all $x$. By Corollary A1, $f(z) = \lim f(f^n(x)) = z$. ∎

---

## 5. Precise Statement of the Obstruction (Where the Harness Stops)

Setting aside Lemmas C and E, the conjecture is **equivalent** to the chain never "straddling": $f(C_k \cap X)$ never crosses a depth-$(k+1)$ rational boundary point.
Let $z$ be the (putative) limit. Straddling at step $k$ is roughly equivalent to $z$ lying within $\lesssim 9^{-k}q_k^{-2}$ of a depth-$(k+1)$ rational,
i.e., $a_{k+2}(z) \gtrsim 9^k q_k^2 / q_{k+1}^2$.

What we can prove is limited to:

1. **Self-consistency bound is too weak.** $z$ is close to $r = p_k/q_k$ and $z = f(z) \approx f(r^\sigma)$ (Lemma B),
   so $|r - f(r^\sigma)|$ is tiny. Now $f(r^\sigma) \in \mathbb Q(\sqrt{r^2 + 4})$ (except for Pythagorean $r$) is a quadratic irrational
   of height $H \sim \prod_{i \le k} q_i^2 = e^{O(k^2)}$. Liouville's bound gives $|r - f(r^\sigma)| \ge c/(q_k^2 H)$,
   yielding only $a_{k+1}(z) \le e^{O(k^2)}$, whereas (D*) needs $a_k \le e^{O(k)}$ — off by a square in the exponent.
2. **Finite computation is insufficient in principle.** (D*) is infinitely many conditions; numerics can check only finitely many $k$ (checked up to 156).
3. **The obstruction is genuine**, not an artifact of proof technique: the same map genuinely straddles in $(1,2)$ at $r = 3/2$,
   resulting in a rational limit and geometric rather than super-exponential convergence. The only difference is that in $(1,2)$, $c_i \ge 1$,
   so the factor $9$ in Lemma A degenerates to $1$.

**Round 2 numerics**: Among all rationals in $(3,4)$ with $q \le 600$, there is no straddling fixed point ($r$ between $f(r^-)$ and $f(r^+)$);
$\min |f(r^\pm) - r| = 3.9\times 10^{-6}$, achieved at $1576/481$. The same scan on $(1,2)$ finds precisely $3/2$.

**Possible ways forward** (in order of feasibility):

- (i) Prove "recoverable straddling": after straddling $r$, the image splits into two clusters near $f(r^\pm)$ (Lemma B).
  If $f(r^+)$ and $f(r^-)$ lie on the same side of $r$, the next iterate leaves $r$ and the chain is merely delayed by one step.
  This reduces D to **D′: in $(3,4)$, no rational $r$ lies between $f(r^-)$ and $f(r^+)$** (plus periodic-orbit analogues).
  D′ involves only explicit quadratic irrationals $f(r^\pm)$, and might be approached via "$f(r^\pm) \in [3.2343, 3.3028]$ bounded away from $r$".
  Note that one must also prevent the two clusters from straddling another rational.
- (ii) Find an independent characterization of $z$ (functional equation $z = G(c_0(z), c_1(z), \dots)$) from which partial-quotient growth bounds can be read off. Currently unclear how.

---

## 6. Attempt to Bypass D (Round 4)

**Bottom line first**: Structurally feasible, but merely replaces D with a weaker condition D″ without removing the obstruction.
D″ is still infinitely many Diophantine conditions, just with scale $9^{-2s}$ instead of $9^{-s}$.

### 6.1 One-Sided Contraction

Let $r$ be a depth-$s$ rational with side-$\sigma$ representation $[b_0; \dots, b_m]$.
If $y \in X$ lies on side $\sigma$ at distance $t$ from $r$, then $y$ starts with $[b_0; \dots, b_m]$ and $a_{m+1}(y) \gtrsim 1/(tq_m^2)$.
Applying the tail-group form of Lemma A gives
$$|f(y) - f(r^\sigma)| \le K_\sigma\, t,\qquad K_\sigma \le \tfrac94\,9^{-(m+1)} \le \tfrac94\,9^{-s} =: K_s.$$
(Using that the tail-group interval has length $\le 2t$.) Thus on each side of $r$, $f$ is a contraction centered at $f(r^\sigma)$ with slope $\le K_s$.

### 6.2 Condition D″

For rational $r \in (3,4)$, write $\mu_\pm(r) = |f(r^\pm) - r|$.

> **D″($r$)**: $f(r^-)$ and $f(r^+)$ lie strictly on the same side of $r$, and
> $$\mu_{\min}(r) > \kappa_s\,\mu_{\max}(r),\qquad \kappa_s = \frac{K_s}{1 - K_s}.$$

### 6.3 Theorem R (**Draft Proof**, assuming E; superseded by the rigorous version in §6.7)

> If every "straddled" rational $r$ (defined below) satisfies D″($r$), then the conjecture holds.

*Draft proof.*
1. By E and Lemma C, $A_n = f^n(X)$ is nested: $A_{n+1} = f(A_n) \subset A_n$, with $A_2 \subset C_2$.
2. Let $d_n$ be the largest $d$ such that $A_n$ lies inside a depth-$d$ cylinder. By nesting, $d_n$ is non-decreasing; by Lemma A, $\operatorname{diam} A_{n+1} \le \varepsilon_{d_n}$.
3. If $d_n \to \infty$, then $\operatorname{diam} A_n \to 0$, and the conclusion follows as in Theorem T*.
4. Suppose $d_n \equiv d$ for $n \ge N$. Then $A_n$ straddles some depth-$(d+1)$ boundary rational $r$ in $I_d$.
   By nesting, one can pick a single $r$ for all $n \ge N$; if multiple boundaries are straddled, they can only accumulate near endpoints of $I_d$ and are handled as tail groups.
5. Suppose $f(r^\pm)$ both lie on the $+$ side (first part of D″). By §6.1:
   - Points on the $-$ side at distance $t$ map to the $+$ side at distance $\ge \mu_- - K_s t$; if still on the $-$ side, the new distance is $\le K_s t - \mu_- < K_s t$. Thus distances on the $-$ side shrink geometrically by $K_s$ and all points jump to the $+$ side in finitely many steps.
   - Points on the $+$ side at distance $t \le M := \mu_{\max}/(1 - K_s) + o(1)$ map to the $+$ side at distance $\ge \mu_+ - K_s M$.
   
   By D″, $\mu_{\min} > K_s M$, so after finitely many steps $A_n$ lies entirely on the $+$ side of $r$.
6. Then $A_n \subset B(r, M)$ and $r \notin A_n$. Other depth-$(d+1)$ boundaries in $I_d$ are much farther than $M$ from $r$ (endpoint cases handled via tail groups),
   so $A_n$ lies in a single depth-$(d+1)$ cylinder, contradicting $d_n \equiv d$. ∎ (draft)

**Unrigorized parts of the draft**: tail-group handling of multiple boundaries near endpoints in Step 4; the $o(1)$ term in $M$ in Step 5; details of the constant $\tfrac94$ in §6.1.
Also §6.1 holds only for irrationals: low-depth rationals $y = [b, N]$ near $r$ satisfy $|f(y) - f(r^\sigma)| \approx 0.3\cdot 9^{-s}$ independently of $t$, so Theorem R likewise needed E.

### 6.4 Comparison of D″ vs. D: Why It Does Not Truly Bypass the Obstruction

If $r$ is straddled, then $|L - r| \lesssim \varepsilon_{s-1}$. The one-sided image on $L$'s side satisfies $\mu_{\sigma_L} \approx |L - r|$
since $L = f(L)$ differs from $f(r^{\sigma_L})$ by $\le K_s|L - r|$; the other side satisfies $\mu \approx J(r) = |f(r^+) - f(r^-)|$. Hence
$$\text{D″}(r)\ \text{fails} \iff |L - r| \lesssim \kappa_s J(r) \approx 9^{-2s}\,|I_{s-1}|,$$
whereas
$$\text{D fails} \iff |L - r| \lesssim \varepsilon_{s-1} \approx 9^{-s}\,|I_{s-1}|.$$

In partial-quotient terms: D requires $a_{s+1}(L) \lesssim 9^s$, while D″ requires $a_{s+1}(L) \lesssim 81^s$. The condition is genuinely weaker,
but still comprises infinitely many conditions on $L$, whereas we can only prove $a_s \le e^{O(s^2)}$ — still off by a square.

Iterating this idea once more (allowing periodic clusters after straddling) would buy only one more factor of $9^{-s}$ each time, never reaching $e^{-O(s^2)}$.
In $(1,2)$, $3/2$ is the extreme failure of D″: $\mu_- = 0$, i.e., $f(3/2^-) = 3/2$.

### 6.5 Numerics

`verify.py` checked all rationals in $(3,4)$ with $q \le 250$ (not just straddled ones): all satisfy D″,
both one-sided images lie on the same side, and $\min_r (\mu_{\min}/\mu_{\max})/\kappa_s = 2.41$ at $r = 13/4$ (depth 1); margins grow with depth.
A separate scan to $q \le 400$ also found no opposite-sided case, with $13/4$ still tightest.
Numerically D itself never triggers (§4, $k < 120$), so D″ acts as a backup margin.

### 6.6 Next Steps

The obstruction is stable: whether via D or D″, everything reduces to "$L$ (or $f(r^\pm)$) does not lie excessively close to a low-depth rational",
needing $e^{-O(s)}$ while available tools give $e^{-O(s^2)}$.

Possible continuations:
- Prove E (independent technical problem);
- Find an algebraic or analytic characterization of $L$ (e.g., an explicit functional equation) yielding partial-quotient growth bounds.

### 6.7 Rigorous Version of Theorem R (Round 8, Route B)

**Lemma S (One-Sided Contraction, PROVED).** Let $\rho$ be rational with a continued-fraction representation $b = [b_0; \dots, b_m]$ ($m \ge 1$, convergents $c_0, \dots, c_m = \rho$),
and let $\sigma$ be the side of the cylinder $I(b)$. Then for all $z \in X \cap I(b)$,
$$|f(z) - f(\rho^\sigma)| \le \tfrac14\,9^{-m}\,|z - \rho|.$$

*Proof.* Set $N = a_{m+1}(z)$ and $\Phi(u) = G(c_0, \dots, c_{m-1}, u)$. Then $f(z) = \Phi(\rho + 1/T_{m+1}(z))$ and by Lemma B, $f(\rho^\sigma) = \Phi(\rho + 1/T_\rho)$.
$\Phi$ is a composition of $m$ maps $u \mapsto c_i + 1/u$ with parameters $\ge 3$, so $\Phi$ is $9^{-m}$-Lipschitz.
Moreover $|1/T_{m+1} - 1/T_\rho| \le |T_{m+1} - T_\rho|/9$, and by the expansion in the proof of E-loc, $|T_{m+1} - T_\rho| \le \frac98|c_{m+1} - \rho| = \frac98|[b, N] - \rho|$.
Finally, $z \in I(b, N)$ with $[b, N+1]$ between $z$ and $\rho$, so
$$|z - \rho| \ge |[b, N+1] - \rho| = \frac{1}{q_m((N+1)q_m + q_{m-1})} \ge \tfrac12\cdot\frac{1}{q_m(Nq_m + q_{m-1})} = \tfrac12|[b, N] - \rho|.$$
Multiplying the three bounds: $|f(z) - f(\rho^\sigma)| \le 9^{-m}\cdot\frac19\cdot\frac98\cdot 2|z - \rho| = \frac14 9^{-m}|z - \rho|$. ∎
(Numerical test: 300 random samples, max ratio $0.38$.)

**Notation.** For a depth-$d$ prefix $p$, set $\rho_p = [p]$, $\sigma_p$ = side of $I(p)$, $w_p = f(\rho_p^{\sigma_p})$, $K_d = \frac14 9^{-d}$;
for $j \ge 2$, set $\delta_j = |[p, j] - \rho_p|$.

> **Conditions.**
> - $\mathrm D_0(p)$: $w_p \ne \rho_p$.
> - $\mathrm D_R(p, j)$: $|w_p - [p, j]| > \dfrac{K_d}{1 - 2K_d}\,\delta_j$.
> - $\mathrm D''(r)$: for $r = [p, j]$, $f(r^\pm)$ lie strictly on the same side of $r$, and $\mu_{\min} > \dfrac{K_{d+1}}{1 - K_{d+1}}\mu_{\max}$.
> - $(\mathrm H)(p, j)$: $\varepsilon(p) < \min\big(|I(p, j)|,\, |I(p, j-1, 1)|\big)$, where $\varepsilon(p) = \frac98 9^{-(d+1)}|I(p)|$.

> **Theorem R (PROVED, assuming E).** If every prefix $p$ (depth $d \ge 2$) satisfies $\mathrm D_0(p)$, and for every $j \ge 2$
> either $\mathrm D_R(p, j)$ holds or both $(\mathrm H)(p, j)$ and $\mathrm D''([p, j])$ hold, then the conjecture holds.
> Moreover, these conditions are needed only on prefixes where the chain could stall; by Theorem A1, any such prefix has depth $\ge 245$ and extends the first 246 partial quotients of $L^*$.

*Proof.*
1. By E, $A_n = f^n(X)$ is nested ($A_{n+1} \subset A_n \subset X$); by Lemma C, $A_2 \subset C_2$.
   Let $d_n$ be the number of shared partial quotients of all points in $A_n$ minus 1, and $p_n$ that common prefix. Then $d_n$ is non-decreasing.
   If $d_n \to \infty$, then by Lemma A, $\operatorname{diam} A_{n+1} \le \varepsilon(p_n) \to 0$, so $\bigcap\overline{A_n} = \{z\}$ and all orbits converge to $z$.
2. Otherwise there exists $N$ such that $d_n = d$, $p_n = p$ for all $n \ge N$, and $\operatorname{diam} A_n \le \varepsilon(p)$ for $n \ge N+1$.
   Set $\mathcal K_p = \{[p, j] : j \ge 2\} \cup \{\rho_p\}$, which is compact ($[p, j] \to \rho_p$).
   Since $A_n$ contains two points with different $a_{d+1}$, say $j < j'$, $\operatorname{hull} A_n$ contains the boundary point $[p, j']$.
   Hence $R_n = \overline{\operatorname{hull} A_n} \cap \mathcal K_p$ is a decreasing sequence of nonempty compact sets, so $\bigcap R_n \ne \varnothing$. Pick $r \in \bigcap R_n$.
3. **General argument (covering $r = \rho_p$ and all $r = [p, j]$).** Set $D_n = \sup_{z \in A_n}|z - \rho_p|$.
   Since $A_n \subset I(p) \cap X$, Lemma S at $b = p$ gives $A_{n+1} \subset \bar B(w_p, K_d D_n)$.
   Since $r \in \overline{\operatorname{hull} A_{n+1}}$, we have $|w_p - r| \le K_d D_n$, and $D_{n+1} \le |w_p - \rho_p| + K_d D_n \le \delta + |w_p - r| + K_d D_n$, where $\delta = |r - \rho_p|$.
   Letting $\lambda = \limsup D_n$, we obtain $\lambda \le (\delta + |w_p - r|)/(1 - K_d)$, hence $|w_p - r| \le K_d \lambda$, which rearranges to $|w_p - r| \le \frac{K_d}{1 - 2K_d}\delta$.
   - When $r = \rho_p$ ($\delta = 0$), this contradicts $\mathrm D_0(p)$;
   - When $r = [p, j]$, this contradicts $\mathrm D_R(p, j)$.
4. **Alternative argument (when $r = [p, j]$ and $(\mathrm H)$ holds).** From $\operatorname{diam} A_n \le \varepsilon(p)$ and $r \in \overline{\operatorname{hull} A_n}$, we get $A_n \subset (r - \varepsilon(p),\, r + \varepsilon(p)) \subset I(b^+) \cup I(b^-)$,
   where $b^\pm$ are the two representations $[p, j]$ and $[p, j-1, 1]$ of $r$ ($m = d+1, d+2$). Applying Lemma S on each side (constant $\le K_{d+1}$)
   gives $A_{n+1} \subset \bar B(f(r^+), K_{d+1}D'_n) \cup \bar B(f(r^-), K_{d+1}D'_n)$, where $D'_n = \sup|z - r|$.
   As in §6.3 Step 5: if both one-sided images lie on side $\tau$, then $\limsup D'_n \le \mu_{\max}/(1 - K_{d+1})$,
   and points of $A_{n+1}$ lie on side $\tau$ at distance $\ge \mu_{\min} - K_{d+1}D'_n$ from $r$. By $\mathrm D''$, for large $n$ this distance is strictly positive,
   so $r \notin \overline{\operatorname{hull} A_{n+1}}$, contradiction.
5. Thus Step 2 cannot occur, and $d_n \to \infty$. ∎

**How much weaker is this than D?** At depth $d$ for small $j$:

| Condition | When it fails | Scale |
|---|---|---|
| D | $|L - [p, j]| \lesssim \varepsilon_d$ | $9^{-d}\lvert I_d\rvert$ |
| $\mathrm D_R$ | explicit $w_p$ lands in $9^{-d}\delta_j$-neighborhood of $[p, j]$ | same order as D for small $j$; $\le 27^{-d}\lvert I_d\rvert$ for $j \gtrsim 3^d$ |
| $\mathrm D''$ (needs H, roughly $j \lesssim 3^d$) | $\mu_{\min} \lesssim 9^{-d}\mu_{\max}$ | $\approx 81^{-d}\lvert I_d\rvert$ |

Combining the weaker of the two: use $\mathrm D''$ ($81^{-d}$) for small $j$ and $\mathrm D_R$ ($\le 27^{-d}$) for large $j$. **Strictly weaker than D in all regimes.**
Moreover, all quantities involved are **explicit numbers** ($w_p$, $f(r^\pm)$, and rationals), not the unknown limit $L$.
For fixed $p$, $\mathrm D_R(p, j)$ follows automatically from $\mathrm D_0(p)$ for all sufficiently large $j$, so **only finitely many checks are needed per prefix**.

**Still infinitely many prefixes.** The gap between $27^{-d}$ and the provable $e^{-O(d^2)}$ is still a square in the exponent; the core obstruction remains.

**Numerics** (prefixes of $L^*$, $d = 2..199$):
- $\mathrm D_R$ holds everywhere, min ratio $53.7$ ($d = 2$), reaching $2\times 10^{95}$ at $d = 100$;
- $\mathrm D_0$: $\min_d |w_p - \rho_p|/|I_d| = 0.0021$, well bounded away from 0.

---

## 7. Theorem A1 (Computer-Assisted, Unconditional; Round 7)

> **Theorem A1.** Let $A'_n = \{f^n(x) : x \in X,\ f(x), \dots, f^{n-1}(x) \in X\}$ be the $n$-th iterate of orbits whose first $n-1$ iterates stay irrational. Then
>
> | $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
> |---|---|---|---|---|---|---|---|
> | $A'_n \subset C_{d_n}$, $d_n =$ | 3 | 9 | 17 | 36 | 73 | 125 | 245 |
> | $\operatorname{diam} A'_n \le$ | $8.6\times 10^{-3}$ | $3.8\times 10^{-7}$ | $8.6\times 10^{-18}$ | $2.3\times 10^{-36}$ | $4.1\times 10^{-72}$ | $6.0\times 10^{-144}$ | $3.4\times 10^{-267}$ |
>
> where $C_d$ is the depth-$d$ cylinder of $L^*$ (the numerical limit), so $d_n$ is the number of shared CF partial quotients minus 1.

*Proof (computer-assisted, `chain_rigorous.py`, ~3 s).*
- $n = 2$ is Lemma C (holds for all points).
- Computing $S_{n+1}$ from $S_n \supset A'_n$: cover $S_n$ by pieces (prefix $p$ and interval $J$; for large partial quotients use geometric bisection $[M, 2M)$ and tail $a \ge M$).
  On each piece, irrational images $f(x) = G(c_0, \dots, c_k, T_{k+1})$ are rigorously enclosed via the invariant interval $T_{k+1} \in [a^*, b^*]$, where
  $b^* = \tfrac12\big(h + \sqrt{h^2 + 4h/\ell}\big)$, $a^* = \ell + 1/b^*$, evaluated with `mpmath.iv` interval arithmetic (precision scaling with depth up to ~400 digits).
- Subdivide until every piece enclosure has width $\le 10^{-3}\varepsilon_{d_n}$; take $S_{n+1}$ to be the union.
- Verify with exact rational endpoints that $\operatorname{hull} S_{n+1} \subset C_{d_{n+1}}$. ∎

**Remarks.**
1. **$d_n$ roughly doubles each step** ($3, 9, 17, 36, 73, 125, 245$), and the diameter roughly squares. This is the rigorous version of "prefix doubling" for the first 8 steps.
2. **The restriction "first $n-1$ iterates irrational" is necessary** because Lemma E is open. Covering rationals as well
   widens enclosures by $\sim 0.3\cdot 9^{-m}$ for depth-$m$ rationals, and every piece contains infinitely many low-depth rationals ($[p, j], j \to \infty$), preventing individual exclusion.
   By E-fin, no orbit can land on a rational with denominator $\le 200$.
3. At step 6, $S_6$ contains a depth-74 rational (its hull straddles it), yet the next step contracts cleanly: $\operatorname{diam} \le \varepsilon_{73}$ and $d_7 = 125$.
   **This is a concrete instance of recoverable straddling**, matching Theorem R in §6.
4. A1 does not prove the conjecture (it covers finitely many steps while D is for all steps), but gives an unconditional quantitative bound:
   **any two irrational-staying orbits agree to within $3.4\times 10^{-267}$ after 8 steps.**

### 6.8 Theorem R Does Not Actually Need Lemma E (Round 9)

Let $A'_0 = (3,4)$ and $A'_{n+1} = f(A'_n \cap X)$ be the set of $(n+1)$-st iterates of orbits that stayed irrational up to step $n$ ($A'_{n+1}$ itself may contain rationals).

- **Nesting does not depend on E**: $A'_1 = f(X) \subset A'_0$; if $A'_n \subset A'_{n-1}$, then $A'_{n+1} = f(A'_n \cap X) \subset f(A'_{n-1} \cap X) = A'_n$.
- **The proof of §6.7 applies verbatim**, replacing $A_n$ by $A'_n$ and applying Lemmas A and S only to points in $A'_n \cap X$:
  - Lemma A: $\operatorname{diam} A'_{n+1} = \operatorname{diam} f(A'_n \cap X) \le \varepsilon(p_n)$;
  - Step 3: $A'_{n+1} = f(A'_n \cap X) \subset \bar B(w_p, K_d D_n)$, where $D_n = \sup_{z \in A'_n \cap X}|z - \rho_p| \le \sup_{z \in A'_n}|z - \rho_p|$;
  - Step 4 is identical; Step 2's compactness argument holds for arbitrary sets; base case $A'_2 \subset C_2$ is Lemma C (valid for all points).

> **Theorem R′ (PROVED, without assuming E).** Under Conditions $\mathrm D_0$ and $\mathrm D_R$ (or $(\mathrm H) + \mathrm D''$) of §6.7, there exists $z$
> such that $f^n(x) \to z$ for every $x \in X$ whose **orbit stays irrational**.

Thus the role of Lemma E is cleanly isolated: **it affects only orbits that hit a rational at some step**. By E-fin, any such hit must have denominator $> 200$,
after which the orbit remains rational forever since $f(\mathbb Q) \subset \mathbb Q$.

### 6.9 Route E3 Conclusion (Round 9): Abandoned, Reduction Recorded

**Goal**: Bypass E by showing that an orbit hitting a rational $y$ still converges to $z$.

**Reduction (heuristic, non-rigorous).** Let $u_n = f^n(y)$ and $m_n = \operatorname{depth}(u_n)$.
By (A$'$), the error between $u_{n+1}$ and a nearby irrational-staying orbit is $\lesssim \varepsilon(j_n) + \frac13 9^{-m_n}$, where $j_n$ is their shared depth.
- If $m_n$ grows faster than $\log(1/e_n)/\log 9$, the error vanishes super-linearly;
- But if a low-depth rational lies between $u_n$ and the nearby orbit, $j_n$ is small, returning to a D-type condition.

**Numerics** (`verify.py` Round 9 check): Across 4000 random rationals $z \in C_2$, $\operatorname{depth}(f(z))/\operatorname{depth}(z) \ge 2.25$, median rising from $3.5$ ($M = 4$) to $9.9$ ($M = 14$).
Rational orbit depths: $3 \to 7 \to 17 \to 118$ ($7/2$), $5 \to 13 \to 77 \to 2696$ ($39/10$). Denominators scale like $(\prod q_i)^{1.1}$.

**Why abandoned.** A lower bound on $\operatorname{depth}(f(z))$ is equivalent to an upper bound on the partial quotients of $f(z) = \Phi_M(z)$:
small depth means $f(z)$ has a huge partial quotient $N$, i.e., $f(z)$ lands in a $1/(Nq_j^2)$-neighborhood of a low-depth rational.
This triggers ROADMAP's abandonment criterion for E3 — "bounding partial quotients of $f(z)$ is itself a D-type Diophantine condition."

---

## 8. Route C1: Self-Consistency Equation $L = f(L)$ (Round 10)

**Conclusion**: Contrary to earlier concern, the self-consistency equation **is informative**: it yields an explicit formula computing the $(s+1)$-st partial quotient of $L$ from the first $s$.
However, turning this into an upper bound requires a lower bound on explicit numbers where existing tools yield only $e^{-O(s^2)}$. C1 therefore ends by its abandonment criterion.

> **Proposition C1 (PROVED).** Let $L \in X$ satisfy $f(L) = L$, let $r = r_s = p_s/q_s$ be the $s$-th convergent of $L$, let $\sigma$ be the side of $L$ relative to $r$, and let $w_s = f(r^\sigma)$ (explicitly determined by the first $s+1$ partial quotients of $L$ via Lemma B). Then:
> 1. $|w_s - L| \le \frac14 9^{-s}|L - r|$, hence $|w_s - r| = |L - r|\,(1 + \theta)$ with $|\theta| \le \frac14 9^{-s}$;
> 2. Letting $\hat\zeta_{s+1} = \dfrac{1}{q_s}\Big(\dfrac{1}{q_s|w_s - r|} - q_{s-1}\Big)$, the complete quotient $\zeta_{s+1} \in (a_{s+1}, a_{s+1}+1)$ of $L$ satisfies $|\hat\zeta_{s+1} - \zeta_{s+1}| \le \frac13 9^{-s}(\zeta_{s+1} + 1)$.
>    Hence unless $\hat\zeta_{s+1}$ lies within this error of an integer, $a_{s+1}(L) = \lfloor\hat\zeta_{s+1}\rfloor$;
> 3. In particular, $a_{s+1}(L) \le \dfrac{1}{q_s^2\,|f(r_s^\sigma) - r_s|}\,(1 + 9^{-s})$.

*Proof.* Part 1: apply Lemma S with $\rho = r$, $b =$ first $s+1$ partial quotients of $L$ ($m = s$), $z = L \in I(b) \cap X$, giving
$|f(L) - f(r^\sigma)| \le \frac14 9^{-s}|L - r|$, and use $f(L) = L$.
Part 2: from $L - r = \pm 1/(q_s(q_s\zeta_{s+1} + q_{s-1}))$, $\zeta_{s+1} = \frac{1}{q_s}\big(\frac{1}{q_s|L - r|} - q_{s-1}\big)$.
Replacing $|L - r|$ by $|w_s - r| = |L - r|(1 + \theta)$ introduces error $\frac{1}{q_s^2|L - r|}\cdot\frac{|\theta|}{1 - |\theta|} \le (\zeta_{s+1} + 1)\cdot\frac13 9^{-s}$.
Part 3 follows directly from Part 2. ∎

**Numerics** (`verify.py` Round 10 check): Along $L^*$ for $s = 1..199$, **$\lfloor\hat\zeta_{s+1}\rfloor = a_{s+1}$ holds identically**.
Actual relative error is $\approx 0.07\,L^{-2s}$, tighter than $9^{-s}$ because actual tails $T_i \approx L > 3$.

**Implications.**
1. The continued fraction of $L$ is generated by an **explicit recursion**: from a prefix, compute the quadratic irrational $w_s = f(r_s^\sigma)$ and take $\lfloor\hat\zeta\rfloor$.
   This computes $L$ without iterating $f$ and shows the partial quotients of $L$ are deterministically driven by preceding ones.
2. **D is equivalent to a lower bound on explicit numbers**: $a_{s+1}$ is large iff $w_s$ is extremely close to $r_s$.
   Equivalently, $a_{s+1} \approx 3.84/|T_{r_s} - t^*_s|$, where $t^*_s = \Phi_s^{-1}(r_s)$ is a rational obtained by inverting $r_s$'s own convergents. Numerically, $a_{s+1}\cdot |T_r - t^*| \in [3.8, 57]$ for $s \le 38$.
3. **Why it stalls.** $T_r$ is a quadratic irrational, hence badly approximable: $|T_r - u/v| \ge c/(p_s v^2)$. But $t^*_s$ has denominator $\approx 10^{0.2 s^2}$ ($10^{287}$ at $s = 38$),
   giving only $a_{s+1} \le e^{O(s^2)}$, the same as §5. Getting $a_s \le C^s$ requires showing "$t^*_s$ approximates $T_{r_s}$ no better than its denominator allows", for which no tool exists.

**Route C1: ABANDONED** (abandonment criterion: only $e^{O(s^2)}$ obtained). Switch to C2.

---

## 9. Route C2: Weighted Piecewise Contracting Maps (Round 11)

**Comparison with CGMU (arXiv:1108.1501) Theorem 3.1.** Its proof has two steps:
- **Lemma A.2**: If $d(\Lambda, \Delta) > 0$, there is a uniform margin $\delta$ such that every $\delta$-ball around a point of $\Lambda$ lies in a single continuity branch.
  Proof by contradiction: finiteness of branches extracts a subsequence in a fixed branch, giving a point in $\Lambda \cap \Delta$, contradiction.
- **Main proof**: High-generation atoms lie in single branches; since there are finitely many atoms, the induced map is eventually periodic, and contraction yields finitely many periodic orbits.

**In our setting, neither step applies directly.**
1. $\Delta = \mathbb Q \cap (3,4)$ is dense, so $d(\Lambda, \Delta) = 0$ always and no uniform margin exists;
2. There are countably infinitely many branches (one per cylinder), so extracting a constant-branch subsequence fails.

**Weighted generalization (abstract form of Theorem R).** Replace "branches" by a hierarchy of cylinders $\{I(p)\}$, and uniform margin by a **level-weighted margin**:

> **Theorem HPC (abstract version; same proof as §6.7).** Let $f$ act on an interval $J$ with a refining hierarchy of cylinders $\{I(p)\}$. If
> - (i) **Hierarchical contraction** (cf. Lemma A): $\operatorname{diam} f(I(p) \cap X) \le \varepsilon(p)$ with $\varepsilon(p)/|I(p)| \to 0$;
> - (ii) **One-sided contraction** (cf. Lemma S): on each side of every boundary point $\rho$, $f$ contracts toward $f(\rho^\sigma)$ with constant $K(\rho) \to 0$;
> - (iii) **Weighted separation** (cf. $\mathrm D_0, \mathrm D_R$): for every prefix $p$ and boundary point $r \in \mathcal K_p$,
>   $|f(\rho_p^\sigma) - r| > \frac{K}{1 - 2K}|r - \rho_p|$ and $f(\rho_p^\sigma) \ne \rho_p$;
>
> then all orbits avoiding $\Delta$ converge to a single point.

CGMU's $d(\Lambda, \Delta) > 0$ corresponds to (iii): instead of a fixed distance from discontinuities, (iii) asks only that at each level the separation exceed the level's contraction constant times boundary spacing.
Compactness of $\mathcal K_p$ (§6.7 Step 2) replaces finiteness of branches.

**Conclusion: C2 yields no new leverage.** Hypothesis (iii) is literally $\mathrm D_0 + \mathrm D_R$, with the same verification obstacle: finitely many checks per prefix, infinitely many prefixes.
Genericity results of CGMU and successors (Nogueira–Pires–Rosales, Gaivão–Pires) hold for almost all parameters in a family and say nothing about a specific $f$.

**Route C2: ABANDONED** (abandonment criterion: abstract hypothesis reduces to $\mathrm D_0 + \mathrm D_R$).

---

## 10. Route E2: Structure and Congruences (Round 12)

**Idea**: If $f(x) = r$ is rational, then all tails $T_i(x)$ are rational and satisfy $T_{i+1} = v_i q_i / (u_i q_i - p_i v_i)$ ($T_i = u_i/v_i$).
Look for a congruence contradiction in the denominators, analogous to rationals in the middle-thirds Cantor set having eventually periodic base-3 expansions.

**Why there is no arithmetic obstruction.**
1. **Rationality is automatic.** Inverting $T_{i+1} = 1/(T_i - c_i)$ from any rational $r$ automatically keeps every $T_i$ rational because $c_i \in \mathbb Q$.
   Thus "$f(x) = r \implies$ all $T_i$ rational" imposes **no constraint**. The only condition for $r \in f(X)$ is the existence of partial quotients keeping $T_i$ inside the allowed tail intervals —
   a **metric/dynamical** condition, not an arithmetic one.
2. **Analogy with Cantor sets breaks down.** In the middle-thirds Cantor set, the backward orbit $x \mapsto 3x \bmod 1$ of $p/q$ preserves denominator $q$, leaving finitely many states and forcing periodicity.
   Here the denominator multiplies by $\sim q_i / \gcd(v_i, q_i)^2$ each step (since $\gcd(v_i q_i, u_i q_i - p_i v_i) \mid \gcd(v_i, q_i)^2$), giving infinitely many states.
3. **Numerics**: For rationals with $q \le 200$ inside the $f(X)$ enclosure, surviving branches in the exclusion search die at prefix depth 2–4 by interval enclosures (metric).
   Tail denominators grow along the deepest branches (e.g., $10^{1.7} \to 10^{2.9}$) with no congruence pattern.

**Route E2: ABANDONED** (abandonment criterion: no arithmetic pattern in deepest branches, and by (1) the arithmetic constraint is vacuous).

---

## 11. Direction 1: Replacing Inequalities with Equations — Ghost Fixed Points (Round 13)

**Classification of failure modes (heuristic).** If orbits stay permanently trapped near a rational $r$, then on either side of $r$, $f$ is a strong contraction (Lemma S). By PCM theory, the limit set can only be:
- (a) **Ghost fixed point**: $f(r^\sigma) = r$, all orbits converging from side $\sigma$ to the rational $r$ (like $3/2$ in $(1,2)$);
- (b) **Straddling periodic orbit**: e.g., a 2-cycle $\{x, y\}$ straddling $r$;
- (c) **Two fixed points**, one on each side.

Mode (a) is an exact equation corresponding to $\mathrm D_0$; modes (b)(c) are governed by the **signs and ratio** of $f(r^\pm) - r$ (e.g., a 2-cycle requires $\mu_\tau < K\mu_{-\tau}$),
which are still inequalities ($\mathrm D_R$ / D″). **So "switching to equations" can at most handle $\mathrm D_0$.**

### 11.1 Algebraic Form of the Ghost Equation

**Lemma G1 (PROVED).** $f(\rho^\sigma)$ is rational if and only if $\rho = T - 1/T$ for some rational $T > 1$. In that case $T = T_\rho$.

*Proof.* $f(\rho^\sigma) = G(c_0, \dots, c_{m-1}, T_\rho)$. Since $\Phi$ is an invertible rational Möbius map, $f(\rho^\sigma) \in \mathbb Q \iff T_\rho \in \mathbb Q$.
Moreover $T_\rho = \rho + 1/T_\rho \iff \rho = T_\rho - 1/T_\rho$, and conversely $\rho = T - 1/T$ makes $T$ the positive root of $u^2 - \rho u - 1 = 0$, i.e., $T = T_\rho$. ∎

In $(3,4)$, $T = s/t \in (3.302, 4.243)$ and $\rho = (s^2 - t^2)/(st)$ (already reduced when $\gcd(s, t) = 1$).

**Lemma G2 (PROVED).** Let $N = \prod_{i < m} \begin{pmatrix}p_i & q_i\\ q_i & 0\end{pmatrix} = \begin{pmatrix}a & b\\ c & d\end{pmatrix}$ (convergents of the $\sigma$-representation of $\rho$, excluding the last). Then
$$f(\rho^\sigma) = \rho \iff cT^3 + (d - a)T^2 - (b + c)T - d = 0\ \ (T = s/t);$$
in particular, necessarily $t \mid c$ and $s \mid d$ (Rational Root Theorem).

*Proof.* $\Phi(u) = (au + b)/(cu + d)$; clearing denominators in $\Phi(T) = T - 1/T$ by multiplying by $T(cT + d)$ gives the cubic. ∎

**Numerics** (`ghost_search.py`, recorded in `NOTES.md` Round 13):
- For $t \le 1200$: 817,164 pairs $(\rho, \sigma)$; $s \mid d$ holds 1,251 times, $t \mid c$ holds 4,957 times, both hold simultaneously only 12 times, and none satisfy the cubic. **No ghost fixed points.**
- For $t \le 400$, $\min |f(\rho^\sigma) - \rho| = 8.0\times 10^{-7}$, at $\rho = 1700957/519138$ (near $L$).

The divisibility conditions rarely hold but are not impossible, so denominator arguments alone do not suffice; proving $\mathrm D_0$ requires the structure of the cubic itself. **This step remains open.**

### 11.2 Proposition G (PROVED): Mutual Exclusion of Ghosts and Irrational Fixed Points

> Let $L \in X$ satisfy $f(L) = L$, let $\rho$ be rational with representation $b_\sigma$, and suppose $L \in I(b_\sigma)$. Then $f(\rho^\sigma) \ne \rho$.

*Proof.* By Lemma S at $z = L$, $|L - f(\rho^\sigma)| = |f(L) - f(\rho^\sigma)| \le \frac14 9^{-m}|L - \rho|$.
If $f(\rho^\sigma) = \rho$, then $|L - \rho| \le \frac14 9^{-m}|L - \rho|$, forcing $L = \rho$, contradicting irrationality of $L$. ∎

Thus no ghost can exist on $L$'s own cylinder chain. However, Theorem R requires $\mathrm D_0$ on any prefix where the chain could stall, before $L$ is known to exist, so Proposition G does not imply $\mathrm D_0$.

### 11.3 Conclusion

Step 1 of Direction 1 (ruling out ghosts) is incomplete: no rational roots for $t \le 1200$, but no general proof.
More importantly, even if completed, it covers only mode (a), leaving inequality modes (b)(c) ($\mathrm D_R$ / D″). The core obstruction persists.

---

## 12. Route R1: Multi-Level Self-Consistent Recursion (Round 16)

**Step 1 (Positive output, verified to 300 terms)**: Starting solely from $[3;3]$ and iterating $a_{s+1} = \lfloor\hat\zeta_{s+1}(w_s, r_s)\rfloor$ (without iterating $f$), all 300 consecutive terms match $L^*$ with **zero mismatches** (min distance to an integer $0.002081$ at $s = 116$).

**Steps 2–3 (Why huge partial quotients are not ruled out: exact two-level cancellation)**:
1. Holding $w_s$ fixed and artificially changing $a_{s+1}$ to $N > a_{s+1}^{\text{true}}$ immediately flips sides and yields $\hat\zeta_{s+2} < 0$; however, this only reflects that Proposition C1 uniquely determines $a_{s+1}$ for fixed $w_s$, and does not rule out "$w_s$ itself being abnormally close to $r_s$".
2. Suppose a putative fixed point $L = f(L)$ genuinely has a huge partial quotient $a_{s+1} = N \gg L^{2s}$, i.e., $L - r_s = (-1)^s/\big(q_s((N + \theta)q_s + q_{s-1})\big)$ ($\theta = 1/\zeta_{s+2} \in (0,1)$).
   - From $w_s = \Phi_s(r_s + 1/T_{r_s})$, $w_{s+1} = \Phi_s(r_s + 1/T_{r_{s+1}})$, and $L = \Phi_s(r_s + 1/T_{s+1}(L))$, since all $c_j(L)$ ($j \ge s+1$) are squeezed into $[r_{s+1}, [p_s; N+1]]$ (width $O(N^{-2}q_s^{-2})$), we automatically have $T_{s+1}(L) = T_{r_{s+1}} + O(N^{-2}q_s^{-2})$.
   - Hence the leading terms of $L - w_s = -\alpha_s|r_{s+1} - r_s|(1 + O(N^{-1}))$ (always negative, where $\alpha_s = |\Phi_s'(T_{r_s})|/(T_{r_s}^2 + 1) \asymp L^{-2s}$) and $w_{s+1} - w_s = -\alpha_s|r_{s+1} - r_s|(1 + O(N^{-1}))$ **cancel identically**!
   - After cancellation, $w_{s+1} - L = O(L^{-2(s+1)}|L - r_{s+1}|)$, so $w_{s+1} - r_{s+1} = (L - r_{s+1})(1 + O(L^{-2(s+1)}))$ necessarily lands on the correct side and consistently recovers any $\zeta_{s+2} \ge 1$.
   - Incidentally, when $N \gg \alpha_s^{-1} \asymp L^{2s}$, only the single-level estimate $\hat\zeta_{s+1} = N + \theta - (-1)^s\alpha_s N + O(1)$ shifts (matching Proposition C1's relative error bound), with no contradiction at levels $s+1$ or $s+2$.

**Route R1: ABANDONED** (abandonment criterion triggered: huge partial quotients cancel at leading order and remain self-consistent). Switch to R2.

---

## 13. Global Injectivity, One-Sided Sign Bias, and Left-Ghost Exclusion (Rounds 17–18)

### Proposition Inj ($f$ is Strictly Injective on $X = (3,4)\setminus\mathbb Q$) — **PROVED**

For any distinct $x, y \in X$, $f(x) \ne f(y)$.

*Proof.* Let $k \ge 1$ be the smallest index with $a_k(x) \ne a_k(y)$, and assume without loss of generality $N := a_k(x) < M := a_k(y)$.
Let $p = (a_0, \dots, a_{k-1})$ ($p = (3), q_0 = 1, q_{-1} = 0$ if $k = 1$) and $u_r := [p; r]$ ($r \ge 1$).
Since
$$u_r - u_{r+1} = \frac{(-1)^{k-1}}{(r q_{k-1} + q_{k-2})((r+1) q_{k-1} + q_{k-2})},$$
the sequence $(u_r)$ is strictly monotone with strictly decreasing step sizes $|u_r - u_{r+1}|$. For all $j \ge k$, $c_j(x) \in I(p, N) = \operatorname{hull}(u_N, u_{N+1})$ and $c_j(y) \in I(p, M) = \operatorname{hull}(u_M, u_{M+1})$, so
$$|\Delta c_j| = |c_j(x) - c_j(y)| \le |u_N - u_{M+1}| = |u_N - u_M| + |u_M - u_{M+1}| < |u_N - u_M| + |u_N - u_{N+1}| \le 2|\Delta c_k|.$$
Set $D := \sup_{j \ge k+1}|\Delta T_j| < \infty$. From $\Delta T_j = \Delta c_j - \frac{\Delta T_{j+1}}{T_{j+1}(x)T_{j+1}(y)}$ and $\frac{1}{T_{j+1}(x)T_{j+1}(y)} \le \frac{1}{9}$, we get $D \le 2|\Delta c_k| + \frac{1}{9}D \implies D \le \frac{9}{4}|\Delta c_k|$.
Hence at $j = k$:
$$|\Delta T_k| \ge |\Delta c_k| - \frac{1}{9}D \ge \frac{3}{4}|\Delta c_k| > 0.$$
Since $c_0, \dots, c_{k-1}$ match and $\Phi_k(u) = G(c_0, \dots, c_{k-1}, u)$ is injective, $f(x) \ne f(y)$. ∎

**Corollary (Co-countable strengthening of Theorem R′ without Condition E).** Because $f|_X$ is injective, $(f^n)^{-1}(\mathbb Q) \cap X$ is at most countable for every $n \ge 1$, so the set of points hitting $\mathbb Q$ at any step is at most countable. Thus under Conditions $\mathrm D_0 + \mathrm D_R/\mathrm D''$ of Theorem R (**without assuming E**), $f^n(x) \to L$ holds for **all but at most countably many reals** in $(3,4)$ (in particular, full Lebesgue measure 1). ∎

### Lemma G3 (One-Sided Sign Bias Theorem) — **PROVED**

For every rational $\rho = [b_0; \dots, b_m] \in (3,4)\cap\mathbb Q$ ($m \ge 1$) with cylinder side $\sigma$, every $x \in I(b) \cap X$ strictly satisfies
$$f(x) < f(\rho^\sigma).$$

*Proof.* $\Phi_m(u) = G(c_0, \dots, c_{m-1}, u)$ is a composition of $m$ reciprocals, strictly monotone on $u > 0$ with derivative sign $(-1)^m$.
By the E-loc expansion, $\delta_i = T_i(x) - T_\rho$ ($i > m$) satisfies $|\delta_{m+2}| \le \frac{9}{8}|c_{m+1} - \rho|$ and $\frac{1}{T_{m+2}T_\rho} \le \frac{1}{9}$, so $\delta_{m+1} = (c_{m+1} - \rho) - \frac{\delta_{m+2}}{T_{m+2}T_\rho}$ has the same sign as $c_{m+1} - \rho$, namely $(-1)^m$.
Hence $(\rho + 1/T_{m+1}(x)) - (\rho + 1/T_\rho)$ has sign $-(-1)^m = (-1)^{m+1}$.
Applying the monotone map $\Phi_m$ gives $\operatorname{sgn}(f(x) - f(\rho^\sigma)) = (-1)^m\cdot(-1)^{m+1} = -1$, i.e., $f(x) < f(\rho^\sigma)$. ∎

### Theorem G4 (Left-Ghost Exclusion Theorem) — **PROVED (combined with Theorem A1)**

If $\rho \in (3,4)\cap\mathbb Q$ is a left ghost fixed point ($f(\rho^-) = \rho$), then $\rho \in C_{245}$ (the closed depth-245 cylinder of Theorem A1, diameter $\le 3.4\times 10^{-267}$). In particular, $(3,4)$ contains no left ghost fixed point with denominator $q < q_{245}(L^*) \approx 8.23\times 10^{132}$.

*Proof.* Let $b_-$ be the left representation of $\rho$ (odd depth $m$) and pick a left open neighborhood $U_- = (\rho - \delta, \rho) \subset I(b_-)$.
For any $x \in U_- \cap X$: Lemma G3 gives $f(x) < f(\rho^-) = \rho$, and Lemma S gives $\rho - f(x) \le \frac{1}{4}9^{-m}(\rho - x) < \delta$.
Thus $f(U_- \cap X) \subset U_-$, and every point $x \in U_- \cap X$ whose first 8 iterates stay irrational satisfies $|f^8(x) - \rho| < \rho - x$.
By Proposition Inj, at most countably many points hit $\mathbb Q$ in the first 8 steps, so for every $\varepsilon \in (0, \delta)$ there exists $x_\varepsilon \in (\rho - \varepsilon, \rho) \cap X$ staying irrational for 8 steps. By Theorem A1, $f^8(x_\varepsilon) \in C_{245}$ while $|f^8(x_\varepsilon) - \rho| < \varepsilon$. Letting $\varepsilon \to 0^+$ and using closedness of $C_{245}$ yields $\rho \in C_{245}$.
Since the endpoints of $C_{245}$ are consecutive Farey fractions $p_{245}/q_{245}$ and $(p_{245}+p_{244})/(q_{245}+q_{244})$, every rational in $C_{245}$ has denominator $\ge q_{245}(L^*) > 8.2\times 10^{132}$. ∎

**R4 Computation & Conclusion (Round 18)**: `ghost_search_fast.c` (128-bit modular sieve) scanned all $t \le 10^4$ ($56{,}739{,}466$ candidates $(\rho, \sigma)$), finding $16{,}605$ hits with $s \mid d$, $64{,}669$ with $t \mid c$, and 37 simultaneous hits, all non-zero in arbitrary-precision evaluation of the cubic (**0 ghosts**). The simultaneous-hit frequency matches heuristic independent collisions with no general congruence obstruction; combined with Theorem G4 pushing all left ghosts beyond $q > 8.2\times 10^{132}$, there is no structural lever for right ghosts, so R4 is marked ABANDONED (retaining Theorem G4 and the $t \le 10^4$ bound).

---

## 14. Route R5: Unified Generalization to $(n, n+1)$ ($n \ge 2$) and Uniqueness of Depth-1 Ghosts (Round 19)

Let $n \ge 2$ be an integer and $X_n = (n, n+1)\setminus\mathbb Q$. For every $x \in X_n$, all $c_i \in [n, n+1]$, so $T_i(x) \in [n,\, n+1+1/n]$ and $\frac{1}{T_{i+1}(x)T_{i+1}(y)} \le \frac{1}{n^2} \le \frac{1}{4}$. All analytic results from Phase 1 and §13 unify into explicit $n$-dependent statements:

1. **Lemma A($n$) (Cylinder Contraction)**: If $x, y \in X_n$ share the first $k+1$ partial quotients, then
   $$|f(x) - f(y)| \le \frac{n^2}{n^2-1}\,n^{-2(k+1)}\,|I_k|.$$
2. **Lemma S($n$) (One-Sided Contraction)**: For every depth-$m$ ($m \ge 1$) rational $\rho = [b_0; \dots, b_m] \in (n, n+1)\cap\mathbb Q$ and all $z \in I(b) \cap X_n$,
   $$|f(z) - f(\rho^\sigma)| \le \frac{2}{n^2-1}\,n^{-2m}\,|z - \rho|.$$
3. **E-meas($n$) and E-loc($n$)**: $f(X_n)$ has Lebesgue measure 0; since $\frac{1}{n^2} < \frac{1}{2}$, every $x \in I(b) \cap X_n$ satisfies $|\delta_{m+1}| \ge \frac{n^2-2}{n^2-1}|c_{m+1} - \rho| > 0$, whence $f(x) \ne f(\rho^\sigma)$ and the one-sided sign bias $f(x) < f(\rho^\sigma)$ holds strictly (Lemma G3($n$)).
4. **Proposition Inj($n$) (Global Injectivity)**: Since $\frac{1}{n^2} \le \frac{1}{4} < \frac{1}{3}$, for all $x \ne y \in X_n$ (first disagreeing at $k \ge 1$),
   $$|\Delta T_k| \ge \frac{n^2-3}{n^2-1}|\Delta c_k| > 0,$$
   so $f|_{X_n}$ is strictly injective, and Theorem R′ (under $\mathrm D_0 + \mathrm D_R/\mathrm D''$, without E) holds on $(n, n+1)$ for all but at most countably many reals (measure 1).
5. **Proposition U1 (Global Uniqueness of Depth-1 Ghost Fixed Points)**: Across all positive intervals $(n, n+1)$ ($n \ge 1$), $\rho = 3/2 = [1;2]$ in $(1,2)$ is the **unique** depth-1 ghost fixed point.

*Proof of Proposition U1.* Any depth-1 interior rational has the form $\rho = [n; a_1] = n + 1/a_1$ ($a_1 \ge 2$), with left one-sided limit $f(\rho^-) = n + 1/T_\rho$. Thus $f(\rho^-) = \rho \iff T_\rho = a_1$.
By Lemma G1, $\rho = T_\rho - 1/T_\rho = a_1 - 1/a_1$. Equating $n + 1/a_1 = a_1 - 1/a_1$ gives
$$a_1 - n = \frac{2}{a_1}.$$
Since $a_1 \ge 2$ and $2/a_1 \in \mathbb Z_{>0}$, the unique solution is $a_1 = 2$, yielding $n = 1$ and $\rho = 3/2$. ∎

*Remark on $(0,1)$*: When $n = 0$, $c_0 = 0$ while $c_i \in (0, 1]$ for all $i \ge 1$, so $T_i(x)$ has no uniform lower bound $\ge 1$ (near $0^+$, $c_1 = 1/a_1 \to 0$ and $T_1 \approx 1/T_2$ oscillates). The uniform contraction constant of Lemma A($n$) does not apply, and $(0,1)$ must be partitioned by $a_1$ as in $(1,2)$.
