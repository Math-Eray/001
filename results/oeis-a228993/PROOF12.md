# OEIS A229350 / A228993 (Interval $(1,2)$): Proof of $L(x) = 3/2$

**Status (Round 20, Route R3 complete)**:
1. For **every point in $(1,2)\setminus\mathbb Q$ whose orbit stays irrational**, we have a pure hand proof with no D-type Diophantine condition: $f^n(x) \to 3/2^-$, entering the attracting basin $(4/3, 3/2)$ in $\le 2$ steps and thereafter converging geometrically with explicit contraction constant $\le 55/348 < 1/6$ and exact asymptotic ratio $1/20$.
2. **Unconditional co-countable theorem on all of $(1,2)$ (Corollary 12.6)**: By a pure hand proof, $f$ is **globally strictly injective** on all of $X_1 = (1,2)\setminus\mathbb Q$; hence **with neither Condition D nor Condition E**, $f^n(x) \to 3/2^-$ with asymptotic ratio $1/20$ holds for **all but at most countably many points in the entire interval $(1,2)$ (full Lebesgue measure 1)**.
3. The sole remaining open tail is ruling out those at most countably many orbits that might hit a rational (the $(1,2)$ version of Condition E); we prove the $(1,2)$ version of E-loc, exclude all 366 rationals with $q \le 200$ in the enclosure (`rigorous12.py`), and exhibit the rational depth-drop counterexample $77/53 \mapsto [1;2,43]$ (depth $4 \to 2$).

```
STATUS Lemma12.0: PROVED
STATUS Lemma12.1: PROVED (right side (3/2,2) enters (4/3,3/2) in 1 step)
STATUS Lemma12.2: PROVED (far left (1,4/3) enters (3/2,5/3) in 1 step, (4/3,3/2) in 2 steps)
STATUS Lemma12.3: PROVED (whole basin (4/3,3/2) self-maps with contraction <= 55/348)
STATUS Prop12.4: PROVED (exact asymptotic contraction ratio 1/20 as x -> 3/2^-)
STATUS Theorem12: PROVED (for all x in (1,2)\Q whose orbit stays irrational: f^n(x) -> 3/2^-)
STATUS Theorem12_Injective: PROVED (f is globally strictly injective on ALL of X_1 = (1,2)\Q)
STATUS Cor12_CoCountable: PROVED (unconditionally, with NO D or E assumption: f^n(x) -> 3/2^- for all but countably many x in the ENTIRE interval (1,2), full Lebesgue measure 1)
STATUS Lemma12_Eloc: PROVED (f(x) != f(rho^sigma) for x in I(b,N)\Q approaching rho in (1,2)\cap Q)
STATUS Lemma12_Efin: PROVED (computer-assisted, rigorous12.py — no rational with q<=200 in f(X_1), 366 candidates)
STATUS Lemma12_E: OPEN (rational-hit orbits; counterexamples: [1;2,N]->19/13, f^3(10/7)>3/2, depth drops 4->2 at 77/53->[1;2,43])
```

---

## 0. Notation

- $X_1 = (1,2)\setminus\mathbb Q$. For $x \in X_1$, write its simple continued fraction as $[a_0; a_1, a_2, \dots]$ ($a_0 = 1$, $a_i \ge 1$) with convergents $c_i = p_i/q_i$ ($c_0 = 1$, $c_1 = 1 + 1/a_1 \in (1,2]$).
- Tails $T_i(x) = G(c_i, c_{i+1}, \dots) = c_i + 1/T_{i+1}(x)$, with $f(x) = T_0(x) = 1 + 1/T_1(x)$.
- The two continued-fraction representations of $3/2$:
  - **Left representation**: $[1;2] = 3/2$ (depth 1), corresponding to the cylinder $I([1;2]) = [4/3, 3/2]$, whose irrationals have the form $[1;2,N,\dots] < 3/2$, with $f(3/2^-) = 1 + 1/T_{3/2} = 1 + 1/2 = 3/2$;
  - **Right representation**: $[1;1,1] = 3/2$ (depth 2), corresponding to the cylinder $I([1;1,1]) = [3/2, 5/3]$, whose irrationals have the form $[1;1,1,N,\dots] > 3/2$, with $f(3/2^+) = 1 + 1/(2 + 1/2) = 7/5$.

---

## Lemma 12.0 (Well-Definedness and Monotone Invariant Tail Interval) — **PROVED**

1. For every $x \in X_1$, all $c_i \in [1,2]$ (and $c_i \in (1,2]$ for $i \ge 1$), so $T_i(x)$ converges and $T_i(x) \in (1, 3]$.
2. **Invariant interval principle**: Suppose there exist $k \ge 0$ and $0 < \ell \le h$ such that $c_i \in [\ell, h]$ for all $i \ge k$. Define recursively
   $$A_0 = \ell,\quad B_0 = h + \frac{1}{\ell},\qquad A_{m+1} = \ell + \frac{1}{B_m},\quad B_{m+1} = h + \frac{1}{A_m}.$$
   Then $T_i(x) \in [A_m, B_m]$ for all $m \ge 0$ and all $i \ge k$. Moreover, $(A_m)$ is non-decreasing and $(B_m)$ is non-increasing, converging to the unique positive solution $(A^*, B^*)$ of $A^* = \ell + 1/B^*$, $B^* = h + 1/A^*$:
   $$A^* = \frac{\ell + \sqrt{\ell^2 + 4\ell/h}}{2},\qquad B^* = \frac{h}{\ell}A^*,$$
   and $T_i(x) \in [A^*, B^*]$ for all $i \ge k$. If in addition $c_i > \ell$ (resp. $c_i < h$) strictly for all $i \ge k$, then $T_i(x) > A^*$ (resp. $T_i(x) < B^*$).

*Proof.* Part 1 is identical to `PROOF.md` Lemma 0 (Seidel–Stern theorem). Part 2 follows by induction on $m$: for $m = 0$, $T_{i+1} > c_{i+1} \ge \ell$ gives $T_i = c_i + 1/T_{i+1} \in (\ell, h + 1/\ell) \subset [A_0, B_0]$. If $T_j \in [A_m, B_m]$ for all $j \ge k$, then for all $i \ge k$,
$$\ell + \frac{1}{B_m} \le c_i + \frac{1}{T_{i+1}} \le h + \frac{1}{A_m},$$
i.e., $T_i \in [A_{m+1}, B_{m+1}]$. Since $A_1 = \ell + 1/B_0 > \ell = A_0$ and $B_1 = h + 1/A_0 = B_0$, monotonicity gives $A_m \le A_{m+1} \le B_{m+1} \le B_m$, and passing to the limit yields $A^* = \ell + 1/B^*$, $B^* = h + 1/A^*$. Multiplying gives $A^*B^* = \ell B^* + 1 = h A^* + 1$, so $B^* = (h/\ell)A^*$, whence $(A^*)^2 - \ell A^* - \ell/h = 0$, yielding the closed form. Strict inequalities follow immediately from $T_i = c_i + 1/T_{i+1}$ with $T_{i+1} \in [A^*, B^*]$. ∎

*Corollary (Uniform tail lower bound on $(1,2)$).* Taking $k = 1, \ell = 1, h = 2$ gives, for all $x \in X_1$ and $i \ge 1$,
$$T_i(x) \ge \frac{1+\sqrt{3}}{2} > \frac{4}{3}.$$
(Since $3 + 3\sqrt{3} > 8 \iff 27 > 25$.)

---

## Lemma 12.1 (One-Step Entry from the Right: $a_1 = 1$) — **PROVED**

For every $x \in (3/2, 2)\setminus\mathbb Q$,
$$f(x) \in \left[\frac{53}{38},\; \frac{129}{91}\right] \subset \left(\frac{4}{3},\; \frac{3}{2}\right).$$

*Proof.* Here $a_1(x) = 1$, $c_0 = 1$, $c_1 = 2$, $c_2 = [1;1,a_2] = (2a_2+1)/(a_2+1) \in [3/2, 2)$. Since convergents alternate around $x \in (c_2, c_1)$, we have $c_i \in [3/2, 2]$ for all $i \ge 2$.
Applying Lemma 12.0 with $k = 2, \ell = 3/2, h = 2$:
- $A_0 = 3/2$, $B_0 = 2 + 2/3 = 8/3$;
- $A_1 = 3/2 + 3/8 = 15/8$, $B_1 = 2 + 8/15 = 38/15$.

Hence $T_2(x) \in [15/8, 38/15]$, so
$$T_1(x) = 2 + \frac{1}{T_2(x)} \in \left[2 + \frac{15}{38},\; 2 + \frac{8}{15}\right] = \left[\frac{91}{38},\; \frac{38}{15}\right],$$
and therefore
$$f(x) = 1 + \frac{1}{T_1(x)} \in \left[1 + \frac{15}{38},\; 1 + \frac{38}{91}\right] = \left[\frac{53}{38},\; \frac{129}{91}\right].$$
Directly, $\frac{53}{38} - \frac{4}{3} = \frac{7}{114} > 0$ and $\frac{3}{2} - \frac{129}{91} = \frac{15}{182} > 0$. ∎

---

## Lemma 12.2 (Two-Step Entry from the Far Left: $a_1 \ge 3$) — **PROVED**

For every $x \in (1, 4/3)\setminus\mathbb Q$,
$$f(x) \in \left(\frac{3}{2},\; \frac{5}{3}\right) \subset \left(\frac{3}{2},\; 2\right).$$
In particular, if $f(x) \notin \mathbb Q$, then Lemma 12.1 gives $f^2(x) \in [53/38, 129/91] \subset (4/3, 3/2)$.

*Proof.* Here $a_1(x) \ge 3$, $c_0 = 1$, $c_1 = 1 + 1/a_1 \in (1, 4/3]$. Since $c_0 < c_2 < \dots < x < \dots < c_3 < c_1 \le 4/3$, we have $1 < c_i < c_1 \le 4/3$ strictly for all $i \ge 2$.
In Lemma 12.0 with $k = 2, \ell = 1, h = 4/3$, the exact fixed point is rational:
$$A^* = \frac{1 + \sqrt{1 + 4\cdot\frac{3}{4}}}{2} = \frac{3}{2},\qquad B^* = \frac{4}{3}\cdot\frac{3}{2} = 2.$$
Since $1 < c_i < 4/3$ strictly for all $i \ge 2$, the strict part of Lemma 12.0 gives $T_i(x) \in (3/2, 2)$ for all $i \ge 2$, in particular $T_2(x) \in (3/2, 2)$. With $c_1 \in (1, 4/3]$,
$$T_1(x) = c_1 + \frac{1}{T_2(x)} > 1 + \frac{1}{2} = \frac{3}{2},\qquad T_1(x) = c_1 + \frac{1}{T_2(x)} < \frac{4}{3} + \frac{2}{3} = 2.$$
Hence $f(x) = 1 + 1/T_1(x) \in (1 + 1/2,\; 1 + 2/3) = (3/2, 5/3)$. ∎

---

## Lemma 12.3 (Full-Basin Self-Map and Geometric Contraction on $(4/3, 3/2)$: $a_1 = 2$) — **PROVED**

For every $x \in (4/3, 3/2)\setminus\mathbb Q$, we have $f(x) \in (4/3, 3/2)$ and
$$0 < \frac{3}{2} - f(x) \le \frac{55}{348}\left(\frac{3}{2} - x\right) < \frac{1}{6}\left(\frac{3}{2} - x\right).$$

*Proof.* Here $a_1(x) = 2$, $c_0 = 1$, $c_1 = 3/2$. Let $N = a_2(x) \ge 1$; then
$$c_2 = [1; 2, N] = \frac{3N+1}{2N+1} \in \left[\frac{4}{3},\; \frac{3}{2}\right),\qquad \Delta := \frac{3}{2} - c_2 = \frac{1}{2(2N+1)} > 0.$$
By alternating bracketing of convergents, $c_2 \le c_i < c_1 = 3/2$ for all $i \ge 2$, so $c_i \in [4/3, 3/2)$ and $|c_i - 3/2| \le \Delta$ for all $i \ge 2$.

**Step 1 (Uniform tail lower bound).** Apply Lemma 12.0 with $k = 2, \ell = 4/3, h = 3/2$:
- $A_0 = 4/3$, $B_0 = 3/2 + 3/4 = 9/4$;
- $A_1 = 4/3 + 4/9 = 16/9$, $B_1 = 3/2 + 9/16 = 33/16$;
- $A_2 = 4/3 + 16/33 = 60/33 = 20/11$.

Thus $T_i(x) \in [20/11, 33/16]$ for all $i \ge 2$, whence
$$\frac{1}{2 T_i(x)} \le \frac{11}{40}\qquad (\forall i \ge 2).$$

**Step 2 (Tail deviation $\delta_i := T_i(x) - 2$).** Using $2 = 3/2 + 1/2$, for every $i \ge 2$,
$$\delta_i = T_i - 2 = \left(c_i - \frac{3}{2}\right) + \left(\frac{1}{T_{i+1}} - \frac{1}{2}\right) = \left(c_i - \frac{3}{2}\right) - \frac{\delta_{i+1}}{2 T_{i+1}}.$$
Set $M := \sup_{i \ge 2}|\delta_i|$ ($M < \infty$ since $T_i \in [20/11, 33/16]$). Then for every $i \ge 2$,
$$|\delta_i| \le \left|c_i - \frac{3}{2}\right| + \frac{1}{2T_{i+1}}|\delta_{i+1}| \le \Delta + \frac{11}{40}M.$$
Taking the supremum on the left gives $M \le \Delta + \frac{11}{40}M$, i.e., $M \le \frac{40}{29}\Delta$.
In particular, at $i = 2$ (since $c_2 - 3/2 = -\Delta$ and $|\delta_3| \le M \le \frac{40}{29}\Delta$):
$$\delta_2 = -\Delta - \frac{\delta_3}{2 T_3} \le -\Delta + \frac{11}{40}\cdot\frac{40}{29}\Delta = -\frac{18}{29}\Delta < 0,$$
while also
$$-\delta_2 \le \Delta + \frac{11}{29}\Delta = \frac{40}{29}\Delta.$$

**Step 3 (Contraction and self-mapping).** From $\delta_2 < 0$ we get $T_2 = 2 + \delta_2 < 2$, hence $T_1 = \frac{3}{2} + \frac{1}{T_2} > 2$.
Algebraically,
$$\frac{3}{2} - f(x) = \frac{1}{2} - \frac{1}{T_1} = \frac{T_1 - 2}{2 T_1} = \frac{\frac{1}{T_2} - \frac{1}{2}}{2 T_1} = \frac{2 - T_2}{4 T_1 T_2} = \frac{-\delta_2}{4 T_1 T_2}.$$
Since $-\delta_2 > 0$, we immediately have $f(x) < 3/2$. Substituting $T_1 > 2$, $T_2 \ge 20/11$, and $-\delta_2 \le \frac{40}{29}\Delta$ yields
$$0 < \frac{3}{2} - f(x) \le \frac{\frac{40}{29}\Delta}{4 \cdot 2 \cdot \frac{20}{11}} = \frac{11}{116}\Delta.$$
Finally, replace $\Delta$ by $\frac{3}{2} - x$: since $x \in I([1;2,N]) = \left[\frac{3N+1}{2N+1}, \frac{3N+4}{2N+3}\right]$ and $N \ge 1$,
$$\frac{3}{2} - x \ge \frac{3}{2} - \frac{3N+4}{2N+3} = \frac{1}{2(2N+3)} = \frac{2N+1}{2N+3}\Delta \ge \frac{3}{5}\Delta,$$
so $\Delta \le \frac{5}{3}\left(\frac{3}{2} - x\right)$. Substituting back gives
$$0 < \frac{3}{2} - f(x) \le \frac{11}{116}\cdot\frac{5}{3}\left(\frac{3}{2} - x\right) = \frac{55}{348}\left(\frac{3}{2} - x\right) < \frac{1}{6}\left(\frac{3}{2} - x\right).$$
In particular, since $x > 4/3$ implies $\frac{3}{2} - x < \frac{1}{6}$, we have $f(x) > \frac{3}{2} - \frac{55}{2088} > \frac{4}{3}$, so $f(x) \in (4/3, 3/2)$. ∎

---

## Proposition 12.4 (Exact Asymptotic Contraction Ratio $1/20$) — **PROVED**

As $x \in (4/3, 3/2)\setminus\mathbb Q$ approaches $(3/2)^-$ (equivalently $N = a_2(x) \to \infty$),
$$\lim_{x\to (3/2)^-,\, x\in X_1} \frac{\frac{3}{2} - f(x)}{\frac{3}{2} - x} = \frac{1}{20}.$$
In particular, once inside $(4/3, 3/2)$, $a_2(f(x)) / a_2(x) \to 20$.

*Proof.* Continuing with the notation of Lemma 12.3, for every $i \ge 2$ we have $c_i \in I([1;2,N]) = \left[\frac{3N+1}{2N+1}, \frac{3N+4}{2N+3}\right]$, so
$$\frac{2N+1}{2N+3}\Delta \le \frac{3}{2} - c_i \le \Delta,\qquad \frac{2N+1}{2N+3}\Delta \le \frac{3}{2} - x \le \Delta.$$
Write $c_i - \frac{3}{2} = -\Delta + r_i$ with $0 \le r_i \le \frac{2}{2N+3}\Delta$.
By Step 2 of Lemma 12.3, $|\delta_i| \le \frac{40}{29}\Delta = O(N^{-1})$, so $T_i = 2 + \delta_i$ satisfies
$$\left|\frac{1}{2 T_{i+1}} - \frac{1}{4}\right| = \frac{|\delta_{i+1}|}{4 T_{i+1}} \le \frac{\frac{40}{29}\Delta}{4\cdot\frac{20}{11}} = \frac{11}{58}\Delta.$$
Set $e_i := \delta_i + \frac{4}{5}\Delta$ (noting $-\frac{4}{5}\Delta = -\Delta - \frac{-\frac{4}{5}\Delta}{4}$). Substituting into $\delta_i = -\Delta + r_i - \frac{\delta_{i+1}}{2T_{i+1}}$ gives
$$e_i = r_i - \left(\frac{1}{2T_{i+1}} - \frac{1}{4}\right)\delta_{i+1} - \frac{1}{4}e_{i+1}.$$
Letting $E := \sup_{i \ge 2}|e_i|$,
$$E \le \frac{2}{2N+3}\Delta + \frac{11}{58}\cdot\frac{40}{29}\Delta^2 + \frac{1}{4}E \implies E \le \frac{4}{3}\left(\frac{2}{2N+3} + \frac{220}{841}\Delta\right)\Delta = O(N^{-1})\Delta.$$
Hence $-\delta_2 = \left(\frac{4}{5} + O(N^{-1})\right)\Delta$. Since $T_2 = 2 + O(N^{-1})$, $T_1 = 2 + O(N^{-1})$, and $\Delta = (1 + O(N^{-1}))\left(\frac{3}{2}-x\right)$, substituting into $\frac{3}{2} - f(x) = \frac{-\delta_2}{4 T_1 T_2}$ gives
$$\frac{\frac{3}{2} - f(x)}{\frac{3}{2} - x} = \frac{\frac{4}{5} + O(N^{-1})}{4\cdot 2\cdot 2 + O(N^{-1})} = \frac{1}{20} + O(N^{-1}) \xrightarrow{N\to\infty} \frac{1}{20}.$$
From $\frac{3}{2} - x = \frac{1}{2(2a_2(x) + O(1))}$ it follows immediately that $a_2(f(x)) / a_2(x) \to 20$. ∎

---

## Theorem 12 (Global Universality for Irrational-Staying Orbits on $(1,2)$) — **PROVED**

Let $x \in (1,2)\setminus\mathbb Q$ be such that its entire orbit stays irrational ($f^n(x) \in X_1$ for all $n \ge 0$). Then:
1. $f^n(x) \in (4/3, 3/2)$ for all $n \ge 2$;
2. $0 < \frac{3}{2} - f^n(x) \le \left(\frac{55}{348}\right)^{n-2}\left(\frac{3}{2} - f^2(x)\right)$ for all $n \ge 2$;
3. $\lim_{n\to\infty} f^n(x) = \frac{3}{2}$, with exact asymptotic ratio $\lim_{n\to\infty} \frac{\frac{3}{2} - f^{n+1}(x)}{\frac{3}{2} - f^n(x)} = \frac{1}{20}$.

*Proof.* Every $x \in X_1$ lies in $(1,4/3)$, $(4/3,3/2)$, or $(3/2,2)$:
- If $x \in (4/3, 3/2)$, induction with Lemma 12.3 gives $f^n(x) \in (4/3, 3/2)$ for all $n \ge 0$;
- If $x \in (3/2, 2)$, Lemma 12.1 gives $f(x) \in (4/3, 3/2)$, and Lemma 12.3 applies for all $n \ge 1$;
- If $x \in (1, 4/3)$, Lemma 12.2 gives $f(x) \in (3/2, 2)$; since $f(x) \notin \mathbb Q$, Lemma 12.1 gives $f^2(x) \in (4/3, 3/2)$.

Thus in all cases $f^2(x) \in (4/3, 3/2)\cap X_1$. Iterating Lemma 12.3 for $n \ge 2$ yields (1), (2), and $f^n(x) \to (3/2)^-$, and Proposition 12.4 gives the asymptotic ratio $1/20$ in (3). ∎

## Theorem 12.5 (Global Strict Injectivity of $f$ on All of $X_1 = (1,2)\setminus\mathbb Q$) — **PROVED**

$f$ is strictly injective on all of $X_1 = (1, 2)\setminus\mathbb Q$.

*Proof.* First verify that the images of the three main branches are pairwise strictly disjoint:
- By Lemma 12.1, $f((3/2,2)\setminus\mathbb Q) \subset [53/38,\, 129/91]$;
- By Lemma 12.3, for $x \in (4/3,3/2)\setminus\mathbb Q$ we have $\frac{3}{2} - f(x) < \frac{55}{348}\cdot\frac{1}{6} = \frac{55}{2088}$, so $f((4/3,3/2)\setminus\mathbb Q) \subset (\frac{3077}{2088},\, \frac{3}{2})$;
- By Lemma 12.2, $f((1,4/3)\setminus\mathbb Q) \subset (\frac{3}{2},\, \frac{5}{3})$.

Since $\frac{129}{91} < \frac{3077}{2088} < \frac{3}{2} < \frac{5}{3}$ (as $129\times 2088 = 269352 < 280007 = 91\times 3077$), the three main branch images are pairwise disjoint. We now prove injectivity on each branch:

**Branches 1 and 2 ($(4/3,3/2)\setminus\mathbb Q$ and $(3/2,2)\setminus\mathbb Q$).** Let $x \ne y$ lie in the same branch; they share $a_0, a_1$. Take the smallest $k \ge 2$ with $N := a_k(x) < M := a_k(y)$, and set $p = (a_0,\dots,a_{k-1})$, $u_r := [p; r]$.
Since $u_r - u_{r+1} = (-1)^{k-1}/\big((rq_{k-1}+q_{k-2})((r+1)q_{k-1}+q_{k-2})\big)$, the sequence $(u_r)$ is strictly monotone with strictly decreasing step sizes $|u_r - u_{r+1}|$.
For all $j \ge k$, $c_j(x) \in I(p,N) = \operatorname{hull}(u_N, u_{N+1})$ and $c_j(y) \in I(p,M) = \operatorname{hull}(u_M, u_{M+1})$, hence:
- **Same sign**: for all $j \ge k$, $\Delta c_j = c_j(x) - c_j(y)$ has the same sign as $\Delta c_k = u_N - u_M \ne 0$ (or is 0);
- **Size bound**: $|\Delta c_j| \le |u_N - u_{M+1}| = |u_N - u_M| + |u_M - u_{M+1}| < |u_N - u_M| + |u_N - u_{N+1}| \le 2|\Delta c_k|$.

On $(4/3,3/2)\setminus\mathbb Q$, Lemma 12.3 gives $T_j \ge 20/11$ ($j \ge 2$), so $\lambda := (11/20)^2 = 121/400 < 1/3$. Letting $D := \sup_{j \ge k+1}|\Delta T_j| < \infty$, $\Delta T_j = \Delta c_j - \frac{\Delta T_{j+1}}{T_{j+1}(x)T_{j+1}(y)}$ gives $D \le \frac{2}{1-\lambda}|\Delta c_k| = \frac{800}{279}|\Delta c_k|$, whence $|\Delta T_k| \ge (1 - \lambda\frac{2}{1-\lambda})|\Delta c_k| = \frac{37}{279}|\Delta c_k| > 0$.
On $(3/2,2)\setminus\mathbb Q$, Lemma 12.1 gives $T_j \ge 15/8$ ($j \ge 2$), $\lambda = 64/225 < 1/3$, yielding $|\Delta T_k| \ge \frac{33}{161}|\Delta c_k| > 0$. By injectivity of $\Phi_k$, $f(x) \ne f(y)$.

**Branch 3 ($(1,4/3)\setminus\mathbb Q$, $a_1 \ge 3$).** For any integer $N \ge 1$, set $\ell_N = 1 + \frac{1}{N+1} = \frac{N+2}{N+1}$ and $h_N = 1 + \frac{1}{N} = \frac{N+1}{N}$. For $x \in I(1, N)\setminus\mathbb Q$, $c_i(x) \in [\ell_N, h_N]$ for all $i \ge 2$, so Lemma 12.0 gives $T_i(x) \in [A^*(N), B^*(N)]$, where
$$A^*(N) = \frac{\ell_N + \sqrt{S_N}}{2},\quad B^*(N) = \frac{h_N + \sqrt{R_N}}{2},\qquad S_N := \ell_N^2 + 4\frac{\ell_N}{h_N},\quad R_N := h_N^2 + 4\frac{h_N}{\ell_N}.$$
Direct algebraic simplification (for all integers $N \ge 1$):
$$S_{N+1} = \left(1+\frac{1}{N+2}\right)^2 + 4\left(1-\frac{1}{(N+2)^2}\right) = 5 + \frac{2N+1}{(N+2)^2} > 5,$$
$$R_N = \left(1+\frac{1}{N}\right)^2 + 4\left(1+\frac{1}{N(N+2)}\right) > 5.$$
Hence $\sqrt{S_{N+1}} > \sqrt{5}$ and $\sqrt{R_N} > \sqrt{5}$ for all $N \ge 1$, and since $\ell_{N+1}, h_N > 1$,
$$A^*(N+1) > \varphi := \frac{1+\sqrt{5}}{2},\qquad B^*(N) > \varphi\qquad (\forall N \ge 1).$$
In particular, for every $x \in (1,4/3)\setminus\mathbb Q$ ($a_1 \ge 3$) and all $i \ge 2$, $T_i(x) \ge A^*(a_1) > \varphi$.

- **Subcase 3a (same $a_1(x) = a_1(y) = N \ge 3$, first disagreement $k \ge 2$)**: Without loss of generality $\Delta c_k > 0$; by the same-sign and size bounds above, $0 \le \Delta c_j < 2\Delta c_k$ for all $j \ge k$. Set $\lambda_j := \frac{1}{T_j(x)T_j(y)} \in (0, \varphi^{-2})$. Expanding $\Delta T_j = \Delta c_j - \lambda_{j+1}\Delta T_{j+1}$ to $2M$ levels gives
  $$\Delta T_k = \Delta c_k + \sum_{m=1}^{M-1}\!\Big(\prod_{i=1}^{2m}\lambda_{k+i}\Big)\Delta c_{k+2m} - \sum_{m=0}^{M-1}\!\Big(\prod_{i=1}^{2m+1}\lambda_{k+i}\Big)\Delta c_{k+2m+1} + \Big(\prod_{i=1}^{2M}\lambda_{k+i}\Big)\Delta T_{k+2M}.$$
  Every term in the first sum is $\ge 0$, and the remainder has absolute value $\le 3\varphi^{-4M} \to 0$ as $M \to \infty$. Bounding $\lambda_i < \varphi^{-2}$ and $\Delta c_j \le 2\Delta c_k$ in the second sum and letting $M \to \infty$, using $\varphi^2 - \varphi^{-2} = \sqrt{5}$, gives
  $$\Delta T_k \ge \Delta c_k - 2\Delta c_k\sum_{m=0}^{\infty}\varphi^{-2(2m+1)} = \left(1 - \frac{2}{\varphi^2 - \varphi^{-2}}\right)\Delta c_k = \left(1 - \frac{2}{\sqrt{5}}\right)\Delta c_k > 0.$$
  By injectivity of $\Phi_k$, $f(x) \ne f(y)$.

- **Subcase 3b (different $a_1$: $3 \le N < M$)**: It suffices to show that adjacent $T_1$ intervals are strictly separated, i.e., $h_N + 1/B^*(N) > h_{N+1} + 1/A^*(N+1)$ for all $N \ge 1$, equivalently
  $$\frac{B^*(N) - A^*(N+1)}{A^*(N+1)\,B^*(N)} < \frac{1}{N(N+1)}.$$
  Computing $R_N - S_{N+1}$ exactly:
  $$R_N - S_{N+1} = (h_N^2 - \ell_{N+1}^2) + 4\left(\frac{1}{N(N+2)} + \frac{1}{(N+2)^2}\right) = \frac{2}{N(N+2)}\left(6 + \frac{1}{N} - \frac{3}{N+2}\right) \le \frac{12}{N(N+2)},$$
  using $\frac{1}{N} - \frac{3}{N+2} = \frac{2-2N}{N(N+2)} \le 0$ for all $N \ge 1$. Combined with $h_N - \ell_{N+1} = \frac{2}{N(N+2)}$ and $\sqrt{R_N} + \sqrt{S_{N+1}} > 2\sqrt{5}$,
  $$B^*(N) - A^*(N+1) = \frac{h_N - \ell_{N+1}}{2} + \frac{R_N - S_{N+1}}{2(\sqrt{R_N} + \sqrt{S_{N+1}})} < \left(1 + \frac{3}{\sqrt{5}}\right)\frac{1}{N(N+2)}.$$
  Since $A^*(N+1)B^*(N) > \varphi^2 = \frac{3+\sqrt{5}}{2}$ and $1 + \frac{3}{\sqrt{5}} < \frac{3+\sqrt{5}}{2} \iff 2\sqrt{5}+6 < 3\sqrt{5}+5 \iff 1 < \sqrt{5}$, we get for all $N \ge 1$:
  $$\frac{B^*(N) - A^*(N+1)}{A^*(N+1)\,B^*(N)} < \frac{1}{N(N+2)} < \frac{1}{N(N+1)}.$$
  By induction, $T_1(x) > T_1(y)$ for all $3 \le N < M$, so $f(x) < f(y)$.

Therefore $f$ is globally strictly injective on all of $X_1 = (1,2)\setminus\mathbb Q$. ∎

## Corollary 12.6 (Unconditional Co-Countable Convergence Theorem on All of $(1,2)$) — **PROVED**

**With no unproven assumptions (neither Condition D nor Condition E)**: there exists an at most countable set $S \subset (1, 2)$ such that for every $x \in (1, 2)\setminus S$, the entire orbit stays irrational and
$$f^n(x) \in \left(\frac{4}{3}, \frac{3}{2}\right)\quad (\forall n \ge 2),\qquad \lim_{n\to\infty} f^n(x) = \frac{3}{2}^-,\qquad \lim_{n\to\infty}\frac{\frac{3}{2} - f^{n+1}(x)}{\frac{3}{2} - f^n(x)} = \frac{1}{20}.$$
In particular, the universality of OEIS A229350 holds unconditionally on $(1,2)$ with full Lebesgue measure 1.

*Proof.* By Theorem 12.5, $f|_{X_1}$ is strictly injective, so for every $n \ge 1$ the preimage $S_n = \{x \in X_1 : f^n(x) \in \mathbb Q\}$ is at most countable. Setting $S = ((1,2)\cap\mathbb Q) \cup \bigcup_{n \ge 1} S_n$, the set $S$ is at most countable and every $x \in (1,2)\setminus S$ has its entire orbit in $X_1$, so Theorem 12 applies directly. ∎

---

## Rational-Point Isolation: $(1,2)$ Version of Condition E

### 1. Why Neither (A$'$) Nor "Rational Depth Growth" Covers Rationals in $(1,2)$

For a finite continued fraction $y = [1; 2, N] \in (4/3, 3/2)\cap\mathbb Q$ (depth 2), even though $y \to (3/2)^-$ as $N \to \infty$, truncation removes the $1/T_3$ tail:
$$f([1;2,N]) = 1 + \frac{1}{\frac{3}{2} + \frac{2N+1}{3N+1}} \xrightarrow{N\to\infty} 1 + \frac{1}{\frac{3}{2} + \frac{2}{3}} = \frac{19}{13} \approx 1.461538.$$
Thus low-depth rationals arbitrarily close to $3/2^-$ jump back near $19/13$ and **do not contract**; even worse:
- $y = 10/7 = [1;2,3] \in (4/3,3/2)$ reaches $f^3(10/7) \approx 1.50836 > 3/2$ after 3 steps, escaping the left attracting basin;
- **$y = 77/53 = [1;2,4,1,4]$ (depth 4) maps to $f(77/53) = 130/87 = [1;2,43]$ (depth drops from 4 to 2!)**, with $\operatorname{depth}(f^2(77/53)) = 4$, showing that CF depth is not monotone along rational orbits (among the 19,023 rationals with $q \le 250$, 29 satisfy $\operatorname{depth}(f(r)) < \operatorname{depth}(r)$).

Hence upgrading Corollary 12.6 from "all but countably many $x \in (1,2)$" to "**every** irrational $x \in (1,2)$" requires excluding those at most countably many rational-hitting orbits (the $(1,2)$ version of Condition E), which is the same independent open problem as Condition E in $(3,4)$.

### 2. $(1,2)$ Version of Lemma E-loc — **PROVED**

Let $\rho = [b_0;\dots,b_m] \in (1,2)\cap\mathbb Q$ ($m \ge 1$) and let $\sigma$ be the side of the cylinder $I(b)$. For every $x \in X_1$ starting with $b$, $f(x) \ne f(\rho^\sigma)$.

*Proof.* As in `PROOF.md` E-loc, it suffices to show $T_{m+1}(x) \ne T_\rho$. Set $\delta_i = T_i(x) - T_\rho$ ($i > m$) and $\Delta = |c_{m+1} - \rho| > 0$; then $|c_j - \rho| \le \Delta$ for all $j > m$.
By the Corollary to Lemma 12.0, $T_j(x) > 4/3$ for all $j \ge 1$; since $\rho > 1$, $T_\rho = (\rho + \sqrt{\rho^2+4})/2 > (1+\sqrt{5})/2 = \varphi > 8/5$ (as $125 > 121$). Hence
$$\frac{1}{T_{i+1}(x) T_\rho} < \frac{3}{4}\cdot\frac{5}{8} = \frac{15}{32} < \frac{1}{2}.$$
Letting $M = \sup_{i > m}|\delta_i| < \infty$, $\delta_i = (c_i - \rho) - \delta_{i+1}/(T_{i+1}T_\rho)$ gives $M \le \Delta + \frac{15}{32}M$, so $M \le \frac{32}{17}\Delta$.
Thus at $i = m+1$:
$$|\delta_{m+1}| \ge \Delta - \frac{15}{32}\cdot\frac{32}{17}\Delta = \frac{2}{17}\Delta > 0.$$
Hence $T_{m+1}(x) \ne T_\rho$, and injectivity of the Möbius map yields $f(x) \ne f(\rho^\sigma)$. ∎

### 3. $(1,2)$ Version of E-fin (Computer-Assisted)

`rigorous12.py` independently verifies Lemmas 12.1–12.3 via `mpmath.iv` interval arithmetic and combines the $(1,2)$ version of E-loc (handling 10 Pythagorean one-sided rational limits such as $3/2 = f(3/2^-)$ and $7/5 = f(3/2^+)$) to prove rigorously that none of the 366 in-enclosure rationals with denominator $q \le 200$ lies in $f(X_1)$.
