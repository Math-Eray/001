# NOTES: A228993 Computation Notes (v3, rebuilt 2026-11-30)

All numbers here are reproducible via `python3 verify.py` (mpmath, 220-digit precision, ~35 s).
An earlier informal version cited a "diameter table" ($6.4\times 10^{-2}$ at $k=1$, $9.8\times 10^{-7}$ at $k=4$, "40× shrinkage per step");
that table **had no reproducible code** and disagrees with the table below — **use the table below as authoritative**.

## 1. Limit and Convergence

$L = L(\pi) = 3.276503385014424463138697235\ldots$; at 220-digit precision $f(L) - L = 0$.

| Start | $\lvert f^n(x)-L\rvert$, $n=1..5$ |
|---|---|
| $\pi$ | 0.0147, 2.1e-4, 1.7e-10, … |
| $\sqrt{11}$ | 3.8e-4, 1.7e-10, 9.8e-23, 1.8e-52, 6.8e-111 |
| $\sqrt{13}$ | 0.042, 6.4e-3, 3.6e-7, 8.5e-18, 1.7e-37 |
| $3.9+\delta$ | 0.041, 6.5e-3, 3.6e-7, 8.5e-18, 1.7e-37 |
| $3.01+\delta$ | 0.025, 3.0e-4, 1.7e-10, 9.8e-23, 1.8e-52 |

The log-error multiplies by roughly $2.2$ per step — **super-exponential** convergence, not linear.
Mechanism: Lemma A gives $|f(x)-L| \lesssim 9^{-k}|x-L|$ with $k \approx \log(1/|x-L|)/(2\log\gamma)$,
where $\gamma \approx 2.65$ is the convergent-denominator growth rate of $L$. Thus $|f(x)-L| \approx |x-L|^{1 + \log 9/(2\log\gamma)} \approx |x-L|^{2.1}$.
**This is the true version of "prefix doubling"**: what doubles is $\log(\text{distance})$, i.e., the log of the shared convergent denominator, not the count of partial quotients.

Limits on other intervals: $L(e) = 2.34840747027923\ldots$, $(4,5)$ gives $4.22347020820989\ldots$, $(5,6)$ gives $5.18565646992802\ldots$.

Partial quotients of $L$: `3; 3,1,1,1,1,1,1,4,3,1,1,14,1,16,2,8,3,16,1,2,2,1,1,1,1,1,15,3,1,1,3,2,1,26,7,4,68,2,1,…`,
max among the first 150 terms is 480 — looks like a "typical" real number.

## 2. Two Dead Ends (Both Have Counterexamples, `verify.py` §3, §5)

**v1: Prefix doubling by partial-quotient count is false.** There exist $x, y$ sharing 5 terms `[3,1,3,3,1]`,
while $f(x)$ and $f(y)$ share only 4 terms: `[3,4,3,1,874]` vs. `[3,4,3,1,873]`. Yet $|f(x)-f(y)| = 2.0\times 10^{-10}$, tiny.
The image landed near a large partial quotient, where differing by 1 in the partial quotient corresponds to a tiny distance. **The invariant must be distance or denominator, not term count.**

**v2: Euclidean contraction (Banach) is false.** $f$ is discontinuous at rationals:

| $r$ | $f(r^-)$ | $f(r^+)$ | Jump |
|---|---|---|---|
| 7/2 | 3.26556 | 3.23444 | 0.0311 |
| 10/3 | 3.27698 | 3.26476 | 0.0122 |
| 13/4 | 3.28304 | 3.27652 | 0.0065 |
| 36/11 | 3.2765097 | 3.2765034 | 6.3e-6 |

One-sided limits have the closed form $G(c_0,\dots,c_{m-1}, T_r)$ with $T_r = (r+\sqrt{r^2+4})/2$ (Lemma B).
The jump at $3 + 1/N$ is $\approx 0.03$ and **does not tend to 0 as $N \to \infty$**, accumulating at $3$. Fortunately these points are far from $L$.

## 3. Control Experiment on $(1,2)$ with $\varphi$: Straddling Stall

$f(3/2^-) = 3/2$ (exact), $f(3/2^+) = 7/5$. Here $3/2$ is trapped between its two one-sided images; iterates stay trapped near $3/2$,
partial quotients grow by ~20× per step ($25, 505, 10102, \dots$), and convergence slows to geometric speed.
In $(1,2)$, $c_i \ge 1$, so Lemma A's factor $9$ degenerates to $1$, giving no contraction from Lemma A alone.
**This confirms that the obstruction in `PROOF.md` §5 is a genuine phenomenon**, which merely does not occur numerically in $(3,4)$.

## 4. Margins of the Chain Condition (PROOF Lemma D)

$\rho_{k+1}/\varepsilon_k$ (where $\rho_{k+1}$ is the distance from $L$ to the boundary of the depth-$(k+1)$ cylinder, and $\varepsilon_k$ is Lemma A's bound):

| $k$ | 0 | 1 | 2 | 3 | 5 | 10 | 20 | 50 | 100 |
|---|---|---|---|---|---|---|---|---|---|
| Margin | **0.21** | 7.96 | 68.5 | 572 | 2.3e4 | 1.0e9 | 5e18 | 1.1e46 | 2.3e95 |

Only $k = 0$ fails, corresponding to $f(X)$ straddling $13/4$; after step 2 everything enters $I(3,3,1)$ (Lemma C).

Sampled $\operatorname{diam} f(I_k(L))$ (where $I_k$ is the depth-$k$ cylinder of $L$):

| $k$ | $q_k$ | $\lvert I_k\rvert$ | diam (sampled) | Lemma A bound |
|---|---|---|---|---|
| 0 | 1 | 1 | 6.8e-2 | 0.125 |
| 1 | 3 | 8.3e-2 | 4.8e-4 | 1.2e-3 |
| 2 | 4 | 3.6e-2 | 1.6e-5 | 5.5e-5 |
| 3 | 7 | 1.3e-2 | 4.7e-7 | 2.2e-6 |
| 4 | 11 | 5.1e-3 | 1.4e-8 | 9.6e-8 |
| 8 | 217 | 1.7e-5 | 2.0e-15 | 5.1e-14 |

On levels with partial quotient 1, each level shrinks by ~33×, close to $L^2\varphi^2 \approx 28$.

## 5. Extra Term at Rationals (PROOF Lemma E)

$f(r)$ differs from $f(r^\pm)$, e.g. $f(7/2) = 23/7$. For a rational point $y$, Lemma A picks up an extra term $\tfrac13 9^{-m}$.
At $k = 16, 35\text{--}41, 45, 49, \dots$, this term exceeds the cylinder margin. Hence one must separately prove that irrational orbits do not hit rationals (Lemma E).

## Round 2 (2026-11-30)

- Exact orbits of rational starting points also converge super-exponentially to $L$: for $7/2$, distances are $9.2\text{e-}3, 1.6\text{e-}3, 6.4\text{e-}8, 6.9\text{e-}19$; for $355/113$, step 4 is within $9.8\text{e-}23$ with a 48,727-digit denominator.
- D′ scan: no straddling rational in $(3,4)$ for $q \le 600$; closest is $1576/481$ ($3.9\text{e-}6$); control scan on $(1,2)$ finds precisely $3/2$.
- $\gamma_L = q_k^{1/k}$: $2.92$ at $k=50$, $3.52$ at $100$, $3.64$ at $150$, $3.29$ at $290$. Lévy's constant is $3.2758$ and $L = 3.2765$.
  The worst-case rational contraction ratio $(\gamma_L/L)^{2m}$ sits right at criticality. $L$ and Lévy's constant already differ in the 4th digit, so **there is no reason to think they are related**; it merely makes the worst-case bound fail.
- Proposition C0: $13/4 \notin f(X)$ proved; $23/7 \notin f(X)$ also proved (splitting by $a_1$, each branch contradicts $T_i \in [3, 13/3]$).

## Round 3 (2026-11-30)

- **Lemma C proved** by a short hand proof (`PROOF.md`). Step 1: $f(X) \subset [3.2308, 3.3095]$; Step 2: $f^2(X) \subset [465/142, 2643/805] = [3.274647, 3.283229] \subset C_2^\circ$ (corrected in Round 7: previously rounded up to $3.27465$, which was not a valid lower bound), using only $T_i \in [\ell, h + 1/\ell]$ and Proposition C0.
- `verify_rigorous.py` (interval arithmetic) independently verifies: outer enclosure of $f(X)$ has 763 intervals, hull $[3.23439, 3.30279]$; $f(X)$ has a gap $(3.2364, 3.2609)$ around $13/4$.
- Correction to Round 2: $13/4$ is not a limit point of $f(X)$, so no special exclusion is needed for interval arithmetic.
- The proof of Lemma C also holds for rationals, so the first two steps do not depend on E. Only D and E remain.

## Round 4 (2026-11-30): Bypassing D

- One-sided contraction: on each side of a rational $r$ of depth $s$, $f$ is a contraction centered at $f(r^\sigma)$ with slope $\le \frac94 9^{-s}$.
- If $f(r^\pm)$ lie on the same side of $r$ and $\mu_{\min} > \kappa_s \mu_{\max}$ (D″), straddling resolves in finitely many steps (Theorem R, currently a draft).
- However, D″ fails $\iff |L - r| \lesssim 9^{-2s}|I_{s-1}|$, whereas D fails $\iff |L - r| \lesssim 9^{-s}|I_{s-1}|$. The condition is only weaker by a $9^{-s}$ factor and remains an infinite Diophantine condition.
- Numerics: all rationals with $q \le 400$ are same-sided; tightest is $13/4$ (ratio/$\kappa = 2.41$).
- Assessment: the obstruction is stable; pause here per stopping criterion B.

## Round 5 (2026-11-30): Attacking Lemma E

- Correction: when $r^2 + 4$ is a rational square (Pythagorean type, e.g. $15/4, 91/30$), both $T_r$ and $f(r^\pm)$ are rational.
- Proved E-loc: as $x$ approaches $\rho$ from side $\sigma$, $f(x) \ne f(\rho^\sigma)$ because $|T_{m+1}(x) - T_\rho| \ge \frac78 |c_{m+1} - \rho|$.
- Proved E-meas: $\operatorname{meas}(f(X)) = 0$.
- Computer-assisted proof: no rational with denominator $\le 200$ lies in $f(X)$ (separate run to $q \le 300$: 66/66 excluded).
- Full E remains open: it is equivalent to a thin Cantor-like set containing no rationals; decidable for each rational individually, but no uniform argument found.

## Round 6 (2026-11-30): Literature Survey + Roadmap

- Literature: OEIS A228993 and the OEIS wiki "Convergents constant" (~2011) have no proof; $(1,2) \to 3/2$ has only Lichtblau's heuristic.
- Closest theory is piecewise contracting maps: CGMU (arXiv:1108.1501) Theorem 3.1 proves $d(\Lambda, \Delta) > 0 \implies$ attractor is a finite union of periodic orbits, but only for finitely many pieces, whereas our discontinuities are dense.
- Irrationality criteria (Tietze; Hančl et al., arXiv:1409.1511) do not apply: here $a_n \sim b_{n-1}b_n$.
- Measured: reduced convergent denominators of $f(x)$ grow like $\prod q_i \cdot L^n$ with no cancellation ($\pi$: at $n=30$, denominator $10^{275}$, error $10^{-33}$). Proving E via convergent approximation is definitely a dead end.
- Wrote `ROADMAP.md` (9 routes + criteria) and switched harness to route-based execution (`app_spec` v2, `ROUTE=` override).

## Round 7 (2026-11-30, Route A1)

- Wrote `chain_rigorous.py` (~3 s): for orbits whose first $n-1$ iterates are irrational, rigorously proves $f^n(x) \in C_{d_n}$ with $d_n = 3, 9, 17, 36, 73, 125, 245$ ($n = 2..8$), $\operatorname{diam} \le 3.4\times 10^{-267}$.
- Fixed two technical issues:
  - Replaced 40-step iteration for invariant intervals with the exact fixed-point formula (40 iterations lacked precision and stalled enclosure shrinkage).
  - Switched large partial quotients to geometric bisection (splitting one-by-one caused exponential piece blow-up).
- Abandoned the rational-inclusive version because every piece contains infinitely many low-depth rationals; handed off to the E routes.
- Correction: Lemma C's lower bound is $465/142 = 3.274647\ldots$; the earlier $3.27465$ was rounded up.
- Observation: $S_6$ straddles a depth-74 rational and still contracts on the next step — an explicit instance of "recoverable straddling".
- Separate run to $n = 10$: $\operatorname{diam} S_9 \le 6.1\times 10^{-505}$, $\operatorname{diam} S_{10} \le 1.9\times 10^{-829}$ (in that run $d_n$ was capped by CF length limit 400; limit raised to 4000).
- Next round: Route B (rigorize Theorem R).

## Round 8 (2026-11-30, Route B)

- Proved Lemma S: $|f(z) - f(\rho^\sigma)| \le \frac14 9^{-m}|z - \rho|$ (better constant than $\frac94$ in the draft; numerical max ratio 0.38).
- Completed rigorous proof of Theorem R (assuming E): by compactness pick a "persistently straddled" $r \in \{[p,j]\} \cup \{[p]\}$, then apply Lemma S at $[p]$ to handle all cases at once. Conditions become explicit $\mathrm D_0 + \mathrm D_R$, or $\mathrm D''$ under (H).
- Comparison with D: failure scale drops from $9^{-d}$ to $\le 27^{-d}$ (large $j$) or $81^{-d}$ (small $j$ with $\mathrm D''$), strictly weaker; involves only explicit numbers and finitely many checks per prefix, though infinitely many prefixes remain.
- Numerics: along $L^*$ prefixes for $d = 2..199$, min $\mathrm D_R$ ratio is $53.7$ ($d = 2$); min $\mathrm D_0$ is $0.0021|I_d|$.
- Route B marked DONE. Abandonment criterion ("D″ insufficient") triggered only partially when (H) fails, patched by $\mathrm D_R$ which remains strictly weaker than D. Next round: E3.

## Round 9 (2026-11-30, Route E3)

- Measurement: $\operatorname{depth}(f(z))/\operatorname{depth}(z) \ge 2.25$ across 4000 random rationals, median growing with depth; denominator of $f(z)$ scales like $(\prod q_i)^{1.1}$.
- Abandoned E3: a depth lower bound is equivalent to a partial-quotient upper bound for $f(z)$, which is a D-type Diophantine condition on explicit rationals, triggering the abandonment criterion.
- Side result (proved): Theorem R does not need E. For the set $A'_n$ of orbits staying irrational, nesting is independent of E and the §6.7 proof applies verbatim (Theorem R′). E only affects orbits hitting a rational, which by E-fin must have denominator $> 200$.
- Next round: C1 (bootstrap a partial-quotient bound from $L = f(L)$).

## Round 10 (2026-11-30, Route C1)

- Self-consistency IS informative: Proposition C1 (proved) gives $a_{s+1}(L) = \lfloor\hat\zeta_{s+1}\rfloor$, where $\hat\zeta$ is computed from the explicit quadratic irrational $f(r_s^\sigma)$ with error $\le \frac13 9^{-s}(\zeta + 1)$. Numerically exact for $s = 1..199$, actual relative error $\approx 0.07 L^{-2s}$.
- Equivalent form: $a_{s+1} \approx 3.84 / |T_{r_s} - t^*_s|$, where $t^*_s = \Phi_s^{-1}(r_s)$ is rational with denominator $\approx 10^{0.2 s^2}$.
- Abandoned: bounding $a_{s+1}$ requires a lower bound on $|T_r - t^*|$ beyond Liouville, which gives only $e^{-O(s^2)}$. Next round: C2 (weighted PCM theory).

## Round 11 (2026-11-30, Route C2)

- Read CGMU Theorem 3.1 proof (Lemma A.2: $d(\Lambda, \Delta) > 0$ gives a uniform margin, then finiteness of branches extracts a subsequence). Both steps fail here: discontinuities are dense and branches are countably infinite.
- Abstracted Theorem R into Theorem HPC: hierarchical contraction + one-sided contraction + weighted separation. Weighted separation is precisely $\mathrm D_0 + \mathrm D_R$.
- Abandoned C2: abstraction yields no new leverage. Next round: E2 (structure and congruences).

## Round 12 (2026-11-30, Route E2)

- Key observation: inverting a rational $r$ produces rational tails $T_i$ automatically, so "$f(x)$ rational $\implies$ tails rational" is a vacuous constraint. E is purely metric/dynamical.
- Cantor-set periodicity arguments fail: denominators multiply by $\sim q_i/\gcd^2$ each step, giving infinitely many states.
- Numerics: for $q \le 200$ candidates, exclusion branches die at depth 2–4 with no congruence pattern.
- Abandoned E2. Assessments of remaining routes C3 and E4 reported to user.

## Round 13 (2026-11-30, Direction 1: Ghost Fixed Points)

- Lemma G1: $f(\rho^\sigma)$ is rational $\iff \rho = T - 1/T$ with $T$ rational.
- Lemma G2: ghost equation $\iff T = s/t$ is a root of an explicit integer cubic, forcing $t \mid c$ and $s \mid d$.
- Numerics: $t \le 1200$ gives 817,164 candidates, 0 ghosts; only 12 satisfy both divisibilities, none satisfy the cubic.
- Proposition G: ghosts and irrational fixed points on $L$'s cylinder chain are mutually exclusive (by Lemma S).
- Insight: among failure modes, only ghosts are exact equations; 2-cycles etc. are inequalities, so "switching to equations" only addresses $\mathrm D_0$.

## Round 14 (2026-11-30, Route W)

- Wrote paper: `paper/main.tex` (English, 8 pages) and `paper/main-zh.tex` (Chinese, 8 pages), compiled to `A228993-en.pdf` and `A228993-zh.pdf`, matching A245212's format.
- Caught and fixed while writing: Lemma C needs separate handling for depth-1 rationals ($f(x) = [3;3,a_1] \in I(3,3)$ of depth 2), fully written in the paper.
- Marked C3 and E4 ABANDONED per Round 12 assessment. By Stop Condition B, harness stopped: `HARNESS_STOP: all routes done or abandoned; obstruction recorded in PROOF.md §5, §11 and paper §8.`

## Round 15 (2026-12-01, Route R3)

- Wrote `PROOF12.md` (pure hand proof, no D-type Diophantine condition): $(3/2, 2)\setminus\mathbb Q$ enters $[53/38, 129/91] \subset (4/3, 3/2)$ in 1 step; $(1, 4/3)\setminus\mathbb Q$ uses the exact invariant tail interval $[3/2, 2]$ to enter $(3/2, 5/3)$ in 1 step and $(4/3, 3/2)$ in 2 steps; all of $(4/3, 3/2)\setminus\mathbb Q$ maps into itself with strict contraction $\le 55/348 < 1/6$ and exact asymptotic ratio $1/20$ (Proposition 12.4).
- Proved $(1,2)$ E-loc ($1/(T_{i+1}T_\rho) < 15/32 < 1/2 \implies |\delta_{m+1}| \ge \frac{2}{17}|c_{m+1} - \rho| > 0$) and isolated rationals (low-depth $[1;2,N] \to 19/13$ does not contract, $f^3(10/7) > 3/2$ escapes the basin).
- Added `verify12.py` (3.7 s, all pass) and `rigorous12.py` (26 s, all pass: interval-arithmetic check of all three cases + $(1,2)$ E-fin excluding all 366 in-enclosure rationals with $q \le 200$, 10 using E-loc). Marked R3 DONE.

## Round 16 (2026-12-01, Route R1)

- Step 1 positive output: pure recursion $a_{s+1} = \lfloor\hat\zeta_{s+1}\rfloor$ from $[3;3]$ matches $L^*$ for 300 terms with 0 mismatches (min distance to an integer $0.002081$ at $s = 116$); added 80-term pure recursion check to `verify.py`.
- Exact two-level analysis: although artificially inflating $a_{s+1}$ for fixed $w_s$ immediately flips sides, if $L = f(L)$ genuinely had a huge partial quotient $N \gg L^{2s}$, then $T_{s+1}(L) = T_{r_{s+1}} + O(N^{-2}q_s^{-2})$, causing the leading $-\alpha_s |r_{s+1} - r_s|$ terms of $L - w_s$ and $w_{s+1} - w_s$ to cancel exactly, leaving level $s+1$ completely self-consistent.
- Abandonment criterion triggered; R1 marked ABANDONED → switch to R2.

## Round 17 (2026-12-01, Route R2)

- Computed $L_2, L_3, L_4, L_5$ to 1200-digit precision (verified $|f(L)-L| = 0$ to 1000+ digits).
- 1000-digit PSLQ (`maxcoeff` $10^{12}$): neither $L_3$ nor $T_{L_3}$ satisfies any algebraic relation of degree $\le 12$; no linear relation with 15 linearly independent standard constants ($\text{Lévy}, \pi, \pi^2, e, \log 2, \log 3, \zeta(3), \gamma, \sqrt2, \sqrt3, \sqrt5, \sqrt{13}$, etc.); 450-digit PSLQ also ruled out $\log L_3, \exp L_3, 1/L_3$ and cross-interval linear/reciprocal/quadratic relations among $L_2..L_5$.
- Abandonment criterion triggered; R2 marked ABANDONED.

## Round 18 (2026-12-01, Route R4 + Injectivity Strengthening)

- Proved Proposition Inj: $f$ is globally strictly injective on $X = (3,4)\setminus\mathbb Q$ ($|\Delta T_k| \ge \frac34 |\Delta c_k| > 0$); corollary: Theorem R′ holds on a **co-countable (measure-1) subset** of $(3,4)$ without Condition E; the same method on $(1,2)$ proves **unconditional** convergence to $3/2^-$ for all but countably many points in $(4/3, 2)$ (added as Corollary 12.5 in `PROOF12.md`).
- Proved Lemma G3 (one-sided bias sign: $f(x) < f(\rho^\sigma)$ strictly for all $x \in I(b_\sigma) \cap X$) and Theorem G4 (combining Proposition Inj with Theorem A1: any left ghost $f(\rho^-) = \rho$ must lie in $C_{245}$, forcing denominator $q \ge q_{245}(L^*) > 8.2\times 10^{132}$). Added G3 and Inj checks to `verify.py` (passing).
- `ghost_search_fast.c` (128-bit modular sieve, verified identical to `ghost_search.py` for $t \le 500$) scanned all $56{,}739{,}466$ candidates for $t \le 10^4$: 37 satisfied both $s \mid d$ and $t \mid c$, all non-zero in arbitrary-precision cubic check (0 ghosts). Hit count matches random collision rate with no general congruence obstruction; R4 marked ABANDONED (retaining Theorem G4).

## Round 19 (2026-12-01, Route R5)

- Added unified explicit constants for all intervals $(n, n+1)$ ($n \ge 2$) in `PROOF.md` §14: Lemmas A($n$), S($n$), E-meas($n$), E-loc($n$), G3($n$), global injectivity Inj($n$) ($|\Delta T_k| \ge \frac{n^2-3}{n^2-1}|\Delta c_k| > 0$).
- Proved Proposition U1: across all positive intervals $(n, n+1)$ ($n \ge 1$), $3/2 = [1;2]$ in $(1,2)$ is the unique depth-1 ghost fixed point (from $a_1 - n = 2/a_1$, unique solution $a_1 = 2, n = 1$). Marked R5 DONE.

## Round 20 (2026-12-01, Route R3 Upgrade: Global Injectivity on All of $(1,2)$ and Unconditional Measure-1 Theorem)

- Proved Theorem 12.5: $f$ is globally strictly injective on all of $X_1 = (1,2)\setminus\mathbb Q$ (the three main branch images $[53/38, 129/91]$, $(3077/2088, 3/2)$, $(3/2, 5/3)$ are pairwise disjoint; on $(1, 4/3)$, $S_{N+1} = 5 + (2N+1)/(N+2)^2 > 5 \implies T_i > \varphi$, giving $|\Delta T_k| \ge (1 - 2/\sqrt5)|\Delta c_k| > 0$ within a branch via same-sign alternating series, and strict separation across branches via $1 + 3/\sqrt5 < \varphi^2$).
- Corollary 12.6: **with neither D nor E**, all but at most countably many $x$ in the entire interval $(1,2)$ (full Lebesgue measure 1) unconditionally satisfy $f^n(x) \to 3/2^-$ (asymptotic ratio $1/20$).
- Found a rational depth-drop counterexample in $(1,2)$: $77/53 = [1;2,4,1,4] \mapsto 130/87 = [1;2,43]$ (depth $4 \to 2$, with 29 drop examples for $q \le 250$), confirming that removing the remaining countable exceptional set is essentially equivalent to $(1,2)$ Condition E. Added all checks to `verify12.py`.
