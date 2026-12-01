# ROADMAP: A228993 Phase 1 — How to Prove It, and What If It Stalls

(2026-11-30, after Round 5. Each round, the harness reads this file, advances one route, and updates the route status table.)

---

## 0. One-Page Status

**Conjecture**: Let $f(x)$ be the generalized continued fraction whose entries are the convergents of $x$. For every irrational $x \in (3,4)$, $\lim f^n(x) = L = 3.2765033850\ldots$

**Already rigorously proved** (see `PROOF.md`):

| Result | Statement |
|---|---|
| Lemma A | Shared first $k+1$ partial quotients $\implies \lvert f(x)-f(y)\rvert \le \frac98 9^{-(k+1)}\lvert I_k\rvert$ |
| Lemma B | Closed form for one-sided limits at rationals: $f(r^\pm) = G(c_0,\dots,c_{m-1}, T_r)$ |
| Lemma C | $f^2(X) \subset [3.27465, 3.28324] \subset I(3,3,1)$, proved by hand and verified by interval arithmetic |
| E-loc / E-meas | As $x$ approaches $\rho$ from one side, $f(x) \ne f(\rho^\sigma)$; $\operatorname{meas}(f(X)) = 0$ |
| E-fin | No rational with denominator $\le 200$ lies in $f(X)$ (computer-assisted) |
| Theorem T* | Conjecture $\Leftarrow$ D + E |
| Theorem R (draft) | Conjecture $\Leftarrow$ D″ + E, where D″ is weaker than D |

**Two obstructions**:

- **D (or the weaker D″)**: Iterated intervals must not stall on low-depth rationals. Equivalently, $L$ does not come within $9^{-s}|I_{s-1}|$ (or $9^{-2s}|I_{s-1}|$ under D″) of a depth-$s$ rational.
  What we can prove is $e^{-O(s^2)}$; what we need is $e^{-O(s)}$. Numerically it never triggers: up to $k = 156$ the margins are huge.
- **E**: $f(X) \cap \mathbb Q = \varnothing$. Decidable for any individual rational, but no uniform proof is known.

---

## 1. Literature Survey Findings

1. **No known proof exists.** OEIS A228993 (Kimberling, 2013) only states the conjecture. The OEIS wiki page "Convergents constant"
   (Marvin Ray Burns et al., ~2011) explicitly marks it as unproved and empirical. For $3/2$ on $(1,2)$, only Lichtblau (MathGroup 2011) gave a heuristic:
   assuming self-similarity of the tail and solving $x = 1/(x-1) - (x-1)$ yields $3/2$; he noted he did not know why the iteration converges.
   **Takeaway**: No off-the-shelf tool applies; our Lemmas A/B/C already go beyond the public literature.
2. **Piecewise contracting maps (PCM) theory is the closest framework.**
   Catsigeras–Guiraud–Meyroneinc–Ugalde (arXiv:1108.1501, Dyn. Syst. 2016), Theorem 3.1: if the attractor $\Lambda$ stays at positive distance from the discontinuity set $\Delta$,
   then $\Lambda$ is a finite union of periodic orbits. Nogueira–Pires–Rosales and Gaivão–Pires (arXiv:2404.02371) showed that generically the attractor avoids discontinuities.
   Our Condition D is precisely a quantitative version of "attractor $\{L\}$ avoids discontinuities", and $3/2$ in $(1,2)$ is precisely "attractor lands on a discontinuity".
   **Difference**: PCM theory assumes finitely many pieces, whereas our $f$ is discontinuous at every rational (dense discontinuities).
   Hence $d(\Lambda, \Delta) > 0$ never holds and must be replaced by a jump-weighted version.
3. **Generalized-CF irrationality criteria do not apply.** Tietze's criterion requires $a_n \le b_n$; Hančl–Leppälä–Matala-aho–Törmä (arXiv:1409.1511)
   Lemma 2.3 requires $\limsup \log\prod a_k / \log B_n < 1$. They explicitly note that no criterion is known when partial numerators grow faster than partial denominators.
   In our integer form $a_n = q_{n-1}q_n$, $b_n = p_n$, which is exactly this regime.
   **Measured** (Round 6): reduced convergent denominators of $f(x)$ grow like $\prod q_i \cdot L^n$ with no cancellation (for $\pi$ at $n = 30$, $\log_{10}(\text{denom}\cdot\text{error}) = 242$).
   So proving irrationality via convergent approximation is **definitely a dead end**.

---

## 2. Route Map

```
                   ┌────────── A: Unconditional finite results (guaranteed) ──────────┐
Current ──┬────────┤  A1 Push chain condition to depth K (interval arithmetic)        │──→ W: Write paper
          │        │  A2 Expand E-fin to q <= 10^4..10^5                              │
          │        └──────────────────────────────────────────────────────────────────┘
          │
          ├── B: Rigorize Theorem R (structural part bypassing D) ── success → Attack D″
          │
          ├── C: Attack D″ (core obstruction)
          │      C1 Self-consistent bootstrap ──fail──→ C2 Weighted PCM ──fail──→ C3 Change metric ──fail──→ W (open problem)
          │
          └── E: Attack E
                 E3 Bypass E (rational orbit depth growth) ──fail──→ E2 Structure/congruence ──fail──→ E4 Weaken E ──fail──→ W
```

**Recommended order**: A1 → B → E3 → C1 → C2 → E2 → C3 → E4. W can start anytime.
Rationale: A1 and B guarantee output; if E3 succeeds, E disappears completely; the C-series is hardest and goes later.

---

## 3. Route Details

Each route lists: **Goal**, **Steps**, **Success criterion**, **Abandonment criterion**, **Fallback**.

### A1 — Push Chain Condition to Depth $K$ (Unconditional, Computer-Assisted)

- **Goal**: Rigorously prove "$f^n(x) \in C_K$ for all $x \in X$" with $K$ as large as possible (target $K \ge 15$).
  This yields $\operatorname{diam} f^n(X) \le |C_K|$, i.e., every orbit enters a $10^{-N}$ neighborhood of $L$ in $n$ steps — an unconditional publishable theorem.
- **Steps**:
  1. Starting from $C_2$ (Lemma C), compute rigorous enclosures of $f(C_k \cap \text{current set})$ level by level, including rationals;
  2. Whenever the rational extra term $\tfrac13 9^{-m}$ widens the enclosure too much (numerically around $k \gtrsim 16$), exclude depth $\le k+1$ rationals in the enclosure individually via `exclude_eloc`;
  3. Switch to Arb (`python-flint`) for speed.
- **Success criterion**: New check in `verify_rigorous.py` reports $K \ge 15$.
- **Abandonment criterion**: At some level, the number of rationals to exclude grows exponentially in $k$ and a single exclusion takes $> 10$ minutes.
- **Fallback**: Record the maximum $K$ reached and proceed to W. Any $K$ is a valid result.

### A2 — Expand E-fin

- **Goal**: Push "no rational with denominator $\le Q$ lies in $f(X)$" to $Q = 10^4$ or $10^5$, as evidence for E and a subroutine for A1.
- **Steps**: Rewrite `exclude_eloc` with Arb; run in denominator batches; record results in `NOTES.md`.
- **Success criterion**: $Q \ge 10^4$ with no rational confirmed in $f(X)$.
- **Abandonment criterion**: N/A — run as far as practical. **If any $r \in f(X)$ is found** (search descends an infinite branch not covered by E-loc),
  immediately switch to the **E-counterexample branch**: construct $x$, verify $f(x) = r$, test whether $L(r) = L$.
  If $L(r) = L$, E is unnecessary and switch to E3; if $L(r) \ne L$, **the conjecture is false** — write up the counterexample.

### B — Rigorize Theorem R

- **Goal**: Turn the draft in `PROOF.md` §6.3 into a complete proof (still assuming D″ and E).
- **Steps**:
  1. Complete the derivation of the one-sided Lipschitz constant in §6.1 and verify the constant $\tfrac94$;
  2. Step 4: handle multiple boundaries clustering near cylinder endpoints (tail groups);
  3. Step 5: replace the $o(1)$ term in $M$ by an explicit bound;
  4. Add numerical checks for $\mu_\pm$ and $K_s$ in `verify.py`.
- **Success criterion**: All three gaps listed in the draft closed; `STATUS` updated to `PROVED (conditional on D″, E)`.
- **Abandonment criterion**: D″ itself turns out insufficient to guarantee recovery, requiring a stronger condition.
- **Fallback**: Write down the exact stronger condition needed and compare with D. If it collapses back to D, return to C1 to attack D directly.

### C1 — Self-Consistent Bootstrap (First Choice for D″)

- **Idea**: Failure of D″ $\iff$ $L$ is extremely close to some depth-$s$ rational $r$ $\iff$ $a_{s+1}(L)$ is huge.
  Meanwhile $L = f(L)$, and $f$ has an explicit one-sided expansion near $r$ (Lemma B, $\delta$-expansion in E-loc).
  Goal: deduce from $L = f(L)$ an upper bound on $a_{s+1}(L)$ better than $e^{O(s^2)}$.
- **Steps**:
  1. Write $L = \Phi_s(\rho + 1/T_{s+1}(L))$ near $r$ and use $T_{s+1}(L) - T_r = \sum(\pm)(c_j - r)\prod w$ (as in E-loc)
     to obtain the **leading term** of $L - f(r^\sigma)$, not merely an upper bound;
  2. The leading term satisfies a self-consistency equation: $L - r \approx \Phi'\cdot(c_{s+1}(L) - r)\cdot(1 + O(9^{-1}))$, where $c_{s+1}(L) - r \approx \pm 1/(a_{s+1}q_s^2)$.
     Express both sides in terms of $a_{s+1}$ and see if it determines $a_{s+1}$ or yields a contradiction;
  3. Numerically verify this leading-term formula to within $1 \pm 10\%$ over the first 100 levels of $L$.
- **Success criterion**: Obtain $a_{s+1}(L) \le C^s$ or $O(81^s)$ (sufficient for D″).
- **Abandonment criterion**: The leading-term equation is an identity in $a_{s+1}$ (any $a_{s+1}$ is self-consistent), carrying no information.
  Expected to be quite likely: in $(1,2)$ the limit $3/2$ sits right on a discontinuity, showing that $L = f(L)$ alone cannot rule out a limit hugging a rational.
- **Fallback**: Go to C2. Record the exact reason the self-consistency equation is uninformative (e.g., a family of formal solutions).

### C2 — Weighted PCM Theory

- **Idea**: Generalize the proof of CGMU Theorem 3.1 (arXiv:1108.1501 Appendix A.2), replacing $d(\Lambda, \Delta) > 0$ with:
  $$\sum_{r\in\Delta}\mathbf 1\big[\,|r-\Lambda| < \kappa\cdot\mathrm{jump}(r)\,\big] < \infty.$$
  That is, require only that the attractor avoid discontinuities whose jump is large relative to distance, with at most finitely many exceptions.
- **Steps**:
  1. Read CGMU Lemma A.2 to see what the step "atom lies in a single continuity branch" needs with countably many branches;
  2. Plug in our jump bound $J(r) \le \varepsilon_{s-1}$ and one-sided contraction $K_s$.
- **Success criterion**: An abstract theorem whose hypotheses can be verified by finite computations from A1/A2 plus a tail estimate.
- **Abandonment criterion**: The abstract theorem's hypotheses still reduce to D″ in our setting (likely, though the generalization may still be worth including in the paper).
- **Fallback**: Go to C3.

### C3 — Change of Metric

- **Idea**: Find a metric under which $f$ is a genuine contraction, making discontinuities invisible.
  Candidates: the Baire metric $d(x,y) = |I_{k(x,y)}|$ was already refuted by the v1 counterexample; consider a hybrid metric $\min(|x-y|^\alpha,\, |I_{k(x,y)}|)$,
  or a quotient space gluing $f(r^\pm)$.
- **Abandonment criterion**: Any such metric reduces near $L$ to requiring Condition D.
- **Fallback**: Go to W and state D″ as an open problem.

### E3 — Bypass E: Depth Growth of Rational Orbits (First Choice for E)

- **Idea**: If some $f(x) = y$ is rational, it suffices to show $L(y) = L$. Numerically, CF depth of rational orbits grows rapidly:
  for $7/2$, depths go $3 \to 7 \to 17 \to 118$; for $39/10$, $5 \to 13 \to 77 \to 2696$.
  Reason: $f(z) = \Phi_M(z)$ has height $\approx \prod q_i^2$ and depth $\approx M^2$.
- **Steps**:
  1. Measure systematically: across many rationals $z$, record $\mathrm{depth}(f(z))$ vs. $\mathrm{depth}(z)$ to find an empirical inequality like $\mathrm{depth}(f(z)) \ge 2\,\mathrm{depth}(z) - C$;
  2. Prove it from a height lower bound plus a partial-quotient upper bound: $\mathrm{depth} \ge \log(\text{denom})/\log(1 + \max a_i)$. The key is bounding partial quotients of $f(z)$;
  3. If successful, fold rationals into the chain argument: the extra term $9^{-\mathrm{depth}}$ becomes negligible.
- **Success criterion**: Rigorously prove $\mathrm{depth}(f(z)) \ge (1+\eta)\,\mathrm{depth}(z)$ for some $\eta > 0$ (at least for $z \in C_2$).
- **Abandonment criterion**: Bounding the partial quotients of $f(z)$ itself turns out to be a D-type Diophantine condition ($f(z)$ cannot lie too close to low-height rationals).
- **Fallback**: Go to E2.

### E2 — Structure and Congruences

- **Idea**: If $f(x) = u/v$ is rational, then all tails $T_i = u_i/v_i$ are rational and $T_{i+1} = v_i q_i / (u_i q_i - p_i v_i)$.
  Look for a contradiction modulo small primes or $p$-adically, e.g. constraints on $\gcd(v_i, q_i)$ or $p$-adic valuations of denominators.
- **Steps**: Extract the longest-surviving branches from A2's exclusion search and inspect $u_i, v_i$ for arithmetic patterns.
- **Success criterion**: A congruence obstruction holding for all branches.
- **Abandonment criterion**: Longest-surviving branches show no arithmetic pattern.
- **Fallback**: Go to E4.

### E4 — Weaken E

- **Goal**: The chain argument only needs "any rational in $f(X)$ (if one exists) has sufficiently large depth", i.e., $\mathrm{depth} \ge \psi(\mathrm{dist}(\cdot, L))$.
  This is weaker than E and might follow from A2 plus a tail argument.
- **Fallback**: Go to W and state E as an open problem.

### W — Write Paper (Can Start Anytime; Endpoint If All Routes Fail)

- **Suggested title**: *On the iterated convergent continued fraction map: a conditional proof of universality on (3,4) and the obstructions*.
- **Contents**:
  1. Lemmas A, B, C (unconditional);
  2. Computer-assisted Theorem A1 (unconditional);
  3. Theorems T*, R (conditional);
  4. Precise statements of obstructions D/D″ and E, numerical evidence, and why existing methods fall short;
  5. Comparison with $(1,2)$ and connection to PCM theory.
- **Format**: Following the repo's A245212 paper structure (English + Chinese editions), placed in `results/oeis-a228993/paper/`.

---

## 4. Route Status Table (read/written by harness)

```
ROUTE A1: DONE (orbits with irrational iterates: d_n = 3,9,17,36,73,125,245 for n=2..8; rational-inclusive version infeasible → E routes)
ROUTE A2: OPEN   (q<=200 done in verify_rigorous.py; q<=300 done ad hoc)
ROUTE B:  DONE (Theorem R proved assuming E: D replaced by D_0 + [D″ under (H) or D_R]; strictly weaker than D (≤27^-d vs 9^-d), explicit numbers, finite check per prefix; still infinitely many prefixes)
ROUTE C1: ABANDONED (round 10: self-consistency IS informative — a_{s+1}(L)=⌊ζ̂⌋ from explicit f(r_s^σ), exact for s≤199 — but bounding it needs a lower bound on |T_r − t*| beyond Liouville; only e^{O(s²)}) → C2
ROUTE C2: ABANDONED (round 11: abstract weighted-PCM theorem HPC = Theorem R; hypothesis (iii) is exactly D_0+D_R; CGMU uniform-margin argument impossible since Δ dense) → E2
ROUTE C3: ABANDONED (assessment, round 12: by Bessaga's converse a contracting metric exists iff (essentially) the conjecture holds; a useful one must be Euclidean-comparable near L, where contraction again needs D-type separation)
ROUTE E3: ABANDONED (round 9: depth lower bound for f(z) ⇔ PQ upper bound ⇔ D-type condition on explicit rationals; side result: Theorem R needs no E for orbits staying irrational) → C1
ROUTE E2: ABANDONED (round 12: rationality of all T_i is automatic once r is rational, so there is no arithmetic constraint; the obstruction is purely metric; surviving branches die at depth 2–4 by enclosures)
ROUTE E4: ABANDONED (assessment, round 12: reduces to the E3 obstacle — a depth lower bound for rationals in f(X) is a D-type condition)
ROUTE W:  DONE (round 14: paper/A228993-en.pdf, A228993-zh.pdf)
```

Status values: `OPEN` / `IN PROGRESS (round N)` / `DONE (one-line result)` / `ABANDONED (one-line reason) → next route`.

## 5. Global Rules

1. Advance only one route per round; when abandoning a route, state which abandonment criterion was triggered, with numbers or reasoning.
2. Any claim of "proved" must be written in full in `PROOF.md` with a corresponding check in the verification scripts.
3. **If any $r \in f(X)$ is found, or any $x$ with $L(x) \ne L$**: stop all other routes immediately and follow A2's "E-counterexample branch".
4. Once all routes are `ABANDONED`, work on W only.
