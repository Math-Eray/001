# ROADMAP2: A228993 Phase 2 (2026-12-01)

Phase 1 (`ROADMAP.md`) is concluded: the paper `paper/A228993-{en,zh}.pdf` documents all results and a stable obstruction —
"$L$ does not lie abnormally close to a low-depth rational", where $e^{-O(s)}$ is needed while only $e^{-O(s^2)}$ is provable.
Phase 2 no longer attacks this obstruction head-on; instead it pursues three goals:

1. **Win a complete theorem**: the sister conjecture $L(x) = 3/2$ on $(1,2)$ (Route R3);
2. **Consolidate existing results**: push the computational frontier (P1) and formalize core lemmas in Lean 4 (P2);
3. **Keep only two attack routes that still yield new information**: multi-level self-consistent recursion (R1) and closed-form / functional-equation search for $L$ (R2).

Each round, the harness reads this file, advances one route, and updates the status table in §4. Global rules are unchanged from Phase 1 (see `app_spec.txt`).

---

## 0. New Lead (2026-12-01 Experiment)

Orbits on $(1,2)$: $\varphi,\ \sqrt2,\ \pi/2,\ e-1,\ 1.9+\delta,\ 1.01+\delta$ all converge to $3/2$ **from the left**,
with the error multiplied by roughly $0.050$ each step (e.g., $\varphi$: $-0.101\to -0.0097\to -4.9\times 10^{-4}\to -2.5\times 10^{-5}\to\cdots$), i.e., geometric convergence.
The corresponding continued fractions show, right after $3/2 = [1;2]$ (the left representation; $[1;1,1]$ corresponds to the right), a large partial quotient growing by ~20× per step ($25, 505, 10102, \dots$).

**Explanation**: $3/2$ is a ghost fixed point — $f(3/2^-) = 3/2$ holds exactly (verified in Phase 1 §11) — and it attracts from the left.
Unlike $(3,4)$, the limit here is a **known rational number**, so there is no D-type Diophantine obstruction ("whether $L$ is abnormally close to rationals").
What needs to be proved: (a) local/full-basin attraction: the entire left cylinder $(4/3, 3/2)$ maps into itself and contracts with an explicit constant $< 1/5$ (asymptotically $1/20$); (b) global entry: every orbit in $(1,2)$ (that stays irrational) enters $(4/3, 3/2)$ in $\le 2$ steps; (c) isolating rationals (the $(1,2)$ version of Condition E).

Numerical limits on other intervals: $(0,1)$: $0.555753\ldots$; $(2,3)$: $2.348407\ldots$; $(4,5)$: $4.223470\ldots$; $(5,6)$: $5.185656\ldots$;
$(6,7)$: $6.158103\ldots$; $(7,8)$: $7.137356\ldots$. Among intervals with $n \le 7$, **only $(1,2)$ has a rational limit**.

---

## 1. Route Map

```
P1 Computational frontier (guaranteed output)  ──→ Update paper numbers
P2 Lean formalization (guaranteed output)      ──→ Add "Formalization" section to paper
R3 Complete theorem on (1,2) (most promising)  ── success → New paper / merge into current paper
      │ failure (global entry unprovable) → R3′: local theorem + computer-assisted global part
R1 Multi-level self-consistent recursion ── failure → R2
R2 Closed-form / functional-equation search for L ── failure → Conclude
R4 Ghost cubic equation (full proof of D_0) ── (standalone number-theory subproblem, anytime)
R5 Unified treatment of other intervals ── (after R3 succeeds)
```

**Recommended order**: R3 → P1 → R1 → P2 → R4 → R2 → R5.
P1 and P2 are fallback routes to interleave whenever the R-series stalls.

---

## 2. Route Details

### R3 — Complete Theorem on $(1,2)$: $L(x) = 3/2$ (Top Priority)

- **Goal**: Rigorously prove $L(x) = 3/2$ on $(1,2)$ (OEIS A229350, Kimberling 2013).
  - **Main theorem (no D-type condition, pure hand proof)**: For every $x \in (1,2)\setminus\mathbb Q$ whose **orbit stays irrational**, $f^n(x) \to 3/2^-$, with geometric convergence once inside $(4/3, 3/2)$ at asymptotic ratio $1/20$.
  - **Distinguish left vs. right representations**: the **left** cylinder of $3/2$ is $I([1;2]) = [4/3, 3/2]$ ($x = [1;2,N,\dots] < 3/2$), while the **right** side is $(3/2, 2)$ ($a_1 = 1$, prefix $[1;1,1]$ near $3/2^+$).
- **Steps**:
  1. **Full-basin self-map and geometric contraction ($a_1 = 2$, i.e., $x \in (4/3, 3/2)\setminus\mathbb Q$)**:
     No large $N_0$ or interval-arithmetic cover is needed: for any $x \in (4/3, 3/2)\setminus\mathbb Q$, all convergents $c_i$ ($i \ge 2$) satisfy $c_i \in [c_2, 3/2) \subset [4/3, 3/2)$.
     Derive a uniform tail lower bound (e.g., $T_i \ge 38/21$, so $\frac{1}{2T_i} \le \frac{21}{76}$), expand $\delta_i = T_i - 2 = (c_i - \tfrac32) - \frac{\delta_{i+1}}{2T_{i+1}}$, prove $\delta_2 < 0$ and $|\delta_2| = O(\frac32 - c_2)$,
     yielding an explicit full-basin contraction:
     $$0 < \tfrac32 - f(x) \le \kappa\big(\tfrac32 - x\big)\qquad\bigl(\text{e.g. }\kappa = \tfrac{21}{110} < \tfrac15,\text{ with asymptotic ratio }1/20\text{ as }x \to 3/2^-\bigr).$$
  2. **Global entry ($a_1 = 1$ and $a_1 \ge 3$, pure hand proof in $\le 2$ steps)**:
     - **Right side ($a_1 = 1$, $x \in (3/2, 2)\setminus\mathbb Q$)**: $c_1 = 2$, $c_i \in [3/2, 2]$ for $i \ge 2$; by hand $T_2 \in [15/8, 8/3]$ gives $f(x) \in [53/38, 27/19] \subset (4/3, 3/2)$, **1-step entry**.
     - **Far left ($a_1 \ge 3$, $x \in (1, 4/3)\setminus\mathbb Q$)**: $c_i \in (1, 4/3]$ for $i \ge 2$; the exact invariant tail interval $T_i \in [3/2, 2]$ (since $1 + \frac12 = \frac32$ and $\frac43 + \frac23 = 2$) strictly gives $T_1 \in (3/2, 2)$, hence $f(x) \in (3/2, 5/3) \subset (3/2, 2)$; if the image stays irrational, **2-step entry** into $(4/3, 3/2)$.
  3. **Rational-point isolation ($(1,2)$ version of Condition E)**:
     - **Never try to cover rationals in $(4/3, 3/2)$ with (A$'$)**: low-depth rationals $y = [1;2,N]$, however close to $3/2^-$, jump back upon truncation to $f([1;2,N]) \to 19/13 \approx 1.4615$ without contracting; $10/7 = [1;2,3]$ even jumps to $1.508 > 3/2$ in 3 steps.
     - Honestly isolate "orbit hits a rational" as the $(1,2)$ version of Condition E (analogous to E in $(3,4)$); run interval-arithmetic $(1,2)$ E-fin to exclude small-denominator rational images while checking for counterexamples in $f((1,2)\setminus\mathbb Q)$.
- **Success criterion**: Complete pure hand proofs of Steps 1–2 (with explicit constants at every step) and the rational analysis of Step 3 written in `PROOF12.md` (with `STATUS` lines), verified by `verify12.py` (numerical extrema and asymptotic ratio) and `rigorous12.py` (independent interval-arithmetic verification of all three cases plus $(1,2)$ E-fin).
- **Abandonment criterion**: A hand inequality fails on some subinterval and cannot be closed by interval arithmetic, or an irrational orbit not converging to $3/2$ is found (immediately triggers emergency rule).
- **Fallback**: Switch to **R3′** — local attraction theorem on $(4/3, 3/2)$ plus numerical global sampling.

### P1 — Push the Computational Frontier (Guaranteed Output)

- **Goal**:
  - Push Theorem A1 to $n = 10\text{--}12$ (currently $n = 8$, $d_8 = 245$);
  - Push E-fin to $q \le 10^4$ (and run a low-denominator E-fin scan on $(1,2)$ as well);
  - Push $\mathrm D_R$ and $\mathrm D_0$ along $L^*$ prefixes to $d \le 1000$, made rigorous with interval arithmetic (currently mpmath float).
- **Steps**: Check availability of `python-flint` (Arb) (install or fall back to `mpmath.iv`), rewrite the kernels of `chain_rigorous.py` and `exclude_eloc`; run in batches; update numbers in the paper tables.
- **Success criterion**: At least two of the three targets reached, paper numbers updated, both PDFs recompiled.
- **Abandonment criterion**: N/A — record whatever frontier is reached.

### P2 — Lean 4 Formalization (Guaranteed Output)

- **Goal**: In the existing Lean project (`MathProof/`, lakefile at repo root), formalize:
  1. Finite-truncation Lemma A: for finite-tail generalized CFs, $|\Delta T_0| \le 9^{-(k+1)}|\Delta T_{k+1}|$;
  2. Finite-truncation Lemma S;
  3. Rational-arithmetic parts of Lemma C (e.g., $3 + 1/(10/3 + 4/13) = 465/142$ via `norm_num`);
  4. If R3 is done, also formalize the three-case hand-proof core of R3 (invariant interval $[3/2, 2]$, 1-step entry for $a_1 = 1$, finite-truncation contraction on $(4/3, 3/2)$) — all pure rational inequalities, ideal for a complete zero-`sorry` theorem.
- **Steps**: Write finite versions first to avoid infinite-CF convergence infrastructure gaps in Mathlib; add limit versions as feasible.
- **Success criterion**: `lake build` with no warnings, `lake env lean Axioms.lean` (or `#print axioms`) shows only standard axioms, zero `sorry`.
- **Abandonment criterion**: If limit versions lack Mathlib support, keep the finite versions and state so honestly in the paper.

### R1 — Multi-Level Self-Consistent Recursion

- **Idea**: Proposition C1 states that $a_{s+1}(L)$ is explicitly determined by the prefix. Check whether requiring both level $s$ and level $s+1$ to satisfy the recursion rules out huge partial quotients:
  if $a_{s+1}$ is huge, $r_{s+1}$ is extremely close to $r_s$, constraining the relation between $w_{s+1}$ and $w_s$.
- **Steps**:
  1. First confirm the recursion **alone** generates $L$: starting from $[3;3]$, generate terms solely via $a_{s+1} = \lfloor\hat\zeta_{s+1}\rfloor$ and compare with $L^*$ for 300 levels. If they match, $L$ has a limit-free constructive definition.
  2. Derive the leading-order implications of a huge partial quotient at level $s$ for $\hat\zeta$ at levels $s+1$ and $s+2$.
  3. Run a "perturbation experiment": artificially replace some $a_{s+1}$ by a huge number and check whether subsequent levels become self-contradictory (e.g., $\hat\zeta \in [0, 1)$ or negative).
- **Success criterion**: A rigorous proposition of the form "$a_{s+1} > C^s \implies$ recursion contradiction at level $s+1$ or $s+2$".
- **Abandonment criterion**: Perturbed recursion remains self-consistent (huge partial quotients are not ruled out by subsequent levels).
- **Fallback**: Switch to R2.

### R2 — Closed Form or Functional Equation for $L$

- **Steps**:
  1. Using $L$ to 1000 digits, run PSLQ (`mpmath.pslq` / `identify`) against standard constants: $1, L, L^2, \dots$ (low-degree algebraicity), $T_L = (L + \sqrt{L^2+4})/2$, Lévy's constant, $\pi$, $e$, $\log 2$, $\zeta(3)$, etc.;
  2. Run the same search on limits for other intervals (e.g., $(2,3), (4,5)$) to test for simple algebraic or integer relations across intervals.
- **Success criterion**: A relation verified to 1000 digits.
- **Abandonment criterion**: No relation found up to height $10^{12}$; record lower bounds and conclude.

### R4 — Ghost Cubic Equation (Full Proof of $\mathrm D_0$)

- **Goal**: Prove that for all $\rho = T - 1/T$ ($T = s/t$), the cubic $cX^3 + (d-a)X^2 - (b+c)X - d$ has no root $s/t$ (Lemma G2).
  Note on scope: even a complete proof of $\mathrm D_0$ only rules out failure mode (a) (one-sided ghosts), not inequality-type modes (b)(c) such as straddling periodic orbits; treat as a standalone number-theory subproblem.
- **Steps**: Study the second row of the matrix product $N$ (recurrence $X_k = p_k X_{k-1} + q_{k-1}q_k X_{k-2}$) modulo $s$ and $t$; push the search to $t \le 10^4$.
- **Success criterion**: Rigorous proof, or a counterexample (equally important to report).
- **Abandonment criterion**: No structural explanation found for the divisibility conditions $t \mid c,\ s \mid d$.

### R5 — Unified Treatment of Other Intervals (After R3)

- For $(n, n+1)$, $n \ge 2$: Lemma A's factor becomes $1/n^2$; unify Phase 1 results as $n$-dependent statements;
- Treat $(0,1)$ separately since $c_0 = 0$.

---

## 3. Global Rules (Supplementing Phase 1)

1. Put R3 outputs in `PROOF12.md`, `verify12.py`, `rigorous12.py`; do not mix them into the $(3,4)$ files.
2. Any paper edit must update both English and Chinese versions and recompile.
3. Put Lean files in `MathProof/A228993*.lean` and import them in `MathProof.lean`.
4. If any irrational orbit in $(1,2)$ is ever found **not** to converge to $3/2$, stop all other work immediately and report: that is a counterexample to the OEIS observation.

## 4. Route Status Table (read/written by harness)

```
ROUTE2 R3: DONE (round 15+20: pure hand proof in PROOF12.md — f is globally strictly injective on ALL of (1,2)\Q (Theorem 12.5) => UNCONDITIONALLY (no D, no E!) f^n(x)->3/2^- (asymptotic ratio 1/20) for all but countably many x in the ENTIRE interval (1,2) (full measure 1), and for every irrational-staying orbit; (1,2) E-loc + E-fin q<=200 via rigorous12.py; rational depth-drop counterexample 77/53->[1;2,43])
ROUTE2 P1: OPEN
ROUTE2 R1: ABANDONED (round 16: pure recursion from [3,3] matches L* for 300 terms with 0 mismatches, but for a true huge a_{s+1}=N>>L^{2s}, w_{s+1}-w_s and L-w_s cancel to leading order so layer s+1 stays completely self-consistent) -> R2
ROUTE2 P2: OPEN
ROUTE2 R4: ABANDONED (round 18: Theorem G4 excludes ALL left ghosts for q < q_245 ≈ 8.2e132 via global injectivity + Lemma G3 + Theorem A1; C modular sieve verified 0 ghosts among 56.7M candidates for t<=10000; 37 simultaneous s|d & t|c hits match random collision rate, no arithmetic obstruction for right ghosts)
ROUTE2 R2: ABANDONED (round 17: 1000-dps PSLQ with maxcoeff=10^12 found no algebraic relation of deg<=12 for L3 or T_L3 and no linear relation with 15 standard constants; 450-dps PSLQ found no log/exp or cross-interval linear/quadratic/reciprocal relations among L2..L5)
ROUTE2 R5: DONE (round 19: unified n>=2 formulas in PROOF.md §14 for Lemmas A(n), S(n), E-meas(n), E-loc(n), G3(n), global injectivity Inj(n), and Prop U1 proving 3/2 in (1,2) is the unique depth-1 ghost across all positive intervals (n,n+1))
```
