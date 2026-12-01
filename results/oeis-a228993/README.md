# OEIS A228993 — Universality of the Convergent-CF Map

**Conjecture**: Let $f(x)$ be the generalized continued fraction whose entries are the convergents $p_i/q_i$ of $x$, and let $L(x) = \lim f^n(x)$.
Then for every irrational $x \in (3,4)$, $L(x) = L(\pi) = 3.2765033850144244631\ldots$

> Legend: ✅ Proved · 🔢 Proved with finite exact computation · 🟨 Conditional · ⬜ Open

**Status: Open.**

| Result | Status |
|---|---|
| Lemma A (cylinder contraction): if $x,y$ share the first $k+1$ partial quotients, then $\|f(x)-f(y)\| \le \frac98 9^{-(k+1)}\|I_k\|$ | ✅ |
| Lemma B: closed form for one-sided limits at rational points | ✅ |
| Lemma C: $f^2(X) \subset I(3,3,1)$ (hand proof, verified by interval arithmetic) | ✅ |
| Theorem A1: for orbits that remain irrational in the first few iterates, $f^8(x)$ lands in a depth-245 cylinder of diameter $\le 3.4\times 10^{-267}$ | 🔢 |
| Finite part of Condition E: $f(X)$ contains no rational with denominator $\le 300$ | 🔢 |
| Theorem T\*: Conjecture $\Leftarrow$ Condition D + Condition E | 🟨 |
| Theorem R / R′: D can be replaced by the weaker D″; E is not needed for orbits that stay irrational | 🟨 |
| Condition D″: growth of partial quotients of the limit $L$ (holds numerically for $k < 156$ with wide margin) | ⬜ |
| Condition E: $f(X)$ contains no rationals | ⬜ |
| Full conjecture | ⬜ |

The same mechanism does fail in $(1,2)$, where $L(\varphi) = 3/2$; see [PROOF.md](PROOF.md) §5 and [PROOF12.md](PROOF12.md).

| File | Contents |
|---|---|
| [PROOF.md](PROOF.md) | Proof document, with a `STATUS` line for each result |
| [PROOF12.md](PROOF12.md) | Sister conjecture on $(1,2)$ ($L(x) = 3/2$, OEIS A229350) |
| [NOTES.md](NOTES.md) | Numerical tables, counterexamples to two dead-end approaches, comparison with $(1,2)$ |
| [verify.py](verify.py) | Numerical verification: `pip install mpmath && python3 verify.py` |
| [verify_rigorous.py](verify_rigorous.py) | Rigorous interval-arithmetic verification of Lemma C |
| [chain_rigorous.py](chain_rigorous.py) | Rigorous computation for Theorem A1 (~3 seconds) |
| [verify12.py](verify12.py) / [rigorous12.py](rigorous12.py) | Numerical & rigorous interval-arithmetic verification for $(1,2)$ |
| [paper/](paper/) | Paper: English `A228993-en.pdf`, Chinese `A228993-zh.pdf` (optional) |
| [app_spec.txt](app_spec.txt), [run.sh](run.sh), [ROADMAP2.md](ROADMAP2.md), [ROADMAP.md](ROADMAP.md) | Automated harness working files. Phase 2 selects tasks from `ROADMAP2.md` (`ROUTE=R3 ./run.sh 3`); `ROADMAP.md` is the completed Phase 1 |
