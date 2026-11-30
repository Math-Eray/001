# Math-Eray 001 — 数学猜想研究 / Math Conjecture Research

AI 辅助的数学猜想研究：Lean 4 形式化验证 + 公开论文。
AI-assisted work on math conjectures: Lean 4 formal verification and public write-ups.

## 论文 / Papers

### ✅ 已解决 / Solved: OEIS A340896 — τ(n²) < 2τ(n) ⟺ n 是素数幂
- 英文版 PDF (English): [A340896-en.pdf](results/oeis-a340896/paper/A340896-en.pdf)
- 中文版 PDF (中文版): [A340896-zh.pdf](results/oeis-a340896/paper/A340896-zh.pdf)
- 预印本 / Preprint: doi:10.5281/zenodo.24671123 (Zenodo)
- 已投稿 / Submitted to: Journal of Integer Sequences (2026-11-29)
- Lean 证明与审查 / Lean proof and review: [results/oeis-a340896/](results/oeis-a340896/)
- 状态：猜想已被完整证明并通过 Lean 内核验证（无 sorry，仅标准公理）。
- Status: the conjecture is fully proved and Lean-kernel-verified (no sorry, standard axioms only).

### On OEIS A245212: A Reduction Identity, the Prime-Power Case, and a Lean Formalization
- 英文版 PDF (English): [A245212-en.pdf](results/oeis-a245212/paper/A245212-en.pdf)
- 中文版 PDF (中文版): [A245212-zh.pdf](results/oeis-a245212/paper/A245212-zh.pdf)
- 预印本 / Preprint: doi:10.5281/zenodo.24670719 (Zenodo)
- 已投稿 / Submitted to: Journal of Integer Sequences (2026-11-29)
- Lean 条目与审查 / Lean entry and review: [results/oeis-a245212/](results/oeis-a245212/)

内容简介：证明 A245212 猜想的 2 的幂方向、约化恒等式与素数幂情形（正方向仍开放，与殆完美数问题纠缠），全部已证结论均经 Lean 验证。
Proves the power-of-two direction, a reduction identity, and the prime-power case of the A245212 conjecture; the forward direction remains open. All proved results are Lean-verified.

### 🔬 进行中 / In progress: OEIS A228993 — 连分数收敛子变换在 (3,4) 上的普适性
- 说明 / Overview: [results/oeis-a228993/](results/oeis-a228993/)
- 已证：柱集压缩引理 A、单侧极限引理 B、条件性定理（猜想 ⇐ 引理 C+D+E）。
- Proved: cylinder-contraction Lemma A, one-sided-limit Lemma B, and a conditional theorem (conjecture ⇐ Lemmas C+D+E).
- 障碍：引理 D 是关于极限 L 的偏商增长的无穷条件（数值上对 k<156 成立）。
- Obstacle: Lemma D is an infinite Diophantine condition on L (numerically true for k<156).

### 🔬 进行中 / In progress: OEIS A063880 — σ(n) = 2·usigma(n) ⟹ n ≡ 108 (mod 216)
- 代码 / Code: [MathProof/A063880.lean](MathProof/A063880.lean) · 说明 / Notes: [docs/A063880.md](docs/A063880.md) · 文献 / Literature: [docs/A063880-literature.md](docs/A063880-literature.md)
- 脚本 / Scripts: [scripts/a063880_verify.py](scripts/a063880_verify.py)（严格验证 / exact check）· [scripts/a063880_cores.py](scripts/a063880_cores.py)（数值搜索 / search）
- 状态：主定理 `OeisA63880.mod_216_of_a` 是**开放问题**，未证明；下列结论均已在 Lean 中验证（无 `sorry`，仅标准公理），除非另行注明。
- Status: the main theorem `OeisA63880.mod_216_of_a` is **open** and not proved here; everything below is Lean-verified (no sorry, standard axioms only) unless marked otherwise.
- 已证 / Proved:
  - 第 1 步：素数幂方程（`A_iff_prod`）；第 3 步：`n % 216 = 108 ↔ v₂(n) = 2 ∧ 27 ∣ n`（`mod_216_eq_108_iff`）
  - 原定理 **等价于** `ExponentPinning`（`mod_216_iff_exponentPinning`），全部难度都在第 2 步
  - **上界是自动的**：4 ∣ n 且 9 ∣ n ⇒ v₂ = 2、v₃ ≤ 3；4 ∣ n 且 27 ∣ n ⇒ n = 108·s。所以**主定理只需证下界 4 ∣ n、27 ∣ n**（`exponentPinning_of_lower_bounds`）
  - 2-adic 恒等式（`two_adic_identity`）：`Σ_{p 奇, e 奇} (v₂(e+1) − 1) = 1 + #{p 奇 : e 偶}`
  - 3-adic 恒等式（`three_adic_identity`）：`Σ_{p≡1 (3)} v₃(e+1) + Σ_{p≡2 (3), e 奇} (v₃(e+1) − v₃(e)) = 0`
  - **至多含两个素数的核心只有 108**（`eq_108_of_card_primeFactors_le_two`）
  - **不存在只含三个奇素数的核心**（`card_primeFactors_ne_three_of_odd`）
  - 局部同余（`local_congruences`）：p^e ∥ n（e ≥ 2）、m = n/p^e 时，p^e ∣ σ(m) + 2(p−1)σ*(m)，p ∣ 2σ*(m) − σ(m)，p^{e−1} < 2σ*(m)
  - 梅森种子同余（`seed_left` / `seed_right`）：a = v₂(n)，q ≠ 3 为奇素数。若 q ∣ 2^{a+1}−1，则 q 整除某个 1+p^e；若 q ∣ 2^a+1，则 q 整除某个 σ(p^e)
  - 分支 v₂ = v₃ = 2 至少还需 2 个平方素数（`two_le_card_squared_of_three_sq`）；含 3 的偶数三素数核心不存在（`not_core_two_three_prime`）
  - 序列中没有无平方因子数（`not_squarefree_of_A`）
- 计算机辅助（严格，尚未 Lean 化）/ Computer-assisted (exact, not yet in Lean):
  - **不存在只含四个奇素数的核心**（[scripts/a063880_oddk.py](scripts/a063880_oddk.py)）
  - 分支 v₂ = v₃ = 2（需要比值乘积恰为 100/91）：至少需要 4 个 ≥ 11 的素数（[scripts/a063880_target.py](scripts/a063880_target.py)）
  - 偶数三素数核心 2^a·q^b·s^c：**a ≤ 13 时不存在**
- 障碍：偶数核心中 r(2,a) → 2，极限方程 2·1·1 = 2 恰好成立，Dickson 型有限性论证失效。
- Obstacle: for even cores r(2,a) → 2, so the limit equation 2·1·1 = 2 holds and Dickson-type finiteness fails.
