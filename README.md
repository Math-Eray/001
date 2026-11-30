# Math-Eray 001 — 数学猜想研究 / Math Conjecture Research

AI 辅助的数学猜想研究：Lean 4 形式化验证 + 公开论文。
AI-assisted work on math conjectures: Lean 4 formal verification and public write-ups.

> 图例 / Legend：✅ 已完成（已证明）· 🔢 已完成（证明中含有限精确计算）· 🟨 部分完成 / 有条件 / 尚不严格 · ⬜ 未完成（开放）
> 最后更新 / Last updated: 2026-11-30

## 总览 / Overview

| 项目 / Project | 猜想 / Conjecture | 状态 / Status |
|---|---|---|
| [A340896](#a340896) | τ(n²) < 2τ(n) ⟺ n 是素数幂 | ✅ 已证明并经 Lean 验证；论文已投稿 JIS |
| [A245212](#a245212) | a(n) = σ(n) ⟺ n = 2^k | 🟨 部分结果（反方向、素数幂情形）；正方向开放 |
| [A228993](#a228993) | (3,4) 上 L(x) = L(π) | 🟨 条件性结果（⇐ D″ + E）；无条件证明开放 |
| [A063880](#a063880) | σ(n) = 2·usigma(n) ⟹ n ≡ 108 (mod 216) | 🟨 小核心情形已证明；完整猜想开放 |

---

<a id="a340896"></a>
## OEIS A340896 — τ(n²) < 2τ(n) ⟺ n 是素数幂

| 内容 | 状态 |
|---|---|
| 陈述形式化（含 n = 1：`n = 1 ∨ IsPrimePow n`） | ✅ |
| 数学证明 — [PROOF.md](results/oeis-a340896/PROOF.md) | ✅ |
| Lean 证明，无 `sorry`、仅标准公理 — [A340896.lean](results/oeis-a340896/A340896.lean) | ✅ |
| 独立审查 — [REVIEW.md](results/oeis-a340896/REVIEW.md) | ✅ |
| 论文 — [英文 PDF](results/oeis-a340896/paper/A340896-en.pdf) · [中文 PDF](results/oeis-a340896/paper/A340896-zh.pdf) | ✅ |
| 预印本 doi:10.5281/zenodo.24671123 | ✅ |
| 投稿 *Journal of Integer Sequences*（2026-11-29） | ✅ |
| 审稿结果 | ⬜ 等待中 |

---

<a id="a245212"></a>
## OEIS A245212 — a(n) = σ(n) ⟺ n 是 2 的幂

| 内容 | 状态 |
|---|---|
| 反方向：n = 2^k ⟹ a(n) = σ(n)（`a_eq_sigma_of_eq_two_pow`，Lean） | ✅ |
| 约化恒等式 a(n) − σ(n) = Σ (n/d)(2d − 1 − σ(d))（`a_sub_sigma_eq_sum`，Lean） | ✅ |
| 素数幂情形（`eq_of_a_prime_pow_eq_sigma`，Lean） | ✅ |
| 数值检验：n ≤ 2·10⁷ 无反例 | 🔢 |
| 论文 — [英文 PDF](results/oeis-a245212/paper/A245212-en.pdf) · [中文 PDF](results/oeis-a245212/paper/A245212-zh.pdf)；预印本 doi:10.5281/zenodo.24670719；已投稿 JIS（2026-11-29） | ✅ |
| **正方向** a(n) = σ(n) ⟹ n = 2^k（`OeisA245212.conjecture` 中仍有一个 `sorry`） | ⬜ 开放 |

文件 / Files: [docs/A245212.md](docs/A245212.md) · [MathProof/A245212.lean](MathProof/A245212.lean)

---

<a id="a228993"></a>
## OEIS A228993 — 连分数收敛子变换在 (3,4) 上的普适性

**猜想**：对 (3,4) 内任意无理数 x，迭代极限 L(x) = L(π) = 3.27650338501442…

| 内容 | 状态 |
|---|---|
| 引理 A（柱集压缩）、B（单侧极限）、C（f²(X) ⊂ I(3,3,1)） | ✅ |
| 定理 T\*：猜想 ⇐ D + E | ✅（条件性） |
| 定理 R / R′：D 可换成更弱的 D″；对始终无理的轨道不需要 E | ✅（条件性） |
| 链条件：f⁸(x) 落在 245 层柱集，直径 ≤ 3.4×10⁻²⁶⁷ | 🔢 |
| E 的有限部分：f(X) 中没有分母 ≤ 300 的有理数 | 🔢 |
| 条件 D″（极限 L 自身偏商的增长；数值上对 k < 156 成立） | ⬜ 开放 |
| 条件 E（f(X) 中没有有理数） | ⬜ 开放 |

文件 / Files: [README](results/oeis-a228993/README.md) · [PROOF.md](results/oeis-a228993/PROOF.md) · [NOTES.md](results/oeis-a228993/NOTES.md)

---

<a id="a063880"></a>
## OEIS A063880 — σ(n) = 2·usigma(n) ⟹ n ≡ 108 (mod 216)

**一句话**：猜想本身**仍开放**。已证明：它等价于"比值 σ/σ* = 2 的核心（n 的 powerful 部分）只有 108"；至多 3 个素数的核心确实只有 108；反例的核心必须大于 10^16。

报告：[诚实版总结](docs/A063880-summary.md) · [中文 PDF 报告](docs/report/A063880_report_zh.pdf) · [进度报告（§1–§20）](docs/A063880-progress-report.md) · [总览](docs/A063880-status.md)

### 已证明的结论

| 结论 | 状态 |
|---|---|
| 化简：猜想 ⟺ 唯一核心是 108 ⟺ `4 ∣ n` 且 `27 ∣ n`（`mod_216_iff_exponentPinning` 等） | ✅ Lean |
| 2-adic / 3-adic 恒等式、局部同余、无平方因子数不在序列中 | ✅ Lean |
| **至多 3 个素数的核心只有 108**（`eq_108_of_card_primeFactors_le_three`） | ✅ Lean |
| 偶数三素数核心 2^a·q^b·s^c 对**所有** a 都不存在（`not_core_even_three_prime`） | ✅ Lean |
| 非零性工具：奇偶性 T1、符号 T2/T3（[A063880Structure.lean](MathProof/A063880Structure.lean)） | ✅ Lean |
| 根基界：core < (2·rad)^{2^{2k−1}} | ✅ 纸面证明 |
| 偶核心结构定理（所有 k）：素数大小有界 ⇒ 指数有界；k = 3 时大小也有界 | 🟨 纸面证明，常数 N₀(k) 尚未写明 |
| 无穷远解 \|F\| = 1 的吸收定理：(1+p^e)/(p+1) 无平方因子、素因子全在 S 中，且 τ(e) ≤ v₂(e+1) − 1 | ✅ 纸面证明 |

### 证明中含有限精确计算的结论

| 结论 | 状态 |
|---|---|
| **反例的核心 > 10^16**（[powerful_survey](scripts/a063880_powerful_survey.py)；OEIS 记录的数值验证为 10^6–10^7） | 🔢 |
| 奇数核心至少 6 个素数（任意指数）（[rigorous_odd](scripts/a063880_rigorous_odd.py)） | 🔢 |
| 100/91 分支至少 5 个素数（任意指数） | 🔢 |
| 无穷远解：目标 2 时 ≤ 5 个分量无解，目标 100/91 时 ≤ 4 个分量无解 | 🔢 |
| **统一猜想（σ/σ* 为整数 ⟹ 取 1 或 2）对至多 3 个素数的核心成立**；特别地 σ = 3σ* 在此范围无解（[sister_c3](scripts/sister_c3_three_primes.py)） | 🔢 纸面化简 + 同余筛 + 有限检验 |
| k = 3、N 足够大时只剩 28 种指数组合（其中 7 种"平衡"组合） | 🟨 依赖浮点线性规划，尚不严格 |

### 未解决

| 卡点 | 状态 |
|---|---|
| 无穷远解（2a）：∏_F r · ∏_S q/(q−1) = 2（或 (N+3)/N）是否有解 | ⬜ 开放 |
| 平衡指数组合（如 k = 3 的 7 种） | ⬜ 开放 |
| 计算类结论的 Lean 证书化 | ⬜ |
| 完整猜想 | ⬜ 开放 |

> 与 Lehmer 欧拉函数问题、奇完全数等问题只有**形式上的相似**，没有证明任何等价或互推关系。

文件 / Files: [MathProof/A063880.lean](MathProof/A063880.lean) · [A063880Even3.lean](MathProof/A063880Even3.lean) · [A063880Bounds.lean](MathProof/A063880Bounds.lean) · [A063880Structure.lean](MathProof/A063880Structure.lean) · [docs/A063880.md](docs/A063880.md) · [文献](docs/A063880-literature.md)

---

## 构建 / Build

```
lake build
lake env lean Axioms.lean
```

Lean 4.33.1，Mathlib 版本与 google-deepmind/formal-conjectures 一致（`0df444a3`）。
