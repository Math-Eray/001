# Math-Eray 001 — 数学猜想研究 / Math Conjecture Research

AI 辅助的数学猜想研究：Lean 4 形式化验证 + 公开论文。
AI-assisted work on math conjectures: Lean 4 formal verification and public write-ups.

> 图例 / Legend：✅ 已完成（已证明）· 🔢 已完成（证明中含有限精确计算）· 🟨 部分完成 / 有条件 / 尚不严格 · ⬜ 未完成（开放）
> 最后更新 / Last updated: 2026-11-30

## 总览 / Overview

| 项目 / Project | 猜想 / Conjecture | 状态 / Status |
|---|---|---|
| [A245212](#a245212) | a(n) = σ(n) ⟺ n = 2^k | 🟨 部分结果（反方向、素数幂情形）；正方向开放 |
| [A228993](#a228993) | (3,4) 上 L(x) = L(π) | 🟨 条件性结果（⇐ D″ + E）；无条件证明开放 |
| [A063880](#a063880) | σ(n) = 2·usigma(n) ⟹ n ≡ 108 (mod 216) | 🟨 小核心情形已证明；完整猜想开放 |
| [A370630](#a370630) | 相邻项 Zeckendorf 展开恰有 1 公共项的贪心序列是正整数的排列 | ✅ 已完成（Lean 4 无 `sorry` 形式化 + 中英文论文）；渐近与变体开放 |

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

**一句话**：猜想本身**仍开放**。已证明：它等价于"比值 σ/σ* = 2 的核心（n 的 powerful 部分）只有 108"；至多 3 个素数的核心确实只有 108；反例的核心必须大于 10^26（含所有整数比 R ≥ 2，超越 A. Eldar 2024 在 OEIS 上对 R = 2 的 10^18 下界）。

论文（中英双语，作者 Eric Zuo）：[英文 PDF](results/oeis-a063880/paper/A063880-en.pdf) · [中文 PDF](results/oeis-a063880/paper/A063880-zh.pdf)（源码：[main.tex](results/oeis-a063880/paper/main.tex) · [main-zh.tex](results/oeis-a063880/paper/main-zh.tex)） · 报告：[突破与壁垒总览](docs/A063880-breakthroughs-and-barriers.md) · [诚实版总结](docs/A063880-summary.md) · [中文 PDF 报告](docs/report/A063880_report_zh.pdf) · [进度报告（§1–§30）](docs/A063880-progress-report.md) · [总览](docs/A063880-status.md)

### 已证明的结论

| 结论 | 状态 |
|---|---|
| 化简：猜想 ⟺ 唯一核心是 108 ⟺ `4 ∣ n` 且 `27 ∣ n`（`mod_216_iff_exponentPinning` 等） | ✅ Lean |
| 2-adic / 3-adic 恒等式、局部同余、无平方因子数不在序列中 | ✅ Lean |
| **至多 3 个素数的核心只有 108**（`eq_108_of_card_primeFactors_le_three`） | ✅ Lean |
| 偶数三素数核心 2^a·q^b·s^c 对**所有** a 都不存在（`not_core_even_three_prime`） | ✅ Lean |
| 非零性工具：奇偶性 T1、符号 T2/T3（[A063880Structure.lean](MathProof/A063880Structure.lean)） | ✅ Lean |
| 根基界：core < (2·rad)^{2^{2k−1}} | ✅ 纸面证明 |
| 偶核心结构定理（所有 k）：素数大小有界 ⇒ 指数有界；k = 3 时大小也有界（已给出显式常数 N₀(k) = ⌈36 k² (26/25)^(2k)⌉ 与 X_k，[证明](docs/A063880-explicit-structure.md) · [审计](scripts/a063880_verify_structure.py)） | ✅ 纸面证明 |
| 无穷远解 \|F\| = 1 的吸收定理：(1+p^e)/(p+1) 无平方因子、素因子全在 S 中，且 τ(e) ≤ v₂(e+1) − 1 | ✅ 纸面证明 |
| **无穷远解 \|F\| = 1 的完全不可能定理**（T = 2、3、100/91 以及任意奇数 N ≥ 7 的 (N+3)/N；`prod_lemma_sharp` + `no_inf_F1_target*`，无 `sorry`，[Lean 4](MathProof/A063880InfF1.lean) · [证明](docs/A063880-F1-impossibility.md)） | ✅ Lean |
| **全 k 无条件稀疏性定理（Route 3）**：对任意整数 R = σ/σ* ≥ 2，核心计数满足 `E(x) ≤ x^{1/2} exp(−(1/√2 − o(1))√(log x log log x))`（初等单调性给出 1/2，模 12 解耦 + 2 维 Selberg 筛提升至 1/√2，[证明](docs/A063880-sparsity.md) · [审计](scripts/a063880_verify_sparsity.py)） | ✅ 纸面证明 |

### 证明中含有限精确计算的结论

| 结论 | 状态 |
|---|---|
| **反例的核心 > 10^26**（含统一猜想所有整数比 R ≥ 2；超越 A. Eldar 2024 在 OEIS 上的 R = 2 的 10^18 下界 10^8 倍，8 线程 C 精确 128-bit 剪枝穷举 13.58s，[powerful_survey_fast.c](scripts/a063880_powerful_survey_fast.c)） | 🔢 |
| 奇数核心至少 6 个素数（任意指数）（[rigorous_odd](scripts/a063880_rigorous_odd.py)） | 🔢 |
| 100/91 分支至少 5 个素数（任意指数） | 🔢 |
| 无穷远解：目标 2 时 ≤ 5 个分量无解，目标 100/91 时 ≤ 4 个分量无解 | 🔢 |
| **统一猜想（σ/σ* 为整数 ⟹ 取 1 或 2）对至多 3 个素数的核心成立**；特别地 σ = 3σ* 在此范围无解（[sister_c3](scripts/sister_c3_three_primes.py)） | 🔢 纸面化简 + 同余筛 + 有限检验 |
| **k = 3 偶核心深度收紧**：① C+GMP 精确尾段锁定扫除全部 **`a ≤ 15`**（全指数，使 `a ≥ 16` 与 `C₃^sharp = 7` 无条件成立，[k3_small_a.c](scripts/a063880_k3_small_a.c)）；② 无条件次小素数界 `q_mid < N(N+3)`（将 `(2,3,3)` 压至 `(N, N², N^{7/2})`）；③ `a ≥ 280` 至多剩 **21 种**组合（6 种平衡，[k3_exact.py](scripts/a063880_k3_exact.py)）；④ 分圆素因子障碍无条件排除无穷多等差数列上的**全部** k = 3 偶核心（`a ≥ 280` 且 `a ≡ 22 mod 23`、`29,57 mod 58` 等，排除 `[280,2000]` 的 32.8%）并排除 `(2,3,3)` 在 `[15,120]` 的 67.9%（[证明](docs/A063880-k3-small-a-and-233.md) · [审计](scripts/a063880_verify_k3_algebraic.py)） | 🔢 精确认证 + 纸面证明 |

### 未解决

| 卡点 | 状态 |
|---|---|
| 无穷远解（2a）：\|F\| ≥ 2 时 ∏_F r · ∏_S q/(q−1) = 2（或 (N+3)/N）是否有解（\|F\| = 1 已彻底排除） | ⬜ 开放 |
| 平衡指数组合（如 k = 3 剩余的 6 种：(2,3,3), (2,5,7), (3,3,4), (3,5,5), (4,5,7), (4,7,9)） | ⬜ 开放 |
| 奇数 e ∈ {2, 3} 零漂移启发式与反例搜寻工程（LP / 有限域可行；40 亿 C 筛 + Markowitz 显示 B ≈ 1.6×10⁴–2×10⁴ 相变与 ~2900-bit 子集和壁垒，详见[分析](docs/A063880-counterexample-heuristic.md)） | 🟨 启发式 / 工程 |
| 计算类结论的 Lean 证书化 | ⬜ |
| 完整猜想 | ⬜ 开放 |

> 与 Lehmer 欧拉函数问题、奇完全数等问题只有**形式上的相似**，没有证明任何等价或互推关系。

文件 / Files: [MathProof/A063880.lean](MathProof/A063880.lean) · [A063880Even3.lean](MathProof/A063880Even3.lean) · [A063880Bounds.lean](MathProof/A063880Bounds.lean) · [A063880Structure.lean](MathProof/A063880Structure.lean) · [A063880InfF1.lean](MathProof/A063880InfF1.lean) · [docs/A063880.md](docs/A063880.md) · [文献](docs/A063880-literature.md)

---

<a id="a370630"></a>
## OEIS A370630 — 相邻项 Zeckendorf 展开恰有 1 个公共项的排列猜想

**猜想**（Rémy Sigrist，2024）：字典序最早的互异正整数序列 $a(n)$，使得相邻两项的 Zeckendorf 展开恰有一个公共项（$1, 4, 3, 11, 8, 9, 6, 5, 7, 2, 10, 12, \dots$），是正整数的一个排列。**已完整证明并在 Lean 4 中机器验证（零 `sorry`，仅依赖标准公理）。**

| 内容 | 状态 |
|---|---|
| 引理 1–2：Zeckendorf 存在唯一性、最高位刻画、Fibbinary 保序与跳步界 $K_{n+1} \le K_n + 2$（`maxBit_eq_iff`, `fibbin_strictMono`, `maxBitUpTo_succ_le`，Lean） | ✅ Lean |
| **主定理（排列猜想）**：A370630 及任意正整数初值 $x_0 \ge 1$ 版本均为 $\mathbb{Z}_{>0}$ 的排列（`seqFrom_surjective`, `a370630_bijective`，并核验 `a370630_1/2/3 = 1, 4, 3`，Lean） | ✅ Lean |
| 抽象推广定理：覆盖任意 $d$-bonacci（禁 `1^d`）与 $g$-稀疏 Zeckendorf 表示（`BoundedRunFamily.greedy_surjective`，Lean）；并精确刻画 A226077 与 $r \ge 2$ 变体的障碍 | ✅ Lean |
| 显式有效上界：$a^{-1}(M) \le F_{s_{\max} + 2M + 3 + 3M \cdot 2^M}$（`a370630_effective_bound`，Lean） | ✅ Lean |
| 数值探索（至 $N = 10^6$）：验证前 67 项与 OEIS 一致；发现 Fibonacci 壳层自相似标度（$a^{-1}(F_k)/F_k \to 1.02704\dots$、$\min a(n)/n \to 0.88586\dots$）；$1..10^5$ 起点轨道全部闭合为 280 个有限轮换 | 🔢 |
| 论文 — [英文 PDF](results/oeis-a370630/paper/A370630-en.pdf) · [中文 PDF](results/oeis-a370630/paper/A370630-zh.pdf)（源码：[main.tex](results/oeis-a370630/paper/main.tex) · [main-zh.tex](results/oeis-a370630/paper/main-zh.tex)） | ✅ |
| 渐近标度（$a(n) = \Theta(n)$、壳层极限存在性）、轮换/不动点无穷性、初值合并、A226077 与 $r \ge 2$ 变体 | ⬜ 开放 |

文件 / Files: [MathProof/A370630.lean](MathProof/A370630.lean) · [docs/A370630.md](docs/A370630.md) · [scripts/a370630_explore.c](scripts/a370630_explore.c) · [scripts/a370630_verify_variants.py](scripts/a370630_verify_variants.py)

---

## 构建 / Build

```
lake build
lake env lean Axioms.lean
```

Lean 4.33.1，Mathlib 版本与 google-deepmind/formal-conjectures 一致（`0df444a3`）。
