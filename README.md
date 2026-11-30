# Math-Eray 001 — 数学猜想研究 / Math Conjecture Research

AI 辅助的数学猜想研究：Lean 4 形式化验证 + 公开论文。
AI-assisted work on math conjectures: Lean 4 formal verification and public write-ups.

> 图例 / Legend：✅ 已完成 done · ❌ 已放弃 abandoned · 📍 **当前位置 we are here** · ⬜ 未开始 not started · ⏭️ 可选 optional
> 最后更新 / Last updated: 2026-11-30

## 总览 / Overview

| 项目 / Project | 猜想 / Conjecture | 进度 / Progress | 当前位置 / We are here |
|---|---|---|---|
| [A340896](#a340896) | τ(n²) < 2τ(n) ⟺ n 是素数幂 | 🟩🟩🟩🟩🟩🟩🟩⬜ 7/8 | ✅ 已证明 → 📍 期刊审稿中 |
| [A245212](#a245212) | a(n) = σ(n) ⟺ n = 2^k | 🟩🟩🟩🟩🟩🟩🟨⬜ 6/8 | 🟡 部分结果已投稿；正方向开放 |
| [A228993](#a228993) | (3,4) 上 L(x) = L(π) | 🟩🟩🟩🟩🟥⬜⬜⬜⬜⬜⬜ 5/11 | 🔬 第 10 轮：路线 C1（攻 D″） |
| [A063880](#a063880) | σ(n) = 2·usigma(n) ⟹ n ≡ 108 (mod 216) | 🟩🟩🟩🟩🟩🟩⬜⬜⬜⬜ 6/10 | 🔬 [中文报告 PDF](docs/report/A063880_report_zh.pdf) · [进度报告](docs/A063880-progress-report.md)：素因子 ≤ 3 的核心只有 108（Lean）；反例核心 > 10^16；偶核心结构定理（所有 k）；统一猜想 σ/σ*∈{1,2} 对 ≤3 素数核心成立；完整猜想仍开放 |

---

<a id="a340896"></a>
## ✅ OEIS A340896 — τ(n²) < 2τ(n) ⟺ n 是素数幂（已解决 / Solved）

**状态**：猜想已被完整证明并通过 Lean 内核验证（无 `sorry`，仅标准公理）。
**Status**: fully proved and Lean-kernel-verified (no `sorry`, standard axioms only).

### 路线图 / Roadmap

```
形式化陈述 ─→ 数学证明 ─→ Lean 验证 ─→ 独立审查 ─→ 中英论文 ─→ Zenodo 预印本 ─→ 投稿 JIS ─→ [ 审稿 ] ─→ 发表
    ✅           ✅          ✅           ✅          ✅            ✅              ✅          📍         ⬜
```

- [x] 1. 陈述形式化（注意 n = 1 的情形：`n = 1 ∨ IsPrimePow n`）
- [x] 2. 数学证明 — [PROOF.md](results/oeis-a340896/PROOF.md)
- [x] 3. Lean 证明 — [A340896.lean](results/oeis-a340896/A340896.lean)
- [x] 4. 独立审查 — [REVIEW.md](results/oeis-a340896/REVIEW.md)
- [x] 5. 论文 — [英文 PDF](results/oeis-a340896/paper/A340896-en.pdf) · [中文 PDF](results/oeis-a340896/paper/A340896-zh.pdf)
- [x] 6. 预印本 — doi:10.5281/zenodo.24671123
- [x] 7. 投稿 *Journal of Integer Sequences*（2026-11-29）
- [ ] 8. 📍 **等待审稿意见**，按意见修改 → 接收 / 发表
- [ ] ⏭️ 发表后：在 OEIS 条目中补充引用，向 formal-conjectures 提交 Lean 证明

---

<a id="a245212"></a>
## 🟡 OEIS A245212 — a(n) = σ(n) ⟺ n 是 2 的幂（部分结果 / Partial result）

论文 / Paper: *On OEIS A245212: A Reduction Identity, the Prime-Power Case, and a Lean Formalization*

**状态**：反方向（2 的幂 ⟹ 等式）、约化恒等式、素数幂情形均已证明并经 Lean 验证；**正方向仍开放**，与殆完美数问题纠缠。到 n ≤ 2·10⁷ 无反例。
**Status**: the power-of-two direction, a reduction identity and the prime-power case are Lean-verified; the forward direction is open (entangled with the almost-perfect-number problem).

### 路线图 / Roadmap

```
              ┌─ 部分结果线 ─→ 中英论文 ─→ 预印本 ─→ 投稿 JIS ─→ [ 审稿 ] ─→ 发表
              │       ✅           ✅        ✅          ✅          📍          ⬜
反方向+约化 ──┤
+素数幂 ✅    └─ 完整证明线 ─→ [ 正方向 a(n)=σ(n) ⟹ n=2^k ] ─→ Lean 去掉最后一个 sorry
                                       📍 开放（≈ 殆完美数问题）           ⬜
```

- [x] 1. 反方向：n = 2^k ⟹ a(n) = σ(n)（`a_eq_sigma_of_eq_two_pow`）
- [x] 2. 约化恒等式 a(n) − σ(n) = Σ (n/d)(2d − 1 − σ(d))（`a_sub_sigma_eq_sum`）
- [x] 3. 素数幂情形（`eq_of_a_prime_pow_eq_sigma`）
- [x] 4. 论文 — [英文 PDF](results/oeis-a245212/paper/A245212-en.pdf) · [中文 PDF](results/oeis-a245212/paper/A245212-zh.pdf)
- [x] 5. 预印本 — doi:10.5281/zenodo.24670719
- [x] 6. 投稿 *Journal of Integer Sequences*（2026-11-29）
- [ ] 7. 📍 **等待审稿意见**
- [ ] 8. 📍 **正方向（开放）**：`OeisA245212.conjecture` 中仍有一个 `sorry`

文件 / Files: [说明 docs/A245212.md](docs/A245212.md) · [Lean MathProof/A245212.lean](MathProof/A245212.lean)

---

<a id="a228993"></a>
## 🔬 OEIS A228993 — 连分数收敛子变换在 (3,4) 上的普适性（进行中 / In progress）

**猜想**：对 (3,4) 内任意无理数 x，迭代极限 L(x) = L(π) = 3.27650338501442…
**状态：开放。** 已证引理 A、B、C，定理 A1（链条件到深度 245），条件性定理 T\* 和 R。第 9 轮发现：对始终保持无理的轨道，定理 R′ 不需要引理 E。剩下两个障碍：
- **D / D″**：关于极限 L 自身偏商增长的无穷丢番图条件（数值上对 k < 156 成立，余量极大）；
- **E**：f(X) 中没有有理数（分母 ≤ 200 已严格排除）。

### 路线图 / Roadmap

详细路线（成功/放弃判据、转向关系）见 [ROADMAP.md](results/oeis-a228993/ROADMAP.md)。

```
引理 A,B,C ─→ 定理 T* ─→ A1 链到深度 245 ─→ B 定理 R ─→ E3 绕开 E ─→ C1 攻 D″ ─→ C2 ─→ E2 ─→ C3 ─→ E4 ─→ W 写论文
    ✅           ✅            ✅              ✅         ❌ 放弃        📍         ⬜     ⬜     ⬜     ⬜      ⬜
                                                     （第 9 轮）    （第 10 轮）
```

| 路线 / Route | 内容 | 状态 |
|---|---|---|
| 基础 | 引理 A（柱集压缩）、B（单侧极限）、C（f²(X) ⊂ I(3,3,1)） | ✅ |
| T\* | 猜想 ⇐ D + E | ✅ 条件性 |
| A1 | 链条件：f⁸(x) 落在 245 层柱集，直径 ≤ 3.4×10⁻²⁶⁷ | ✅（计算机辅助） |
| B | 定理 R：D 换成更弱的 D″ | ✅（第 8 轮；第 9 轮去掉对 E 的依赖） |
| E3 | 证明有理轨道深度增长，从而绕开 E | ❌ 第 9 轮放弃：深度下界 ⇔ D 型条件；副产品：定理 R′ 不需要 E |
| A2 | E-fin 扩到分母 ≤ 10⁴~10⁵ | 🟨 ≤ 300 已完成 |
| **C1** | **攻 D″：从 L = f(L) 自洽自举出 a_{s+1}(L) 的上界** | 📍 **第 10 轮** |
| C2 → C3 | 攻 D″：加权 PCM 理论 → 换度量 | ⬜ |
| E2 → E4 | 攻 E：同余结构 → 弱化 E | ⬜ |
| W | 写论文（随时可启动，所有路线失败时的终点） | ⬜ |

文件 / Files: [README](results/oeis-a228993/README.md) · [PROOF.md](results/oeis-a228993/PROOF.md) · [NOTES.md](results/oeis-a228993/NOTES.md) · [ROADMAP.md](results/oeis-a228993/ROADMAP.md)

---

<a id="a063880"></a>
## 🔬 OEIS A063880 — σ(n) = 2·usigma(n) ⟹ n ≡ 108 (mod 216)（进行中 / In progress）

**状态**：主定理 `OeisA63880.mod_216_of_a` 是**开放问题**，未证明。已证明它**等价于**两个下界 `4 ∣ n` 和 `27 ∣ n`（上界是自动的）。以下结论除注明外均已 Lean 验证（无 `sorry`，仅标准公理）。
**Status**: the main theorem is **open**. It is proved equivalent to the two lower bounds `4 ∣ n` and `27 ∣ n`.

### 路线图 / Roadmap

```
第1步 素数幂方程 ─→ 第3步 mod 216 ⟺ v₂=2 ∧ 27|n ─→ 化归为下界 4|n, 27|n ─→ ┬─ 4|n（无奇数项）  ─→ 主定理 ─→ 论文
       ✅                     ✅                          ✅                   │     🟨 ≤4 个奇素数已排除
                                                                              └─ 9|n / 27|n       ─→
                                                                                    📍 难点：不含 3 的偶数核心
```

- [x] 1. 第 1 步：素数幂方程（`A_iff_prod`）
- [x] 2. 第 3 步：`n % 216 = 108 ↔ v₂(n) = 2 ∧ 27 ∣ n`（`mod_216_eq_108_iff`）
- [x] 3. 原定理 ⟺ `ExponentPinning`（`mod_216_iff_exponentPinning`）
- [x] 4. 上界自动成立，问题化归为下界 `4 ∣ n`、`27 ∣ n`（`exponentPinning_of_lower_bounds`）
- [x] 5. 工具：2-adic / 3-adic 恒等式、局部同余、梅森种子同余、无平方因子数不在序列中
- [ ] 6. 🟨 **下界 4 ∣ n**（等价于“没有奇数项”）
  - [x] 至多两个素数的核心只有 108（Lean）
  - [x] 不存在三个奇素数的核心（Lean）
  - [x] 不存在四个奇素数的核心（计算机辅助，[a063880_oddk.py](scripts/a063880_oddk.py)，尚未 Lean 化）
  - [x] **奇数核心至少 6 个素数，对任意指数成立**（精确计算，[a063880_rigorous_odd.py](scripts/a063880_rigorous_odd.py)）
  - [ ] 一般情形（Heath-Brown 迭代的后续非退化性缺口，见进度报告 §3）
- [ ] 7. 📍 **下界 9 ∣ n / 27 ∣ n**
  - [x] 含 3 的偶数三素数核心不存在（Lean）
  - [x] 分支 v₂ = v₃ = 2 至少还需 2 个平方素数（Lean）；**至少 5 个素数，对任意指数成立**（精确计算）
  - [x] **偶数三素数核心 2^a·q^b·s^c 对所有 a 都不存在**（Lean：`not_core_even_three_prime`）⇒ **素因子 ≤ 3 的核心只有 108**（Lean：`eq_108_of_card_primeFactors_le_three`）
  - [ ] 📍 **给 a = v₂(n) 定上界**——不含 3 的偶数核心中 r(2,a) → 2，Dickson 型有限性失效，这是整个问题的核心难点
- [ ] 8. 把计算机辅助结果 Lean 化
- [x] 9. 研究：Zsigmondy / bounded-box / Heath-Brown–Nielsen 调研；根基界 core < (2·rad)^{2^{2k−1}}；无伪解；无全 k 局部障碍（见[进度报告](docs/A063880-progress-report.md)）
- [ ] 10. 主定理（开放）；当前成果见 [中文报告 PDF](docs/report/A063880_report_zh.pdf)、[进度报告](docs/A063880-progress-report.md) 与 [总览](docs/A063880-status.md)
  - 收尾（2026-11-30）：剩余难点全部归结为“无穷远解”，其中 |F|=1 情形等价于 Lehmer 型方程 φ(n)/n = r(p,e)/2，形式上类似 Lehmer 欧拉函数问题、Steinerberger 猜想（**仅为类比，未证明任何等价或互推关系**）
- [x] 11. **新突破（2026-11-30 下午，进度报告 §11–§19）**
  - [x] 偶核心结构定理（对所有 k）：素数大小有界 ⇒ 指数 ≤ 2^{k−1}(1+kX)（无条件）；大小有界，除非出现偶数无穷远解；k=3 无条件。非零性工具 T1–T3 已 Lean 化（[A063880Structure.lean](MathProof/A063880Structure.lean)）
  - [x] k=3、N 足够大：只剩 28 种指数组合（7 种平衡组合是硬核）
  - [x] **反例核心 > 10^16**（精确计算 [powerful_survey](scripts/a063880_powerful_survey.py)；此前 OEIS 只验证到 10^6）
  - [x] **统一猜想 σ/σ* ∈ {1,2} 对核心 ≤ 3 个素数成立**；特别地 σ = 3σ* 在这个范围内无解（[sister_c3](scripts/sister_c3_three_primes.py)）

文件 / Files: [Lean MathProof/A063880.lean](MathProof/A063880.lean) · [说明 docs/A063880.md](docs/A063880.md) · [文献 docs/A063880-literature.md](docs/A063880-literature.md) · 脚本 [verify](scripts/a063880_verify.py) · [cores](scripts/a063880_cores.py) · [target](scripts/a063880_target.py) · [oddk](scripts/a063880_oddk.py)

---

## 构建 / Build

```
lake build
lake env lean Axioms.lean
```

Lean 4.33.1，Mathlib 版本与 google-deepmind/formal-conjectures 一致（`0df444a3`）。
