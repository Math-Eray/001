# ROADMAP2：A228993 第二阶段（2026-12-01）

第一阶段（ROADMAP.md）已结项：论文 `paper/A228993-{en,zh}.pdf` 写明了全部结果，以及一个稳定的障碍——
“$L$ 不会异常接近低深度有理数”，需要的界是 $e^{-O(s)}$，能证明的只有 $e^{-O(s^2)}$。
第二阶段不再正面硬攻这个障碍，而是三件事：

1. **拿一个完整的定理**：$(1,2)$ 区间的姊妹猜想 $L(x)=3/2$（路线 R3）；
2. **把已有成果做实**：计算前沿推远（P1），核心引理 Lean 形式化（P2）；
3. **只保留两条有新信息的攻坚路线**：自洽递推的多层分析（R1），以及 $L$ 的闭式或函数方程搜索（R2）。

harness 每轮读这份文件，选一条路线推进，并更新 §4 的状态表。全局规则与第一阶段相同（见 app_spec.txt）。

---

## 0. 新线索（2026-12-01 的实验）

$(1,2)$ 上的轨道：$\varphi,\ \sqrt2,\ \pi/2,\ e-1,\ 1.9+\delta,\ 1.01+\delta$ 全部**从左侧**收敛到 $3/2$，
误差每步约乘以 $0.050$（例如 $\varphi$：$-0.101\to-0.0097\to-4.9\times10^{-4}\to-2.5\times10^{-5}\to\cdots$），是几何收敛。
对应的连分数在 $3/2=[1;2]$（左侧表示；$[1;1,1]$ 对应右侧）之后出现一个每步约放大 20 倍的大偏商（25、505、10102、……）。

**解释**：$3/2$ 是幽灵不动点，$f(3/2^-)=3/2$ 精确成立（第一阶段 §11 已验证），并且从左侧吸引。
与 $(3,4)$ 不同，这里的极限是一个**已知的有理数**，所以不存在“$L$ 是否异常接近有理数”这种 D 型丢番图障碍。
需要证明的是：(a) 局部/全盆吸引：整个左侧柱集 $(4/3,3/2)$ 被映回自身，并以显式常数 $<1/5$（渐近 $1/20$）收缩；(b) 全局进入：$(1,2)$ 中每个（保持无理的）轨道在 $\le2$ 步内进入 $(4/3,3/2)$；(c) 隔离有理点（$(1,2)$ 版条件 E）。

其它区间的数值极限：$(0,1)$：$0.555753\ldots$；$(2,3)$：$2.348407\ldots$；$(4,5)$：$4.223470\ldots$；$(5,6)$：$5.185656\ldots$；
$(6,7)$：$6.158103\ldots$；$(7,8)$：$7.137356\ldots$。在 $n\le7$ 的区间里，**只有 $(1,2)$ 的极限是有理数**。

---

## 1. 路线总图

```
P1 计算前沿（必有产出）  ──→ 更新论文数字
P2 Lean 形式化（必有产出）──→ 论文加一节“形式化”
R3 (1,2) 完整定理（最有希望）── 成功 → 新论文 / 并入现论文
      │ 失败（全局进入证不出）→ R3′：局部定理 + 计算机辅助的全局部分
R1 多层自洽递推 ── 失败 → R2
R2 L 的闭式/函数方程搜索 ── 失败 → 结项
R4 幽灵三次方程（D_0 全证）──（独立的数论小题，可随时做）
R5 其它区间的统一处理 ──（R3 成功后再做）
```

**建议顺序**：R3 → P1 → R1 → P2 → R4 → R2 → R5。
P1、P2 是“保底”路线，在 R 系列卡住时穿插着做。

---

## 2. 各路线细节

### R3　$(1,2)$ 上的完整定理：$L(x)=3/2$（第一优先）

- **目标**：严格证明 $(1,2)$ 上 $L(x)=3/2$（OEIS A229350，Kimberling 2013）。
  - **主定理（无 D 型条件、纯手算）**：对 $(1,2)\setminus\mathbb Q$ 中每个**轨道保持无理**的 $x$，都有 $f^n(x)\to3/2^-$，且进入 $(4/3,3/2)$ 后几何收敛，渐近比 $1/20$。
  - **注意区分左右表示**：$3/2$ 的**左侧**柱集是 $I([1;2])=[4/3,3/2]$（$x=[1;2,N,\dots]<3/2$），**右侧**是 $(3/2,2)$（$a_1=1$，靠近 $3/2^+$ 时前缀为 $[1;1,1]$）。
- **步骤**：
  1. **全盆自映射与几何收缩（$a_1=2$，即 $x\in(4/3,3/2)\setminus\mathbb Q$）**。
     无需取大 $N_0$，也无需区间算术覆盖：对任意 $x\in(4/3,3/2)\setminus\mathbb Q$，所有 $i\ge2$ 的收敛子满足 $c_i\in[c_2,3/2)\subset[4/3,3/2)$。
     先推出一致尾项下界（如 $T_i\ge38/21$，从而 $\frac{1}{2T_i}\le\frac{21}{76}$），再展开 $\delta_i=T_i-2=(c_i-\tfrac32)-\frac{\delta_{i+1}}{2T_{i+1}}$，证明 $\delta_2<0$ 且 $|\delta_2|=O(\frac32-c_2)$，
     由此得到显式全盆收缩：
     $$0<\tfrac32-f(x)\le\kappa\big(\tfrac32-x\big)\qquad(\text{例如 }\kappa=\tfrac{21}{110}<\tfrac15\text{，并给出 }x\to3/2^-\text{ 时的渐近比 }1/20)。$$
  2. **全局进入（$a_1=1$ 与 $a_1\ge3$，纯手算 $\le2$ 步）**。
     - **右侧（$a_1=1$，$x\in(3/2,2)\setminus\mathbb Q$）**：$c_1=2$，对 $i\ge2$ 有 $c_i\in[3/2,2]$，手算 $T_2\in[15/8,8/3]$ 得 $f(x)\in[53/38,27/19]\subset(4/3,3/2)$，**1 步进入**。
     - **远左侧（$a_1\ge3$，$x\in(1,4/3)\setminus\mathbb Q$）**：对 $i\ge2$ 有 $c_i\in(1,4/3]$，利用精确不变尾项区间 $T_i\in[3/2,2]$（因 $1+\frac12=\frac32$ 且 $\frac43+\frac23=2$），严格得 $T_1\in(3/2,2)$，从而 $f(x)\in(3/2,5/3)\subset(3/2,2)$；若像仍无理，**第 2 步进入** $(4/3,3/2)$。
  3. **有理点隔离（$(1,2)$ 版条件 E）**。
     - **切勿试图用 (A$'$) 覆盖 $(4/3,3/2)$ 中的有理点**：低深度有理点 $y=[1;2,N]$ 无论离 $3/2^-$ 多近，截断后都跳回 $f([1;2,N])\to19/13\approx1.4615$，不收缩；$10/7=[1;2,3]$ 甚至在 3 步后跳到 $1.508>3/2$。
     - 如实将“轨道中途落到有理数”隔离为 $(1,2)$ 版条件 E（与 $(3,4)$ 中的 E 同类）；并用区间算术做 $(1,2)$ 版 E-fin（排除小分母有理像，同时排查 $f((1,2)\setminus\mathbb Q)$ 中是否存在反例）。
- **成功判据**：第 1、2 步的纯手算证明（含每步显式常数）及第 3 步的有理点分析完整写进 `PROOF12.md`（带 `STATUS` 行），并由 `verify12.py`（数值极值与渐近比校验）与 `rigorous12.py`（区间算术独立复核三情形及 $(1,2)$ 版 E-fin）验证通过。
- **放弃判据**：手算不等式在某个子区间失效且区间算术覆盖无法闭合，或发现不收敛到 $3/2$ 的无理轨道（立即触发紧急规则）。
- **放弃后**：转 **R3′**——仅证 $(4/3,3/2)$ 内的局部吸引定理 + 全局采样数值结论。

### P1　计算前沿推远（保底）

- **目标**：
  - 定理 A1 推到 $n=10$ 到 $12$（目前到 $n=8$，$d_8=245$）；
  - E-fin 推到 $q\le10^4$（并顺手对 $(1,2)$ 跑一次低分母 E-fin 扫描，兼顾搜反例）；
  - $\mathrm D_R$、$\mathrm D_0$ 沿 $L^*$ 前缀推到 $d\le1000$，并用区间算术严格化（目前是 mpmath 浮点）。
- **步骤**：先确认 `python-flint`（Arb）可用性（未装则安装或回退 `mpmath.iv`），重写 `chain_rigorous.py` 与 `exclude_eloc` 的内核；分批运行；把数字更新进论文的表格。
- **成功判据**：三项中至少两项达到目标，论文数字更新，两版 PDF 重新编译。
- **放弃判据**：不适用，做到多少算多少。

### P2　Lean 4 形式化（保底）

- **目标**：在仓库已有的 Lean 项目（`MathProof/`，lakefile 在仓库根目录）中形式化：
  1. 有限截断版的引理 A：对有限个尾项的广义连分数，$|\Delta T_0|\le9^{-(k+1)}|\Delta T_{k+1}|$；
  2. 有限截断版的引理 S；
  3. 引理 C 的有理数算术部分（例如 $3+1/(10/3+4/13)=465/142$ 等不等式，用 `norm_num`）；
  4. 若 R3 已完成，把 R3 的三情形手算核心（不变区间 $[3/2,2]$、$a_1=1$ 一步进入、$(4/3,3/2)$ 上有限截断版收缩）一并形式化——这部分全是纯有理不等式，适合做成完整的无 `sorry` 定理。
- **步骤**：先写有限版本，避开无穷连分数收敛性在 Mathlib 中的基础设施问题；再视情况补上极限版本。
- **成功判据**：`lake build` 无警告，`lake env lean Axioms.lean`（或 `#print axioms`）只出现标准公理，没有 `sorry`。
- **放弃判据**：极限版本缺少 Mathlib 支持时，只保留有限版本，并在论文中如实说明。

### R1　多层自洽递推

- **想法**：命题 C1 说 $a_{s+1}(L)$ 由前缀显式决定。看第 $s$ 层与第 $s+1$ 层同时满足递推时，会不会排除巨大的偏商：
  如果 $a_{s+1}$ 很大，$r_{s+1}$ 就极接近 $r_s$，于是 $w_{s+1}$ 与 $w_s$ 的关系受到约束。
- **步骤**：
  1. 先确认递推**单独**就能生成 $L$：从前缀 $[3;3]$ 出发，只用 $a_{s+1}=\lfloor\hat\zeta_{s+1}\rfloor$ 逐项生成，与 $L^*$ 比较 300 层。若一致，$L$ 就有了一个不依赖极限的构造性定义。
  2. 推导：大偏商在第 $s$ 层出现，对第 $s+1$、$s+2$ 层的 $\hat\zeta$ 意味着什么？写出主项。
  3. 做“扰动实验”：人为把某个 $a_{s+1}$ 换成很大的数，看递推在后续层是否自相矛盾（例如 $\hat\zeta$ 落到 $[0,1)$ 或为负）。
- **成功判据**：得到形如“$a_{s+1}>C^s$ ⇒ 第 $s+1$ 或 $s+2$ 层的递推矛盾”的严格命题。
- **放弃判据**：扰动后的递推照样自洽（大偏商不会被后续层否定）。
- **放弃后**：转 R2。

### R2　$L$ 的闭式或函数方程

- **步骤**：
  1. 用 1000 位精度的 $L$，配合 PSLQ（`mpmath.pslq` / `identify`）与常见常数做整数关系搜索：$1,L,L^2,\dots$（低次代数性），$T_L=(L+\sqrt{L^2+4})/2$，Lévy 常数，$\pi$，$e$，$\log2$，$\zeta(3)$ 等；
  2. 对其它区间（如 $(2,3),(4,5)$）的极限做同样的搜索，看各区间的极限之间有没有简单代数或整数关系。
- **成功判据**：找到可以验证到 1000 位的关系式。
- **放弃判据**：所有搜索在高度 $10^{12}$ 以内都没有关系，记录下界后结项。

### R4　幽灵三次方程（$\mathrm D_0$ 的完整证明）

- **目标**：证明对所有 $\rho=T-1/T$（$T=s/t$），三次方程 $cX^3+(d-a)X^2-(b+c)X-d$ 都没有根 $s/t$（引理 G2）。
  注意定位：即便证完 $\mathrm D_0$，也只排除失败模式 (a)（单侧幽灵），不覆盖跨线周期轨道等不等式型失败模式 (b)(c)，因此作为独立数论小题推进。
- **步骤**：研究矩阵乘积 $N$ 的第二行（递推 $X_k=p_kX_{k-1}+q_{k-1}q_kX_{k-2}$）模 $s$ 和模 $t$ 的结构；把搜索推到 $t\le10^4$。
- **成功判据**：严格证明，或找到反例（反例本身同样重要，要报告）。
- **放弃判据**：整除条件 $t\mid c,\ s\mid d$ 找不到结构性解释。

### R5　其它区间的统一处理（R3 之后）

- 对 $(n,n+1)$，$n\ge2$：引理 A 的因子变为 $1/n^2$，把第一阶段的结果统一写成依赖 $n$ 的版本；
- $(0,1)$ 的情形需要单独看，因为 $c_0=0$。

---

## 3. 全局规则（补充第一阶段）

1. R3 的产出放在 `PROOF12.md`、`verify12.py`、`rigorous12.py`，不要混进 $(3,4)$ 的文件。
2. 论文的任何改动都要同时更新中英两版，并重新编译。
3. Lean 文件放在 `MathProof/A228993*.lean`，并在 `MathProof.lean` 中 import。
4. 一旦发现 $(1,2)$ 中某个无理数的轨道**不**收敛到 $3/2$，立即停止其它工作并报告：这是对 OEIS 观察的反例。

## 4. 路线状态表（harness 读写）

```
ROUTE2 R3: DONE (round 15+20: pure hand proof in PROOF12.md — f is globally strictly injective on ALL of (1,2)\Q (Theorem 12.5) => UNCONDITIONALLY (no D, no E!) f^n(x)->3/2^- (asymptotic ratio 1/20) for all but countably many x in the ENTIRE interval (1,2) (full measure 1), and for every irrational-staying orbit; (1,2) E-loc + E-fin q<=200 via rigorous12.py; rational depth-drop counterexample 77/53->[1;2,43])
ROUTE2 P1: OPEN
ROUTE2 R1: ABANDONED (round 16: pure recursion from [3,3] matches L* for 300 terms with 0 mismatches, but for a true huge a_{s+1}=N>>L^{2s}, w_{s+1}-w_s and L-w_s cancel to leading order so layer s+1 stays completely self-consistent) -> R2
ROUTE2 P2: OPEN
ROUTE2 R4: ABANDONED (round 18: Theorem G4 excludes ALL left ghosts for q < q_245 ≈ 8.2e132 via global injectivity + Lemma G3 + Theorem A1; C modular sieve verified 0 ghosts among 56.7M candidates for t<=10000; 37 simultaneous s|d & t|c hits match random collision rate, no arithmetic obstruction for right ghosts)
ROUTE2 R2: ABANDONED (round 17: 1000-dps PSLQ with maxcoeff=10^12 found no algebraic relation of deg<=12 for L3 or T_L3 and no linear relation with 15 standard constants; 450-dps PSLQ found no log/exp or cross-interval linear/quadratic/reciprocal relations among L2..L5)
ROUTE2 R5: DONE (round 19: unified n>=2 formulas in PROOF.md §14 for Lemmas A(n), S(n), E-meas(n), E-loc(n), G3(n), global injectivity Inj(n), and Prop U1 proving 3/2 in (1,2) is the unique depth-1 ghost across all positive intervals (n,n+1))
```
