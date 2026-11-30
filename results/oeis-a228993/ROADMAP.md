# ROADMAP：A228993 接下来怎么证，走不通怎么办

（2026-11-30，第 5 轮之后。harness 每轮读这份文件，选一条路线推进，并更新路线状态表。）

---

## 0. 一页纸现状

**猜想**：设 $f(x)$ 是以 $x$ 的收敛子为项的广义连分数。对 $(3,4)$ 内的任意无理数 $x$，都有 $\lim f^n(x)=L=3.2765033850\ldots$

**已经严格证明的**（详见 PROOF.md）：

| 结果 | 内容 |
|---|---|
| 引理 A | 前 $k+1$ 个偏商相同 ⇒ $\lvert f(x)-f(y)\rvert\le\frac98 9^{-(k+1)}\lvert I_k\rvert$ |
| 引理 B | 有理点处单侧极限的闭式 $f(r^\pm)=G(c_0,\dots,c_{m-1},T_r)$ |
| 引理 C | $f^2(X)\subset[3.27465,3.28324]\subset I(3,3,1)$，手算证明，并用区间算术复核 |
| E-loc / E-meas | $x$ 从一侧靠近 $\rho$ 时 $f(x)\ne f(\rho^\sigma)$；$f(X)$ 的测度为 0 |
| E-fin | 分母 $\le200$ 的有理数都不在 $f(X)$ 中（计算机辅助） |
| 定理 T* | 猜想 ⇐ D + E |
| 定理 R（草稿） | 猜想 ⇐ D″ + E，其中 D″ 比 D 弱 |

**两个障碍**：

- **D（或更弱的 D″）**：迭代区间不能卡在低深度有理数上。这等价于 $L$ 不会离深度为 $s$ 的有理数近到 $9^{-s}|I_{s-1}|$（用 D″ 时是 $9^{-2s}|I_{s-1}|$）量级。
  能证明的界是 $e^{-O(s^2)}$，需要的是 $e^{-O(s)}$。数值上从未触发：到 $k=156$ 余量都极大。
- **E**：$f(X)\cap\mathbb Q=\varnothing$。逐个有理数可以判定，但没有一次性的证明。

---

## 1. 文献调研结论

1. **这个问题没有已知证明。** OEIS A228993（Kimberling, 2013）只给出猜想。OEIS wiki 上的 “Convergents constant” 页面
   （Marvin Ray Burns 等，约 2011 年）明确标注为未经证明、基于经验。对 $(1,2)$ 的 $3/2$，只有 Lichtblau（MathGroup 2011）的启发式论证：
   假设尾部自相似，解不动点方程 $x=1/(x-1)-(x-1)$ 得到 $3/2$。他本人说不知道迭代为什么收敛。
   **启示**：没有现成工具可以借用；我们手里的引理 A/B/C 已经超过公开文献的程度。
2. **分段压缩映射（piecewise contracting maps, PCM）理论是最对口的框架。**
   Catsigeras–Guiraud–Meyroneinc–Ugalde（arXiv:1108.1501，Dyn. Syst. 2016）定理 3.1：若吸引子 $\Lambda$ 与间断点集 $\Delta$ 保持正距离，
   则 $\Lambda$ 是有限个周期轨道的并。Nogueira–Pires–Rosales、Gaivão–Pires（arXiv:2404.02371）证明了“一般情况下吸引子与间断点不相交”。
   我们的 D 正是“吸引子 $\{L\}$ 避开间断点”的定量版本，$(1,2)$ 中的 $3/2$ 正是“吸引子落在间断点上”。
   **差别**：PCM 理论要求有限个分段；而我们的 $f$ 在每个有理数处都间断，间断点处处稠密。
   所以 $d(\Lambda,\Delta)>0$ 永远不成立，必须换成按跳跃大小加权的版本。
3. **广义连分数的无理性判据用不上。** Tietze 判据要求 $a_n\le b_n$；Hančl–Leppälä–Matala-aho–Törmä（arXiv:1409.1511）
   引理 2.3 要求 $\limsup\log\prod a_k/\log B_n<1$。他们明确说，部分分子增长快于部分分母时没有判据。
   我们的整系数形式中 $a_n=q_{n-1}q_n$、$b_n=p_n$，正是这种情形。
   **实测**（Round 6）：$f(x)$ 的收敛子化简后分母约为 $\prod q_i\cdot L^n$，完全没有约分抵消（$\pi$ 在 $n=30$ 时 $\log_{10}$(分母·误差)$=242$）。
   所以“用收敛子逼近证明无理性”的路线**确定走不通**。

---

## 2. 路线总图

```
                 ┌──────────── A：无条件的有限结果（一定能做完）────────────┐
现状 ──┬─────────┤  A1 链条件做到深度 K（区间算术 + 有理点排除）            │──→ W：写论文
       │         │  A2 E-fin 扩大到 q≤10^4~10^5                           │
       │         └──────────────────────────────────────────────────────────┘
       │
       ├── B：把定理 R 写成严格证明（绕开 D 的结构部分）── 成功 → 主攻 D″
       │
       ├── C：攻 D″（核心障碍）
       │      C1 自洽自举 ──失败──→ C2 加权 PCM 理论 ──失败──→ C3 换度量 ──失败──→ W（作为开放问题）
       │
       └── E：攻 E
              E3 绕开 E（有理轨道深度增长）──失败──→ E2 结构/同余 ──失败──→ E4 弱化 E ──失败──→ W
```

**建议顺序**：A1 → B → E3 → C1 → C2 → E2 → C3 → E4。W 可以随时启动。
理由：A1、B 是“一定有产出”的；E3 如果成功，E 就整个消失；C 系列难度最高，放在后面。

---

## 3. 各路线细节

每条路线都列出：**目标**、**步骤**、**成功判据**、**放弃判据**、**放弃后去哪**。

### A1　链条件做到深度 $K$（无条件，计算机辅助）

- **目标**：严格证明“对所有 $x\in X$，$f^{n}(x)\in C_K$”，$K$ 尽量大（目标 $K\ge15$）。
  由此得到 $\operatorname{diam}f^{n}(X)\le|C_K|$，也就是所有轨道在 $n$ 步内进入 $L$ 的 $10^{-N}$ 邻域。这是一个可以写进论文的无条件定理。
- **步骤**：
  1. 从引理 C 的 $C_2$ 出发，逐层计算 $f(C_k\cap\text{当前集合})$ 的严格包络，包括有理点；
  2. 当包络因为有理点附加项 $\tfrac13 9^{-m}$ 过宽时（数值上 $k\gtrsim16$ 开始），对包络内深度 $\le k+1$ 的有理数逐个调用 `exclude_eloc` 排除；
  3. 换用 Arb（python-flint）提高速度。
- **成功判据**：`verify_rigorous.py` 新增的步骤报告 $K\ge15$。
- **放弃判据**：在某一层，需要排除的有理数个数随 $k$ 指数增长，且单个排除的耗时超过 10 分钟。
- **放弃后**：记录能达到的最大 $K$，直接转 W。$K$ 多大都是有效结果。

### A2　E-fin 扩大范围

- **目标**：把“分母 $\le Q$ 的有理数都不在 $f(X)$ 中”推到 $Q=10^4$ 或 $10^5$，作为 E 的证据和 A1 的子程序。
- **步骤**：用 Arb 重写 `exclude_eloc`；按分母分批，结果写进 NOTES 的表格。
- **成功判据**：$Q\ge10^4$，并且没有任何有理数被确认在 $f(X)$ 中。
- **放弃判据**：不适用，跑多少算多少。**如果找到某个 $r\in f(X)$**（搜索沿一条无限分支走下去，且不是 E-loc 的情形），
  就立刻转 **E-反例分支**：构造出对应的 $x$，验证 $f(x)=r$，检验 $L(r)$ 是否等于 $L$。
  若 $L(r)=L$，E 不再必要，改走 E3；若 $L(r)\ne L$，**猜想不成立**，写成反例。

### B　定理 R 严格化

- **目标**：把 PROOF.md §6.3 的草稿写成完整证明（仍假设 D″ 和 E）。
- **步骤**：
  1. 把 6.1 的单侧 Lipschitz 常数推导写全，常数 $\tfrac94$ 也要核实；
  2. 第 4 步：处理多个边界在柱集端点附近聚集的情形（尾组）；
  3. 第 5 步：$M$ 的 $o(1)$ 项要给出显式界；
  4. 在 `verify.py` 中对 $\mu_\pm$ 和 $K_s$ 加数值检验。
- **成功判据**：草稿中列出的三处缺口全部补上，STATUS 改为 PROVED (conditional on D″, E)。
- **放弃判据**：发现 D″ 本身不足以保证恢复，需要更强的条件。
- **放弃后**：把需要的更强条件精确写下来，并与 D 比较。如果它退化成 D，就说明绕开路线无效，回到 C1 直接攻 D。

### C1　自洽自举（攻 D″ 的第一选择）

- **想法**：D″ 失败 ⇔ $L$ 离某个深度 $s$ 的有理数 $r$ 极近 ⇔ $a_{s+1}(L)$ 极大。
  同时 $L=f(L)$，而 $f$ 在 $r$ 附近的单侧展开是显式的（引理 B、E-loc 中的 $\delta$ 展开）。
  目标是从 $L=f(L)$ 推出 $a_{s+1}(L)$ 的上界，比现在的 $e^{O(s^2)}$ 更好。
- **步骤**：
  1. 把 $L$ 在 $r$ 附近写成 $L=\Phi_s(\rho+1/T_{s+1}(L))$，利用 $T_{s+1}(L)-T_r=\sum(\pm)(c_j-r)\prod w$ 的展开（与 E-loc 相同），
     得到 $L-f(r^\sigma)$ 的**主项**，而不只是上界；
  2. 主项满足自洽方程：$L-r\approx\Phi'\cdot\big(c_{s+1}(L)-r\big)\cdot(1+O(9^{-1}))$，其中 $c_{s+1}(L)-r\approx\pm1/(a_{s+1}q_s^2)$。
     两边都用 $a_{s+1}$ 表示，看能不能解出 $a_{s+1}$，或推出矛盾；
  3. 数值上先检验这个主项公式在 $L$ 的前 100 层是否精确到 $1\pm10\%$。
- **成功判据**：得到 $a_{s+1}(L)\le C^s$，或者 $a_{s+1}(L)\le 81^s$ 量级（足以推出 D″）。
- **放弃判据**：主项方程对 $a_{s+1}$ 是恒等式（任何 $a_{s+1}$ 都自洽），也就是没有信息量。
  我预计有相当大的可能落到这一步：$(1,2)$ 中的极限 $3/2$ 正好落在间断点上，说明单靠 $L=f(L)$ 这个自洽方程，排除不了“极限贴着有理数”的情形。
- **放弃后**：去 C2。记录“自洽方程没有信息量”的精确原因，例如给出一族形式解。

### C2　加权 PCM 理论

- **想法**：推广 CGMU 定理 3.1 的证明（arXiv:1108.1501 附录 A.2），把 $d(\Lambda,\Delta)>0$ 换成：
  $$\sum_{r\in\Delta}\mathbf 1\big[\,|r-\Lambda|<\kappa\cdot\mathrm{jump}(r)\,\big]<\infty .$$
  意思是只要求吸引子避开“跳跃相对距离足够大”的间断点，并且例外只有有限个。
- **步骤**：
  1. 读 CGMU 引理 A.2 的证明，看“atom 落在单一连续分支”这一步在可数分支下需要什么；
  2. 把我们的跳跃界 $J(r)\le\varepsilon_{s-1}$ 和单侧压缩 $K_s$ 代进去。
- **成功判据**：得到一个抽象定理，其假设可以由 A1、A2 的有限计算加上一个尾部估计来验证。
- **放弃判据**：抽象定理的假设在我们的情形下仍然等价于 D″。我预计大概率如此，但这个推广本身可能值得写进论文。
- **放弃后**：去 C3。

### C3　换度量

- **想法**：找一个度量，使得 $f$ 关于它是真正的压缩，从而让间断点“看不见”。
  候选：Baire 空间上的度量 $d(x,y)=|I_{k(x,y)}|$ 已被 v1 反例否定；可以考虑混合度量 $\min(|x-y|^\alpha,\,|I_{k(x,y)}|)$，
  或者以 $f(r^\pm)$ 为“粘合点”的商空间。
- **放弃判据**：任何这样的度量，在 $L$ 附近都等价于要求 D 成立。
- **放弃后**：去 W，把 D″ 作为开放问题写出来。

### E3　绕开 E：有理轨道的深度增长（攻 E 的第一选择）

- **想法**：如果某个 $f(x)=y$ 是有理数，只需证明 $L(y)=L$。数值上有理轨道的连分数深度增长极快：
  $7/2$ 的轨道深度依次为 $3\to7\to17\to118$，$39/10$ 的为 $5\to13\to77\to2696$。
  理由是 $f(z)=\Phi_M(z)$ 的高度约为 $\prod q_i^2$，深度约为 $M^2$。
- **步骤**：
  1. 系统测量：对大量有理数 $z$，记录 $\mathrm{depth}(f(z))$ 与 $\mathrm{depth}(z)$ 的关系，找出类似 $\mathrm{depth}(f(z))\ge2\,\mathrm{depth}(z)-C$ 的经验不等式；
  2. 用高度下界加偏商上界来证明它：$\mathrm{depth}\ge\log(\text{分母})/\log(1+\max a_i)$。关键是给 $f(z)$ 的偏商一个上界；
  3. 若成功，把有理点并入链论证：附加项 $9^{-\mathrm{depth}}$ 变得可以忽略。
- **成功判据**：严格证明 $\mathrm{depth}(f(z))\ge(1+\eta)\,\mathrm{depth}(z)$ 对某个 $\eta>0$ 成立（至少对 $C_2$ 内的 $z$）。
- **放弃判据**：发现 $f(z)$ 的偏商上界本身就是一个 D 型的丢番图条件（$f(z)$ 不能太接近低高度有理数）。
- **放弃后**：去 E2。

### E2　结构与同余

- **想法**：若 $f(x)=u/v$ 是有理数，则所有尾项 $T_i=u_i/v_i$ 都是有理数，并且 $T_{i+1}=v_iq_i/(u_iq_i-p_iv_i)$。
  在模小素数或 $p$-adic 意义下寻找矛盾，例如 $\gcd(v_i,q_i)$ 的约束，或分母的 $p$-adic 赋值随 $i$ 的变化。
- **步骤**：从 A2 的排除搜索里，取出“活得最久”的分支，观察它们的 $u_i,v_i$ 有没有规律。
- **成功判据**：找到一个对所有分支都成立的同余障碍。
- **放弃判据**：活得最久的分支看起来没有算术规律。
- **放弃后**：去 E4。

### E4　弱化 E

- **目标**：链论证实际只需要“$f(X)$ 中的有理数（如果有）深度足够大”，即深度 $\ge\psi(\text{它与 }L\text{ 的距离})$。
  这比 E 弱，可能可以从 A2 的有限计算加上一个尾部论证得到。
- **放弃后**：去 W，把 E 作为开放问题。

### W　写论文（随时可启动，所有路线失败时的终点）

- **标题建议**：*On the iterated convergent continued fraction map: a conditional proof of universality on (3,4) and the obstructions*。
- **内容**：
  1. 引理 A、B、C（无条件）；
  2. A1 的计算机辅助定理（无条件）；
  3. 定理 T*、R（条件性）；
  4. 障碍 D/D″ 和 E 的精确陈述、数值证据，以及为什么现有方法不够；
  5. 与 $(1,2)$ 的对照，以及与 PCM 理论的联系。
- **格式**：仿照仓库里 A340896、A245212 的论文结构（中英两版），放在 `results/oeis-a228993/paper/`。

---

## 4. 路线状态表（harness 读写这一节）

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

状态取值：`OPEN` / `IN PROGRESS (round N)` / `DONE (结果一句话)` / `ABANDONED (放弃原因一句话) → 下一路线`。

## 5. 全局规则

1. 一轮只推进一条路线；放弃一条路线时，必须写明放弃判据是如何被触发的，附上数值或推理。
2. 任何“证明了”的说法，都要在 PROOF.md 里写全，并在 verify 脚本里加对应检查。
3. **一旦发现 $r\in f(X)$，或者找到某个 $x$ 使 $L(x)\ne L$**：立即停止其它路线，按 A2 的“E-反例分支”处理。
4. 所有路线都 `ABANDONED` 之后，只做 W。
