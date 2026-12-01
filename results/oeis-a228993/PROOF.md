# OEIS A228993：$(3,4)$ 内的普适性，证明骨架

**状态（2026-11-30，Round 3）**：**未证完。** 已严格证明的是引理 A、B、C，以及条件性定理 T*：
如果引理 D、E 成立，那么猜想成立。
E 是技术性问题，预期成立，但还没证；**D 是真正的障碍**，见 §5。

状态行（`run.sh` 会读取这几行）：

```
STATUS Lemma0: PROVED
STATUS LemmaA: PROVED
STATUS LemmaB: PROVED
STATUS LemmaC: PROVED (by hand, uses C0; confirmed by verify_rigorous.py)
STATUS TheoremA1: PROVED (computer-assisted, chain_rigorous.py) — for orbits whose first n-1 iterates are irrational: f^n(x) ∈ C_{d_n}, d_8 = 245, diam ≤ 3.4e-267
STATUS LemmaD: OPEN — genuine obstacle (infinite Diophantine condition on the limit)
STATUS LemmaE: OPEN — partial: E-loc PROVED, f(X) has measure 0 PROVED, no rational with q≤200 in f(X) PROVED (computer-assisted)
STATUS TheoremT*: PROVED (conditional on D, E)
STATUS TheoremR: PROVED (conditional on the explicit conditions D_0 + D_R/D″ of §6.7; E NOT needed for orbits that stay irrational — Round 9)
STATUS LemmaD″: OPEN — weaker than D (9^-2s instead of 9^-s), still an infinite Diophantine condition
STATUS PropositionC1: PROVED (if L=f(L)∈X exists: a_{s+1}(L) is determined by the explicit number f(r_s^σ) up to relative error 9^-s/3)
STATUS PropositionG: PROVED (a ghost one-sided fixed point ρ cannot coexist with an irrational fixed point L ∈ I(b_σ(ρ)))
STATUS PropInjective: PROVED (f is strictly injective on X=(3,4)\Q => Theorem R' holds for all but countably many x in (3,4), full measure 1, without E)
STATUS LemmaG3: PROVED (universal sign bias: f(x) < f(ρ^σ) strictly for every ρ ∈ (3,4)∩Q, every side σ, and every x ∈ I(b_σ)∩X)
STATUS TheoremG4: PROVED (every left ghost f(ρ^-)=ρ must lie in C_{245}, hence q >= q_{245} > 8.2e132)
STATUS LemmaD_0 (no ghosts): OPEN — left ghosts excluded for q < 8.2e132 (Theorem G4); right ghosts open (0 ghosts among 56.7M candidates for t<=10000)
STATUS Conjecture: OPEN
```

---

## 0. 记号

- $X=(3,4)\setminus\mathbb Q$。对 $x\in X$：偏商 $a_i=a_i(x)$，收敛子 $c_i=p_i/q_i$。
- 广义连分数 $G(t_0,t_1,\dots)=t_0+\cfrac{1}{t_1+\cfrac{1}{t_2+\cdots}}$。$f(x)=G(c_0,c_1,c_2,\dots)$。
- 柱集 $I(a_0,\dots,a_k)$ 指前 $k+1$ 个偏商为 $a_0,\dots,a_k$ 的实数的闭包，长度为
  $|I_k|=\dfrac{1}{q_k(q_k+q_{k-1})}\le q_k^{-2}$。
- 尾项 $T_i(x)=G(c_i,c_{i+1},\dots)$，满足 $T_i=c_i+1/T_{i+1}$，且 $f(x)=T_0$。

## 引理 0（良定义）　**PROVED**

对 $x\in X$，所有 $c_i\in[3,4]$，所以 $T_i$ 收敛，且 $T_i\in[3,\,4+\tfrac13]$。

*证明。* $c_0=3$；$i\ge1$ 时 $c_i=[3;a_1,\dots,a_i]\in[3,4]$。部分分母 $\ge 3>0$、部分分子为 1，
且 $\sum c_i=\infty$，由 Seidel–Stern 定理知广义连分数收敛。因为 $T_{i+1}\ge3$，所以
$T_i=c_i+1/T_{i+1}\in[3,4+1/3]$。∎

## 引理 A（柱集上的压缩）　**PROVED**，`verify.py` §4

若 $x,y\in X$ 共享 $a_0,\dots,a_k$，则
$$|f(x)-f(y)|\;\le\;\tfrac98\,9^{-(k+1)}\,|I_k| \;=:\;\varepsilon_k .$$

*证明。* 收敛子 $c_0,\dots,c_k$ 只依赖 $a_0,\dots,a_k$，所以 $\Delta c_i:=c_i(x)-c_i(y)=0$（$i\le k$）。
$j\ge k$ 时 $c_j(x),c_j(y)$ 都是以 $a_0,\dots,a_k$ 开头的有理数，落在闭柱集 $I_k$ 内，所以 $|\Delta c_j|\le|I_k|$。
由 $T_i=c_i+1/T_{i+1}$ 得
$$\Delta T_i=\Delta c_i-\frac{\Delta T_{i+1}}{T_{i+1}(x)\,T_{i+1}(y)},\qquad \Big|\frac1{T_{i+1}(x)T_{i+1}(y)}\Big|\le\frac19 .$$
从第 $k+1$ 层往上推 $k+1$ 次，得到 $|\Delta T_0|\le 9^{-(k+1)}|\Delta T_{k+1}|$。
再往下展开（截断误差同样以 $9^{-n}$ 趋于 0）：
$|\Delta T_{k+1}|\le\sum_{j\ge0}9^{-j}|\Delta c_{k+1+j}|\le\tfrac98|I_k|$。∎

*注。* 数值上最坏比值约 0.545。在 $C_2=I(3,3,1)$ 内有 $c_i\ge 3.25$（$i\ge1$），因数 9 可以换成约 $10.5$。

**推论 A1。** $f$ 在每个无理点 $z\in(3,4)$ 处连续（作为 $(3,4)$ 上的函数）。

对无理点 $x$ 直接用引理 A。对有理点 $y=[a_0;\dots,a_m]$（$m>k$），同样的推导在第 $m$ 层多出一项
$1/T_{m+1}(x)\le 1/3$，得到
$$|f(x)-f(y)|\le\varepsilon_k+\tfrac13\,9^{-m}. \tag{A$'$}$$
当 $y\to z$ 时 $m\to\infty$，所以也趋于 0。∎

## 引理 B（有理点的单侧极限）　**PROVED**，`verify.py` §3

设 $r\in(3,4)\cap\mathbb Q$，从 $\sigma$ 侧逼近 $r$ 的那个连分数表示为 $[b_0;\dots,b_m]$，其收敛子为 $c_0,\dots,c_m=r$。则
$$f(r^\sigma)=\lim_{x\to r^\sigma,\,x\in X}f(x)=G\big(c_0,\dots,c_{m-1},\,T_r\big),\qquad T_r=\frac{r+\sqrt{r^2+4}}2 .$$

*证明。* 当 $x\to r^\sigma$ 时，$x$ 以 $[b_0;\dots,b_m]$ 开头，且 $a_{m+1}(x)\to\infty$；
$j>m$ 的收敛子落在长度 $\le 1/(a_{m+1}q_m^2)\to0$ 的柱集里，所以都趋于 $r$。
由引理 A 证明中的尾项压缩，$T_{m+1}(x)\to G(r,r,\dots)=T_r$，从而 $T_m\to r+1/T_r=T_r$。∎

**更正（Round 5）。** 以前我说 $f(r^\pm)$ 总是二次无理数，这是错的。当 $r^2+4$ 是有理数的平方时，$T_r$ 是有理数，
此时 $f(r^\pm)$ 也是有理数。这种 $r=p/q$ 对应毕达哥拉斯三元组 $(p,2q,m)$。例如：
- $r=15/4$：$T_r=4$，$f(r^\pm)=55/17,\ 647/200$；
- $r=91/30$：$T_r=10/3$，一侧的极限为 $33/10$。

一般情况下 $f(r)$ 本身（有限广义连分数）不等于任何一侧的极限。例如 $f(7/2)=23/7\approx3.2857$，
而 $f(7/2^-)=3.26556$，$f(7/2^+)=3.23444$。
$(1,2)$ 中的情形是 $f(3/2^-)=3/2$、$f(3/2^+)=7/5$：$3/2$ 夹在自己的两个单侧像之间，迭代在这里卡住，
这就是 $L(\varphi)=3/2$ 的机制（NOTES §3）。

## 引理 C（有限起步）　**PROVED**（手算；`verify_rigorous.py` 用区间算术独立复核）

$$f^2(X)\subset\Big[\tfrac{465}{142},\,\tfrac{2643}{805}\Big]=[3.274647\ldots,\;3.283229\ldots]\subset C_2^\circ,\qquad C_2=I(3,3,1)=[13/4,\,23/7]=[3.25,\,3.28571\ldots].$$

*证明。* 记号同前，并用到两个事实：
对有理点 $y=[a_0;\dots,a_m]$，其尾项满足 $T_m=c_m$；对任意点，所有 $T_i\ge c_i$。

**第一步：$f(X)\subset[3+3/13,\;3+13/42]=[3.2308,3.3095]$。**
$f(x)=3+1/T_1$，$T_1=c_1+1/T_2$，其中 $c_1\in(3,4]$，$T_2\in[3,13/3]$（引理 0）。
所以 $T_1\in(3+3/13,\;4+1/3]$，$f(x)\in[3+3/13,\;3+13/42)$。
因为 $3+1/5<3+3/13$ 且 $3+13/42<10/3$，所以 $f(X)\subset I(3,3)\cup I(3,4)$，并且 $10/3\notin f(X)$。

**第二步：对 $y\in(I(3,3)\cup I(3,4))\setminus\{13/4,10/3\}$（有理、无理都包括），$f(y)\in[465/142,\,2643/805]$。**
这样的 $y$ 深度 $\ge2$，所以 $T_2(y)$ 有定义，并且 $T_2\in[\ell,\;h+1/\ell]$，其中 $[\ell,h]$ 是对应的柱集。
（$T_2\ge c_2\ge\ell$；若 $y$ 的深度 $>2$，则 $T_2=c_2+1/T_3\le h+1/\ell$；若深度恰为 2，则 $T_2=c_2\le h$。）

- 前缀 $[3;3]$：$[\ell,h]=[13/4,10/3]$，$T_2\in[13/4,\,142/39]$，
  $T_1=10/3+1/T_2\in[10/3+39/142,\;10/3+4/13]=[3.60798,3.64103]$，
  所以 $f(y)=3+1/T_1\in[3+39/142,\,3.27716]=[3.274647,\,3.27716]$。
- 前缀 $[3;4]$：$[\ell,h]=[16/5,13/4]$，$T_2\in[16/5,\,57/16]$，
  $T_1=13/4+1/T_2\in[13/4+16/57,\;13/4+5/16]=[3.53070,3.56250]$，
  所以 $f(y)=3+1/T_1\in[3.28070,\,3.28323]$。

**第三步。** 由第一步，$f(X)$ 只可能在两个特殊点 $13/4$、$10/3$ 上落在第二步的范围之外。
$10/3\notin f(X)$ 已由第一步得到；$13/4\notin f(X)$ 由命题 C0 得到（也可以直接看出：$T_1$ 只能取
$[4+3/13,\,13/3]$（$a_1=1$）或 $\le 7/2+1/3$（$a_1\ge2$）中的值，所以 $f(X)$ 与 $(3.2364,\,3.2609)$ 不相交）。
由第二步即得结论。∎

这个证明**不依赖引理 E**：第二步对 $f(X)$ 中可能出现的有理数同样成立。

`verify_rigorous.py` 用 `mpmath.iv` 区间算术，在 0.8 秒内独立复核：
- $f(X)$ 的外包络是 763 段，凸包为 $[3.23439,3.30279]$；
- $f^2(X)$ 的包络在 $[3.274647,3.283230]$ 内；
- $f(X)$ 的包络中没有需要单独排除的特殊有理点。

（Round 2 时我说过“$13/4$ 两侧都有像点，区间算术必须先排除 $13/4\in f(X)$”。实际上 $f(X)$ 在 $13/4$ 附近有一个空隙 $(3.2364,3.2609)$，所以不需要单独排除。保留命题 C0 作为手算证明中的一步。）

### 命题 C0　**PROVED**

$13/4\notin f(X)$，$23/7\notin f(X)$。

*证明。* 对 $x\in X$，$T_i\in[3,13/3]$，所以 $T_i-c_i=1/T_{i+1}\in[3/13,1/3]$。
若 $f(x)=13/4$，则 $T_1=4$；$c_1=4$（$a_1=1$）时要求 $1/T_2=0$，矛盾；$c_1\le7/2$ 时 $1/T_2\ge1/2>1/3$，矛盾。
若 $f(x)=23/7$，则 $T_1=7/2$。
- $a_1=1$ 时 $c_1>T_1$；
- $a_1=2$ 时 $1/T_2=0$；
- $a_1=3$ 时 $1/T_2=1/6<3/13$；
- $a_1=4$ 时 $T_2=4$，此时 $c_2\in[3.2,3.25)$，于是 $1/T_3>0.75$；
- $a_1=5$ 时 $c_1=16/5$，$T_2=10/3$；而 $c_2=[3;5,a_2]\in[19/6,16/5)$，所以 $1/T_3=10/3-c_2\in(2/15,1/6]$，小于 $3/13$；
- $a_1\ge6$ 时 $1/T_2=7/2-c_1\ge 7/2-19/6=1/3$，只有 $a_1=6$、$T_2=3$ 时取等，但 $T_2>c_2\ge3$。

每种情况都矛盾。∎

## 引理 D（链条件）　**OPEN，真正的障碍**

定义链 $C_2=I(3,3,1)$。若 $C_k$ 已定义，并且凸包 $\operatorname{hull} f(C_k\cap X)$
（由引理 A，长度 $\le\varepsilon_k$）不含 $C_k$ 的任何深度 $k+1$ 子柱集边界点，
就令 $C_{k+1}$ 为包含 $f(C_k\cap X)$ 的那个子柱集。

**引理 D**：对所有 $k\ge2$，这个条件都成立，因而链无限延续。

- 数值上：用 $\varepsilon_k<\rho_{k+1}(L^*)$ 检验（$\rho$ 是 $L^*$ 到 $\partial I_{k+1}(L^*)$ 的距离），
  对 $1\le k<120$ 全部成立，余量从 $k=1$ 的 8 倍增长到 $k=100$ 的 $10^{95}$ 倍。只有 $k=0$ 失败，由引理 C 跳过。
- 只依赖偏商的充分条件（对最终的极限 $z$）：
  $$(a_{k+1}+1)^2(a_{k+2}+2)(a_{k+3}+1)<4\cdot 9^{k}. \tag{D*}$$
  推导：$\rho_{k+1}\ge\big(2q_{k+1}^2(a_{k+2}+2)(a_{k+3}+1)\big)^{-1}$，$q_{k+1}\le(a_{k+1}+1)q_k$，$|I_k|\le q_k^{-2}$。
  数值上对 $2\le k<156$ 成立（`verify.py` §6）。

为什么卡住见 §5。

## 引理 E（无理性保持）　**OPEN**

$f(X)\subset X$，即无理数的像仍是无理数。

需要它，是因为 (A$'$) 中的附加项 $\tfrac13 9^{-m}$ 不随柱集缩小，而它只按 $9^{-k}$ 衰减；
柱集余量约为 $q_k^{-2}\approx\gamma^{-2k}$，其中 $\gamma^2\approx7$，与 9 相差不远。
`verify.py` 显示，从 $k=16,35,36,\dots$ 起，附加项超出余量。
所以如果某条无理轨道落到有理点上，链论证就不覆盖它。

想法：$f(x)$ 是无穷广义连分数，项为两两不同的有理数，并且以 $q_k^{-2}$ 的速度逼近 $x$。
可以试一个 Tietze/Brouncker 型的无理性判据（Tietze 判据要求 $b_n\ge a_n+1$；这里 $a_n=1$、$b_n=c_n\ge3$，形式上满足，
但 Tietze 要求整数项）。也可以化成整系数广义连分数：乘开分母后部分分子变成 $q_iq_{i+1}$ 量级，
看是否满足 Pringsheim 型条件 $|b_n|\ge|a_n|+1$。**这条路值得优先试。**

### 引理 E 的 Round 2 进展

- **数值**：有理起点的精确轨道（$7/2$、$22/7$、$39/10$、$301/100$、$355/113$）也以超指数速度收敛到 $L$
  （`verify.py` §7）。轨道上的有理数偏商都很长：$7/2$ 第 4 步时与 $L$ 相差 $6.9\times10^{-19}$，有 118 项、分母 54 位。
  所以猜想很可能对 $(3,4)$ 内**所有**数都成立；若能证明这一点，就不再需要 E。
- **为什么 (A$'$) 的最坏情形界不够**：对深度为 $m$ 的有理点，附加项约为 $\prod_{i\le m}T_i^{-2}\approx L^{-2m}$，
  而柱集余量约为 $q_m^{-2}\approx\gamma_L^{-2m}$，比值是 $(\gamma_L/L)^{2m}$。
  数值上 $\gamma_L=q_k^{1/k}\approx3.29$（$k=290$），Lévy 常数为 3.2758，$L=3.2765$：**恰好在临界点附近**。
  所以只对凸包做最坏估计，原则上就不能处理有理点；必须利用实际轨道中的有理数深度很大这一事实（深度 $m\gg\log q/\log\gamma$）。

### 引理 E 的 Round 5 进展

E 等价于 $f(X)\cap\mathbb Q=\varnothing$。目前得到的结果如下。

**E-meas（已证）。** $f(X)$ 的 Lebesgue 测度为 0。

*证明。* 用全部深度为 $k$ 的柱集覆盖 $X$。由引理 A，每个柱集的像落在长度 $\le\varepsilon_k=\frac98 9^{-(k+1)}|I_k|$ 的区间里。
所以 $f(X)$ 的外测度 $\le\frac98 9^{-(k+1)}\sum|I_k|=\frac98 9^{-(k+1)}\to0$。∎

粗略估计还给出 Hausdorff 维数 $\le 0.75$，常数尚未仔细核对。所以 $f(X)$ 是一个很“瘦”的类 Cantor 集；E 问的是这个集合里有没有有理数。

**E-loc（已证）。** 设 $\rho=[b_0;\dots,b_m]$ 是有理数，$x\in X$ 以 $b_0,\dots,b_m$ 开头，且 $a_{m+1}(x)=N$。则 $f(x)\ne f(\rho^\sigma)$，
这里 $\sigma$ 是 $x$ 所在的那一侧。

*证明。* 记 $\Phi(t)=G(c_0,\dots,c_{m-1},t)$，它是单射（Möbius 变换）。由于 $T_\rho=\rho+1/T_\rho$，有
$f(x)=\Phi(\rho+1/T_{m+1}(x))$，$f(\rho^\sigma)=\Phi(\rho+1/T_\rho)$。所以只需证明 $T_{m+1}(x)\ne T_\rho$。
记 $\delta_i=T_i(x)-T_\rho$（$i>m$），则 $\delta_i=(c_i-\rho)-\delta_{i+1}/(T_{i+1}T_\rho)$，其中 $1/(T_{i+1}T_\rho)\le1/9$。
所有 $c_j$（$j>m$）都落在柱集 $I(b,N)$ 中。这个柱集的两个端点是 $[b,N]=c_{m+1}$ 和 $[b,N+1]$，都在 $\rho$ 的同一侧，
而且 $[b,N+1]$ 介于 $[b,N]$ 与 $\rho$ 之间，所以 $|c_j-\rho|\le|c_{m+1}-\rho|$。
由此 $|\delta_{m+2}|\le\frac98|c_{m+1}-\rho|$，从而
$|\delta_{m+1}|\ge|c_{m+1}-\rho|-\frac19\cdot\frac98|c_{m+1}-\rho|=\frac78|c_{m+1}-\rho|>0$。∎

E-loc 的作用是：当 $f(\rho^\sigma)$ 是有理数时（毕达哥拉斯型的 $\rho$），这个有理数是 $f(X)$ 的极限点，单纯的区间细分不会自动结束；
E-loc 把这一支直接排除。

**E-fin（已证，计算机辅助，`verify_rigorous.py` 步骤 4）。** 分母 $\le200$ 的有理数都不在 $f(X)$ 中。
在 $f(X)$ 的严格包络里，这样的有理数共 33 个，其中 $33/10$、$55/17$、$360/109$、$647/200$ 用到了 E-loc；包络之外的有理数由步骤 1 直接排除。
另外单独跑过：$q\le300$ 的 66 个候选也全部排除。

**为什么完整的 E 难。**
- 每个具体的有理数 $r$ 都可以判定：$f(X)$ 的闭包只比 $f(X)$ 多出所有单侧极限 $f(\rho^\pm)$。
  所以要么 $r$ 不在闭包里（由紧性，细分搜索有限步结束），要么 $r$ 是某个单侧极限（用 E-loc 排除那一支），要么 $r\in f(X)$。
  对 $q\le300$，第三种情况从未出现。
- 但这只是逐个判定的“半判定”。一次性证明需要说明：一个测度为零、由非算术“数字系统”生成的 Cantor 集里不含有理数。
  标准的无理性判据都用不上：把 $f(x)$ 化成整系数广义连分数后，部分分子是 $q_{n-1}q_n$，部分分母是 $p_n$，
  Tietze/Pringsheim 条件 $b_n\ge a_n+1$ 不成立；用收敛子逼近的判据也不行，因为分母 $\sim\prod q_i^2$ 的增长远快于误差 $L^{-2n}$ 的衰减。
- 我没有找到一次性的论证。E 是否对所有无理数都成立，我也不确定：$f(X)$ 不可数，类 Cantor 集里含有有理数并不罕见（例如三分 Cantor 集含 $1/4$）。

**能否绕开 E。** 如果某个 $f(x)=y$ 是有理数，只需证明 $L(y)=L$。有理起点的轨道数值上都收敛（§7），但严格证明要求有理轨道上点的连分数深度增长得够快。
最坏情形下的增长比是 $\log L/\log\gamma_L\approx1$，又正好卡在临界点上，与 §E Round 2 的现象相同。

## 定理 T*（条件性）　**PROVED（假设 D、E）**

若引理 D、E 成立，则存在无理数 $z\in(3,4)$，使得对所有 $x\in X$，$f^n(x)\to z$，且 $f(z)=z$。
特别地，$L(x)=L(\pi)$。

*证明。* 由引理 C，$f^2(X)\subset C_2$；由引理 E，$f^2(X)\subset C_2\cap X$。
由引理 D，链 $C_2\supset C_3\supset\cdots$ 无限延续，且 $f(C_k\cap X)\subset C_{k+1}$。
用引理 E 归纳得 $f^{n}(X)\subset C_{n}\cap X$（$n\ge2$）。
$|C_k|\le q_k^{-2}\le F_k^{-2}\to0$，所以 $\bigcap C_k=\{z\}$。$z$ 有无穷连分数，因此是无理数。
于是 $f^n(x)\to z$ 对所有 $x$ 一致成立。由推论 A1，$f(z)=\lim f(f^n(x))=z$。∎

---

## 5. 障碍的精确表述（这是 harness 停住的地方）

去掉引理 C、E 之后，猜想**等价于**链永不“骑线”：$f(C_k\cap X)$ 永远不跨过深度 $k+1$ 的有理边界点。
设 $z$ 是（假设存在的）极限。骑线发生在第 $k$ 步，大致等价于 $z$ 离某个深度 $k+1$ 的有理数的距离
$\lesssim 9^{-k}q_k^{-2}$，也就是 $a_{k+2}(z)$ 大到 $\gtrsim 9^k q_k^2/q_{k+1}^2$ 的量级。

能证的只有下面这些：

1. **自洽界太弱。** $z$ 离 $r=p_k/q_k$ 很近，又有 $z=f(z)\approx f(r^\sigma)$（引理 B），
   所以 $|r-f(r^\sigma)|$ 很小。而 $f(r^\sigma)\in\mathbb Q(\sqrt{r^2+4})$（除毕达哥拉斯型的 $r$ 外）是二次无理数，
   高度 $H\sim\prod_{i\le k}q_i^2=e^{O(k^2)}$。Liouville 界给出 $|r-f(r^\sigma)|\ge c/(q_k^2H)$，
   从而只得到 $a_{k+1}(z)\le e^{O(k^2)}$。（D*）需要的是 $a_k\le e^{O(k)}$，差一个平方。
2. **有限计算原则上不够。** (D*) 是无穷多个条件；数值只能验证有限个 $k$（这里验到 156）。
3. **这个障碍是真实存在的**，不是证明技术的问题：同一个映射在 $(1,2)$ 中就真的骑线了（$r=3/2$），
   结果是极限为有理数，收敛也变成代数速度而不是超指数速度。区别只在于：$(1,2)$ 中 $c_i\ge1$，
   因数 9 退化成 1，引理 A 不再给出压缩。

**Round 2 数值**：在 $(3,4)$ 内分母 $q\le600$ 的有理数中，没有骑线不动点（$r$ 夹在 $f(r^-)$ 与 $f(r^+)$ 之间）；
$\min|f(r^\pm)-r|=3.9\times10^{-6}$，在 $1576/481$ 处取到。同一扫描在 $(1,2)$ 内恰好找出 $3/2$。

**可能的出路**（按可行性排序）：

- (i) 证明“骑线可恢复”：骑在 $r$ 上之后，像分成两簇，分别在 $f(r^\pm)$ 附近（引理 B）。
  如果 $f(r^+)$ 和 $f(r^-)$ 在 $r$ 的同一侧，下一步就离开了 $r$，链只是延迟一步。
  这样 D 就化归为 **D′：在 $(3,4)$ 内，没有有理数 $r$ 夹在 $f(r^-)$ 与 $f(r^+)$ 之间**（以及周期轨道版本）。
  D′ 只涉及显式的二次无理数 $f(r^\pm)$，有希望用“$f(r^\pm)$ 都在 $[3.2343,3.3028]$ 里且与 $r$ 的距离有下界”来证。
  这是**最有希望的下一步**。注意还要排除骑线后的两簇又骑到别的有理数上，需要逐层计数。
- (ii) 找到 $z$ 的独立刻画（函数方程 $z=G(c_0(z),c_1(z),\dots)$），从中读出偏商增长的界。目前看不到怎么做。


---

## 6. 绕开 D 的尝试（Round 4）

**结论先说**：绕开在结构上可行，但只是把 D 换成了一个更弱的条件 D″，没有消除障碍。
D″ 仍然是无穷多个丢番图条件，只是尺度从 $9^{-s}$ 变成 $9^{-2s}$。

### 6.1 单侧压缩

设 $r$ 是深度为 $s$ 的有理数，$\sigma$ 侧的表示为 $[b_0;\dots,b_m]$。
若 $y\in X$ 在 $\sigma$ 侧且与 $r$ 的距离为 $t$，则 $y$ 以 $[b_0;\dots,b_m]$ 开头，且 $a_{m+1}(y)\gtrsim 1/(tq_m^2)$。
对这个尾组用引理 A（尾组形式），得到
$$|f(y)-f(r^\sigma)|\le K_\sigma\,t,\qquad K_\sigma\le\tfrac94\,9^{-(m+1)}\le\tfrac94\,9^{-s}=:K_s .$$
（推导中用到：尾组区间的长度 $\le 2t$。）也就是说，在 $r$ 的每一侧，$f$ 都是以 $f(r^\sigma)$ 为中心、斜率 $\le K_s$ 的压缩。

### 6.2 条件 D″

对 $(3,4)$ 内的有理数 $r$，记 $\mu_\pm(r)=|f(r^\pm)-r|$。

> **D″($r$)**：$f(r^-)$ 与 $f(r^+)$ 严格位于 $r$ 的同一侧，并且
> $$\mu_{\min}(r)>\kappa_s\,\mu_{\max}(r),\qquad \kappa_s=\frac{K_s}{1-K_s}.$$

### 6.3 定理 R（**证明草稿**，假设 E；已被 §6.7 的严格版本取代）

> 若每个“被骑上”的有理数 $r$（定义见下）都满足 D″($r$)，则猜想成立。

*证明草稿。*
1. 由 E 和引理 C，集合 $A_n=f^n(X)$ 单调递减：$A_{n+1}=f(A_n)\subset A_n$，且 $A_2\subset C_2$。
2. 记 $d_n$ 为满足“$A_n$ 落在某个深度 $d$ 柱集内”的最大 $d$。由嵌套性，$d_n$ 不减；由引理 A，$\operatorname{diam}A_{n+1}\le\varepsilon_{d_n}$。
3. 若 $d_n\to\infty$，则 $\operatorname{diam}A_n\to0$，结论与定理 T* 的证明相同。
4. 假设 $d_n\equiv d$（$n\ge N$）。这时 $A_n$ 跨过 $I_d$ 中某个深度 $d+1$ 的边界有理数，称 $r$ 被骑上。
   由嵌套性，可以取所有 $n\ge N$ 共同的 $r$；如果跨过的边界不止一个，它们只能聚集在 $I_d$ 的端点附近，按尾组处理。
5. 设 $f(r^\pm)$ 都在 $+$ 侧（D″ 的第一部分）。由 6.1：
   - 在 $-$ 侧、距离为 $t$ 的点，像落在 $+$ 侧距离 $\ge\mu_-$ 减 $K_st$ 处；若仍在 $-$ 侧，新距离 $\le K_st-\mu_-<K_st$。所以 $-$ 侧的距离按 $K_s$ 的倍数几何式缩小，有限步后全部跳到 $+$ 侧。
   - 在 $+$ 侧、距离为 $t\le M:=\mu_{\max}/(1-K_s)+o(1)$ 的点，像落在 $+$ 侧距离 $\ge\mu_+-K_sM$ 处。
   
   由 D″，$\mu_{\min}>K_sM$，所以有限步之后 $A_n$ 完全位于 $r$ 的 $+$ 侧。
6. 此时 $A_n\subset B(r,M)$ 且不含 $r$。$I_d$ 中其它深度 $d+1$ 的边界离 $r$ 的距离远大于 $M$（端点附近的情形按尾组处理），
   所以 $A_n$ 落在单个深度 $d+1$ 柱集内，与 $d_n\equiv d$ 矛盾。∎（草稿）

**草稿中尚未严格化的地方**：第 4 步“多个边界在端点处聚集”的尾组处理；第 5 步中 $M$ 的 $o(1)$ 项；6.1 中常数 $\tfrac94$ 的推导细节。
另外 6.1 只对无理点成立：靠近 $r$ 的低深度有理点 $y=[b,N]$ 满足 $|f(y)-f(r^\sigma)|\approx 0.3\cdot9^{-s}$，与 $t$ 无关。所以定理 R 同样需要 E。

### 6.4 D″ 与 D 的比较：为什么没有真正绕开

若 $r$ 被骑上，则 $|L-r|\lesssim\varepsilon_{s-1}$。$L$ 所在一侧的单侧像满足 $\mu_{\sigma_L}\approx|L-r|$，
因为 $L=f(L)$ 与 $f(r^{\sigma_L})$ 相差 $\le K_s|L-r|$；另一侧的像满足 $\mu\approx J(r)=|f(r^+)-f(r^-)|$。所以
$$\text{D″}(r)\ \text{不成立}\iff |L-r|\lesssim\kappa_s J(r)\approx 9^{-2s}\,|I_{s-1}|,$$
而
$$\text{D 不成立}\iff |L-r|\lesssim\varepsilon_{s-1}\approx 9^{-s}\,|I_{s-1}| .$$

换成偏商的语言：D 需要 $a_{s+1}(L)\lesssim 9^{s}$ 量级，D″ 只需要 $a_{s+1}(L)\lesssim 81^{s}$ 量级。条件确实变弱了，
但它仍是关于 $L$ 的无穷多个条件，而能证明的只有 $a_s\le e^{O(s^2)}$。差距仍然是一个平方。

把这个想法再迭代一次（允许骑上之后形成周期簇），预计每次只能再换来一个 $9^{-s}$ 因子，永远达不到 $e^{-O(s^2)}$。
$(1,2)$ 中的 $3/2$ 正是 D″ 失败的极端情形：$\mu_-=0$，即 $f(3/2^-)=3/2$。

### 6.5 数值

`verify.py` 检查了 $(3,4)$ 内所有 $q\le250$ 的有理数（不只是被骑上的），全部满足 D″：
两个单侧像都在同侧，$\min_r(\mu_{\min}/\mu_{\max})/\kappa_s=2.41$，在 $r=13/4$（深度 1）处取到；深度越大，余量越大。
另外扫描了 $q\le400$ 的有理数，同样没有异侧的情形，最紧的仍是 $13/4$。
数值上 D 本身也从未被触发（§4，$k<120$），所以 D″ 是一道“备用保险”。

### 6.6 下一步

障碍已经稳定：无论走 D 还是 D″，最后都归结为“$L$（或 $f(r^\pm)$）不会过分接近低深度有理数”，
而且所需界是 $e^{-O(s)}$，现有工具只能给出 $e^{-O(s^2)}$。按 app_spec 的验收标准 B，这是一个**精确写下的真正障碍**。

如果要继续，有两个方向：
- 证明 E（与 D 无关，是独立的技术问题）；
- 寻找 $L$ 的某种代数或分析刻画，例如它是不是某个显式函数方程的解，从中读出偏商增长的界。


### 6.7 定理 R 的严格版本（Round 8，路线 B）

**引理 S（单侧压缩，已证）。** 设 $\rho$ 是有理数，它的某个连分数表示为 $b=[b_0;\dots,b_m]$（$m\ge1$，收敛子 $c_0,\dots,c_m=\rho$），
$\sigma$ 是柱集 $I(b)$ 所在的那一侧。则对所有 $z\in X\cap I(b)$，
$$|f(z)-f(\rho^\sigma)|\le\tfrac14\,9^{-m}\,|z-\rho| .$$

*证明。* 记 $N=a_{m+1}(z)$，$\Phi(u)=G(c_0,\dots,c_{m-1},u)$。则 $f(z)=\Phi(\rho+1/T_{m+1}(z))$，而由引理 B，$f(\rho^\sigma)=\Phi(\rho+1/T_\rho)$。
$\Phi$ 是 $m$ 个映射 $u\mapsto c_i+1/u$ 的复合，每个映射的参数都 $\ge3$，所以 $\Phi$ 是 $9^{-m}$-Lipschitz 的。
又 $|1/T_{m+1}-1/T_\rho|\le|T_{m+1}-T_\rho|/9$；由 E-loc 证明中的展开，$|T_{m+1}-T_\rho|\le\frac98|c_{m+1}-\rho|=\frac98|[b,N]-\rho|$。
最后，$z\in I(b,N)$，而 $[b,N+1]$ 介于 $z$ 与 $\rho$ 之间，所以
$$|z-\rho|\ge|[b,N+1]-\rho|=\frac{1}{q_m((N+1)q_m+q_{m-1})}\ge\tfrac12\cdot\frac{1}{q_m(Nq_m+q_{m-1})}=\tfrac12|[b,N]-\rho| .$$
三者相乘：$|f(z)-f(\rho^\sigma)|\le9^{-m}\cdot\frac19\cdot\frac98\cdot2|z-\rho|=\frac14 9^{-m}|z-\rho|$。∎
（数值检验：300 个随机样本，最大比值 0.38。）

**记号。** 对深度为 $d$ 的前缀 $p$，令 $\rho_p=[p]$，$\sigma_p$ 为 $I(p)$ 所在的一侧，$w_p=f(\rho_p^{\sigma_p})$，$K_d=\frac14 9^{-d}$；
对 $j\ge2$，令 $\delta_j=|[p,j]-\rho_p|$。

> **条件。**
> - $\mathrm D_0(p)$：$w_p\ne\rho_p$。
> - $\mathrm D_R(p,j)$：$|w_p-[p,j]|>\dfrac{K_d}{1-2K_d}\,\delta_j$。
> - $\mathrm D''(r)$：对 $r=[p,j]$，$f(r^\pm)$ 严格位于 $r$ 的同一侧，并且 $\mu_{\min}>\dfrac{K_{d+1}}{1-K_{d+1}}\mu_{\max}$。
> - $(\mathrm H)(p,j)$：$\varepsilon(p)<\min\big(|I(p,j)|,\,|I(p,j-1,1)|\big)$，其中 $\varepsilon(p)=\frac98 9^{-(d+1)}|I(p)|$。

> **定理 R（已证，假设 E）。** 若对每个前缀 $p$（深度 $d\ge2$）都有 $\mathrm D_0(p)$，并且对每个 $j\ge2$，
> $\mathrm D_R(p,j)$ 成立，或者 $(\mathrm H)(p,j)$ 与 $\mathrm D''([p,j])$ 同时成立，则猜想成立。
> 并且只需要对“链会停留的前缀”验证这些条件；由定理 A1，这些前缀的深度 $\ge245$，并且延伸了 $L^*$ 的前 246 个偏商。

*证明。*
1. 由 E，$A_n=f^n(X)$ 单调递减（$A_{n+1}\subset A_n\subset X$）；由引理 C，$A_2\subset C_2$。
   记 $d_n$ 为 $A_n$ 中所有点共享的偏商数减 1，$p_n$ 为这个公共前缀。$d_n$ 不减。
   若 $d_n\to\infty$，由引理 A，$\operatorname{diam}A_{n+1}\le\varepsilon(p_n)\to0$，从而 $\bigcap\overline{A_n}=\{z\}$，所有轨道都收敛到 $z$。
2. 否则存在 $N$，使得 $n\ge N$ 时 $d_n=d$、$p_n=p$，并且 $\operatorname{diam}A_n\le\varepsilon(p)$（$n\ge N+1$）。
   令 $\mathcal K_p=\{[p,j]:j\ge2\}\cup\{\rho_p\}$，这是一个紧集（$[p,j]\to\rho_p$）。
   由于 $A_n$ 中存在两个点的 $a_{d+1}$ 不同，比如 $j<j'$，凸包 $\operatorname{hull}A_n$ 包含边界点 $[p,j']$。
   所以 $R_n=\overline{\operatorname{hull}A_n}\cap\mathcal K_p$ 是非空、闭、递减的集合列，交集非空。取 $r\in\bigcap R_n$。
3. **一般论证（覆盖 $r=\rho_p$ 和所有 $r=[p,j]$）。** 令 $D_n=\sup_{z\in A_n}|z-\rho_p|$。
   由于 $A_n\subset I(p)\cap X$，对 $b=p$ 用引理 S：$A_{n+1}\subset\bar B(w_p,K_dD_n)$。
   因为 $r\in\overline{\operatorname{hull}A_{n+1}}$，有 $|w_p-r|\le K_dD_n$；同时 $D_{n+1}\le|w_p-\rho_p|+K_dD_n\le\delta+|w_p-r|+K_dD_n$，其中 $\delta=|r-\rho_p|$。
   令 $\lambda=\limsup D_n$，则 $\lambda\le(\delta+|w_p-r|)/(1-K_d)$，从而 $|w_p-r|\le K_d\lambda$，整理得 $|w_p-r|\le\frac{K_d}{1-2K_d}\delta$。
   - 当 $r=\rho_p$（$\delta=0$）时，这与 $\mathrm D_0(p)$ 矛盾；
   - 当 $r=[p,j]$ 时，这与 $\mathrm D_R(p,j)$ 矛盾。
4. **另一种论证（当 $r=[p,j]$ 且 $(\mathrm H)$ 成立）。** 由 $\operatorname{diam}A_n\le\varepsilon(p)$ 和 $r\in\overline{\operatorname{hull}A_n}$，得 $A_n\subset(r-\varepsilon(p),\,r+\varepsilon(p))\subset I(b^+)\cup I(b^-)$，
   这里 $b^\pm$ 是 $r$ 的两个表示 $[p,j]$ 和 $[p,j-1,1]$（$m=d+1$ 和 $d+2$）。在两侧分别用引理 S（常数 $\le K_{d+1}$），
   得 $A_{n+1}\subset\bar B(f(r^+),K_{d+1}D'_n)\cup\bar B(f(r^-),K_{d+1}D'_n)$，其中 $D'_n=\sup|z-r|$。
   接下来与 §6.3 第 5 步相同：设两个单侧像都在 $\tau$ 侧，则 $\limsup D'_n\le\mu_{\max}/(1-K_{d+1})$，
   且 $A_{n+1}$ 的点在 $\tau$ 侧、与 $r$ 的距离 $\ge\mu_{\min}-K_{d+1}D'_n$。由 $\mathrm D''$，$n$ 足够大时这个距离有正的下界，
   于是 $r\notin\overline{\operatorname{hull}A_{n+1}}$，矛盾。
5. 所以第 2 步的情形不可能出现，$d_n\to\infty$。∎

**这个条件比 D 弱多少？** 以深度 $d$、小的 $j$ 为例：

| 条件 | 何时失败 | 尺度 |
|---|---|---|
| D | $|L-[p,j]|\lesssim\varepsilon_d$ | $9^{-d}\lvert I_d\rvert$ |
| $\mathrm D_R$ | 显式数 $w_p$ 落在 $[p,j]$ 的 $9^{-d}\delta_j$ 邻域内 | $j$ 小时与 D 同阶；$j\gtrsim3^d$ 时 $\le27^{-d}\lvert I_d\rvert$ |
| $\mathrm D''$（需要 H，大约 $j\lesssim3^d$） | $\mu_{\min}\lesssim9^{-d}\mu_{\max}$ | 约 $81^{-d}\lvert I_d\rvert$ |

按“取较弱者”组合后：$j$ 小时用 $\mathrm D''$（$81^{-d}$），$j$ 大时用 $\mathrm D_R$（$\le27^{-d}$）。**在所有情形下都严格弱于 D。**
而且这些条件涉及的都是**显式的数**（$w_p$、$f(r^\pm)$ 和有理数），不是未知的极限 $L$。
对固定的 $p$，$\mathrm D_R(p,j)$ 在 $j$ 足够大时由 $\mathrm D_0(p)$ 自动推出，所以**每个前缀只需有限次检查**。

**但仍然是无穷多个前缀。** 尺度 $27^{-d}$ 与能证明的 $e^{-O(d^2)}$ 之间仍差一个平方，核心障碍没有消失。

**数值**（$L^*$ 的前缀，$d=2..199$）：
- $\mathrm D_R$ 处处成立，最小比值 53.7（$d=2$），$d=100$ 时为 $2\times10^{95}$；
- $\mathrm D_0$：$\min_d|w_p-\rho_p|/|I_d|=0.0021$，远离 0。
---

## 7. 定理 A1（计算机辅助，无条件；Round 7）

> **定理 A1。** 记 $A'_n=\{f^n(x):\ x\in X,\ f(x),\dots,f^{n-1}(x)\in X\}$，即前 $n-1$ 次迭代都是无理数的那些轨道的第 $n$ 个点。则
>
> | $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
> |---|---|---|---|---|---|---|---|
> | $A'_n\subset C_{d_n}$，$d_n=$ | 3 | 9 | 17 | 36 | 73 | 125 | 245 |
> | $\operatorname{diam}A'_n\le$ | $8.6\times10^{-3}$ | $3.8\times10^{-7}$ | $8.6\times10^{-18}$ | $2.3\times10^{-36}$ | $4.1\times10^{-72}$ | $6.0\times10^{-144}$ | $3.4\times10^{-267}$ |
>
> 这里 $C_d$ 是 $L^*$（数值极限）的深度 $d$ 柱集，所以 $d_n$ 就是这些点共享的连分数偏商个数减 1。

*证明（计算机辅助，`chain_rigorous.py`，约 3 秒）。*
- $n=2$ 就是引理 C（对所有点成立）。
- 由 $S_n\supset A'_n$ 得到 $S_{n+1}$：把 $S_n$ 覆盖成块（前缀 $p$ 加上 $J$；对很大的偏商，采用几何式的分段 $[M,2M)$ 和尾组 $a\ge M$）。
  在每块上，无理点的像 $f(x)=G(c_0,\dots,c_k,T_{k+1})$ 由不变区间 $T_{k+1}\in[a^*,b^*]$ 严格包住，其中
  $b^*=\tfrac12\big(h+\sqrt{h^2+4h/\ell}\big)$，$a^*=\ell+1/b^*$，计算用 `mpmath.iv` 区间算术（精度随层数增加，最高约 400 位）。
- 一直细分到每块的包络宽度 $\le10^{-3}\varepsilon_{d_n}$；各块包络的并就是 $S_{n+1}$。
- 用精确分数检查 $\operatorname{hull}S_{n+1}$ 落在所声称的闭柱集 $C_{d_{n+1}}$ 内。∎

**说明。**
1. **$d_n$ 大约每步翻倍**（3, 9, 17, 36, 73, 125, 245），直径的数量级每步大约平方。这就是“前缀翻倍”的正确版本，前 8 步已严格成立。
2. **限定条件“前 $n-1$ 次迭代都是无理数”是必要的**，原因是引理 E 尚未证明。我也试过把有理点一起覆盖：
   深度为 $m$ 的有理点会让包络额外变宽约 $0.3\cdot9^{-m}$，而每个块里都含有无穷多个低深度有理数（例如 $[p,j]$，$j\to\infty$），没法逐个处理。
   所以有理点仍然交给路线 E3/E2/E4。由 E-fin，轨道不会落到分母 $\le200$ 的有理数上。
3. 第 6 步的 $S_6$ 包含一个深度为 74 的有理数（凸包跨过了它），但下一步仍然顺利收缩：直径 $\le\varepsilon_{73}$，而 $d_7=125$。
   **这是“骑线后立即恢复”的一个实例**，与 §6 的定理 R 一致。
4. A1 没有证明猜想：它只覆盖有限步，而 D 是关于所有步的条件。但它给出了一个无条件的定量结论：
   **任意两条（保持无理的）轨道在 8 步后相差不超过 $3.4\times10^{-267}$。**


### 6.8 定理 R 其实不需要引理 E（Round 9）

记 $A'_0=(3,4)$，$A'_{n+1}=f(A'_n\cap X)$，即一直保持无理的轨道在第 $n+1$ 步的位置（$A'_{n+1}$ 本身可能含有理数）。

- **嵌套性不依赖 E**：$A'_1=f(X)\subset A'_0$；若 $A'_n\subset A'_{n-1}$，则 $A'_{n+1}=f(A'_n\cap X)\subset f(A'_{n-1}\cap X)=A'_n$。
- **§6.7 的证明逐字适用**，只需把 $A_n$ 换成 $A'_n$，并且只对 $A'_n\cap X$ 中的点用引理 A、S：
  - 引理 A：$\operatorname{diam}A'_{n+1}=\operatorname{diam}f(A'_n\cap X)\le\varepsilon(p_n)$；
  - 第 3 步：$A'_{n+1}=f(A'_n\cap X)\subset\bar B(w_p,K_dD_n)$，其中 $D_n=\sup_{z\in A'_n\cap X}|z-\rho_p|\le\sup_{z\in A'_n}|z-\rho_p|$；
  - 第 4 步同理；第 2 步的紧性论证对任意点集都成立；起点 $A'_2\subset C_2$ 由引理 C 给出（引理 C 对所有点成立）。

> **定理 R′（已证，不假设 E）。** 在 §6.7 的条件 $\mathrm D_0$ 与 $\mathrm D_R$（或 $(\mathrm H)+\mathrm D''$）下，存在 $z$，
> 使得对每个**轨道始终是无理数**的 $x\in X$，都有 $f^n(x)\to z$。

于是引理 E 的作用被精确地隔离出来：**它只影响那些在某一步落到有理数上的轨道**。由 E-fin，落点的分母必须大于 200。
这些轨道落到有理数之后，就一直留在有理数上，因为 $f(\mathbb Q)\subset\mathbb Q$。

### 6.9 路线 E3 的结论（Round 9）：放弃，并记录归约

**目标**是绕开 E：证明落到有理数 $y$ 上的轨道仍然收敛到 $z$。

**归约（启发式，未严格化）。** 记 $u_n=f^n(y)$，$m_n=\operatorname{depth}(u_n)$。
由 (A$'$)，$u_{n+1}$ 与某个保持无理的轨道点之间的误差 $\lesssim\varepsilon(j_n)+\frac13 9^{-m_n}$，其中 $j_n$ 是 $u_n$ 与附近无理轨道点的公共深度。
- 若 $m_n$ 的增长快于 $\log(1/e_n)/\log9$，误差就会以超线性速度消失；
- 但如果 $u_n$ 与附近轨道点之间夹着低深度的有理数，$j_n$ 就会很小，这又回到 D 型条件。

**数值**（`verify.py` Round 9 检查）：4000 个随机有理数 $z\in C_2$ 中，$\operatorname{depth}(f(z))/\operatorname{depth}(z)\ge2.25$，中位数 3.5（$M=4$）到 9.9（$M=14$）。
有理轨道的深度依次为 $3\to7\to17\to118$（$7/2$），$5\to13\to77\to2696$（$39/10$）。$f(z)$ 的分母约为 $(\prod q_i)^{1.1}$。

**为什么放弃。** 给 $\operatorname{depth}(f(z))$ 一个下界，等价于给 $f(z)=\Phi_M(z)$ 的偏商一个上界：
深度小意味着 $f(z)$ 有一个巨大的偏商 $N$，即 $f(z)$ 落在某个低深度有理数的 $1/(Nq_j^2)$ 邻域里。
这正是 ROADMAP 中 E3 的放弃判据——“$f(z)$ 的偏商上界本身是一个 D 型的丢番图条件”。

按路线图，下一条是 C1。


---

## 8. 路线 C1：自洽方程 $L=f(L)$（Round 10）

**结论**：与我之前的担心相反，自洽方程**有信息量**。它给出一个显式公式，从 $L$ 的前 $s$ 个偏商算出第 $s+1$ 个。
但要把它变成偏商的上界，需要一个关于显式数的下界，现有方法只能给出 $e^{-O(s^2)}$。所以 C1 按放弃判据结束（没有得到 $a_s\le C^s$）。

> **命题 C1（已证）。** 设 $L\in X$ 满足 $f(L)=L$，$r=r_s=p_s/q_s$ 是 $L$ 的第 $s$ 个收敛子，$\sigma$ 是 $L$ 相对 $r$ 所在的一侧，$w_s=f(r^\sigma)$（由引理 B，$w_s$ 由 $L$ 的前 $s+1$ 个偏商显式决定）。则
> 1. $|w_s-L|\le\frac14 9^{-s}|L-r|$，从而 $|w_s-r|=|L-r|\,(1+\theta)$，$|\theta|\le\frac14 9^{-s}$；
> 2. 令 $\hat\zeta_{s+1}=\dfrac1{q_s}\Big(\dfrac1{q_s|w_s-r|}-q_{s-1}\Big)$，则 $L$ 的完全商 $\zeta_{s+1}\in(a_{s+1},a_{s+1}+1)$ 满足 $|\hat\zeta_{s+1}-\zeta_{s+1}|\le\frac13 9^{-s}(\zeta_{s+1}+1)$。
>    所以，除非 $\hat\zeta_{s+1}$ 离某个整数的距离在这个误差之内，否则 $a_{s+1}(L)=\lfloor\hat\zeta_{s+1}\rfloor$；
> 3. 特别地，$a_{s+1}(L)\le\dfrac{1}{q_s^2\,|f(r_s^\sigma)-r_s|}\,(1+9^{-s})$。

*证明。* 第 1 条：在引理 S 中取 $\rho=r$、$b=$ $L$ 的前 $s+1$ 个偏商（$m=s$）、$z=L\in I(b)\cap X$，得到
$|f(L)-f(r^\sigma)|\le\frac14 9^{-s}|L-r|$，再用 $f(L)=L$。
第 2 条：由 $L-r=\pm1/(q_s(q_s\zeta_{s+1}+q_{s-1}))$，得 $\zeta_{s+1}=\frac1{q_s}\big(\frac1{q_s|L-r|}-q_{s-1}\big)$。
把 $|L-r|$ 换成 $|w_s-r|=|L-r|(1+\theta)$，误差为 $\frac{1}{q_s^2|L-r|}\cdot\frac{|\theta|}{1-|\theta|}\le(\zeta_{s+1}+1)\cdot\frac13 9^{-s}$。
第 3 条由第 2 条直接得到。∎

**数值**（`verify.py` Round 10 检查）：沿 $L^*$ 的 $s=1..199$，**$\lfloor\hat\zeta_{s+1}\rfloor=a_{s+1}$ 全部精确成立**。
实际的相对误差约为 $0.07\,L^{-2s}$，比证明给出的 $9^{-s}$ 更小，因为实际的尾项 $T_i\approx L$，大于下界 3。

**这意味着什么。**
1. $L$ 的连分数由一个**显式递推**生成：给定前缀，算出二次无理数 $w_s=f(r_s^\sigma)$，下一个偏商就是 $\lfloor\hat\zeta\rfloor$。
   这给出了一种不迭代 $f$ 就能计算 $L$ 的方法，也说明 $L$ 的偏商不是“随机”的，而是被前面的偏商决定的。
2. **D 等价于一个关于显式数的下界**：偏商 $a_{s+1}$ 大，当且仅当 $w_s$ 极接近 $r_s$。
   等价地写成 $a_{s+1}\approx3.84/|T_{r_s}-t^*_s|$，其中 $t^*_s=\Phi_s^{-1}(r_s)$ 是用 $r_s$ 自己的收敛子反推出来的有理数。数值上，$a_{s+1}\cdot|T_r-t^*|$ 在 $s\le38$ 时稳定在 3.8 到 57 之间。
3. **为什么卡住。** $T_r$ 是二次无理数，所以它是坏逼近的：$|T_r-u/v|\ge c/(p_s v^2)$。但 $t^*_s$ 的分母约为 $10^{0.2s^2}$（$s=38$ 时为 $10^{287}$），
   代进去只得到 $a_{s+1}\le e^{O(s^2)}$，与 §5 的界相同。要得到 $a_s\le C^s$，需要证明“$t^*_s$ 逼近 $T_{r_s}$ 的程度不比它的分母所允许的更好”，而这没有现成工具。

**路线 C1：ABANDONED**（放弃判据：只能得到 $e^{O(s^2)}$）。转 C2。


---

## 9. 路线 C2：加权的分段压缩映射理论（Round 11）

**对照 CGMU（arXiv:1108.1501）定理 3.1 的证明。** 它分两步：
- **引理 A.2**：若 $d(\Lambda,\Delta)>0$，则存在一致的边距 $\delta$，使得吸引子上任一点的 $\delta$-邻域都落在同一个连续分支里。
  证明靠反证：用分支只有有限个，取一列固定分支的点，得到 $\Lambda\cap\Delta$ 中的一个点，矛盾。
- **主证明**：高代的 atom 都落在单个分支内；由于 atom 只有有限个，诱导映射最终是周期的，再用压缩得到吸引子是有限个周期轨道。

**在我们的情形下，两步都不能直接用。**
1. $\Delta=\mathbb Q\cap(3,4)$ 处处稠密，所以 $d(\Lambda,\Delta)=0$ 永远成立，不存在一致的边距；
2. 分支有可数无穷个（每个柱集都是一个分支），“有限个分支，取子列”的论证失效。

**加权推广（就是定理 R 的抽象形式）。** 把“分支”换成柱集的层级结构 $\{I(p)\}$，把一致边距换成**按层加权的边距**：

> **定理 HPC（抽象版，证明与 §6.7 相同）。** 设 $f$ 定义在区间 $J$ 上，$\{I(p)\}$ 是一族逐层细分的柱集。若
> - (i) **层级压缩**（对应引理 A）：$\operatorname{diam}f(I(p)\cap X)\le\varepsilon(p)$，且 $\varepsilon(p)/|I(p)|\to0$；
> - (ii) **单侧压缩**（对应引理 S）：在每个边界点 $\rho$ 的每一侧，$f$ 以常数 $K(\rho)\to0$ 压缩到单侧极限 $f(\rho^\sigma)$；
> - (iii) **加权分离**（对应 $\mathrm D_0$、$\mathrm D_R$）：对每个前缀 $p$ 和边界点 $r\in\mathcal K_p$，
>   $|f(\rho_p^\sigma)-r|>\frac{K}{1-2K}|r-\rho_p|$，且 $f(\rho_p^\sigma)\ne\rho_p$；
>
> 则所有一直避开 $\Delta$ 的轨道收敛到同一点。

CGMU 的 $d(\Lambda,\Delta)>0$ 对应这里的 (iii)：前者要求吸引子离间断点有一个固定距离，(iii) 只要求在每一层都比那一层的压缩常数乘以边界间距更远。
紧集 $\mathcal K_p$ 上的论证（§6.7 第 2 步）取代了“有限个分支取子列”。

**结论：C2 没有带来新的杠杆。** 抽象化之后，假设 (iii) 正是 $\mathrm D_0+\mathrm D_R$，验证它的困难与 §6.7 相同：每个前缀只需有限次检查，但前缀有无穷多个。
CGMU 及其后续工作（Nogueira–Pires–Rosales，Gaivão–Pires）的“一般性”结果说，对**一般**参数，吸引子与间断点不相交；
但它们针对的是参数族中的几乎所有成员，无法用于这一个具体的 $f$。

**路线 C2：ABANDONED**（放弃判据：抽象定理的假设在我们的情形下仍然等价于 $\mathrm D_0+\mathrm D_R$）。
定理 HPC 的表述与对照可以写进论文（路线 W）。下一条按顺序是 E2。


---

## 10. 路线 E2：结构与同余（Round 12）

**想法**：若 $f(x)=r$ 是有理数，则所有尾项 $T_i(x)$ 都是有理数，满足 $T_{i+1}=v_iq_i/(u_iq_i-p_iv_i)$（$T_i=u_i/v_i$）。
希望在分母的同余结构里找到矛盾，就像三分 Cantor 集中的有理数可以由“三进制展开最终周期”刻画那样。

**为什么没有算术障碍。**
1. **有理性是自动的。** 从有理数 $r$ 出发反推 $T_{i+1}=1/(T_i-c_i)$，由于 $c_i$ 都是有理数，每个 $T_i$ 自动是有理数。
   所以“$f(x)=r$ ⇒ 所有 $T_i$ 都是有理数”**不构成任何约束**。$r\in f(X)$ 的唯一条件是：存在一串偏商选择，使反推的 $T_i$ 永远落在允许的尾项区间里。
   这是一个**度量/动力学**条件，不是算术条件。
2. **与 Cantor 集的类比失效。** 在三分 Cantor 集里，有理数 $p/q$ 的反向轨道（$x\mapsto3x\bmod1$）分母保持为 $q$，只有有限个状态，所以必然周期。
   这里的分母每一步大约乘以 $q_i/\gcd(v_i,q_i)^2$（因为 $\gcd(v_iq_i,\,u_iq_i-p_iv_i)$ 整除 $\gcd(v_i,q_i)^2$），状态有无穷多个，周期性论证用不上。
3. **数值**：对 $(3,4)$ 内分母 $\le200$、落在 $f(X)$ 包络里的有理数，排除搜索中“仍可能”的分支只能活到前缀深度 2 到 4，随后由区间包络（度量）排除。
   最深分支上尾项的分母依次增长（例如 $10^{1.7}\to10^{2.9}$），看不到同余规律。

**路线 E2：ABANDONED**（放弃判据：存活最久的分支没有算术规律；而且由第 1 点，算术约束本来就是空的）。


---

## 11. 方向 1：把不等式换成等式——幽灵不动点（Round 13）

**失败模式的分类（启发式）。** 如果轨道永久地卡在某个有理数 $r$ 附近，那么在 $r$ 两侧，$f$ 是两个强压缩（引理 S）。由分段压缩映射的理论，极限集只能是：
- (a) **幽灵不动点**：$f(r^\sigma)=r$，所有轨道从 $\sigma$ 侧收敛到有理数 $r$，就像 $(1,2)$ 中的 $3/2$；
- (b) **跨线周期轨道**：例如 2-周期 $\{x,y\}$，$x,y$ 分处 $r$ 两侧；
- (c) **两侧各有一个不动点**。

(a) 是精确方程，对应条件 $\mathrm D_0$；(b)(c) 的存在性由 $f(r^\pm)-r$ 的**符号和大小比**决定（例如 $\mu_\tau<K\mu_{-\tau}$ 时才可能出现 2-周期），
仍然是不等式，对应 $\mathrm D_R$ 和 D″。**所以“换成等式”最多只能换掉 $\mathrm D_0$ 这一半。**

### 11.1 幽灵方程的代数形式

**引理 G1（已证）。** $f(\rho^\sigma)$ 是有理数，当且仅当 $\rho=T-1/T$，其中 $T>1$ 是有理数。此时 $T=T_\rho$。

*证明。* $f(\rho^\sigma)=G(c_0,\dots,c_{m-1},T_\rho)$。若 $T_\rho$ 是有理数，结果显然是有理数；反之，$\Phi$ 是可逆的有理 Möbius 变换，$f(\rho^\sigma)$ 有理推出 $T_\rho$ 有理。
又 $T_\rho=\rho+1/T_\rho$，所以 $\rho=T_\rho-1/T_\rho$；反过来，若 $\rho=T-1/T$，则 $T$ 是 $u^2-\rho u-1=0$ 的正根，即 $T=T_\rho$。∎

在 $(3,4)$ 内，$T=s/t\in(3.302,\,4.243)$，$\rho=(s^2-t^2)/(st)$（$\gcd(s,t)=1$ 时已是最简分数）。

**引理 G2（已证）。** 记 $N=\prod_{i<m}\begin{pmatrix}p_i&q_i\\ q_i&0\end{pmatrix}=\begin{pmatrix}a&b\\c&d\end{pmatrix}$（$\rho$ 的 $\sigma$ 表示的收敛子，不含最后一个）。则
$$f(\rho^\sigma)=\rho\iff cT^3+(d-a)T^2-(b+c)T-d=0\ \ (T=s/t),$$
特别地，必须同时有 $t\mid c$ 和 $s\mid d$（有理根定理）。

*证明。* $\Phi(u)=(au+b)/(cu+d)$，方程 $\Phi(T)=T-1/T$ 两边乘以 $T(cT+d)$ 并整理即得。∎

**数值**（`ghost2.py`，记录见 NOTES Round 13）：
- $t\le1200$ 共 817164 个 $(\rho,\sigma)$；$s\mid d$ 的有 1251 个，$t\mid c$ 的有 4957 个，两者同时成立的只有 12 个，而这 12 个都不满足三次方程。**没有幽灵不动点。**
- $t\le400$ 时，$\min|f(\rho^\sigma)-\rho|=8.0\times10^{-7}$，在 $\rho=1700957/519138$（$L$ 附近）取到。

整除条件很少成立但并非从不成立，所以单靠分母论证不够；要证 $\mathrm D_0$，还需要用到三次方程本身的结构。**这一步没有完成。**

### 11.2 命题 G（已证）：幽灵与无理不动点互斥

> 设 $L\in X$ 满足 $f(L)=L$，$\rho$ 是有理数，$b_\sigma$ 是它的一个表示，且 $L\in I(b_\sigma)$。则 $f(\rho^\sigma)\ne\rho$。

*证明。* 由引理 S（取 $z=L$），$|L-f(\rho^\sigma)|=|f(L)-f(\rho^\sigma)|\le\frac14 9^{-m}|L-\rho|$。
若 $f(\rho^\sigma)=\rho$，则 $|L-\rho|\le\frac14 9^{-m}|L-\rho|$，所以 $L=\rho$，与 $L$ 是无理数矛盾。∎

意思是：在 $L$ 自己的柱集链上，不可能有幽灵。但定理 R 需要的 $\mathrm D_0$ 是针对“链会停留的前缀”，而在那种情形下还不知道 $L$ 是否存在，所以命题 G 不能直接推出 $\mathrm D_0$。

### 11.3 结论

方向 1 的第一步（排除幽灵）没有完成：三次方程的有理根问题在 $t\le1200$ 内无解，但没有一般证明。
更重要的是，即使完成了，也只覆盖失败模式 (a)；(b)(c) 仍是不等式型的 $\mathrm D_R$ / D″。核心障碍不变。

---

## 12. 路线 R1：多层自洽递推（Round 16）

**步骤 1（正产出，数值验证至 300 项）**：仅从前缀 $[3;3]$ 出发，反复令 $a_{s+1}=\lfloor\hat\zeta_{s+1}(w_s,r_s)\rfloor$（不迭代 $f$），连续 300 步与 $L^*$ 的偏商**零错位完全一致**（最小到整数距离为 $0.002081$，取于 $s=116$）。

**步骤 2–3（为何无法排除大偏商：精确双层抵消）**：
1. 若保持 $w_s$ 不变、人为把 $a_{s+1}$ 改为 $N > a_{s+1}^{\text{true}}$，下一层立刻出现方向翻转与 $\hat\zeta_{s+2} < 0$；但这只说明命题 C1 对固定 $w_s$ 唯一决定 $a_{s+1}$，并不能排除“$w_s$ 自身恰好极度接近 $r_s$”的情形。
2. 设假设存在的不动点 $L=f(L)$ 在第 $s$ 层真正出现极大偏商 $a_{s+1}=N\gg L^{2s}$，即 $L-r_s=(-1)^s/\big(q_s((N+\theta)q_s+q_{s-1})\big)$（$\theta=1/\zeta_{s+2}\in(0,1)$）。
   - 由 $w_s=\Phi_s(r_s+1/T_{r_s})$、$w_{s+1}=\Phi_s(r_s+1/T_{r_{s+1}})$ 与 $L=\Phi_s(r_s+1/T_{s+1}(L))$，因为 $j\ge s+1$ 时所有 $c_j(L)$ 都挤在 $[r_{s+1},[p_s;N+1]]$（宽度 $O(N^{-2}q_s^{-2})$）内，自动有 $T_{s+1}(L)=T_{r_{s+1}}+O(N^{-2}q_s^{-2})$。
   - 于是 $L-w_s = -\alpha_s|r_{s+1}-r_s|(1+O(N^{-1}))$（符号恒为负，其中 $\alpha_s=|\Phi_s'(T_{r_s})|/(T_{r_s}^2+1)\asymp L^{-2s}$）与 $w_{s+1}-w_s = -\alpha_s|r_{s+1}-r_s|(1+O(N^{-1}))$ 的主项**精确抵消**！
   - 抵消后 $w_{s+1}-L=O(L^{-2(s+1)}|L-r_{s+1}|)$，从而 $w_{s+1}-r_{s+1}=(L-r_{s+1})(1+O(L^{-2(s+1)}))$ 必然落在正确一侧并无矛盾地复原任意 $\zeta_{s+2}\ge1$。
   - 顺带可见：当 $N\gg\alpha_s^{-1}\asymp L^{2s}$ 时，只是单层估计 $\hat\zeta_{s+1}=N+\theta-(-1)^s\alpha_s N+O(1)$ 发生偏移（与命题 C1 的相对误差界一致），并不会在 $s+1$ 或 $s+2$ 层产生自洽矛盾。

**路线 R1：ABANDONED**（触发放弃判据：大偏商在后续层精确抵消、照样自洽）。转 R2。

---

## 13. 全局单射性、单侧符号偏置与左侧幽灵排除（Round 17–18）

### 命题 Inj（$f$ 在 $X=(3,4)\setminus\mathbb Q$ 上严格单射）　**PROVED**

对任意不同的 $x, y \in X$，均有 $f(x) \ne f(y)$。

*证明。* 取最小下标 $k\ge 1$ 使 $a_k(x) \ne a_k(y)$，不妨设 $N := a_k(x) < M := a_k(y)$。
记公共前缀 $p = (a_0, \dots, a_{k-1})$（$k=1$ 时 $p=(3),\, q_0=1,\, q_{-1}=0$），并令 $u_r := [p; r]$（$r\ge 1$）。
由于
$$u_r - u_{r+1} = \frac{(-1)^{k-1}}{(r q_{k-1} + q_{k-2})((r+1) q_{k-1} + q_{k-2})},$$
数列 $(u_r)$ 严格单调且步长 $|u_r - u_{r+1}|$ 严格递减。对所有 $j\ge k$，$c_j(x) \in I(p, N) = \operatorname{hull}(u_N, u_{N+1})$ 且 $c_j(y) \in I(p, M) = \operatorname{hull}(u_M, u_{M+1})$，故
$$|\Delta c_j| = |c_j(x) - c_j(y)| \le |u_N - u_{M+1}| = |u_N - u_M| + |u_M - u_{M+1}| < |u_N - u_M| + |u_N - u_{N+1}| \le 2|\Delta c_k|.$$
令 $D := \sup_{j\ge k+1}|\Delta T_j| < \infty$。由 $\Delta T_j = \Delta c_j - \frac{\Delta T_{j+1}}{T_{j+1}(x)T_{j+1}(y)}$ 及 $\frac{1}{T_{j+1}(x)T_{j+1}(y)} \le \frac{1}{9}$，得 $D \le 2|\Delta c_k| + \frac{1}{9}D \implies D \le \frac{9}{4}|\Delta c_k|$。
由此在 $j=k$ 处：
$$|\Delta T_k| \ge |\Delta c_k| - \frac{1}{9}D \ge \frac{3}{4}|\Delta c_k| > 0.$$
因为 $c_0, \dots, c_{k-1}$ 相同且 $\Phi_k(u) = G(c_0, \dots, c_{k-1}, u)$ 是单射，故 $f(x) \ne f(y)$。∎

**推论（定理 R′ 的余可数加强，无需条件 E）。** 因为 $f|_X$ 单射，对任意 $n\ge 1$，$(f^n)^{-1}(\mathbb Q)\cap X$ 至多可数，从而在某一步命中 $\mathbb Q$ 的全体点集至多可数。于是在定理 R 的条件 $\mathrm D_0 + \mathrm D_R/\mathrm D''$ 下（**不假设 E**），$f^n(x) \to L$ 对 $(3,4)$ 中除至多可数个点之外的**所有实数**（特别地，Lebesgue 测度 1）成立。∎

### 引理 G3（单侧偏置符号定理）　**PROVED**

对任意有理数 $\rho = [b_0;\dots,b_m] \in (3,4)\cap\mathbb Q$（$m\ge 1$），设 $\sigma$ 为柱集 $I(b)$ 所在一侧。则对任意 $x \in I(b)\cap X$，严格有
$$f(x) < f(\rho^\sigma).$$

*证明。* 记 $\Phi_m(u) = G(c_0, \dots, c_{m-1}, u)$，它是 $m$ 次取倒数的复合，在 $u > 0$ 上严格单调且导数符号为 $(-1)^m$。
由 E-loc 的展开，对 $\delta_i = T_i(x) - T_\rho$（$i > m$）有 $|\delta_{m+2}| \le \frac{9}{8}|c_{m+1}-\rho|$，且 $\frac{1}{T_{m+2}T_\rho} \le \frac{1}{9}$，故 $\delta_{m+1} = (c_{m+1}-\rho) - \frac{\delta_{m+2}}{T_{m+2}T_\rho}$ 与 $c_{m+1}-\rho$ 同号，符号为 $(-1)^m$。
于是 $(\rho + 1/T_{m+1}(x)) - (\rho + 1/T_\rho)$ 的符号为 $-(-1)^m = (-1)^{m+1}$。
作用单调映射 $\Phi_m$ 后，得 $\operatorname{sgn}(f(x) - f(\rho^\sigma)) = (-1)^m\cdot(-1)^{m+1} = -1$，即 $f(x) < f(\rho^\sigma)$。∎

### 定理 G4（左侧幽灵排除定理）　**PROVED（结合定理 A1）**

若 $\rho \in (3,4)\cap\mathbb Q$ 是左侧幽灵不动点（即 $f(\rho^-) = \rho$），则 $\rho \in C_{245}$（定理 A1 的 245 层闭柱集，直径 $\le 3.4\times 10^{-267}$）。特别地，$(3,4)$ 中不存在分母 $q < q_{245}(L^*) \approx 8.23\times 10^{132}$ 的左侧幽灵不动点。

*证明。* 设 $b_-$ 为 $\rho$ 的左侧表示（深度 $m$ 为奇数），取左侧开邻域 $U_- = (\rho-\delta, \rho) \subset I(b_-)$。
对任意 $x \in U_-\cap X$：由引理 G3 有 $f(x) < f(\rho^-) = \rho$；由引理 S 有 $\rho - f(x) \le \frac{1}{4}9^{-m}(\rho - x) < \delta$。
故 $f(U_-\cap X) \subset U_-$，且任何前 8 步保持无理的点 $x\in U_-\cap X$ 满足 $|f^8(x) - \rho| < \rho - x$。
由命题 Inj，前 8 步落入 $\mathbb Q$ 的点至多可数，因此对任意 $\varepsilon \in (0,\delta)$，存在前 8 步保持无理的 $x_\varepsilon \in (\rho-\varepsilon, \rho)\cap X$。由定理 A1，$f^8(x_\varepsilon) \in C_{245}$，同时 $|f^8(x_\varepsilon) - \rho| < \varepsilon$。令 $\varepsilon \to 0^+$，由 $C_{245}$ 闭性得 $\rho \in C_{245}$。
又 $C_{245}$ 的两个端点为相邻 Farey 分数 $p_{245}/q_{245}$ 与 $(p_{245}+p_{244})/(q_{245}+q_{244})$，故 $C_{245}$ 内任意有理数的分母均 $\ge q_{245}(L^*) > 8.2\times 10^{132}$。∎

**R4 计算与结案（Round 18）**：`ghost_search_fast.c` 用 128-bit 模筛扫描全部 $t\le 10^4$（共 $56{,}739{,}466$ 个候选 $(\rho,\sigma)$），得 $s\mid d$ 共 $16{,}605$ 次、$t\mid c$ 共 $64{,}669$ 次，两者同时成立的共 37 个，精确任意精度检验三次方程**全部非零（0 个幽灵）**。整除同时命中的频次与启发式独立碰撞一致，无一般性的同余障碍；结合定理 G4 已将全部左侧幽灵推至 $q > 8.2\times 10^{132}$，剩余的右侧幽灵一般性证明无结构突破口，R4 按放弃判据标为 ABANDONED（保留定理 G4 与 $t\le 10^4$ 结论）。

---

## 14. 路线 R5：一般区间 $(n, n+1)$（$n \ge 2$）的统一推广与深度-1 幽灵唯一性（Round 19）

设 $n \ge 2$ 为整数，$X_n = (n, n+1)\setminus\mathbb Q$。对任意 $x\in X_n$，所有 $c_i \in [n, n+1]$，故 $T_i(x) \in [n,\, n+1+1/n]$ 且 $\frac{1}{T_{i+1}(x)T_{i+1}(y)} \le \frac{1}{n^2} \le \frac{1}{4}$。第一阶段及 §13 的全部解析结论均统一推广为含参 $n$ 的显式版本：

1. **引理 A($n$)（柱集压缩）**：若 $x, y \in X_n$ 共享前 $k+1$ 个偏商，则
   $$|f(x) - f(y)| \le \frac{n^2}{n^2-1}\,n^{-2(k+1)}\,|I_k|.$$
2. **引理 S($n$)（单侧压缩）**：对深度 $m\ge 1$ 的有理点 $\rho = [b_0;\dots,b_m] \in (n,n+1)\cap\mathbb Q$ 及所有 $z\in I(b)\cap X_n$，
   $$|f(z) - f(\rho^\sigma)| \le \frac{2}{n^2-1}\,n^{-2m}\,|z - \rho|.$$
3. **E-meas($n$) 与 E-loc($n$)**：$f(X_n)$ 的 Lebesgue 测度为 0；且因 $\frac{1}{n^2} < \frac{1}{2}$，对所有 $x\in I(b)\cap X_n$ 有 $|\delta_{m+1}| \ge \frac{n^2-2}{n^2-1}|c_{m+1}-\rho| > 0$，从而 $f(x) \ne f(\rho^\sigma)$，且同样严格满足单侧偏置符号 $f(x) < f(\rho^\sigma)$（引理 G3($n$)）。
4. **命题 Inj($n$)（全局单射性）**：因 $\frac{1}{n^2} \le \frac{1}{4} < \frac{1}{3}$，对所有 $x\ne y \in X_n$（首次分歧于 $k\ge 1$）有
   $$|\Delta T_k| \ge \frac{n^2-3}{n^2-1}|\Delta c_k| > 0,$$
   故 $f|_{X_n}$ 严格单射，从而定理 R′（条件 $\mathrm D_0 + \mathrm D_R/\mathrm D''$ 下不依赖 E）在 $(n,n+1)$ 上对除至多可数集外的所有实数（测度 1）成立。
5. **命题 U1（深度-1 幽灵不动点的全局唯一性）**：在全体正区间 $(n, n+1)$（$n\ge 1$）中，深度为 1 的幽灵不动点**有且仅有** $(1,2)$ 内的 $\rho = 3/2 = [1;2]$。

*命题 U1 证明。* 深度为 1 的内点必形如 $\rho = [n; a_1] = n + 1/a_1$（$a_1 \ge 2$），其一侧极限为 $f(\rho^-) = n + 1/T_\rho$。故 $f(\rho^-) = \rho \iff T_\rho = a_1$。
由引理 G1，$\rho = T_\rho - 1/T_\rho = a_1 - 1/a_1$。联立 $n + 1/a_1 = a_1 - 1/a_1$ 得
$$a_1 - n = \frac{2}{a_1}.$$
因为 $a_1 \ge 2$ 且 $2/a_1 \in \mathbb Z_{>0}$，唯一解为 $a_1 = 2$，代回得 $n = 1$、$\rho = 3/2$。∎

*注（$(0,1)$ 区间）*：当 $n=0$ 时 $c_0=0$，但对所有 $i\ge 1$ 有 $c_i \in (0, 1]$，故 $T_i(x)$ 无一致下界 $\ge 1$（靠近 $0^+$ 时 $c_1 = 1/a_1 \to 0$，$T_1 \approx 1/T_2$ 振荡），引理 A($n$) 的统一压缩常数不适用，需像 $(1,2)$ 那样按 $a_1$ 分段处理。



