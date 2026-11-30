# OEIS A228993：$(3,4)$ 内的普适性，证明骨架

**状态（2026-11-30）**：**未证完。** 已严格证明的是引理 A 和引理 B，以及条件性定理 T*：
如果引理 C、D、E 成立，那么猜想成立。C 是有限计算，可以做成严格的；
E 是技术性问题，预期成立，但还没证；**D 是真正的障碍**，见 §5。

状态行（`run.sh` 会读取这几行）：

```
STATUS Lemma0: PROVED
STATUS LemmaA: PROVED
STATUS LemmaB: PROVED
STATUS LemmaC: NUMERICAL ONLY (needs interval arithmetic)
STATUS LemmaD: OPEN — genuine obstacle (infinite Diophantine condition on the limit)
STATUS LemmaE: OPEN (expected true)
STATUS TheoremT*: PROVED (conditional on C, D, E)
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

一般情况下 $f(r)$ 本身（有限广义连分数）不等于任何一侧的极限。例如 $f(7/2)=23/7\approx3.2857$，
而 $f(7/2^-)=3.26556$，$f(7/2^+)=3.23444$。
$(1,2)$ 中的情形是 $f(3/2^-)=3/2$、$f(3/2^+)=7/5$：$3/2$ 夹在自己的两个单侧像之间，迭代在这里卡住，
这就是 $L(\varphi)=3/2$ 的机制（NOTES §3）。

## 引理 C（有限起步）　**NUMERICAL ONLY**

$f^2(X)\subset C_2:=I(3,3,1)=[3.25,\;3.2857\ldots]$。

采样结果：$f(X)\subset[3.2343,3.3028]$，它跨过了 $13/4$，所以 $f(X)$ 不在任何一个深度为 1 的柱集里；
$f^2(X)\subset[3.27650,3.28296]\subset C_2$。

*严格化方案*：把 $(3,4)$ 覆盖为柱集 $I(3,a_1,\dots,a_j)$；对大的 $a_i$，用 (A) 和引理 B 的尾估计成组处理；
在每块上用引理 A 得到 $f(\text{块})\subset[f(\text{中心})\pm\varepsilon]$，算两步，全程用区间算术（`mpmath.iv` 或 Arb）。
这是有限计算，没有原则性障碍。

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

## 定理 T*（条件性）　**PROVED（假设 C、D、E）**

若引理 C、D、E 成立，则存在无理数 $z\in(3,4)$，使得对所有 $x\in X$，$f^n(x)\to z$，且 $f(z)=z$。
特别地，$L(x)=L(\pi)$。

*证明。* 由引理 C 和引理 E，$f^2(X)\subset C_2\cap X$。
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
   所以 $|r-f(r^\sigma)|$ 很小。而 $f(r^\sigma)\in\mathbb Q(\sqrt{r^2+4})$ 是二次无理数，
   高度 $H\sim\prod_{i\le k}q_i^2=e^{O(k^2)}$。Liouville 界给出 $|r-f(r^\sigma)|\ge c/(q_k^2H)$，
   从而只得到 $a_{k+1}(z)\le e^{O(k^2)}$。（D*）需要的是 $a_k\le e^{O(k)}$，差一个平方。
2. **有限计算原则上不够。** (D*) 是无穷多个条件；数值只能验证有限个 $k$（这里验到 156）。
3. **这个障碍是真实存在的**，不是证明技术的问题：同一个映射在 $(1,2)$ 中就真的骑线了（$r=3/2$），
   结果是极限为有理数，收敛也变成代数速度而不是超指数速度。区别只在于：$(1,2)$ 中 $c_i\ge1$，
   因数 9 退化成 1，引理 A 不再给出压缩。

**可能的出路**（按可行性排序）：

- (i) 证明“骑线可恢复”：骑在 $r$ 上之后，像分成两簇，分别在 $f(r^\pm)$ 附近（引理 B）。
  如果 $f(r^+)$ 和 $f(r^-)$ 在 $r$ 的同一侧，下一步就离开了 $r$，链只是延迟一步。
  这样 D 就化归为 **D′：在 $(3,4)$ 内，没有有理数 $r$ 夹在 $f(r^-)$ 与 $f(r^+)$ 之间**（以及周期轨道版本）。
  D′ 只涉及显式的二次无理数 $f(r^\pm)$，有希望用“$f(r^\pm)$ 都在 $[3.2343,3.3028]$ 里且与 $r$ 的距离有下界”来证。
  这是**最有希望的下一步**。注意还要排除骑线后的两簇又骑到别的有理数上，需要逐层计数。
- (ii) 找到 $z$ 的独立刻画（函数方程 $z=G(c_0(z),c_1(z),\dots)$），从中读出偏商增长的界。目前看不到怎么做。
