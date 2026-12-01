# OEIS A229350 / A228993（$(1,2)$ 区间）：$L(x)=3/2$ 的证明

**状态（Round 20，路线 R3 完整版）**：
1. 对 $(1,2)\setminus\mathbb Q$ 中**所有轨道保持无理的点**，已给出纯手算、无任何 D 型丢番图条件的完整证明：$f^n(x)\to 3/2^-$，在 $\le 2$ 步内进入吸引盆 $(4/3,3/2)$，之后以显式常数 $\le 55/348 < 1/6$ 几何收敛，渐近收缩比精确为 $1/20$。
2. **全区间 $(1,2)$ 无条件余可数定理（推论 12.6）**：已纯手算证明 $f$ 在**整个** $X_1=(1,2)\setminus\mathbb Q$ 上**全局严格单射**，从而**无需条件 D 也无需条件 E**，在**整个区间 $(1,2)$ 上除至多可数个点外（Lebesgue 测度 1）**均有 $f^n(x)\to 3/2^-$ 且渐近收敛比为 $1/20$。
3. 唯一剩余的开放尾巴是排除那至多可数个可能中途撞上有理数的轨道（$(1,2)$ 版条件 E）；本文给出 $(1,2)$ 版 E-loc 证明、$q\le 200$ 全部 366 个有理数排除（`rigorous12.py`），以及有理深度可跌落的反例 $77/53\mapsto [1;2,43]$（深度 $4\to 2$）。

```
STATUS Lemma12.0: PROVED
STATUS Lemma12.1: PROVED (right side (3/2,2) enters (4/3,3/2) in 1 step)
STATUS Lemma12.2: PROVED (far left (1,4/3) enters (3/2,5/3) in 1 step, (4/3,3/2) in 2 steps)
STATUS Lemma12.3: PROVED (whole basin (4/3,3/2) self-maps with contraction <= 55/348)
STATUS Prop12.4: PROVED (exact asymptotic contraction ratio 1/20 as x -> 3/2^-)
STATUS Theorem12: PROVED (for all x in (1,2)\Q whose orbit stays irrational: f^n(x) -> 3/2^-)
STATUS Theorem12_Injective: PROVED (f is globally strictly injective on ALL of X_1 = (1,2)\Q)
STATUS Cor12_CoCountable: PROVED (unconditionally, with NO D or E assumption: f^n(x) -> 3/2^- for all but countably many x in the ENTIRE interval (1,2), full Lebesgue measure 1)
STATUS Lemma12_Eloc: PROVED (f(x) != f(rho^sigma) for x in I(b,N)\Q approaching rho in (1,2)\cap Q)
STATUS Lemma12_Efin: PROVED (computer-assisted, rigorous12.py — no rational with q<=200 in f(X_1), 366 candidates)
STATUS Lemma12_E: OPEN (rational-hit orbits; counterexamples: [1;2,N]->19/13, f^3(10/7)>3/2, depth drops 4->2 at 77/53->[1;2,43])
```

---

## 0. 记号

- $X_1 = (1,2)\setminus\mathbb Q$。对 $x\in X_1$，记其简单连分数为 $[a_0;a_1,a_2,\dots]$（$a_0=1$，$a_i\ge 1$），收敛子 $c_i = p_i/q_i$（$c_0=1$，$c_1 = 1 + 1/a_1 \in (1,2]$）。
- 尾项 $T_i(x) = G(c_i, c_{i+1}, \dots) = c_i + 1/T_{i+1}(x)$，$f(x) = T_0(x) = 1 + 1/T_1(x)$。
- $3/2$ 的两个连分数表示：
  - **左侧表示**：$[1;2] = 3/2$（深度 1），对应柱集 $I([1;2]) = [4/3, 3/2]$，其内无理数形如 $[1;2,N,\dots] < 3/2$，有 $f(3/2^-) = 1 + 1/T_{3/2} = 1 + 1/2 = 3/2$；
  - **右侧表示**：$[1;1,1] = 3/2$（深度 2），对应柱集 $I([1;1,1]) = [3/2, 5/3]$，其内无理数形如 $[1;1,1,N,\dots] > 3/2$，有 $f(3/2^+) = 1 + 1/(2 + 1/2) = 7/5$。

---

## 引理 12.0（良定义与单调不变尾项区间）　**PROVED**

1. 对任意 $x\in X_1$，所有 $c_i \in [1,2]$（$i\ge 1$ 时 $c_i \in (1,2]$），故 $T_i(x)$ 收敛且 $T_i(x) \in (1, 3]$。
2. **不变区间原理**：设存在 $k\ge 0$ 与 $0 < \ell \le h$，使得对所有 $i\ge k$ 都有 $c_i \in [\ell, h]$。递推定义
   $$A_0 = \ell,\quad B_0 = h + \frac{1}{\ell},\qquad A_{m+1} = \ell + \frac{1}{B_m},\quad B_{m+1} = h + \frac{1}{A_m}.$$
   则对任意 $m\ge 0$ 与任意 $i\ge k$，均有 $T_i(x) \in [A_m, B_m]$。进一步，$(A_m)$ 单调不减、$(B_m)$ 单调不增，其极限 $(A^*, B^*)$ 是方程组 $A^* = \ell + 1/B^*$、$B^* = h + 1/A^*$ 的唯一正根：
   $$A^* = \frac{\ell + \sqrt{\ell^2 + 4\ell/h}}{2},\qquad B^* = \frac{h}{\ell}A^*,$$
   且对所有 $i\ge k$ 都有 $T_i(x) \in [A^*, B^*]$。若对所有 $i\ge k$ 还有严格不等式 $c_i > \ell$（相应地 $c_i < h$），则 $T_i(x) > A^*$（相应地 $T_i(x) < B^*$）。

*证明。* 第 1 条同 `PROOF.md` 引理 0（Seidel–Stern 定理）。第 2 条对 $m$ 归纳：$m=0$ 时，因 $T_{i+1} > c_{i+1} \ge \ell$，得 $T_i = c_i + 1/T_{i+1} \in (\ell, h + 1/\ell) \subset [A_0, B_0]$。若 $T_j \in [A_m, B_m]$ 对所有 $j\ge k$ 成立，则对所有 $i\ge k$ 有
$$\ell + \frac{1}{B_m} \le c_i + \frac{1}{T_{i+1}} \le h + \frac{1}{A_m},$$
即 $T_i \in [A_{m+1}, B_{m+1}]$。又 $A_1 = \ell + 1/B_0 > \ell = A_0$，$B_1 = h + 1/A_0 = B_0$，由单调性归纳得 $A_m \le A_{m+1} \le B_{m+1} \le B_m$，取极限即得 $(A^*, B^*)$ 满足 $A^* = \ell + 1/B^*$、$B^* = h + 1/A^*$。两式相乘得 $A^*B^* = \ell B^* + 1 = h A^* + 1$，故 $B^* = (h/\ell)A^*$，代入得 $(A^*)^2 - \ell A^* - \ell/h = 0$，解出正根即得闭式。严格不等式由 $T_i = c_i + 1/T_{i+1}$ 直接代入 $T_{i+1} \in [A^*, B^*]$ 得到。∎

*推论（全区间一致尾项下界）。* 取 $k=1,\ \ell=1,\ h=2$，得对所有 $x\in X_1$ 与 $i\ge 1$，
$$T_i(x) \ge \frac{1+\sqrt{3}}{2} > \frac{4}{3}.$$
（因 $3+3\sqrt{3} > 8 \iff 27 > 25$。）

---

## 引理 12.1（右侧一步进入：$a_1 = 1$）　**PROVED**

对任意 $x \in (3/2, 2)\setminus\mathbb Q$，都有
$$f(x) \in \left[\frac{53}{38},\; \frac{129}{91}\right] \subset \left(\frac{4}{3},\; \frac{3}{2}\right).$$

*证明。* 此时 $a_1(x)=1$，$c_0=1$，$c_1=2$，$c_2 = [1;1,a_2] = (2a_2+1)/(a_2+1) \in [3/2, 2)$。因连分数收敛子交替包夹 $x \in (c_2, c_1)$，对所有 $i\ge 2$ 均有 $c_i \in [3/2, 2]$。
在引理 12.0 中取 $k=2,\ \ell=3/2,\ h=2$：
- $A_0 = 3/2$，$B_0 = 2 + 2/3 = 8/3$；
- $A_1 = 3/2 + 3/8 = 15/8$，$B_1 = 2 + 8/15 = 38/15$。

故 $T_2(x) \in [15/8, 38/15]$。由此
$$T_1(x) = 2 + \frac{1}{T_2(x)} \in \left[2 + \frac{15}{38},\; 2 + \frac{8}{15}\right] = \left[\frac{91}{38},\; \frac{38}{15}\right],$$
于是
$$f(x) = 1 + \frac{1}{T_1(x)} \in \left[1 + \frac{15}{38},\; 1 + \frac{38}{91}\right] = \left[\frac{53}{38},\; \frac{129}{91}\right].$$
直接通分验证：$\frac{53}{38} - \frac{4}{3} = \frac{7}{114} > 0$，且 $\frac{3}{2} - \frac{129}{91} = \frac{15}{182} > 0$。∎

---

## 引理 12.2（远左侧两步进入：$a_1 \ge 3$）　**PROVED**

对任意 $x \in (1, 4/3)\setminus\mathbb Q$，都有
$$f(x) \in \left(\frac{3}{2},\; \frac{5}{3}\right) \subset \left(\frac{3}{2},\; 2\right).$$
特别地，若 $f(x) \notin \mathbb Q$，则由引理 12.1 得 $f^2(x) \in [53/38, 129/91] \subset (4/3, 3/2)$。

*证明。* 此时 $a_1(x)\ge 3$，$c_0=1$，$c_1 = 1 + 1/a_1 \in (1, 4/3]$。因 $c_0 < c_2 < \dots < x < \dots < c_3 < c_1 \le 4/3$，对所有 $i\ge 2$ 都有严格不等式 $1 < c_i < c_1 \le 4/3$。
在引理 12.0 中取 $k=2,\ \ell=1,\ h=4/3$，其精确不动点恰为有理数：
$$A^* = \frac{1 + \sqrt{1 + 4\cdot\frac{3}{4}}}{2} = \frac{3}{2},\qquad B^* = \frac{4}{3}\cdot\frac{3}{2} = 2.$$
因对所有 $i\ge 2$ 有 $1 < c_i < 4/3$，由引理 12.0 的严格不等式得 $T_i(x) \in (3/2, 2)$（$\forall i\ge 2$），特别地 $T_2(x) \in (3/2, 2)$。再由 $c_1 \in (1, 4/3]$ 得
$$T_1(x) = c_1 + \frac{1}{T_2(x)} > 1 + \frac{1}{2} = \frac{3}{2},\qquad T_1(x) = c_1 + \frac{1}{T_2(x)} < \frac{4}{3} + \frac{2}{3} = 2.$$
因此 $f(x) = 1 + 1/T_1(x) \in (1 + 1/2,\; 1 + 2/3) = (3/2, 5/3)$。∎

---

## 引理 12.3（吸引盆 $(4/3, 3/2)$ 全局自映射与几何收缩：$a_1 = 2$）　**PROVED**

对任意 $x \in (4/3, 3/2)\setminus\mathbb Q$，都有 $f(x) \in (4/3, 3/2)$，并且
$$0 < \frac{3}{2} - f(x) \le \frac{55}{348}\left(\frac{3}{2} - x\right) < \frac{1}{6}\left(\frac{3}{2} - x\right).$$

*证明。* 此时 $a_1(x)=2$，$c_0=1$，$c_1 = 3/2$。记 $N = a_2(x) \ge 1$，则
$$c_2 = [1; 2, N] = \frac{3N+1}{2N+1} \in \left[\frac{4}{3},\; \frac{3}{2}\right),\qquad \Delta := \frac{3}{2} - c_2 = \frac{1}{2(2N+1)} > 0.$$
由收敛子交替包夹，$c_2 \le c_i < c_1 = 3/2$ 对所有 $i\ge 2$ 成立，故所有 $i\ge 2$ 满足 $c_i \in [4/3, 3/2)$ 及 $|c_i - 3/2| \le \Delta$。

**第一步（一致尾项下界）。** 在引理 12.0 中取 $k=2,\ \ell=4/3,\ h=3/2$：
- $A_0 = 4/3$，$B_0 = 3/2 + 3/4 = 9/4$；
- $A_1 = 4/3 + 4/9 = 16/9$，$B_1 = 3/2 + 9/16 = 33/16$；
- $A_2 = 4/3 + 16/33 = 60/33 = 20/11$。

于是对所有 $i\ge 2$ 都有 $T_i(x) \in [20/11, 33/16]$，从而
$$\frac{1}{2 T_i(x)} \le \frac{11}{40}\qquad (\forall i\ge 2).$$

**第二步（尾项偏差 $\delta_i := T_i(x) - 2$）。** 利用 $2 = 3/2 + 1/2$，对任意 $i\ge 2$ 有恒等式
$$\delta_i = T_i - 2 = \left(c_i - \frac{3}{2}\right) + \left(\frac{1}{T_{i+1}} - \frac{1}{2}\right) = \left(c_i - \frac{3}{2}\right) - \frac{\delta_{i+1}}{2 T_{i+1}}.$$
令 $M := \sup_{i\ge 2}|\delta_i|$（因 $T_i \in [20/11, 33/16]$，$M < \infty$）。由上式对任意 $i\ge 2$ 有
$$|\delta_i| \le \left|c_i - \frac{3}{2}\right| + \frac{1}{2T_{i+1}}|\delta_{i+1}| \le \Delta + \frac{11}{40}M.$$
对左侧取上确界得 $M \le \Delta + \frac{11}{40}M$，即 $M \le \frac{40}{29}\Delta$。
特别地，在 $i=2$ 处（因为 $c_2 - 3/2 = -\Delta$ 且 $|\delta_3| \le M \le \frac{40}{29}\Delta$）：
$$\delta_2 = -\Delta - \frac{\delta_3}{2 T_3} \le -\Delta + \frac{11}{40}\cdot\frac{40}{29}\Delta = -\frac{18}{29}\Delta < 0,$$
同时
$$-\delta_2 \le \Delta + \frac{11}{29}\Delta = \frac{40}{29}\Delta.$$

**第三步（收缩与自映射）。** 由 $\delta_2 < 0$ 得 $T_2 = 2 + \delta_2 < 2$，从而 $T_1 = \frac{3}{2} + \frac{1}{T_2} > 2$。
恒等变形得
$$\frac{3}{2} - f(x) = \frac{1}{2} - \frac{1}{T_1} = \frac{T_1 - 2}{2 T_1} = \frac{\frac{1}{T_2} - \frac{1}{2}}{2 T_1} = \frac{2 - T_2}{4 T_1 T_2} = \frac{-\delta_2}{4 T_1 T_2}.$$
因为 $-\delta_2 > 0$，立即得到 $f(x) < 3/2$。代入 $T_1 > 2$、$T_2 \ge 20/11$ 与 $-\delta_2 \le \frac{40}{29}\Delta$，得
$$0 < \frac{3}{2} - f(x) \le \frac{\frac{40}{29}\Delta}{4 \cdot 2 \cdot \frac{20}{11}} = \frac{11}{116}\Delta.$$
最后将 $\Delta$ 换为 $\frac{3}{2} - x$：因 $x \in I([1;2,N]) = \left[\frac{3N+1}{2N+1}, \frac{3N+4}{2N+3}\right]$ 且 $N\ge 1$，有
$$\frac{3}{2} - x \ge \frac{3}{2} - \frac{3N+4}{2N+3} = \frac{1}{2(2N+3)} = \frac{2N+1}{2N+3}\Delta \ge \frac{3}{5}\Delta,$$
故 $\Delta \le \frac{5}{3}\left(\frac{3}{2} - x\right)$。代回得
$$0 < \frac{3}{2} - f(x) \le \frac{11}{116}\cdot\frac{5}{3}\left(\frac{3}{2} - x\right) = \frac{55}{348}\left(\frac{3}{2} - x\right) < \frac{1}{6}\left(\frac{3}{2} - x\right).$$
特别地，因 $x > 4/3$ 有 $\frac{3}{2} - x < \frac{1}{6}$，故 $f(x) > \frac{3}{2} - \frac{55}{2088} > \frac{4}{3}$，从而 $f(x) \in (4/3, 3/2)$。∎

---

## 命题 12.4（精确渐近收缩比 $1/20$）　**PROVED**

当 $x \in (4/3, 3/2)\setminus\mathbb Q$ 且 $x \to (3/2)^-$（等价于 $N = a_2(x) \to \infty$）时，
$$\lim_{x\to (3/2)^-,\, x\in X_1} \frac{\frac{3}{2} - f(x)}{\frac{3}{2} - x} = \frac{1}{20}.$$
特别地，进入 $(4/3, 3/2)$ 后，$a_2(f(x)) / a_2(x) \to 20$。

*证明。* 沿用引理 12.3 记号。对任意 $i\ge 2$，$c_i \in I([1;2,N]) = \left[\frac{3N+1}{2N+1}, \frac{3N+4}{2N+3}\right]$，所以
$$\frac{2N+1}{2N+3}\Delta \le \frac{3}{2} - c_i \le \Delta,\qquad \frac{2N+1}{2N+3}\Delta \le \frac{3}{2} - x \le \Delta.$$
于是可写 $c_i - \frac{3}{2} = -\Delta + r_i$，其中 $0 \le r_i \le \frac{2}{2N+3}\Delta$。
又由引理 12.3 的第二步，$|\delta_i| \le \frac{40}{29}\Delta = O(N^{-1})$，故 $T_i = 2 + \delta_i$ 满足
$$\left|\frac{1}{2 T_{i+1}} - \frac{1}{4}\right| = \frac{|\delta_{i+1}|}{4 T_{i+1}} \le \frac{\frac{40}{29}\Delta}{4\cdot\frac{20}{11}} = \frac{11}{58}\Delta.$$
令 $e_i := \delta_i + \frac{4}{5}\Delta$（注意到 $-\frac{4}{5}\Delta = -\Delta - \frac{-\frac{4}{5}\Delta}{4}$）。代入 $\delta_i = -\Delta + r_i - \frac{\delta_{i+1}}{2T_{i+1}}$ 整理得：
$$e_i = r_i - \left(\frac{1}{2T_{i+1}} - \frac{1}{4}\right)\delta_{i+1} - \frac{1}{4}e_{i+1}.$$
取 $E := \sup_{i\ge 2}|e_i|$，由上界得
$$E \le \frac{2}{2N+3}\Delta + \frac{11}{58}\cdot\frac{40}{29}\Delta^2 + \frac{1}{4}E \implies E \le \frac{4}{3}\left(\frac{2}{2N+3} + \frac{220}{841}\Delta\right)\Delta = O(N^{-1})\Delta.$$
因此 $-\delta_2 = \left(\frac{4}{5} + O(N^{-1})\right)\Delta$。又 $T_2 = 2 + O(N^{-1})$、$T_1 = 2 + O(N^{-1})$、$\Delta = (1 + O(N^{-1}))\left(\frac{3}{2}-x\right)$，代入 $\frac{3}{2} - f(x) = \frac{-\delta_2}{4 T_1 T_2}$ 即得
$$\frac{\frac{3}{2} - f(x)}{\frac{3}{2} - x} = \frac{\frac{4}{5} + O(N^{-1})}{4\cdot 2\cdot 2 + O(N^{-1})} = \frac{1}{20} + O(N^{-1}) \xrightarrow{N\to\infty} \frac{1}{20}.$$
由 $\frac{3}{2} - x = \frac{1}{2(2a_2(x) + O(1))}$ 即得 $a_2(f(x)) / a_2(x) \to 20$。∎

---

## 定理 12（$(1,2)$ 上无理轨道的全局普适性）　**PROVED**

设 $x \in (1,2)\setminus\mathbb Q$ 满足其整条轨道均保持无理（即对所有 $n\ge 0$，$f^n(x) \in X_1$）。则：
1. 对所有 $n\ge 2$，均有 $f^n(x) \in (4/3, 3/2)$；
2. 对所有 $n\ge 2$，均有 $0 < \frac{3}{2} - f^n(x) \le \left(\frac{55}{348}\right)^{n-2}\left(\frac{3}{2} - f^2(x)\right)$；
3. $\lim_{n\to\infty} f^n(x) = \frac{3}{2}$，且渐近收敛比率 $\lim_{n\to\infty} \frac{\frac{3}{2} - f^{n+1}(x)}{\frac{3}{2} - f^n(x)} = \frac{1}{20}$。

*证明。* 任意 $x\in X_1$ 必落入 $(1,4/3)$、$(4/3,3/2)$、$(3/2,2)$ 三者之一：
- 若 $x \in (4/3, 3/2)$，由引理 12.3 归纳得 $f^n(x) \in (4/3, 3/2)$（$\forall n\ge 0$）；
- 若 $x \in (3/2, 2)$，由引理 12.1 得 $f(x) \in (4/3, 3/2)$，继而由引理 12.3 对所有 $n\ge 1$ 成立；
- 若 $x \in (1, 4/3)$，由引理 12.2 得 $f(x) \in (3/2, 2)$，因 $f(x)\notin\mathbb Q$，再由引理 12.1 得 $f^2(x) \in (4/3, 3/2)$。

因此总有 $f^2(x) \in (4/3, 3/2)\cap X_1$。再对 $n\ge 2$ 反复应用引理 12.3 得第 1、2 条与 $f^n(x) \to (3/2)^-$，最后由命题 12.4 得第 3 条中的渐近比率 $1/20$。∎

## 定理 12.5（$f$ 在整个 $X_1=(1,2)\setminus\mathbb Q$ 上的全局严格单射性）　**PROVED**

$f$ 在整个 $X_1 = (1, 2)\setminus\mathbb Q$ 上严格单射。

*证明。* 先验证三个主分支的像集两两严格不相交：
- 由引理 12.1，$f((3/2,2)\setminus\mathbb Q) \subset [53/38,\, 129/91]$；
- 由引理 12.3，对 $x\in(4/3,3/2)\setminus\mathbb Q$ 有 $\frac{3}{2} - f(x) < \frac{55}{348}\cdot\frac{1}{6} = \frac{55}{2088}$，故 $f((4/3,3/2)\setminus\mathbb Q) \subset (\frac{3077}{2088},\, \frac{3}{2})$；
- 由引理 12.2，$f((1,4/3)\setminus\mathbb Q) \subset (\frac{3}{2},\, \frac{5}{3})$。

因为 $\frac{129}{91} < \frac{3077}{2088} < \frac{3}{2} < \frac{5}{3}$（因 $129\times 2088 = 269352 < 280007 = 91\times 3077$），三个主分支像集两两不交。下面分分支证单射：

**分支 1 与 2（$(4/3,3/2)\setminus\mathbb Q$ 与 $(3/2,2)\setminus\mathbb Q$）。** 设同分支内 $x\ne y$，两者共享 $a_0, a_1$，取最小下标 $k\ge 2$ 使 $N:=a_k(x) < M:=a_k(y)$，记前缀 $p=(a_0,\dots,a_{k-1})$、$u_r := [p; r]$。
因 $u_r - u_{r+1} = (-1)^{k-1}/\big((rq_{k-1}+q_{k-2})((r+1)q_{k-1}+q_{k-2})\big)$，数列 $(u_r)$ 严格单调且步长 $|u_r - u_{r+1}|$ 严格递减。
对所有 $j\ge k$，$c_j(x)\in I(p,N)=\operatorname{hull}(u_N, u_{N+1})$，$c_j(y)\in I(p,M)=\operatorname{hull}(u_M, u_{M+1})$，因此：
- **同号性**：对所有 $j\ge k$，$\Delta c_j = c_j(x) - c_j(y)$ 与 $\Delta c_k = u_N - u_M \ne 0$ 具有相同符号（或为 0）；
- **大小界**：$|\Delta c_j| \le |u_N - u_{M+1}| = |u_N - u_M| + |u_M - u_{M+1}| < |u_N - u_M| + |u_N - u_{N+1}| \le 2|\Delta c_k|$。

在 $(4/3,3/2)\setminus\mathbb Q$ 上，引理 12.3 给出 $T_j \ge 20/11$（$j\ge 2$），故 $\lambda := (11/20)^2 = 121/400 < 1/3$。令 $D := \sup_{j\ge k+1}|\Delta T_j| < \infty$，由 $\Delta T_j = \Delta c_j - \frac{\Delta T_{j+1}}{T_{j+1}(x)T_{j+1}(y)}$ 得 $D \le \frac{2}{1-\lambda}|\Delta c_k| = \frac{800}{279}|\Delta c_k|$，进而 $|\Delta T_k| \ge (1 - \lambda\frac{2}{1-\lambda})|\Delta c_k| = \frac{37}{279}|\Delta c_k| > 0$。
在 $(3/2,2)\setminus\mathbb Q$ 上，引理 12.1 给出 $T_j \ge 15/8$（$j\ge 2$），$\lambda = 64/225 < 1/3$，同理得 $|\Delta T_k| \ge \frac{33}{161}|\Delta c_k| > 0$。由 $\Phi_k$ 单射性得 $f(x)\ne f(y)$。

**分支 3（$(1,4/3)\setminus\mathbb Q$，$a_1 \ge 3$）。** 对任意整数 $N \ge 1$，记 $\ell_N = 1 + \frac{1}{N+1} = \frac{N+2}{N+1}$、$h_N = 1 + \frac{1}{N} = \frac{N+1}{N}$。对 $x \in I(1, N)\setminus\mathbb Q$，所有 $i\ge 2$ 有 $c_i(x) \in [\ell_N, h_N]$，由引理 12.0 得 $T_i(x) \in [A^*(N), B^*(N)]$，其中
$$A^*(N) = \frac{\ell_N + \sqrt{S_N}}{2},\quad B^*(N) = \frac{h_N + \sqrt{R_N}}{2},\qquad S_N := \ell_N^2 + 4\frac{\ell_N}{h_N},\quad R_N := h_N^2 + 4\frac{h_N}{\ell_N}.$$
直接代数化简（对任意整数 $N \ge 1$）：
$$S_{N+1} = \left(1+\frac{1}{N+2}\right)^2 + 4\left(1-\frac{1}{(N+2)^2}\right) = 5 + \frac{2N+1}{(N+2)^2} > 5,$$
$$R_N = \left(1+\frac{1}{N}\right)^2 + 4\left(1+\frac{1}{N(N+2)}\right) > 5.$$
于是对所有 $N \ge 1$ 有 $\sqrt{S_{N+1}} > \sqrt{5}$、$\sqrt{R_N} > \sqrt{5}$，且因 $\ell_{N+1}, h_N > 1$，立得
$$A^*(N+1) > \varphi := \frac{1+\sqrt{5}}{2},\qquad B^*(N) > \varphi\qquad (\forall N\ge 1).$$
特别地，对任意 $x \in (1,4/3)\setminus\mathbb Q$（$a_1 \ge 3$）及所有 $i\ge 2$，都有 $T_i(x) \ge A^*(a_1) > \varphi$。

- **子情形 3a（相同 $a_1(x) = a_1(y) = N \ge 3$，首次分歧 $k\ge 2$）**：不失一般性设 $\Delta c_k > 0$，由上述同号性与大小界，对所有 $j\ge k$ 有 $0 \le \Delta c_j < 2\Delta c_k$。令 $\lambda_j := \frac{1}{T_j(x)T_j(y)} \in (0, \varphi^{-2})$。将 $\Delta T_j = \Delta c_j - \lambda_{j+1}\Delta T_{j+1}$ 展开 $2M$ 层：
  $$\Delta T_k = \Delta c_k + \sum_{m=1}^{M-1}\!\Big(\prod_{i=1}^{2m}\lambda_{k+i}\Big)\Delta c_{k+2m} - \sum_{m=0}^{M-1}\!\Big(\prod_{i=1}^{2m+1}\lambda_{k+i}\Big)\Delta c_{k+2m+1} + \Big(\prod_{i=1}^{2M}\lambda_{k+i}\Big)\Delta T_{k+2M}.$$
  第一和式每项 $\ge 0$，余项绝对值 $\le 3\varphi^{-4M}\to 0$（$M\to\infty$）。对第二和式放缩 $\lambda_i < \varphi^{-2}$、$\Delta c_j \le 2\Delta c_k$ 并令 $M\to\infty$，利用 $\varphi^2 - \varphi^{-2} = \sqrt{5}$ 得
  $$\Delta T_k \ge \Delta c_k - 2\Delta c_k\sum_{m=0}^{\infty}\varphi^{-2(2m+1)} = \left(1 - \frac{2}{\varphi^2 - \varphi^{-2}}\right)\Delta c_k = \left(1 - \frac{2}{\sqrt{5}}\right)\Delta c_k > 0.$$
  由 $\Phi_k$ 单射性得 $f(x)\ne f(y)$。

- **子情形 3b（不同 $a_1$：$3 \le N < M$）**：只需证明相邻两段 $T_1$ 严格分离，即对任意 $N \ge 1$ 有 $h_N + 1/B^*(N) > h_{N+1} + 1/A^*(N+1)$，等价于
  $$\frac{B^*(N) - A^*(N+1)}{A^*(N+1)\,B^*(N)} < \frac{1}{N(N+1)}.$$
  精确计算 $R_N - S_{N+1}$：
  $$R_N - S_{N+1} = (h_N^2 - \ell_{N+1}^2) + 4\left(\frac{1}{N(N+2)} + \frac{1}{(N+2)^2}\right) = \frac{2}{N(N+2)}\left(6 + \frac{1}{N} - \frac{3}{N+2}\right) \le \frac{12}{N(N+2)},$$
  这里用到 $\frac{1}{N} - \frac{3}{N+2} = \frac{2-2N}{N(N+2)} \le 0$（$\forall N\ge 1$）。结合 $h_N - \ell_{N+1} = \frac{2}{N(N+2)}$ 与 $\sqrt{R_N} + \sqrt{S_{N+1}} > 2\sqrt{5}$，得
  $$B^*(N) - A^*(N+1) = \frac{h_N - \ell_{N+1}}{2} + \frac{R_N - S_{N+1}}{2(\sqrt{R_N} + \sqrt{S_{N+1}})} < \left(1 + \frac{3}{\sqrt{5}}\right)\frac{1}{N(N+2)}.$$
  又 $A^*(N+1)B^*(N) > \varphi^2 = \frac{3+\sqrt{5}}{2}$，且 $1 + \frac{3}{\sqrt{5}} < \frac{3+\sqrt{5}}{2} \iff 2\sqrt{5}+6 < 3\sqrt{5}+5 \iff 1 < \sqrt{5}$。故对所有 $N\ge 1$：
  $$\frac{B^*(N) - A^*(N+1)}{A^*(N+1)\,B^*(N)} < \frac{1}{N(N+2)} < \frac{1}{N(N+1)}.$$
  递推即得对所有 $3\le N < M$ 都有 $T_1(x) > T_1(y)$，故 $f(x) < f(y)$。

综上，$f$ 在整个 $X_1 = (1,2)\setminus\mathbb Q$ 上全局严格单射。∎

## 推论 12.6（全区间 $(1,2)$ 无条件余可数收敛定理）　**PROVED**

**不依赖任何未证假设（既不需要条件 D 也不需要条件 E）**：存在至多可数集 $S \subset (1, 2)$，使得对所有 $x \in (1, 2)\setminus S$，整条轨道均保持无理，且
$$f^n(x) \in \left(\frac{4}{3}, \frac{3}{2}\right)\quad (\forall n\ge 2),\qquad \lim_{n\to\infty} f^n(x) = \frac{3}{2}^-,\qquad \lim_{n\to\infty}\frac{\frac{3}{2} - f^{n+1}(x)}{\frac{3}{2} - f^n(x)} = \frac{1}{20}.$$
特别地，OEIS A229350 的普适性结论在整个 $(1,2)$ 上以 Lebesgue 测度 1 无条件成立。

*证明。* 由定理 12.5，$f|_{X_1}$ 严格单射，故对任意 $n\ge 1$，前 $n$ 步命中 $\mathbb Q$ 的原像集 $S_n = \{x\in X_1 : f^n(x)\in\mathbb Q\}$ 均至多可数。令 $S = ((1,2)\cap\mathbb Q) \cup \bigcup_{n\ge 1} S_n$，则 $S$ 至多可数，且所有 $x\in(1,2)\setminus S$ 轨道始终留在 $X_1$ 内，直接由定理 12 得结论。∎

---

## 有理点隔离：$(1,2)$ 版条件 E

### 1. 为何无法用 (A$'$) 或“有理深度递增”直接覆盖 $(1,2)$ 中的有理点

对有限连分数 $y = [1; 2, N] \in (4/3, 3/2)\cap\mathbb Q$（深度 2），虽然当 $N\to\infty$ 时 $y \to (3/2)^-$，但截断导致尾项没有 $1/T_3$：
$$f([1;2,N]) = 1 + \frac{1}{\frac{3}{2} + \frac{2N+1}{3N+1}} \xrightarrow{N\to\infty} 1 + \frac{1}{\frac{3}{2} + \frac{2}{3}} = \frac{19}{13} \approx 1.461538.$$
因此任意靠近 $3/2^-$ 的低深度有理点都会向回跳到 $19/13$ 附近，**不满足收缩**；甚至：
- $y = 10/7 = [1;2,3] \in (4/3,3/2)$ 经过 3 步后 $f^3(10/7) \approx 1.50836 > 3/2$，跳出左侧吸引盆；
- **$y = 77/53 = [1;2,4,1,4]$（深度 4）映射到 $f(77/53) = 130/87 = [1;2,43]$（深度从 4 跌落至 2！）**，且 $\operatorname{depth}(f^2(77/53)) = 4$，表明有理轨道的连分数深度并非单调增长（在 $q\le 250$ 的 19,023 个有理数中，共有 29 个满足 $\operatorname{depth}(f(r)) < \operatorname{depth}(r)$）。

故要将推论 12.6 从“$(1,2)$ 除至多可数集外全部成立”进一步加强为“对 $(1,2)$ 内**每一个**无理数均成立”，必须排除这至多可数个可能中途落到有理数上的轨道（即 $(1,2)$ 版条件 E），这与 $(3,4)$ 中的条件 E 属于同一独立开放问题。

### 2. $(1,2)$ 版引理 E-loc　**PROVED**

设 $\rho = [b_0;\dots,b_m] \in (1,2)\cap\mathbb Q$（$m\ge 1$），$\sigma$ 为柱集 $I(b)$ 所在一侧。对任意以 $b$ 开头的 $x\in X_1$，均有 $f(x) \ne f(\rho^\sigma)$。

*证明。* 同 `PROOF.md` 中 E-loc，只需证 $T_{m+1}(x) \ne T_\rho$。记 $\delta_i = T_i(x) - T_\rho$（$i > m$），$\Delta = |c_{m+1} - \rho| > 0$，所有 $j > m$ 有 $|c_j - \rho| \le \Delta$。
由引理 12.0 推论，对所有 $j\ge 1$ 有 $T_j(x) > 4/3$；又因 $\rho > 1$，有 $T_\rho = (\rho + \sqrt{\rho^2+4})/2 > (1+\sqrt{5})/2 = \varphi > 8/5$（因 $125 > 121$）。于是
$$\frac{1}{T_{i+1}(x) T_\rho} < \frac{3}{4}\cdot\frac{5}{8} = \frac{15}{32} < \frac{1}{2}.$$
令 $M = \sup_{i > m}|\delta_i| < \infty$，由 $\delta_i = (c_i - \rho) - \delta_{i+1}/(T_{i+1}T_\rho)$ 得 $M \le \Delta + \frac{15}{32}M$，即 $M \le \frac{32}{17}\Delta$。
从而在 $i = m+1$ 处：
$$|\delta_{m+1}| \ge \Delta - \frac{15}{32}\cdot\frac{32}{17}\Delta = \frac{2}{17}\Delta > 0.$$
故 $T_{m+1}(x) \ne T_\rho$，由 Möbius 映射的单射性得 $f(x) \ne f(\rho^\sigma)$。∎

### 3. $(1,2)$ 版 E-fin（计算机辅助）

`rigorous12.py` 用 `mpmath.iv` 区间算术独立复核引理 12.1–12.3，并结合上述 $(1,2)$ 版 E-loc（处理 $3/2 = f(3/2^-)$、$7/5 = f(3/2^+)$ 等 10 个毕达哥拉斯型单侧有理极限），严格证明分母 $q \le 200$ 的所有有理数（包络内 366 个候选）均不在 $f(X_1)$ 中。
