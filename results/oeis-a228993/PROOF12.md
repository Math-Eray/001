# OEIS A229350 / A228993（$(1,2)$ 区间）：$L(x)=3/2$ 的证明

**状态（Round 15，路线 R3）**：对 $(1,2)\setminus\mathbb Q$ 中**所有轨道保持无理的点**，已给出纯手算、无条件（不依赖任何 D 型丢番图条件）的完整证明：$f^n(x)\to 3/2^-$，在 $\le 2$ 步内进入吸引盆 $(4/3,3/2)$，之后以显式常数 $\le 55/348 < 1/6$ 几何收敛，渐近收缩比精确为 $1/20$。

有理点落入轨道的情形（$(1,2)$ 版条件 E）与 $(3,4)$ 中的情形同理，已独立隔离，并由 `rigorous12.py` 配合 $(1,2)$ 版 E-loc 给出有限分母排除结果。

```
STATUS Lemma12.0: PROVED
STATUS Lemma12.1: PROVED (right side (3/2,2) enters (4/3,3/2) in 1 step)
STATUS Lemma12.2: PROVED (far left (1,4/3) enters (3/2,5/3) in 1 step, (4/3,3/2) in 2 steps)
STATUS Lemma12.3: PROVED (whole basin (4/3,3/2) self-maps with contraction <= 55/348)
STATUS Prop12.4: PROVED (exact asymptotic contraction ratio 1/20 as x -> 3/2^-)
STATUS Theorem12: PROVED (for all x in (1,2)\Q whose orbit stays irrational: f^n(x) -> 3/2^-)
STATUS Cor12_CoCountable: PROVED (f is injective on (4/3,3/2)\Q and (3/2,2)\Q => Theorem 12 holds unconditionally for all but countably many x in (4/3,2), full Lebesgue measure 1)
STATUS Lemma12_Eloc: PROVED (f(x) != f(rho^sigma) for x in I(b,N)\Q approaching rho in (1,2)\cap Q)
STATUS Lemma12_Efin: PROVED (computer-assisted, rigorous12.py — no rational with q<=200 in f(X_1), 366 candidates)
STATUS Lemma12_E: OPEN (rational-hit orbits; low-depth rationals [1;2,N] jump back to ~19/13)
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

## 推论 12.5（单射性与 $(4/3, 2)$ 上余可数无条件收敛）　**PROVED**

1. $f$ 在 $(4/3, 3/2)\setminus\mathbb Q$ 与 $(3/2, 2)\setminus\mathbb Q$ 上分别严格单射。
2. **无条件余可数定理（不依赖条件 E）**：存在至多可数集 $S \subset (4/3, 2)$，使得对所有 $x \in (4/3, 2)\setminus S$，整条轨道保持无理且 $f^n(x) \to 3/2^-$（渐近比 $1/20$）。特别地，结论在 $(4/3, 2)$ 上以 Lebesgue 测度 1 无条件成立。

*证明。* 设 $x, y \in (4/3, 3/2)\setminus\mathbb Q$ 且 $x \ne y$。两者共享 $a_0=1, a_1=2$，取最小下标 $k\ge 2$ 使 $N:=a_k(x) < M:=a_k(y)$，记前缀 $p=(a_0,\dots,a_{k-1})$、$u_r := [p; r]$。
因 $u_r - u_{r+1} = (-1)^{k-1}/\big((rq_{k-1}+q_{k-2})((r+1)q_{k-1}+q_{k-2})\big)$，数列 $(u_r)$ 严格单调且步长 $|u_r - u_{r+1}|$ 严格递减。
对所有 $j\ge k$，$c_j(x)\in\operatorname{hull}(u_N, u_{N+1})$，$c_j(y)\in\operatorname{hull}(u_M, u_{M+1})$，故
$$|\Delta c_j| \le |u_N - u_{M+1}| = |u_N - u_M| + |u_M - u_{M+1}| < |u_N - u_M| + |u_N - u_{N+1}| \le 2|\Delta c_k|.$$
由引理 12.3 第一步，对所有 $j\ge 2$ 有 $T_j \ge 20/11$，故 $\frac{1}{T_{j+1}(x)T_{j+1}(y)} \le \lambda := \frac{121}{400} < \frac{1}{3}$。
令 $D := \sup_{j\ge k+1}|\Delta T_j| < \infty$，由 $\Delta T_j = \Delta c_j - \frac{\Delta T_{j+1}}{T_{j+1}(x)T_{j+1}(y)}$ 得 $D \le 2|\Delta c_k| + \lambda D \implies D \le \frac{800}{279}|\Delta c_k|$。
从而
$$|\Delta T_k| \ge |\Delta c_k| - \lambda D \ge \frac{37}{279}|\Delta c_k| > 0.$$
由 $\Phi_k$ 的单射性得 $f(x) \ne f(y)$。在 $(3/2, 2)\setminus\mathbb Q$ 上同理：$T_j \ge 15/8$（$j\ge 2$），$\lambda = 64/225 < 1/3$，得 $|\Delta T_k| \ge \frac{33}{161}|\Delta c_k| > 0$，亦严格单射。

第 2 条：记 $U = (4/3, 3/2)\setminus\mathbb Q$。由引理 12.3，$f(U) \subset (4/3, 3/2)$；因 $f|_U$ 单射，$(f|_U)^{-1}(\mathbb Q)$ 至多可数，归纳知对所有 $n\ge 1$，在 $U$ 内前 $n$ 步落入 $\mathbb Q$ 的点集 $S_n$ 至多可数，故 $S_U = \bigcup_{n\ge 1} S_n$ 至多可数。对 $(3/2, 2)\setminus\mathbb Q$，由引理 12.1 它被 $f$ 单射映入 $(4/3, 3/2)$，故映入 $\mathbb Q \cup S_U$ 的原像亦至多可数。合之即得至多可数例外集 $S$。∎

---

## 有理点隔离：$(1,2)$ 版条件 E

### 1. 为何无法用 (A$'$) 直接覆盖 $(4/3, 3/2)$ 中的有理点

对有限连分数 $y = [1; 2, N] \in (4/3, 3/2)\cap\mathbb Q$（深度 2），虽然当 $N\to\infty$ 时 $y \to (3/2)^-$，但截断导致尾项没有 $1/T_3$：
$$f([1;2,N]) = 1 + \frac{1}{\frac{3}{2} + \frac{2N+1}{3N+1}} \xrightarrow{N\to\infty} 1 + \frac{1}{\frac{3}{2} + \frac{2}{3}} = \frac{19}{13} \approx 1.461538.$$
因此任意靠近 $3/2^-$ 的低深度有理点都会向回跳到 $19/13$ 附近，**不满足收缩**；甚至 $y = 10/7 = [1;2,3] \in (4/3,3/2)$ 经过 3 步后 $f^3(10/7) \approx 1.50836 > 3/2$，会跳出左侧吸引盆。

故要去掉定理 12 中“轨道保持无理”的前提，必须建立 $(1,2)$ 版条件 E：$f(X_1)\cap\mathbb Q = \varnothing$（或证明落入有理数后的轨道连分数深度必然发散），这与 $(3,4)$ 中的条件 E 属于同一独立开放问题。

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
