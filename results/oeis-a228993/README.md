# OEIS A228993 — 连分数收敛子变换的普适性 / Universality of the convergent-CF map

**猜想**：设 $f(x)$ 是以 $x$ 的收敛子 $p_i/q_i$ 为项的广义连分数，$L(x)=\lim f^n(x)$。
则对 $(3,4)$ 内任意无理数 $x$，都有 $L(x)=L(\pi)=3.2765033850144244631\ldots$

> 图例：✅ 已证明 · 🔢 证明中含有限精确计算 · 🟨 条件性 · ⬜ 开放

**状态：开放。**

| 结论 | 状态 |
|---|---|
| 引理 A（柱集压缩）：若 $x,y$ 共享前 $k+1$ 个偏商，则 $\|f(x)-f(y)\|\le\frac98 9^{-(k+1)}\|I_k\|$ | ✅ |
| 引理 B：有理点处单侧极限的闭式 | ✅ |
| 引理 C：$f^2(X)\subset I(3,3,1)$（手算证明，区间算术复核） | ✅ |
| 定理 A1：对前几次迭代保持无理的轨道，$f^8(x)$ 落在 245 层柱集，直径 $\le3.4\times10^{-267}$ | 🔢 |
| 条件 E 的有限部分：$f(X)$ 中没有分母 $\le 300$ 的有理数 | 🔢 |
| 定理 T\*：猜想 ⇐ 条件 D + 条件 E | 🟨 |
| 定理 R / R′：D 可换成更弱的 D″；对始终保持无理的轨道不需要 E | 🟨 |
| 条件 D″：极限 $L$ 自身偏商的增长（数值上对 $k<156$ 成立，余量很大） | ⬜ |
| 条件 E：$f(X)$ 中没有有理数 | ⬜ |
| 完整猜想 | ⬜ |

同一机制在 $(1,2)$ 中确实失效，结果是 $L(\varphi)=3/2$，详见 [PROOF.md](PROOF.md) §5。

| 文件 | 内容 |
|---|---|
| [PROOF.md](PROOF.md) | 证明，每个结论带 STATUS 行 |
| [NOTES.md](NOTES.md) | 数值表、两个错误思路的反例、与 $(1,2)$ 的对照 |
| [verify.py](verify.py) | 数值检验：`pip install mpmath && python3 verify.py`，约 35 秒 |
| [verify_rigorous.py](verify_rigorous.py) | 引理 C 的严格区间算术复核 |
| [chain_rigorous.py](chain_rigorous.py) | 定理 A1 的严格计算（约 3 秒） |
| [paper/](paper/) | 论文：英文 `A228993-en.pdf`、中文 `A228993-zh.pdf` |
| [app_spec.txt](app_spec.txt)、[run.sh](run.sh)、[ROADMAP2.md](ROADMAP2.md)、[ROADMAP.md](ROADMAP.md) | 自动 harness 的工作文件。第二阶段按 ROADMAP2 选择任务（`ROUTE=R3 ./run.sh 3`）；ROADMAP 是已结项的第一阶段 |
