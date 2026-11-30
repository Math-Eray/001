# OEIS A228993 — 连分数收敛子变换的普适性 / Universality of the convergent-CF map

**猜想**：设 $f(x)$ 是以 $x$ 的收敛子 $p_i/q_i$ 为项的广义连分数，$L(x)=\lim f^n(x)$。
则对 $(3,4)$ 内任意无理数 $x$，都有 $L(x)=L(\pi)=3.2765033850144244631\ldots$

**状态：开放（未证完）。** 已严格证明：
- **引理 A**（柱集压缩）：若 $x,y$ 共享前 $k+1$ 个偏商，则 $|f(x)-f(y)|\le\frac98 9^{-(k+1)}|I_k|$；
- **引理 B**：有理点处单侧极限的闭式；
- **引理 C**：$f^2(X)\subset I(3,3,1)$（手算证明，并由区间算术复核）；
- **定理 A1**（计算机辅助）：对前几次迭代都保持无理的轨道，$f^8(x)$ 落在 245 层深的柱集里，直径 $\le3.4\times10^{-267}$；
- **定理 R′**：在显式条件 $\mathrm D_0+\mathrm D_R$ 下，所有一直保持无理的轨道收敛到同一点（不需要引理 E）；
- **条件性定理 T\***：猜想 ⇐ 引理 D（链条件）+ E（无理性保持）。

**真正的障碍**是引理 D：它是关于极限 $L$ 自身偏商增长的无穷多个条件，数值上对 $k<156$ 成立，而且余量巨大。
同一个机制在 $(1,2)$ 里真的失效了，结果是 $L(\varphi)=3/2$。详见 [PROOF.md](PROOF.md) §5。

| 文件 | 内容 |
|---|---|
| [PROOF.md](PROOF.md) | 证明骨架，带 STATUS 行 |
| [NOTES.md](NOTES.md) | 数值表、两个假路子的反例、$(1,2)$ 对照 |
| [verify.py](verify.py) | 数值 ground truth：`pip install mpmath && python3 verify.py`，约 35 秒，全部通过 |
| [verify_rigorous.py](verify_rigorous.py) | 引理 C 的严格区间算术复核（`mpmath.iv`，不到 1 秒） |
| [ROADMAP.md](ROADMAP.md) | 路线图：文献调研、9 条路线的成功/放弃判据与转向关系、路线状态表 |
| [chain_rigorous.py](chain_rigorous.py) | 定理 A1：严格的链，8 步后 $d_8=245$（约 3 秒） |
| [paper/](paper/) | 论文：英文 `A228993-en.pdf`、中文 `A228993-zh.pdf`（LaTeX 源文件 `main.tex`、`main-zh.tex`） |
| [app_spec.txt](app_spec.txt) | 给自动 harness 的任务书（三条禁令 + 验收标准） |
| [run.sh](run.sh) | `./run.sh 3`：循环调用 Claude Code CLI；每轮结束跑 verify，失败就停 |

`run.sh` 会读取 `.env`（依次查找 `$HARNESS_ENV`、`./.env`、`~/workspace/claude-harness/.env`）；`.env` 已被 git 忽略。
`run.sh` 还没有实际跑过，第一次用请先跑 `./run.sh 1`。可以用 `ROUTE=A1 ./run.sh 3` 指定路线。
