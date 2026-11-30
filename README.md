# A063880 部分形式化成果

`OeisA63880.mod_216_of_a`（formal-conjectures）是**开放问题**，这里没有证明它。

已在 Lean 4.33.1 + Mathlib 中验证（无 `sorry`，只依赖标准公理）：
- 第 1 步：σ 和 usigma 的积性分解，条件化为素数幂方程（`A_iff_prod`）
- 第 3 步：`n % 216 = 108 ↔ v₂(n) = 2 ∧ 27 ∣ n`（`mod_216_eq_108_iff`）
- 原定理 **等价于** `ExponentPinning`（`mod_216_iff_exponentPinning`），全部难度都在第 2 步
- 附带：序列中没有无平方因子数（`not_squarefree_of_A`）

详见 [PROOF.md](PROOF.md)。
