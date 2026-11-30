# Math-Eray/001：OEIS 开放猜想的部分形式化成果

两个都是 google-deepmind/formal-conjectures 里标为 `research open` 的猜想，**主定理都没有证明**。下表只收录在 Lean 中验证过的部分结果。

| 序列 | 猜想 | 已验证 | 开放部分 | 文档 |
|---|---|---|---|---|
| A063880 | σ(n) = 2·usigma(n) ⟹ n ≡ 108 (mod 216) | 第 1、3 步；原定理 ⇔ `ExponentPinning`；2-adic 恒等式 | `ExponentPinning`（v₂(n)=2 且 27∣n） | [docs/A063880.md](docs/A063880.md) |
| A245212 | a(n) = σ(n) ⟺ n 是 2 的幂 | 反方向、约化恒等式、素数幂情形 | 正方向（与 almost perfect numbers 问题纠缠） | [docs/A245212.md](docs/A245212.md) |

## 结构

```
MathProof/A063880.lean   # 无 sorry
MathProof/A245212.lean   # 仅 conjecture 有 1 个 sorry（开放方向）
Axioms.lean              # 所有主要引理的 #print axioms
docs/                    # 每个问题一份说明（英文）
```

## 构建

Lean 4.33.1，Mathlib `0df444a3`，与 formal-conjectures 一致。

```
lake build
lake env lean Axioms.lean
```

除 `OeisA245212.conjecture` 外，所有引理只依赖 `propext`、`Classical.choice`、`Quot.sound`。
