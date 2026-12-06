# 二进制串中 10 与 011 的总出现次数严格对数凹

设 $b_{n,k}$ 是长度为 $n$、以 1 结尾、恰有 $k$ 次模式 `10` 或 `011` 的二进制串数。按起始位置计数，允许重叠。例如，`1011` 的前两位和末三位各贡献一次。

**定理。** 对每个 $n\ge1$，计数的正支撑恰为 $0\le k\le d_n$，其中 $d_n=\lfloor(2n-2)/3\rfloor$。对每个 $1\le k<d_n$，有

$$
b_{n,k}^2>b_{n,k-1}b_{n,k+1}.
$$

Lean 中的定理从二进制串逐位计数的定义出发。由 Elizalde、Rivera Jr. 与 Zhuang 的引理 3.6，这个结论也给出其猜想 4.6 在同时避免 123 和 132 的排列上的情形。排列与二进制串之间的双射引用原论文。[期刊论文](https://doi.org/10.1007/s00026-026-00805-1) · [开放预印本](https://arxiv.org/abs/2408.15111)

| 材料 | 内容 |
| --- | --- |
| [中文证明与求解记录](求解记录.md) · [English proof](proof.en.md) | 游程计数、二阶子式、带权 Cassini 不等式和两个方向估计的合并 |
| [计数定义](Lean/Patterns/WordModel.lean) · [Lean 主定理](Lean/Patterns.lean) | 支撑范围、内部的严格对数凹性、补零后的对数凹性 |
| [公理审计](Lean/Audit.lean) | 列出计数公式和三条主定理实际依赖的公理 |
| [整数验证程序](verify.py) | 用字符串枚举、显式公式和递推交叉复核 |

## 复算

在本题目录运行以下命令。Python 程序仅使用标准库。Lean 项目通过 `lean-toolchain` 和 `lake-manifest.json` 固定 Lean 4.28.0 和 mathlib 的提交版本。

```sh
python verify.py
cd Lean
lake exe cache get Mathlib.Data.Nat.Choose.Sum Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.LinearCombination Mathlib.Data.Rat.Cast.Order Mathlib.Algebra.Polynomial.Eval.Degree Mathlib.Data.Finset.Max
lake build
lake env lean Audit.lean
```

Python 默认枚举到 $n=15$，把显式公式与递推核对到 $n=80$，并检查 $n\le1000$ 的全部 331,669 个内部不等式。Lean 证明覆盖所有 $n\ge1$。四条被审计的定理均只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

本题的证明推导、代码和形式化工作在 OpenAI Codex 辅助下完成。
