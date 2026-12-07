# 二进制串中 10 与 011 总出现次数的对数凹差

设 $b_{n,k}$ 是长度为 $n$、以 1 结尾、恰有 $k$ 次模式 `10` 或 `011` 的二进制串数。按起始位置计数，允许重叠。例如，`1011` 的前两位和末三位各贡献一次。

## Ronova 定理 · 最优统一常数

令 $d_n=\lfloor(2n-2)/3\rfloor$。对每个 $n\ge1$，计数的正支撑恰为 $0\le k\le d_n$。对所有 $1\le k\le d_n$，相对对数凹差满足

$$
\frac{b_{n,k}^2-b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}>\frac{8}{9(k+1)}.
$$

**Ronova 定理的充要条件。** 对实数 $C$，相对差严格大于 $C/(k+1)$ 对所有上述 $n,k$ 成立，当且仅当 $C\le8/9$。给定任何实数 $C>8/9$，只要固定 $k=1$，就能找到使下界失效的 $n$。普通对数凹差恰在 $1\le k\le d_n$ 时为正，恰在 $k>d_n$ 时为零。若 $k=d_n\ge1$，相对差恰为 1。[Ronova 定理及其证明](main-theorem.md)

**去掉 $k=1$ 后的最优统一常数为 $61/64$。** 对所有 $2\le k\le d_n$，归一化差 $(k+1)\Delta_{n,k}/b_{n,k}^2$ 严格超过 $61/64$，其中 $\Delta_{n,k}=b_{n,k}^2-b_{n,k-1}b_{n,k+1}$。固定 $k=3$、让 $n$ 增大可任意逼近该值。[有限长度的下界与最优性](main-theorem.md#tail-bound)

**证明的贡献。** 上述锐界涵盖每个有限长度和每个合法正下标。对所有正偶数 $k$，右侧还可提高到 $1/(k+1)$。证明将二维计数数组的对角线比拆成两个因子，用牛顿不等式和带权 Cassini 估计同时控制它们。Lean 从逐位计数的定义验证了全范围 $8/9$ 下界、偶指标加强界以及任何更大统一常数的失效。[证明与奇偶估计](main-theorem.md) · [Lean 定理](Lean/Patterns/Optimal.lean)

该统一常数的上限可由 Elizalde、Rivera Jr. 与 Zhuang 在 2024 年的生成函数推出。Zeng 在 2026 年 9 月给出按事件位置条件化的不等式。FlareZ123/sniper 在 12 月 1 日给出各长度的普通严格对数凹性。主定理页逐项对照了这些结论和本文的定量加强。[原生成函数](https://arxiv.org/html/2408.15111v1#S3.SS3) · [Zeng 的条件不等式](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex) · [先行严格对数凹证明](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

## 推论 · 排列大下降数的定量下界

由 Elizalde、Rivera Jr. 与 Zhuang 的引理 3.6，上述下界同样适用于同时避免 123 和 132 的排列按大下降数的计数。由此得到其猜想 4.6 对这一等价类要求的普通对数凹性。排列与二进制串之间的双射引用原论文，Lean 证明从二进制串逐位计数的定义出发。[期刊论文](https://doi.org/10.1007/s00026-026-00805-1) · [开放预印本](https://arxiv.org/abs/2408.15111)

## 证明与复核材料

| 材料 | 内容 |
| --- | --- |
| [中文证明与求解记录](求解记录.md) · [English proof](proof.en.md) | 游程计数、二阶子式、带权 Cassini 不等式和两个方向估计的合并 |
| [计数定义](Lean/Patterns/WordModel.lean) · [下界](Lean/Patterns/OptimalBound.lean) · [最优性上界](Lean/Patterns/SharpWitness.lean) · [第三列与 $61/64$ 的最优性](Lean/Patterns/ThirdColumn.lean) · [统一常数的 Lean 证明](Lean/Patterns/Optimal.lean) | 从逐位计数证明 $8/9$ 与 $61/64$ 的下界，并刻画两个范围内所有可行的实常数 |
| [分布的其他性质](Lean/Patterns.lean) · [公理审计](Lean/Audit.lean) | 正支撑、严格与取等的完整范围，以及十六个公开声明的公理依赖（含原定理名） |
| [整数验证程序](verify.py) | 用字符串枚举、显式公式和递推交叉复核 |

## 复算

在本题目录运行以下命令。Python 程序仅使用标准库。Lean 项目通过 `lean-toolchain` 和 `lake-manifest.json` 固定 Lean 4.28.0 和 mathlib 的提交版本。

```sh
python verify.py
cd Lean
lake exe cache get Mathlib.Data.Nat.Choose.Sum Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.LinearCombination Mathlib.Data.Rat.Cast.Order Mathlib.Data.Real.Archimedean Mathlib.Algebra.Polynomial.Eval.Degree Mathlib.Data.Finset.Max
lake build
lake env lean Audit.lean
```

Python 默认枚举到 $n=15$，把显式公式与递推核对到 $n=80$，并在 $1\le k\le n\le1000$ 上检查 332,667 个正支撑下标上的锐界与 167,833 个等号，并对其中 166,167 个正偶数下标核对更强的界。去掉 $k=1$ 后，另核对 331,669 个 $61/64$ 严格不等式。Lean 定理覆盖所有 $n\ge1$。

本题的证明推导、代码和形式化工作在 OpenAI Codex 辅助下完成。
