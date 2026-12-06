# shrink 定理 · 同时避免 0120 和 0121 的上升序列

记 $A_n$ 为长度 $n$、同时避免模式 0120 和 0121 的上升序列数，约定 $A_0=1$。模式按子序列计，所选四个位置可以不相邻。Liu、Kitaev 与 Zhang 在 2026 年的论文中给出了这一类的前 11 项，并将其枚举列为开放问题。[原论文](https://doi.org/10.46298/dmtcs.17977) · [表 1](https://strathprints.strath.ac.uk/97803/1/Liu-etal-DMTCS-2026-Simultaneous-avoidance-of-length-4-patterns-in-ascent-sequences.pdf#page=4)

## shrink 定理

令 $H_n=n\log n-2n\log\log n$，其中 $\log$ 为自然对数。对一切满足 $n>1$ 且 $\log n\ge72$ 的整数 $n$，有

$$
H_n-35n\ \le\ \log A_n\ \le\ H_n+33n.
$$

因此 $\log A_n=n\log n-2n\log\log n+O(n)$。上界来自递增游程的编码，下界来自逐块选择新字的构造。[主定理与证明摘要](main-theorem.md) · [English proof](proof.en.md)

## 精确计数与生成函数

每逢出现一个新的最大值，只需记录两个整数，即尚未用过的较小可选值数，以及下一项上界超过当前最大值的幅度。这给出计算每个 $A_n$ 的精确递推。从空序列起，前七项为 $1,1,2,5,13,34,90$。把递推按长度取生成函数，还得到一个逐系数有限的有理函数之和。[分块递推与矩阵公式](求解记录.md)

普通生成函数 $\sum_{n\ge0}A_nz^n$ 的收敛半径为零，指数生成函数 $\sum_{n\ge0}A_nz^n/n!$ 是无限阶整函数。数列 $(A_n)$ 不满足任何非平凡的实多项式系数线性递推，普通生成函数非 D 有限。[增长与非 D 有限性证明](增长与非D有限性.md)

## 证明与复核材料

| 材料 | 内容 |
| --- | --- |
| [中文计数证明](求解记录.md) · [中文增长证明](增长与非D有限性.md) · [English proof](proof.en.md) | 纪录分块、精确计数、增长与生成函数 |
| [Lean 形式化说明](Lean形式化.md) · [Lean 入口](Lean/Ascent.lean) · [公理审计](Lean/Audit.lean) | 从上升序列与禁形的定义推导结论 |
| [整数验证程序](verify.py) | 按块计数，并与直接枚举和可用字集合算法交叉核对 |

## 复算

在本题目录运行以下命令。Python 程序使用标准库。Lean 项目固定使用 Lean 4.28.0 和 mathlib v4.28.0。

~~~sh
python verify.py -n 50 --brute 13 --active 40
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

本题的证明推导、代码和形式化工作在 OpenAI Codex 辅助下完成。
