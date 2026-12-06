# Solved Math Problems · 数学问题与证明

## 主定理 · 二进制串模式计数的最优统一常数是 $8/9$

在长度为 $n\ge1$、以 1 结尾的二进制串中，记模式 10 和 011 合计恰好出现 $k$ 次的串数为 $b_{n,k}$，允许重叠。令 $d_n=\lfloor(2n-2)/3\rfloor$。对每个 $1\le k\le d_n$，

$$
b_{n,k}^{\,2}-b_{n,k-1}b_{n,k+1}
>\frac{8}{9(k+1)}\,b_{n,k}^{\,2}.
$$

**最优性。** 把右侧的 $8/9$ 写作实数 $C$，不等式对所有上述 $n,k$ 成立，当且仅当 $C\le8/9$。决定常数的是 $k=1$ 这一列，其中相对差的两倍随 $n\to\infty$ 趋于 $8/9$。正支撑恰为 $0\le k\le d_n$，普通对数凹不等式在 $k\ge1$ 中恰在 $k>d_n$ 时取等号。[中文主定理与证明](problems/binary-pattern-log-concavity/main-theorem.md) · [Lean 最优常数定理](problems/binary-pattern-log-concavity/Lean/Patterns/Optimal.lean) · [English proof](problems/binary-pattern-log-concavity/proof.en.md)

**原猜想的推论。** 由 Elizalde、Rivera Jr. 和 Zhuang 的保统计量双射，同时避免 123 和 132 的排列按大下降数计数时也满足上述下界。取其弱不等式，就得到猜想 4.6 对这一等价类要求的普通对数凹性。[原论文，引理 3.6、定理 3.8 和猜想 4.6](https://doi.org/10.1007/s00026-026-00805-1)

## 题目目录

| 题目 | 材料 |
| --- | --- |
| [二进制串中 10 与 011 的总出现次数](problems/binary-pattern-log-concavity/) | [中文证明](problems/binary-pattern-log-concavity/求解记录.md) · [整数复核](problems/binary-pattern-log-concavity/verify.py) |

每个题目在 `problems/` 下独立收录。引用时可注明题目、版本标签或提交号。[引用元数据](CITATION.cff)
