<a name="数学问题与证明"></a>

# 组合数学证明与 Lean 形式化

[English](README.md) · **简体中文**

- **六位三元单编辑纠错码最多有 35 个码字。** 插入、删除、替换各计一步。可以取到 35 个两两编辑距离至少为 3 的六位串，而任取 36 个六位串，必有一对距离小于 3。[证明与 CPU 复算](problems/ternary-edit-code/README.zh-CN.md) · [Lean 定理](problems/ternary-edit-code/Lean/Exact.lean)
- **上升序列计数。** 对同时避免 0120 和 0121 的上升序列，递推式可以精确计算任意长度 $n$ 的序列数 $A_n$，其增长满足 $\log A_n=n\log n-2n\log\log n+O(n)$。[精确递推](problems/shrink-theorem/求解记录.md) · [增长界证明](problems/shrink-theorem/main-theorem.md)
- **二进制串计数的对数凹性。** 把以 1 结尾的二进制串按模式 10 和 011 出现的总次数分组，所得计数的对数凹不等式中，最优统一常数为 **8/9**。[不等式及最优性证明](problems/binary-pattern-log-concavity/main-theorem.md)
- **九条路径森林的燃烧数。** 若每条路径至少有 **78 个顶点**，总顶点数为 $N$ 的九条路径森林的燃烧数恰为 $\lceil\sqrt{N}\rceil$。78 是保证这一结论的最小阈值。[阈值证明](problems/unshrink-theorem/求解记录.md)

随便让AI做的，AI说通过Lean验证后就交了，如果有错误还请多多指正，定理的命名纯粹瞎命名的，不要骂我ヽ(*≧ω≦)ﾉ。

## 六位三元单编辑纠错码

**定理。** 从字母表 $\{0,1,2\}$ 上的六位串中选取码字，要求任意两个码字的 Levenshtein 距离至少为 3。满足条件的最大码字数为 **$E_3(6,3)=35$**。仓库给出了两组达到上界的构造，每组 35 个码字的全部 595 对距离均已逐对核验。[第一组码字](problems/ternary-edit-code/local_seed35.txt) · [第二组码字](problems/ternary-edit-code/prefix35.txt)

为证明上界，只需排除 36 词码，因为任何更大的码都含有 36 词子码。证明先推出，在这样的子码中，三个符号作为首符号必须各出现 12 次，作为末符号也必须各出现 12 次。按首、末符号统计码字得到一个 $3\times3$ 矩阵。穷举证明，每一种候选矩阵都无法由 36 个两两相容的码字实现。Lean 定理 `EditCode.maximum_thirty_five` 同时给出了 35 词构造和对任意合法码的上界。[中文证明思路与枚举计数](problems/ternary-edit-code/README.zh-CN.md#证明思路) · [Lean 定理](problems/ternary-edit-code/Lean/Exact.lean)

**用 CPU 独立复算。** 在仓库根目录运行以下命令，需要 Python 3.9 或以上版本以及支持 C++17 的 `g++`。成功时最后一行是 `All cases passed. E_3(6,3) = 35.`

```sh
python problems/ternary-edit-code/verify_full.py --workers 4
```

完整的 Lean 4.28.0 证明也可在 CPU 上重建，矩阵分片由 Lean 读取公开证书并逐一核验。[Lean 完整复算步骤](problems/ternary-edit-code/README.zh-CN.md#从源码重建-lean-证明) · [v0.5.0 证书下载](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.5.0)

## 同时避免 0120 和 0121 的上升序列（shrink 定理）

**定理。** 令 $A_n$ 为同时避免子序列模式 $0120$ 和 $0121$ 的长度 $n$ 上升序列数，令 $H_n=n\log n-2n\log\log n$。对所有 $n>1$ 且 $\log n\ge72$，有

$$
H_n-35n\le\log A_n\le H_n+33n.
$$

纪录分块给出任意长度的精确计数。普通生成函数的收敛半径为零且非 D 有限，指数生成函数是无限阶整函数。[中文主定理与证明](problems/shrink-theorem/main-theorem.md) · [English proof](problems/shrink-theorem/proof.en.md) · [Lean 增长界](problems/shrink-theorem/Lean/Ascent/Asymptotic.lean)

## 二进制串模式计数的最优统一常数是 8/9（Ronova 定理）

在长度为 $n\ge1$、以 1 结尾的二进制串中，记模式 10 和 011 合计恰好出现 $k$ 次的串数为 $b_{n,k}$，允许重叠。令 $d_n=\lfloor(2n-2)/3\rfloor$。

**定理。** 对给定实数 $C$，下式对所有 $n\ge1$ 和 $1\le k\le d_n$ 成立，当且仅当 $C\le8/9$。

```math
b_{n,k}^{\,2}-b_{n,k-1}b_{n,k+1}>\frac{C}{k+1}\,b_{n,k}^{\,2}.
```

最佳统一常数为 $8/9$。决定常数的是 $k=1$ 这一列，其中相对差的两倍随 $n\to\infty$ 趋于 $8/9$。正支撑恰为 $0\le k\le d_n$，普通对数凹不等式在 $k\ge1$ 中恰在 $k>d_n$ 时取等号。[中文主定理与证明](problems/binary-pattern-log-concavity/main-theorem.md) · [最优统一常数的 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/Optimal.lean) · [English proof](problems/binary-pattern-log-concavity/proof.en.md)

**原猜想的推论。** 由 Elizalde、Rivera Jr. 和 Zhuang 的保统计量双射，同时避免 123 和 132 的排列按大下降数计数时也满足上述下界。取其弱不等式，就得到猜想 4.6 对这一等价类要求的普通对数凹性。[原论文，引理 3.6、定理 3.8 和猜想 4.6](https://doi.org/10.1007/s00026-026-00805-1)

## 九条路径的精确燃烧阈值为 78（Unshrink 定理）

九条路径各有至少 78 个顶点，总顶点数为 $N$ 时，按每轮选择一个尚未燃烧顶点的规则，恰好需要 $\lceil\sqrt N\rceil$ 轮烧完全图。78 是最小的统一下界。整数分组表述中，只要九个目标均至少为 78、总和为 $m^2$，前 $m$ 个正奇数就能恰好分给这九组。[中文证明](problems/unshrink-theorem/求解记录.md) · [English proof](problems/unshrink-theorem/proof.en.md) · [Lean 定理与复算](problems/unshrink-theorem/Lean形式化.md)

## 题目目录

| 题目 | 材料 |
| --- | --- |
| [六位三元单编辑纠错码的最大大小](problems/ternary-edit-code/README.zh-CN.md) | [两个 35 词构造与独立穷举](problems/ternary-edit-code/verify_full.py) · [Lean 全量复算](problems/ternary-edit-code/Lean/reproduce.py) |
| [同时避免 0120 和 0121 的上升序列（shrink 定理）](problems/shrink-theorem/) | [精确计数](problems/shrink-theorem/求解记录.md) · [增长界](problems/shrink-theorem/增长与非D有限性.md) · [整数复核](problems/shrink-theorem/verify.py) |
| [二进制串模式计数的最优统一常数是 8/9（Ronova 定理）](problems/binary-pattern-log-concavity/) | [中文证明](problems/binary-pattern-log-concavity/求解记录.md) · [整数复核](problems/binary-pattern-log-concavity/verify.py) |
| [九条路径的精确燃烧阈值为 78（Unshrink 定理）](problems/unshrink-theorem/) | [完整证明与十层证书](problems/unshrink-theorem/求解记录.md) · [独立检查器](problems/unshrink-theorem/verify_cover.cpp) · [分组构造](problems/unshrink-theorem/partition.py) |

每个题目在 `problems/` 下独立收录。引用时可注明题目、版本标签或提交号。[引用元数据](CITATION.cff)
