# 一阶项消失后，从哪一侧逼近？

[English](Second.md) · [原始模型](Axis.zh-CN.md#model) · [一阶根](../two-run/critical-function/04-discrete.zh-CN.md) · [二阶变号定理](../two-run/critical-function/06-second.md) · [复算](#check)

令 $j$ 是不小于 $K$ 的首个奇数。若 $j>P$，最短的同向下降模式有唯一正的一阶临界根 $W$。超过它时参照公式一定失效。**在根本身也可能失效。** 例如 $P=2$ 时，第 57 列和第 59 列的长串给出的判断不同。两列分别在各自的临界根处检验。

<a name="scope"></a>
## 对整个成立集有什么推论

记 $E$ 为长串参照恰好等于真实下确界的权重集合。下确界遍历四个方向、所有 $p\ge P$、不小于 $K$ 的全部分数和所有正中心串长。下表的严格上界已经用 Lean 证明。

| $P$ | 截断 $K$ | 首个奇数列 $j$ | 结论 |
|---:|---|---|---|
| 1 | $10\le K\le31$ | $11,13,\ldots,31$ | $1\le\max E<W$ |
| 2 | $58,59$ | $59$ | $1\le\max E<W$ |
| 3 | $690,691$ | $691$ | $1\le\max E<W$ |

[`Patterns.Weighted.Second.strict_endpoint`](Patterns/SecondEndpoints.lean)给出在 $W$ 处对最短同向下降模式的全部拆分通用的串长门槛。从该长度起，指定列的中心计数都为正，且间隙严格低于参照。再用[成立集闭性](Patterns/AxisClosed.lean)、[长串上界](Patterns/AxisFailure.lean)和 $[0,1]$ 内成立，得到最大值的严格界。这里没有给出最大值的公式。

符号反过来时，[`Patterns.Weighted.Second.above_endpoint`](Patterns/SecondEndpoints.lean)证明该列所有充分长串都严格高于参照。例如 $P=2,\ 2\le K\le57$ 就是这种情况。要判定根是否属于 $E$，还须检查有限短串和其他列。这 486 组正号截断都满足[该列的长串切换规律](Turning.zh-CN.md)。完整的单列实例见[第 5 列](Fifth.zh-CN.md)。

<a name="formula"></a>
## 四种方向的二阶公式

固定任一合法模式、权重 $z\ge0$ 和分数 $k\ge1$。记 $g=\lim_nG_{n,k}$，$M=k+1-g$，$d$ 为[一阶修正](Patterns/EventualRate.lean)。[`Patterns.Weighted.Second.gap_error`](Patterns/SecondGap.lean)给出
$$
 G_{n,k}=g+M\left(\frac d n+\frac{S_2-d^2/2}{n^2}\right)+O(n^{-3}).
$$
[`Patterns.Weighted.Second.gap_expansion`](Patterns/SecondGap.lean)还证明余项乘以 $n^3$ 后收敛。这里固定分数和权重，不要求对变化的参数一致。

先把[带平移的二项式计数](Patterns/SecondRows.lean)展开到二阶。令 $s$ 为次数，$a$ 为平移量，$y,v$ 是平移后分数对应的铺砖代价均值和方差。[矩递推](Patterns/SecondMoments.lean)已计入边界。归一化计数取对数后的二阶系数为
$$
 B_k=\frac12\left[s(s-1)v-s\left(a+y+\frac{s-1}{2}\right)^2-\frac{s(s^2-1)}{12}\right],
 \qquad S_2=2B_k-B_{k-1}-B_{k+1}.
$$
[`Patterns.Weighted.Second.words`](Patterns/SecondWords.lean)用多项式恒等式求出该系数，从而避开对零计数取对数的问题。相邻计数乘积除以中心平方时出现修正项 $-d^2/2$。

临界奇数列上 $d=0$，且 $g=D_K(W/P^2)$。由[`Patterns.Weighted.Second.critical_limit`](Patterns/SecondCritical.lean)得到
$$
 \lim_{n\to\infty}n^2(G_{n,j}-g)=(j+1-g)S_2.
$$
因子 $j+1-g$ 严格为正。本页用分数 $j$ 标记 $S_2$，[研究稿](../two-run/critical-function/06-second.md)用 $m=j+1$ 标记同一个量。

<a name="signs"></a>
## 验证了哪些符号

| 范围 | 正号 | 负号 | Lean |
|---|---|---|---|
| 奇数 $3\le j\le31$，所有 $1\le P<j$ | $P>1$ 或 $j\le9$ | $P=1,\ j\ge11$ | [`Patterns.Weighted.Second.Bounds.small_sign`](Patterns/SecondSmall.lean) |
| $P=2$，奇数 $33\le j\le59$ | $j\le57$ | $j=59$ | [`Patterns.Weighted.Second.Bounds.two_sign`](Patterns/SecondExamples.lean) |
| $P=3$，单独验证两列 | $j=689$ | $j=691$ | [`Patterns.Weighted.Second.Bounds.three_sign`](Patterns/SecondExamples.lean) |

合计 243 个正号和 13 个负号。这 256 组有限检验不能推出每个 $P$ 都只变号一次。其余范围另见[解析证明](../two-run/critical-function/06-second.md)与[不消失证明](../two-run/critical-function/04-rigidity.md)。

每组先由[`Patterns.Weighted.Second.Bounds.locate`](Patterns/SecondCertificate.lean)证明 $W\in(A/D,(A+1)/D]$，其中 $D=10^{14}$。[整数递推](Patterns/SecondKernel.lean)把第 $k$ 列的质量、总代价和代价平方和同时乘以 $(6D)^k$。消去正分母后，$S_2$ 的分子是两个单调不减表达式之差。[`Patterns.Weighted.Second.Bounds.certify`](Patterns/SecondCertificate.lean)比较一项的下界与另一项的上界。整数比较由 Lean 通过 `decide +kernel` 核验。

<a name="check"></a>
## 复算

在本目录运行以下命令。[Python 复算](check_second.py)只用标准库，按双格数分组另算各阶矩。[Lean 测试](SecondTest.lean)还会验证颠倒符号或错移区间时证书会被拒绝。

~~~sh
python3 check_second.py
lake build Patterns.SecondEndpoints
lake env lean SecondTest.lean
~~~

安装、完整构建及公理审计见 [Lean 导读](README.md#reproduce-the-checks)。
