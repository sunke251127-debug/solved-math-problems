# 为什么串长 461 首次下穿，913 才最优？

[English](Fifth.md) · [计数模型](Axis.zh-CN.md#model) · [七次方程](Axis.zh-CN.md#fifth) · [原始证明](../two-run/critical-function/05-switches.md) · [复算](#check)

只看基本模式 `10` 配 `1000`、`1100` 或 `1110`，得分恰为 5。固定权重 $z$，在所有中心计数为正的串长中，找出 $G_{n,5}$ 取最小值的长度。三种拆分的答案相同。

**两个不同的比较。** 在 $z=35$ 时，串长 $461$ 是[第一次低于长串极限](Patterns/FifthLengths.lean)的位置。相邻两项的比较表明，此后数值仍在下降，直到串长 $913$。这时[列最小值](Patterns/FifthComparison.lean)约为 $-2.879836872$。两个位置都经过 Lean 验证。

| 权重 $z$ | 唯一最优串长 | 核验 |
|---:|---:|---|
| $35$ | 913 | [`Patterns.Weighted.Fifth.Steps.at_35`](Patterns/FifthExamples.lean) |
| $34.5$ | 5,537 | [`Patterns.Weighted.Fifth.Steps.length_5537`](Patterns/FifthLengths.lean) |
| $34.41$ | 83,735 | [`Patterns.Weighted.Fifth.Steps.length_83735`](Patterns/FifthLengths.lean) |
| $34.404$ | 1,529,099 | [`Patterns.Weighted.Fifth.Steps.length_1529099`](Patterns/FifthLengths.lean) |
| $34.403653$ | 1,039,011,070 | [`Patterns.Weighted.Fifth.Steps.length_1039011070`](Patterns/FifthLengths.lean) |

[取值范围定理](Patterns/FifthWindow.lean)给出更强的结论。在 $0\le z\le35$ 内，所有 $n\ge913$ 都有开区间独自最优，所有更短的串长连并列都不会出现。表中每个候选只要与左右邻项各比一次，就能确定全局最小性。下文说明原因。

<a name="rule"></a>

## 任意权重下的取整规则

记 $t=34.40365248857920037\ldots$ 为七次式的正根，$g(z)$ 为第 5 列的长串极限。

* $0\le z\le t$ 时，每个有限正中心严格高于 $g(z)$，没有最优串长。[端点证明](Axis.zh-CN.md#fifth)包含正根本身。
* $z>t$ 时，最小值严格低于 $g(z)$。取下节方程的唯一正实根 $X(z)$。最小的最优串长为 $12+\lceil X(z)\rceil$。恰在 $X(z)$ 为整数时，下一个长度也取到最小值。

[`Patterns.Weighted.Fifth.Steps.rounding`](Patterns/FifthReal.lean) 对每个合法拆分给出全部最优串长。$X$ 连续严格递减，从正无穷趋于 $(7+\sqrt{241})/2\in(11,12)$。因此每个 $n\ge24$ 都能在某段开区间上独自最优。$z\ge686$ 时只剩串长 24。

以 $z_n$ 表示 $n$ 和 $n+1$ 并列的唯一权重。它们严格递减到 $t$。Lean 中 `switch i` 表示 $z_{i+24}$。按并列时较短的串长划分，每个 $z>t$ 恰好落在一行。

| 最小的最优串长 | 权重区间 | 刚好在左端点 |
|---|---|---|
| $24$ | $[z_{24},\infty)$ | 24 和 25 并列 |
| $n\ge25$ | $[z_n,z_{n-1})$ | $n$ 和 $n+1$ 并列 |

[完整分区](Patterns/FifthMinimum.lean) · [所有并列及唯一性](Patterns/FifthWinners.lean) · [实根的连续性和极限](Patterns/FifthLimits.lean) · [首个切换点和 35 附近的有理区间](Patterns/FifthExamples.lean)

<a name="sign"></a>

## 相邻比较为什么够用

从串长 $12$ 起，置 $x=n-12$ 和 $u=1/z$。记左、中、右三列计数乘以各自阶乘 $5!,6!,7!$ 后为 $A_x,B_x,C_x$。Lean 从原始计数推出

$$
 A_{x+1}C_{x+1}B_x^2-A_xC_xB_{x+1}^2=4z^9 R(x,u).
$$

当 $z>0$ 时，$R$ 与 $G_{n,5}-G_{n+1,5}$ 同号，和[原文](../two-run/critical-function/05-switches.md)的 $F$ 反号。较短的合法串长与串长 12 的值相同。[`Patterns.Weighted.Fifth.Steps.identity`](Patterns/FifthDifference.lean) 验证多项式恒等式，[`Patterns.Weighted.Fifth.Steps.all_lengths`](Patterns/FifthSequence.lean) 处理全部长度。

1. 把 $R$ 按 $x$ 升幂写成 23 行，行系数为 $q_0(u),\ldots,q_{22}(u)$。每行随 $u\ge0$ 非减，常数行严格递增。因此增大权重时，每个固定的 $x\ge0$ 上，$R$ 严格减小。
2. 前 16 行始终为正。其余各行满足 $q_i(u)\le0\Rightarrow q_{i+1}(u)\le0$。用六个有理数分开相邻行的变号区间即可。[系数表和符号检查](Patterns/FifthRows.lean)完全由内核核验。
3. 从最高次项向下用霍纳法求值。如果在某个 $x>0$ 处已有 $R(x,u)\le0$，那么每个更大的自变量都给出严格负值。[`Patterns.Weighted.Fifth.Steps.later`](Patterns/FifthRows.lean) 把这一结论用于相邻差。所以一旦停止下降，后面就只会上升。

在根处，[`Patterns.Weighted.Fifth.Steps.simple`](Patterns/FifthSlope.lean) 给出 $\partial_x R<0$ 和 $\partial_u R>0$。[`Patterns.Weighted.Fifth.Steps.transversal`](Patterns/FifthCorner.lean) 证明并列时两条分支对权重的导数严格不同。由 [`Patterns.Weighted.Fifth.Steps.value_continuous`](Patterns/FifthLocal.lean) 和 [`Patterns.Weighted.Fifth.Steps.value_diff_iff`](Patterns/FifthLocal.lean)，列下确界在 $z>t$ 上连续，恰在所有切换点不可微。

<a name="rate"></a>

## 临界值附近，串长增长有多快？

把方程除以 $X^{22}$，最高次项含有七次式因子。去掉在 $t$ 处的零点后，剩下的因子严格为正。[反向多项式](Patterns/FifthReverse.lean)和[因式分解](Patterns/FifthScale.lean)给出如下展开，其中 $c,d$ 的精确定义见 [FifthSpeed](Patterns/FifthSpeed.lean)。

$$
 X(z)=\frac{c}{z-t}+d+O(z-t),\qquad
 z_n=t+\frac{c}{n-12-d}+O(n^{-3}).
$$

| 结论 | Lean |
|---|---|
| $531.37186119469<c<531.37186119470$ | [`Patterns.Weighted.Fifth.Steps.speed_bracket`](Patterns/FifthConstant.lean) |
| 取整后的最优串长满足 $(z-t)(12+\lceil X(z)\rceil)\to c$ | [`Patterns.Weighted.Fifth.Steps.integer_speed`](Patterns/FifthSpacing.lean) |
| $n^2(z_n-z_{n+1})\to c$ | [`Patterns.Weighted.Fifth.Steps.spacing`](Patterns/FifthSpacing.lean) |
| 两个余项按相应幂次归一化后都有有限极限 | [`Patterns.Weighted.Fifth.Steps.X_linear`](Patterns/FifthError.lean) · [`Patterns.Weighted.Fifth.Steps.switch_cubic`](Patterns/FifthAsymptotic.lean) |

<a name="scope"></a>

## 从单列到全部模式还缺什么

上面各项均从计数证明。[`Patterns.Weighted.Fifth.Steps.obstruction`](Patterns/FifthComparison.lean) 进一步证明，在 $0\le z\le35$、$P=2$、$1\le K\le5$ 时，这一列的最优值严格低于全家族参照值，当且仅当 $K\in\{4,5\}$ 且 $z>t$。截断更高时这一列不在备选范围内。

对于 $P\ge2,\ K\ge1$，[`Patterns.Weighted.Fifth.Steps.classification_35`](Patterns/FifthFamily.lean) 和 [`Patterns.Weighted.Fifth.Steps.exceptional`](Patterns/FifthFamily.lean) 的跨模式结论还要求 `OtherColumns`，即每个其余合法有限中心都严格高于自身列极限。这部分依据[四位起点证明](../two-run/critical-function/01-zeta2.md)及独立证书。这里的无穷次串长切换只涉及最小值由谁取得，双区间定理研究的是最优值与参照相等的权重集合。

<a name="check"></a>

## 复算

按 [Lean 环境说明](README.md) 准备依赖，在本目录运行

~~~sh
lake build Patterns.FifthOptimal Patterns.FifthLengths Patterns.FifthLocal
lake build Patterns.FifthWindow Patterns.FifthAsymptotic Patterns.FifthConstant
lake env lean FifthTest.lean
python -B -E -S -X utf8 ../two-run/check_index.py
~~~

[测试文件](FifthTest.lean)给出可复制的具体实例。[独立整数程序](../two-run/critical-function/switch2.py)用另一种多项式展开复算。完整的公理依赖见[审计说明](Axis.zh-CN.md#check)。
