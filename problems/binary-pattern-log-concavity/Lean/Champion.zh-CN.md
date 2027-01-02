# 谁最先失效，谁最后取到最小值？

[English](Champion.md) · [完整名单](Permanent.zh-CN.md#list) · [根的区间](Slope.zh-CN.md#six) · [Lean 示例](ChampionTest.lean)

取 $(P,K)$ 为 $(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)$ 之一。以 $j$ 表示不小于 $K$ 的首个奇数。下面分别处理两种比较。

* 在[所有长期失效的固定中心](Permanent.zh-CN.md#list)中，最早的交点和此后的切换可以明确写出。这个交点以前，仍需检查名单外的中心是否破坏全局公式。
* 对任意固定的 $J\ge j$，在得分 $K\le k\le J$ 的**全部**正支撑中心中，最终取到最小值的位置也可明确写出。第二个结论的起效权重可以依赖 $J$。

<a name="first"></a>
## 1　一个上界代替整张名单

在 $P=5$ 时取得分 $5$，在 $P=6,7$ 时取得分 $K$。都取方向 III、$p=P$ 和 $n=2k+P-3$，拆分不限。记它的[唯一交点](Slope.zh-CN.md#six)为 $t$。在 $[0,t)$ 上，名单中所有中心都严格高于 $D$。在 $t$ 处，恰好是指定位置的全部拆分达到 $D$。在 $z>t$ 时，该位置失效。

因此不限得分的成立判据等价于 $0\le z\le t$ 加上名单外的全部比较。要证明 $t$ 就是全局端点，还要验证后者，见[单独的解析论证](../two-run/critical-function/07-small.md)。

[`Patterns.Weighted.Champion.Root.first`](Patterns/ChampionFirst.lean) · [`Patterns.Weighted.Champion.Root.equality`](Patterns/ChampionRoot.lean) · [`Patterns.Weighted.Champion.Root.exact`](Patterns/ChampionFirst.lean) · [`Patterns.Weighted.Champion.Root.reduce`](Patterns/ChampionFirst.lean)

<a name="switches"></a>
## 2　名单内的两次切换

在全部 $z\ge200$ 上，只需方向 III 就能取到名单的最小值。当 $P=6,7$ 时只有 $k=K$ 最优。当 $P=5$ 时，最优得分从 $5$ 切换到 $6$ 再到 $7$，两个切换权重依次为

$$
 r=\frac{239239}{431},\qquad s=\frac{355628}{53}.
$$

每个切换点保留相邻两个得分。若名单受上界 $J$ 限制，删去超出上界的得分即可。特别地，$J=5$ 时没有切换，$J=6$ 时只剩第一次。当 $P=5$ 时，最早的交点满足 $504<t<505<r$。

| $(p,k)$ | 串长 | 方向 III 的间隙 |
|---|---:|---|
| $(5,5)$ | $12$ | $(23166-126z)/4356$ |
| $(5,6)$ | $14$ | $(50960-252z)/8281$ |
| $(5,7)$ | $16$ | $(100640-440z)/14400$ |
| $(6,4)$ | $11$ | $(110715-550z)/27225$ |
| $(6,5)$ | $13$ | $(390390-1638z)/81796$ |
| $(7,4)$ | $12$ | $(920205-3300z)/245025$ |
| $(7,6)$ | $16$ | $(16460080-30240z)/3312400$ |

排除其他直线时，只比较 $200$ 处的函数值和下降速率，两处都得到严格不等式。若 $P=5$，比较得分取 $\min(7,\max(k,5))$，否则取 $K$。同时保留 $j$ 和 $k$ 的任何得分上界都保留所选得分。[独立核验](../two-run/check_index.py)直接统计重叠命中来重建这些直线。

[`Patterns.Weighted.Champion.literal`](Patterns/ChampionLiteral.lean) · [`Patterns.Weighted.Champion.comparisons`](Patterns/ChampionCompare.lean) · [`Patterns.Weighted.Champion.five_six`](Patterns/ChampionBreaks.lean) · [`Patterns.Weighted.Champion.six_seven`](Patterns/ChampionBreaks.lean) · [`Patterns.Weighted.Champion.minimum_iff`](Patterns/ChampionMinimum.lean)

<a name="last"></a>
## 3　全部正支撑中心中的最终最优者

对每个固定的 $J\ge j$，全部失效者最终恰为名单在该范围内的部分。这个集合非空，所以它的最小值就是整个得分范围的最小值。此时最优者恰为方向 III 中 $p=P$、$n=2k+P-3$ 的全部拆分，其中

$$
 k=\begin{cases}\min(J,7)&P=5,\\ K&P=6,7.\end{cases}
$$

[`Patterns.Weighted.Champion.winners`](Patterns/ChampionBand.lean) 给出全部取等中心，[`Patterns.Weighted.Champion.formula`](Patterns/ChampionBand.lean) 给出对应的仿射最小值。两者均不依赖额外解析估计。

不设得分上界时，只需假设超过某个共同权重后，所有得分 $k>14$ 的中心都不失效。在此前提下，取 $J=14$ 即可。[`Patterns.Weighted.Champion.all_winners`](Patterns/ChampionGlobal.lean) · [`Patterns.Weighted.Champion.all_formula`](Patterns/ChampionGlobal.lean)。[`Patterns.Weighted.Champion.safe_of_estimate`](Patterns/ChampionGlobal.lean) 从[单独的高分估计](../two-run/global-tail.md)导出这个前提。
