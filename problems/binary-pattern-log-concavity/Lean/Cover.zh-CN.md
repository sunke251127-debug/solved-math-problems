# 什么时候最优串可以任意长？

[English](Cover.md) · [解析证明](../two-run/global-activity.md) · [示例](CoverTest.lean) · [有限表](Ray.zh-CN.md)

设 $P,K\ge1$，记 $j$ 为不小于 $K$ 的首个奇数。固定 $J\ge j$。对 $p\ge P$ 和 $K\le k\le J$ 的全部正支撑中心，记[原始间隙](Axis.zh-CN.md)的下确界为 $\Gamma_J(z)$。有限中心只要取得下确界，就计为最优，包括所有并列。

<a name="column"></a>
## 1　一份有限表和一列

任意指定起始长度 $a\ge1$，所有 $z\ge0$ 都可以共用**一份有限表** $S$。在表外加上参照 $D$，再保留一列长串。这一列的基本模式为 $10$，额外模式以 $1$ 开头，且 $p=P,k=j$。记它在串长 $n$ 时的间隙为 $V_n$。略去没有支撑的项，有

$$
\Gamma_J(z)=\min\bigl(\{D(z)\}\cup\{G_c(z):c\in S\}\cup\{V_n(z):n\ge a\}\bigr).
$$

每一个有限最优者都在表中或这一列内。同一串长下，这一列的全部指数拆分有相同的支撑和间隙。有时由参照给出最小值，没有有限最优者。证明没有给出表长的具体上界。

* [`Patterns.Weighted.Cover.band_entries`](Patterns/CoverColumn.lean) · [`Patterns.Weighted.Cover.same_column`](Patterns/CoverColumn.lean)
* [`Patterns.Weighted.Cover.one_column`](Patterns/CoverCompact.lean) · [`Patterns.Weighted.Cover.tables_iff`](Patterns/CoverTables.lean)

<a name="root"></a>
## 2　哪些权重还需要长串？

记 $\Gamma_J=D$ 的权重集合为 $E_J$。若 $P<j$，记[一阶修正](../two-run/global-activity.md)的唯一正根为 $W$。下表所说的有限表同时保留下确界和**全部**并列。

| 条件 | 一份有限表可以覆盖的范围 |
|---|---|
| $j\le P$ | $[0,\infty)$ |
| $P<j,\ W\notin E_J$ | $[0,\infty)$ |
| $P<j,\ W\in E_J,\ u>W$ | $[0,W]\cup[u,\infty)$ |

因此，只要一列最优者的串长趋于无穷，就必有 $P<j$、$W\in E_J$，且权重**从右侧**趋于 $W$，无需假设权重单调。方向和指标最终都与第 1 节的那一列相同。这只是必要条件。是否出现无穷次切换，另见[最优值判据](Ray.zh-CN.md#formula)。

* [`Patterns.Weighted.Ray.whole_axis`](Patterns/RayCap.lean) · [`Patterns.Weighted.Cover.finite_of_miss`](Patterns/CoverTables.lean)
* [`Patterns.Weighted.Cover.off_right`](Patterns/CoverTables.lean) · [`Patterns.Weighted.Cover.long_winners`](Patterns/CoverSequences.lean)

<a name="continuity"></a>
## 3　为什么根处仍然连续？

在正权重处，选一个任意接近下确界的正支撑中心，就能控制邻近权重的上界。为控制下界，取严格小于下确界的数。超过[统一模式长度界](Uniform.zh-CN.md)后，每个间隙都大于参照。对余下的有限列，让权重变化、串长趋于无穷，利用联合极限找到公共邻域，使全部长串都大于所取的数。短串用连续性和支撑不变性即可。在 $[0,1]$ 上，最优值等于连续的参照。

同一个论证还能分辨出串长可能无界的列。列极限至少为 $D$，而 $\Gamma_J\le D$。要使越来越长的串仍为最优，两边只能同时取等，这就强制得到了第 1 节的方向和指标。

* [`Patterns.Weighted.Cover.band_continuous`](Patterns/CoverContinuous.lean) · [`Patterns.Weighted.Cover.weak_target`](Patterns/CoverSeparation.lean)

<a name="all"></a>
## 4　取消得分上界还需要什么？

在一个权重处，`Reduces` 要求每个 $k>J$ 的正支撑中心都被得分范围内某个正支撑中心严格打败。这等价于保留全部下界和所有最优者。作比较的串长无需预先有界。取消上界时各条结论采用以下假设。

| 假设 | 可以推出 |
|---|---|
| `OnBounded` 在每段 $[0,U]$ 给出公共的 $J$，允许依赖 $U$。 | 不限得分时的下确界在 $[0,\infty)$ 上连续。[有界矩形](LocalAxis.zh-CN.md)足以推出该假设。 |
| `Recovery.Estimate` 给出 $k,z\to\infty$ 时的[高分尾界](../two-run/global-tail.md)。 | 所有充分大权重下共用一个有理函数和一个固定的有限最优者集合。集合可以为空。 |
| 两条假设同时成立 | 整条轴共用一个 $J$，即 `Global`。 |
| `Global` | 第 1、2 节推广到全部得分。[有限有效性检验](Ray.zh-CN.md)也适用。 |

只有本节需要这些附加假设。解析估计与 Lean 中的条件推导分开。仅凭有限分段仍推不出区间数至多为二。

* [`Patterns.Weighted.Cover.reduces_iff`](Patterns/CoverScores.lean) · [`Patterns.Weighted.Cover.full_continuous`](Patterns/CoverFull.lean) · [`Patterns.Weighted.Cover.global_iff`](Patterns/CoverFull.lean)
* [`Patterns.Weighted.Cover.final_law`](Patterns/CoverLaws.lean) · [`Patterns.Weighted.Cover.final_winners`](Patterns/CoverLaws.lean) · [`Patterns.Weighted.Cover.envelope`](Patterns/CoverAll.lean)
* [`Patterns.Weighted.Cover.Global.long_winners`](Patterns/CoverAll.lean) · [`Patterns.Weighted.Cover.Global.test`](Patterns/CoverSearch.lean) · [`Patterns.Weighted.Cover.Global.obstruction`](Patterns/CoverLaws.lean)
