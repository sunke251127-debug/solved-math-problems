# 一张有限表能覆盖任意大的权重吗？

[English](Ray.md) · [模型](Axis.zh-CN.md#model) · [有限表](ScoreBands.zh-CN.md#compact) · [串长切换](CriticalOrder.zh-CN.md#switch) · [测试](RayTest.lean)

**判定固定得分范围内的有效性时，可以。** 若要计算下确界，唯一可能的例外在一阶根的紧右侧。权重趋于无穷不会带来新的例外。

取正整数 $P,K$，设 $j$ 是不小于 $K$ 的首个奇数。保留中心得分 $K\le k\le J$，其中 $j\le J$。下确界 $\Gamma_J$ 仍包括四种方向、所有模式参数 $p\ge P$、全部拆分和每个有正支撑的串长 $n\ge1$。两项参照记作 $D$。有限表列出一批固定的中心，串长也固定。计算时只取有正支撑的间隙，和 $D$ 一起求最小值。

| 问题 | 范围与结论 | Lean |
|---|---|---|
| 是否有 $\Gamma_J=D$？ | 一张表和一阶符号判定全部 $z\ge0$，只有有限个代数切点。 | [`Patterns.Weighted.Ray.test`](Patterns/RayCap.lean) · [`Patterns.Weighted.Ray.pieces`](Patterns/RayCap.lean) |
| $\Gamma_J$ 是多少？谁能达到？ | 一阶修正非负的整个区间共用一张表，包括全部并列最优中心。若 $j\le P$，这就是全轴。 | [`Patterns.Weighted.Ray.cap_table`](Patterns/RayCap.lean) · [`Patterns.Weighted.Ray.whole_axis`](Patterns/RayCap.lean) |
| 当 $z\to\infty$ 时最优者能不断切换吗？ | 最终一个有理公式就够了，所有达到下确界的中心组成的集合也不再变化。 | [`Patterns.Weighted.Ray.eventual_law`](Patterns/RayChoice.lean) · [`Patterns.Weighted.Ray.eventual_winners`](Patterns/RayWinners.lean) |

例如 $P=5,K=4,J=7$ 时，$j=P=5$，整条非负轴共用一张表。改为 $P=2,K=4,J=7$，则 $[0,W]$ 共用一张表，含根 $W$。超过根后该得分范围必失效，但最优串仍可能变化。这些定理给出共用表的存在性。给定权重要实际求值，可用[整数选点](IntegerSearch.zh-CN.md#search)。

<a name="corner"></a>

## 1　为什么两个极限要一起处理

[与权重无关的模式界](Uniform.zh-CN.md)把问题缩到有限多列。每列若只固定 $z$ 让 $n$ 趋于无穷，所需串长仍可能随权重增大。改用

$$
 t=1/z,\qquad u=1/n,\qquad F(t,u)=t\,G(1/t,n).
$$

对铺法下标为 $r$ 的行，在 $1/t$ 处求值后乘 $t^{\lfloor r/2\rfloor}$。[`Patterns.Weighted.Ray.rev_eval`](Patterns/RayReverse.lean) 给出准确的二元多项式。原点处，偶数 $r$ 的值为 $1$，奇数 $r$ 的值为 $((r+1)/2)p+b$，其中 $b\in\{0,1\}$ 是边界项。两者都为正，因此相应的商在原点分母非零。对充分长的串和接近零的正 $t$，[`Patterns.Weighted.Ray.rescaled`](Patterns/RayScale.lean) 和 [`Patterns.Weighted.Ray.trial_at`](Patterns/RayLiteral.lean) 将它与缩放后的原始间隙对应起来。

只有方向 IV 的 $p=P,k=j$ 一列能达到奇数参照项的主斜率，这列的全部拆分同值。对其余每一列，[`Patterns.Weighted.Ray.separate`](Patterns/RaySeparate.lean) 给出

$$
 F(0,0)>-R,\qquad R=\frac4{(j+2)P^2}.
$$

对例外列，关键在 $u$ 的前两阶系数。[`Patterns.Weighted.Ray.first_origin`](Patterns/RayDerivatives.lean) 和 [`Patterns.Weighted.Ray.second_origin`](Patterns/RayDerivatives.lean) 用精确的迭代差商证明

$$
 F(0,0)=-R,\qquad [u]F(0,u)=R(P-j),\qquad
 [u^2]F(0,u)\big|_{P=j}=R\frac{(j+1)^2((j+1)^2+2)}{12}>0 .
$$

末式来自中间行唯一普通步的 $p$ 种偏移的平均。两侧邻行都只用双格。在 [`Patterns.Weighted.Ray.quad_diagonal`](Patterns/RayExpansion.lean) 中，共同偏移消去。取 $P=K=1$，两个系数分别为 $0$ 和 $8/3$。

* 若 $j<P$，一阶系数为正。若 $j=P$，对正 $t$，在 $u=0$ 的一阶差商始终非负，原点附近二阶差商严格为正。因此两种情况下，[充分长的串都严格高于参照](Patterns/RayPass.lean)。
* 若 $j>P$，一阶系数为负，先找到一个固定的正整数串长，使其值低于 $u=0$ 处的值。连续性保证权重充分大后，[这个短串](Patterns/RayImprove.lean)严格胜过同列所有充分长的串。

对保留下来的列取串长上界的最大值。[`Patterns.Weighted.Ray.eventually_complete`](Patterns/RayBound.lean) 给出一张在充分大权重处通用的表。再拼上[紧集选点](ScoreBands.zh-CN.md#compact)，就得到整个一阶许可区间上的结论。

<a name="formula"></a>

## 2　最优值与全体最优中心

在正权重上，取权重为一时有支撑的各行，再加上常数参照项和奇数参照项。各分母都为正。由 [`Patterns.Weighted.Ray.laws_degree`](Patterns/RayLaws.lean)，分子、分母均为次数至多 $J+1$ 的有理系数多项式。两两比较只产生有限个代数切点。越过最后一个切点，[`Patterns.Weighted.Ray.stable`](Patterns/RayChoice.lean) 保留全部并列最优者。若参照只能由极限逼近，有限最优中心集合可以为空。零权重处单独检查支撑。

若允许任意实系数，并允许每个权重自由选择公式，有限多个有理函数能否描述全轴上的下确界？[`Patterns.Weighted.Ray.finite_iff`](Patterns/RayGlobal.lean) 证明，这等价于**一张固定有限表给出最优值**。[`Patterns.Weighted.Ray.obstruction`](Patterns/RayGlobal.lean) 给出精确障碍。须存在一个在该得分范围内有效的一阶根，在其右侧任意近处，移动的最优值都能在某个权重严格胜过[有限例外表](CriticalOrder.zh-CN.md#list)的所有成员。仅仅追平不会妨碍用有限表表示最优值。这个判据不保证表中收录每个并列最优串。

<a name="scores"></a>

## 3　得分没有上界时还差什么

以下两个结论的前提不同。

* **无条件结论。** 对所有得分都有效的权重，若有限中心在 $k\le J$ 处达到 $D$，则由权重和该中心组成的二元组只有有限多个，见 [`Patterns.Weighted.Ray.finite_pairs`](Patterns/RayContacts.lean)。不限制得分时，对任意两两不同的有效接触权重序列，[`Patterns.Weighted.Ray.escape`](Patterns/RayContacts.lean) 说明接触得分趋于无穷。无需假设权重收敛。
* **等价条件。** 在任意权重集合上，[`Patterns.Weighted.Ray.stabilizes_iff`](Patterns/RayDetect.lean) 证明，得分截断后的有效性判据最终不变，等价于有一张有限串长表配合一阶符号判定有效性。在全轴上，[`Patterns.Weighted.Ray.global_test`](Patterns/RayDetect.lean) 说明需要且只需要[各紧集上可检出失效](LocalAxis.zh-CN.md#table)，以及以下两种情况之一。或者充分大的权重全部有效，或者同一个固定有限中心在每个充分大的权重处都失效。对所有参数验证这些前提是独立的工作。

对 $j>P$ 以及 $j\le P$ 中的六组例外，[同一个固定中心](Slope.zh-CN.md#six)给出第二种情况。因此，对这些参数，[`Patterns.Weighted.Slope.detection`](Patterns/SlopeExceptions.lean) 只留下紧集上的条件。

如果无效权重处的接触也计入呢？在 $j\le J$ 时，全部取等权重与中心的二元组有限[恰好等价于 $j\le P$](Ratio.zh-CN.md#axis)。这个范围内，充分大权重处的所有违例还有[显式串长界](Ratio.zh-CN.md#length)。

全得分双区间结论见[解析证明与区间证书](../two-run/critical-function/25-axis.md)。仅凭分段有限，无法把区间数限制为二。
