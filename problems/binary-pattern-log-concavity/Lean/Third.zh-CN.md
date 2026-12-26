# 得分到 3 为止，哪些串会失效？

[English](Third.md) · [四方向模型](Axis.zh-CN.md#model) · [前两个得分](LowScores.zh-CN.md) · [有限表](FiniteAxis.zh-CN.md) · [Lean 导航](README.md#critical)

**先看一个例子。** 取起点 $P=1$、截断 $K=2$、权重 $z=5$。只看得分为 2 或 3 的中心。所有长度小于 27 的串都通过，长度从 27 起，每个长度都有严格失效的中心。这个结论覆盖四个方向、所有允许的模式长度和拆分。判定最短长度只需计算两个相邻长度的整数多项式。

[有效区间](#window) · [有限中心分类](#columns) · [最短长度](#length) · [全问题](#full) · [复算](#check)

<a name="window"></a>

## 1　有效区间由长串端点完全确定

给定 $P\ge1$ 和 $1\le K\le3$，保留 $p\ge P$、$K\le k\le3$ 和所有正支撑的有限中心。记其间隙下确界为 $\Gamma_3$。只限制中心得分，计算 $G$ 时仍用原来的邻项，包括得分 4 的计数。参照 $D$ 也保留原截断。由 [`Patterns.Weighted.ScoreThree.exact_window`](Patterns/ScoreThreeWindow.lean)、[`Patterns.Weighted.ScoreThree.unbounded`](Patterns/ScoreThreeEnclosures.lean) 和 [`Patterns.Weighted.ScoreThree.bounded`](Patterns/ScoreThreeEnclosures.lean)，

$$
\{z\ge0:\Gamma_3(z)=D(z)\}=
\begin{cases}
[0,\infty),&K=1\text{ or } P\ge3,\\
[0,W_P],&K\in\{2,3\},\ P\in\{1,2\}.
\end{cases}
$$

$W_P$ 是下表相应多项式的唯一正根，权重用原始单位。右列给出 Lean 验证的严格开区间。

| $P$ | 多项式 | 根的开区间 |
|---|---|---|
| 1 | $3+16z+30z^2+10z^3-4z^4$ | $(4.413436023838113248,4.413436023838113249)$ |
| 2 | $512+704z+336z^2+38z^3-z^4$ | $(45.695533723655195861,45.695533723655195862)$ |

[`Patterns.Weighted.ScoreThree.first_one`](Patterns/ScoreThreeProfile.lean) 和 [`Patterns.Weighted.ScoreThree.first_two`](Patterns/ScoreThreeProfile.lean) 给出一阶修正中的正分母，[`Patterns.Weighted.ScoreThree.small_enclosure`](Patterns/ScoreThreeEnclosures.lean) 和 [`Patterns.Weighted.ScoreThree.double_enclosure`](Patterns/ScoreThreeEnclosures.lean) 核对两端的符号。[`Patterns.Weighted.ScoreThree.through_three`](Patterns/ScoreThreeWindow.lean) 和 [`Patterns.Weighted.ScoreThree.no_minimum`](Patterns/ScoreThreeWindow.lean) 证明在整个有效区间内，包括端点，所有允许的有限中心均有 $G>D$。下确界由[列极限](ScoreBands.zh-CN.md)逼近。

<a name="columns"></a>

## 2　哪些中心会碰到参照？

令 $z$ 从零增大。所有可能取等或严格失效的中心都满足 $K\in\{2,3\},\ k=3,\ p=P$，且恰好落在下表中。方向 III 用基本模式 $01$ 和额外模式 $0^a1^b$，方向 IV 用 $10$ 和 $1^a0^b$，其中 $a+b=p+2$。

| 方向 | $P$ | 串长 $n$ | 多项式的长度变量 |
|---|---|---|---|
| III | 1 | $10,11,12$ | $u=n-6$ |
| IV | 1 | $n\ge8$ | $u=n-7$ |
| IV | 2 | $n\ge18$ | $u=n-9$ |

[`Patterns.Weighted.ScoreThree.eligible_iff`](Patterns/ScoreThreeClassify.lean)、[`Patterns.Weighted.ScoreThree.possible`](Patterns/ScoreThreeClassify.lean) 和 [`Patterns.Weighted.ScoreThree.possible_contact`](Patterns/ScoreThreeClassify.lean) 证明充要性。[`Patterns.Weighted.ScoreThree.Eligible.threshold`](Patterns/ScoreThreeClassify.lean) 给表中每个中心一个唯一的临界权重 $t>0$。在 $t$ 取等，在 $z>t$ 严格失效。在表外，每个正支撑中心都严格高于参照。

### 如何排除其余无限多行

以 $A,B,C$ 记得分 2、3、4 的计数。对目标参数 $p$，清除奇数参照的正分母得

$$
F=(4B^2-5AC)(p^3+2pz)^2+4z^3B^2 .
$$

[`Patterns.Weighted.ScoreThree.formula_I`](Patterns/ScoreThreeRows.lean)、[`Patterns.Weighted.ScoreThree.formula_II`](Patterns/ScoreThreeRows.lean)、[`Patterns.Weighted.ScoreThree.formula_III`](Patterns/ScoreThreeRows.lean) 和 [`Patterns.Weighted.ScoreThree.formula_IV`](Patterns/ScoreThreeRows.lean) 从二进制串计数推出各方向的二项式公式。对一般参数，按串长扣去方向偏移后跨过的 $p$ 的倍数分段。把每段的长度余量和距下一边界的距离作为两个非负变量，另一个变量为 $z$。对无界末段改用超过左端点的长度和超过下界的参数。

[`Patterns.Weighted.CoefficientBox.B.sound`](Patterns/BoxCore.lean) 核对三重整数系数表的求值与严格正性。计数统一乘以 $9!$，比较式就乘以 $(9!)^2$。Lean 内核计算各段的非负系数及正常数项。边缘的小参数单独处理。[`Patterns.Weighted.ScoreThree.away`](Patterns/ScoreThreeStrict.lean) 和 [`Patterns.Weighted.ScoreThree.forced`](Patterns/ScoreThreeStrict.lean) 汇总后，只有上表涉及的三列需要研究一阶修正变负后的行为。

在这三列，[`Patterns.Weighted.ScoreThree.Placed.signs`](Patterns/ScoreThreeSigns.lean) 给出 $F$ 的零点和负号与原始比较的准确对应，包括 $z=0$。[`Patterns.Weighted.ScoreThree.Track.scaled`](Patterns/ScoreThreeSign.lean) 证明 $F/z^5$ 在正轴上严格递减。[`Patterns.Weighted.ScoreThree.Track.lead_iff`](Patterns/ScoreThreeTrack.lean) 和 [`Patterns.Weighted.ScoreThree.Track.root`](Patterns/ScoreThreeRoot.lean) 证明有正根恰好等价于五次项系数为负。这一步同时处理了五次项消失的长度。

<a name="length"></a>

## 3　从首次失效到全部更长串

方向 III 一旦取等或失效，[`Patterns.Weighted.ScoreThree.Track.asc_bound`](Patterns/ScoreThreePrefix.lean) 给出 $z>14$，此时 [`Patterns.Weighted.ScoreThree.Track.desc_first`](Patterns/ScoreThreePrefix.lean) 已在方向 IV、长度 8 找到严格失效。对两列 IV，[`Patterns.Weighted.ScoreThree.Track.next_neg`](Patterns/ScoreThreeShift.lean) 比较相邻长度的多项式。一个长度取等或失效，下一长度必严格失效。由 [`Patterns.Weighted.ScoreThree.length_iff`](Patterns/ScoreThreeLengths.lean) 和 [`Patterns.Weighted.ScoreThree.polynomial_test`](Patterns/ScoreThreeLengths.lean)，在允许取等的长度，只需算一次 IV 的 $F$，即可判断该长度是否有任意方向失效。

设 $s=8$ 或 $18$ 分别对应 $P=1$ 或 $2$。记方向 IV 长度 $s+i$ 的取等权重为 $t_i$。对两个截断都成立

$$
t_0>t_1>\cdots>W_P,\qquad \lim_{i\to\infty}t_i=W_P .
$$

[`Patterns.Weighted.ScoreThree.Track.cut_decreases`](Patterns/ScoreThreeLimit.lean) 和 [`Patterns.Weighted.ScoreThree.Track.cut_limit`](Patterns/ScoreThreeLimit.lean) 证明这两项结论。极限利用了 $z>W_P$ 时长串必失效。在 $z=t_i$，最短失效长度恰为 $s+i+1$，见 [`Patterns.Weighted.ScoreThree.Track.first_at_cut`](Patterns/ScoreThreeLimit.lean)。对任意 $z>W_P$，由 [`Patterns.Weighted.ScoreThree.first_length`](Patterns/ScoreThreeLengths.lean) 和 [`Patterns.Weighted.ScoreThree.located`](Patterns/ScoreThreeSamples.lean)，只需定位最后通过的长度与首个失效长度。若首个候选已失效，直接取它。

| $P$ | $z$ | 最短失效长度 | Lean |
|---|---|---:|---|
| 1 | $5$ | 27 | [`Patterns.Weighted.ScoreThree.at_five`](Patterns/ScoreThreeSamples.lean) |
| 2 | $50$ | 157 | [`Patterns.Weighted.ScoreThree.at_fifty`](Patterns/ScoreThreeSamples.lean) |
| 1 | $4.413436023838113249$ | 19,766,416,387,819,171,188 | [`Patterns.Weighted.ScoreThree.just_above_one`](Patterns/ScoreThreeSamples.lean) |
| 2 | $45.695533723655195862$ | 9,788,372,796,582,397,401,210 | [`Patterns.Weighted.ScoreThree.just_above_two`](Patterns/ScoreThreeSamples.lean) |

表中的十进制输入均为精确有理数。最短失效长度回答的是何时第一次出现 $G<D$。求最小的 $G$ 还要比较相邻长度的间隙。 [最优长度的精确范围](ThirdOptimal.zh-CN.md)说明，只需再比较至多三个长度。在 $P=1,\ K=2,\ z=5$ 的例子中，首次失效在 27，最小值在 48。

<a name="full"></a>

## 4　回到全参数双区间问题

**保留所有得分。** [`Patterns.Weighted.ScoreThree.valid_test`](Patterns/ScoreThreeWindow.lean) 适用于任意正整数 $P,K$。先要求一阶修正非负，再用原来的 $D$ 检查 $k\ge\max(4,K)$ 的全部中心。两个条件合起来恰好等价于全问题有效。[`Patterns.Weighted.ScoreThree.contact_score`](Patterns/ScoreThreeWindow.lean) 和 [`Patterns.Weighted.ScoreThree.optimizer_score`](Patterns/ScoreThreeWindow.lean) 分别约束有效点处的取等中心和一阶修正非负时的最优中心。全问题可能在更低的权重失效，表中的最短长度也只对受限得分成立。

**两张有限表。** 在[交替检验](FiniteAxis.zh-CN.md)的 $a<b<c<d$ 四个权重中，用长度上限 $M$ 寻找两次失效，用 $N\ge M$ 检验两次通过。[`Patterns.Weighted.ScoreThree.mixed_iff`](Patterns/ScoreThreeReduced.lean) 允许四处都只查 $n\ge16,\ k\ge4$，再在最后一个权重 $d$ 补查两类中心。

* 查 $n\le\min(15,N)$ 的全部得分。由[短串定理](ShortWords.zh-CN.md)，这部分一旦失效就不会恢复。
* 对 $k\le3$ 只查 $n=N$。由 [`Patterns.Weighted.ScoreThree.irreversible`](Patterns/ScoreThreeClassify.lean) 和 [`Patterns.Weighted.ScoreThree.length_tail`](Patterns/ScoreThreeReduced.lean)，任何更早的反例都会使这项检查失败。

[`Patterns.Weighted.ScoreThree.reduced_criterion`](Patterns/ScoreThreeReduced.lean) 和 [`Patterns.Weighted.ScoreThree.reduced_universal`](Patterns/ScoreThreeReduced.lean) 分别给定一对参数或全部参数的等价判据。判据保留对所有长度上限的量词。全参数的[分区证明](../two-run/critical-function/25-axis.md)另用解析估计和区间计算。

<a name="check"></a>

## 复算

在 Lean 目录运行。最后三条命令使用 Python 标准库。[计算器](../two-run/critical-function/third_score.py)用整数倍增和二分定位最短长度，按指定串长还可包围取等权重。[独立复核](../two-run/critical-function/check_third_score.py)直接枚举短串，并用通用计数公式检验大长度。

~~~sh
lake build
lake env lean ThirdTest.lean
lake env lean InventoryTest.lean
cd ../two-run/critical-function
python3 -B -E -S third_score.py 1 2 5 --length 8
python3 -B -E -S third_score.py 2 3 45.695533723655195862
python3 -B -E -S check_third_score.py
~~~
