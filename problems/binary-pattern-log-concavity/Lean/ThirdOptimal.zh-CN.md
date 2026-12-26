# 最短失效长度怎样确定最优长度？

[English](ThirdOptimal.md) · [得分至 3](Third.zh-CN.md) · [一般的串长极限](Turning.zh-CN.md) · [Lean 导航](README.md#critical)

**知道最短失效长度后，最多只需再比较三个长度。** 只限制中心得分 $K\le k\le3$，仍比较四个方向、所有实际模式参数 $p\ge P$、所有拆分及所有正支撑串长。取 $P\in\{1,2\}$、$K\in\{2,3\}$，权重 $z$ 大于[长串端点](Third.zh-CN.md#window) $W_P$。设 $n$ 为首次出现 $G<D$ 的串长，$m$ 为使 $G$ 最小的任一串长。

$$
\boxed{P+3\le 2n-m\le P+5.}
$$

| $P$ | 最短失效长度 | 可能的最优长度，另须满足下限 | 最优长度下限 |
|---|---|---|---|
| 1 | $n\ge8$ | $2n-6,\ 2n-5,\ 2n-4$ | $m\ge10$ |
| 2 | $n\ge18$ | $2n-7,\ 2n-6,\ 2n-5$ | $m\ge30$ |

[`Patterns.Weighted.ScoreThree.Track.twice_first`](Patterns/ThirdOffset.lean) 证明界限。[`Patterns.Weighted.ScoreThree.Track.attainable`](Patterns/ThirdSharp.lean) 证明反向结论。每一对符合表格的整数 $n,m$ 都有非空开区间，在整个区间内，$n$ 恰好是最短失效长度，$m$ 恰好是唯一最优长度。下限只在 $P=2,\ n=18$ 时删去候选 29。给定一个权重，实际最优长度只有一个或相邻两个。

[`Patterns.Weighted.ScoreThree.no_winner`](Patterns/ThirdSelection.lean) 处理一阶修正非负的区间。此时受限下确界等于参照，没有有限中心取到它。得分高于 3 时可能改变最短失效长度或最优值。本文的结论均指上述受限下确界。

[例子](#examples) · [最优中心](#minima) · [偏移量的证明](#bounds) · [正向和反向计算](#check)

<a name="examples"></a>

## 1　保持首次失效长度不变，让最优长度移动

下表中每个权重都给出唯一最优长度。最后两行采用端点开区间上界的精确有理数。所有行同时适用于两个截断。

| $P$ | $z$ | $n$ | $m$ | Lean |
|---|---|---:|---:|---|
| 1 | $5$ | 27 | 48 | [`Patterns.Weighted.ScoreThree.Track.Examples.five`](Patterns/ThirdExamples.lean) |
| 1 | $319/64$ | 27 | 49 | [`Patterns.Weighted.ScoreThree.Track.Examples.next_one`](Patterns/ThirdExamples.lean) |
| 1 | $637/128$ | 27 | 50 | [`Patterns.Weighted.ScoreThree.Track.Examples.last_one`](Patterns/ThirdExamples.lean) |
| 2 | $3201/64$ | 157 | 307 | [`Patterns.Weighted.ScoreThree.Track.Examples.first_two`](Patterns/ThirdExamples.lean) |
| 2 | $50$ | 157 | 308 | [`Patterns.Weighted.ScoreThree.Track.Examples.fifty`](Patterns/ThirdExamples.lean) |
| 2 | $12797/256$ | 157 | 309 | [`Patterns.Weighted.ScoreThree.Track.Examples.last_two`](Patterns/ThirdExamples.lean) |
| 1 | $4.413436023838113249$ | 19,766,416,387,819,171,188 | 39,532,832,775,638,342,371 | [`Patterns.Weighted.ScoreThree.Track.Examples.near_one`](Patterns/ThirdExamples.lean) |
| 2 | $45.695533723655195862$ | 9,788,372,796,582,397,401,210 | 19,576,745,593,164,794,802,414 | [`Patterns.Weighted.ScoreThree.Track.Examples.near_two`](Patterns/ThirdExamples.lean) |

例如，$P=1,\ z=5$ 时的最小值恰为 $-375039536/148997365$，见 [`Patterns.Weighted.ScoreThree.Track.Examples.low_one`](Patterns/ThirdExamples.lean)。$P=2,\ z=50$ 时恰为 $-7107005582482470464/841361655041362499$，见 [`Patterns.Weighted.ScoreThree.Track.Examples.low_two`](Patterns/ThirdExamples.lean)。

<a name="minima"></a>

## 2　最优中心和切换权重

[有限中心分类](Third.zh-CN.md#columns)只留下三列候选。对 $p=1,\ z\ge1$ 和任何长度至少 10 的串，[`Patterns.Weighted.ScoreThree.Adjacent.dominates`](Patterns/ThirdCross.lean) 证明方向 IV 严格优于同长度的方向 III。由 [`Patterns.Weighted.ScoreThree.Track.compare_center`](Patterns/ThirdSelection.lean) 和 [`Patterns.Weighted.ScoreThree.Track.wins_iff`](Patterns/ThirdSelection.lean)，越过端点后，所有最优中心都在方向 IV，且 $p=P,\ k=3$。每一种允许的模式拆分都取到相同值。

以 $A_r,B_r,C_r$ 表示这一列长度 $r$、得分 2、3、4 的计数。由 [`Patterns.Weighted.ScoreThree.Track.delta_sign`](Patterns/ThirdDelta.lean)，比较相邻间隙只需看

$$
\Delta_r=A_{r+1}C_{r+1}B_r^2-A_r C_r B_{r+1}^2,
\qquad
\Delta_r>0\iff G_{r+1}<G_r .
$$

记表中的最优长度下限为 $b$。更短的候选由 [`Patterns.Weighted.ScoreThree.Track.earlier`](Patterns/ThirdSwitch.lean) 排除。从 $r=b$ 开始，[`Patterns.Weighted.ScoreThree.Track.leading_neg`](Patterns/ThirdDelta.lean) 确定五次项为负，[`Patterns.Weighted.ScoreThree.Track.delta_scaled`](Patterns/ThirdChecks.lean) 证明 $\Delta_r/z^5$ 随正权重严格递减。[`Patterns.Weighted.ScoreThree.Track.switch_root`](Patterns/ThirdSwitch.lean) 得到唯一正根。记 $s_j$ 为长度 $b+j$ 和 $b+j+1$ 的切换权重，[`Patterns.Weighted.ScoreThree.Track.switch_decreases`](Patterns/ThirdSwitch.lean) 和 [`Patterns.Weighted.ScoreThree.Track.switch_limit`](Patterns/ThirdLimit.lean) 给出

$$
s_0>s_1>\cdots>W_P,\qquad s_j\longrightarrow W_P .
$$

从零开始取首个满足 $s_j\le z$ 的下标。由 [`Patterns.Weighted.ScoreThree.Track.all_lengths`](Patterns/ThirdMinima.lean) 和 [`Patterns.Weighted.ScoreThree.Track.FirstSwitch.winners`](Patterns/ThirdMinima.lean)，长度 $b+j$ 取得严格低于参照的最小值。恰在 $z=s_j$ 时，[`Patterns.Weighted.ScoreThree.Track.at_switch`](Patterns/ThirdMinima.lean) 给出另一最优长度 $b+j+1$。每个长度都有[单独最优的开区间](Patterns/ThirdMinima.lean)。

<a name="bounds"></a>

## 3　两列临界权重如何交错

记 $a=8,18$ 分别对应 $P=1,2$，令 $t_i$ 为首次失效检验中长度 $a+i$ 的取等权重。首个满足 $t_i<z$ 的下标给出 $n=a+i$，见 [`Patterns.Weighted.ScoreThree.Track.FirstFailure.lengths`](Patterns/ThirdFirstIndex.lean)。这里的严格不等号保留了恰在权重 $t_i$ 时该长度通过的情形。

[`Patterns.Weighted.ScoreThree.Track.interlace`](Patterns/ThirdOffset.lean) 给出关键次序。置 $q=2i+2-P$，则

$$
s_{q+1}<t_i<s_q .
$$

**符号证明。** 在长度 $a+i$ 取[失效多项式](Third.zh-CN.md#columns) $F$，记其五次项系数为 $L<0$。取 $r=b+q$，记 $\Delta_r$ 的五次项系数为 $H_r$。解出临界根之前，[`Patterns.Weighted.ScoreThree.Interlace.certificates`](Patterns/ThirdBracket.lean) 就能对 $i\ge0,\ z\ge4$ 检验两个严格正的多项式。

$$
F H_r-\Delta_r L>0,\qquad
\Delta_{r+1}L-F\big(H_{r+1}+(i+1)^{12}\big)>0.
$$

令 $z=4+u$，检查 $i,u$ 的非负系数和正常数项。第二式加入的项在 $F=0$ 时消失。[`Patterns.Weighted.ScoreThree.Track.cut_gt_four`](Patterns/ThirdFirstIndex.lean) 保证 $t_i>4$。代入 $z=t_i$ 后，[`Patterns.Weighted.ScoreThree.Interlace.bracket`](Patterns/ThirdBracket.lean) 给出 $\Delta_r>0$ 和 $\Delta_{r+1}<0$，从而得到上面的交错式。

**从次序到整数长度。** 若 $n=a+i$ 为首个失效长度，必有 $s_{q+1}<t_i<z$。当 $i>0$ 时，又有 $z\le t_{i-1}<s_{q-2}$。因此最优长度的下标只能落在 $q-1,q,q+1$ 中，忽略负下标。等号情形见 [`Patterns.Weighted.ScoreThree.Track.FirstFailure.indices`](Patterns/ThirdOffset.lean)。换回长度即得开头的界。

**反向构造。** 任选允许的 $m=b+j$。由 [`Patterns.Weighted.ScoreThree.Track.room`](Patterns/ThirdSharp.lean) 和 [`Patterns.Weighted.ScoreThree.Track.realize_indices`](Patterns/ThirdSharp.lean)，下列区间非空。缺失的负下标项视为正无穷。区间中每个权重都给出指定的首次失效长度和唯一最优长度。

$$
\max(t_i,s_j)<z<\min(t_{i-1},s_{j-1}) .
$$

<a name="check"></a>

## 4　正向和反向计算

在 Lean 目录运行。给定权重，[计算器](../two-run/critical-function/third_score.py)先用二分找到首次失效长度，再比较至多三项。反向输入两个长度时，用上式找到一个严格位于区间内的有理权重。[独立程序](../two-run/critical-function/check_third_score.py)检查计数、取等区间、两侧符号及反向构造。计算器使用 Python 标准库，符号定理和表中结果由 Lean 另外核对。

~~~sh
lake build
lake env lean ThirdOptimalTest.lean
lake env lean InventoryTest.lean
cd ../two-run/critical-function
python3 -B -E -S third_score.py 1 2 5 --length 48
python3 -B -E -S third_score.py 1 2 --pair 27 50
python3 -B -E -S third_score.py 2 3 --pair 157 308
python3 -B -E -S check_third_score.py
~~~
