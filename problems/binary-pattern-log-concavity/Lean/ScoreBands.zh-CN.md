# 固定得分范围时，一张有限表就够了

[English](ScoreBands.md) · [计数与参照](Axis.zh-CN.md#model) · [显式模式长度界](LongPattern.zh-CN.md) · [双区间检验](LocalAxis.zh-CN.md) · [证明导航](README.md#critical)

[与权重无关的模式界](Uniform.zh-CN.md)已给出全轴共用的有限候选列。本页进一步讨论哪些情况下连串长也能固定。

**结论。** 固定 $P,K\ge1$。取 $j$ 为不小于 $K$ 的首个奇数。若只比较 $K\le k\le J$ 且 $j\le J$，可以在权重变化时共用一张有限表，同时求下确界和判定参照是否成立。只限制中心得分，左右邻项仍用原行。模式长度和串长事先都没有上界。

| 参数 | 求下确界的权重范围 | 判定参照的权重范围 |
|---|---|---|
| $j>P$ | 整个 $[0,W]$，含一阶根 | 整个 $[0,\infty)$，超出 $W$ 必失效 |
| $j\le P$ | 整个 $[0,\infty)$ | 整个 $[0,\infty)$ |

上表中 $W$ 是最短下降方向第 $j$ 列的[一阶根](Axis.zh-CN.md#model)。下文把一阶修正非负的权重集记作 $C$，即第一行的闭区间或第二行的整个非负轴。Lean 对模式参数 $p$ 给出[显式上界](Uniform.zh-CN.md)，对共用串长上界 $N$ 证明存在性。这里没有给出求 $N$ 的数值程序。另有[逐个权重选点的公式](IntegerSearch.zh-CN.md)，它在一阶根右侧也能找到全部最优中心。

[有限表](#compact) · [取等与并列](#ties) · [是否只需有限个得分](#all) · [复算](#check)

<a name="compact"></a>

## 1　有限表算的是什么

令 $\Gamma_J$ 为上述得分范围内原始 $G$ 的下确界，仍允许四个方向、每个 $p\ge P$ 及所有拆分和串长。把两项参照记为 $D$。[`Patterns.Weighted.LongPattern.sharp`](Patterns/LongPatternScores.lean) 说明 $\Gamma_J\le D$。参照中的常数项由得分 $K$、模式长度趋于无穷时的列极限逼近，奇数项由得分 $j$ 的最短下降列逼近。若一阶修正为负，这同一奇数列的长串已经失效，见 [`Patterns.Weighted.LongPattern.window_cap`](Patterns/LongPatternScores.lean)。

在 $C$ 的紧子集上，[`Patterns.Weighted.LongPattern.compact_minimum`](Patterns/LongPatternMinimum.lean) 给出单个 $N$。[`Patterns.Weighted.Ray.cap_table`](Patterns/RayCap.lean) 再[处理充分大的权重](Ray.zh-CN.md#corner)，覆盖整个 $C$，包括 $j\le P$ 的情形。在这个集合内，对每个权重都有

$$
\begin{aligned}
 \mathcal L_{J,N}
  &=\{c:\ P\le p,\ p+2\le n\le N,\ K\le k\le \min(J,2n)\},\\
 \Gamma_J(z)&=\min\big(\{D(z)\}\cup
  \{G_c(z):c\in\mathcal L_{J,N},\ b_{n,k}(z)>0\}\big).
\end{aligned}
$$

表中保留所有方向和拆分。参照项可以独自取到这个最小值，此时下确界未必能由有限串达到。若某串低于或等于参照，它一定能容纳额外模式，且总分至多为两倍串长。这就是表中另外两条限制的来源。

### 为什么串长上界可以共用

先用显式模式界留下有限多列。固定其中一列和一个权重 $t\in C$。每列都只改动串长，方向、拆分和得分保持不变。

1. 若该列在 $t$ 有严格失效的串，它比该列极限更低。由串长倒数与权重的联合连续性，这个固定串在附近严格胜过全部充分长的串，见 [`Patterns.Weighted.LongPattern.near_failure`](Patterns/LongPatternSelection.lean)。
2. 若该列在 $t$ 通过，[单列的局部严格界](Patterns/LocalUniform.lean)排除附近 $z\in C,\ z\ne t$ 的全部长串竞争者。在一阶根处，利用[关于权重的严格负斜率](Patterns/LocalRoot.lean)，把长串同它自己在根处的值比较。这一步只假定本列通过，允许其他列失效。
3. 只剩 $z=t$。串长充分大时，差值是 $1/n$ 的有理函数。清分母后，分子恒零或只有有限个零点。即使整个尾部都取等，也可保留一个代表，[`Patterns.Weighted.LongPattern.near_pass`](Patterns/LongPatternSelection.lean) 因而成立。

在紧集上取有限子覆盖，再在有限多列中取最大上界，得到 [`Patterns.Weighted.LongPattern.compact`](Patterns/LongPatternCompact.lean)。证明在 $t<1$ 时直接用[单位区间严格界](Patterns/AxisWords.lean)。临界点右侧不在 $C$ 内，那里可能出现[无穷多次最优长度切换](Turning.zh-CN.md)。

<a name="ties"></a>

## 2　取等权重与并列最优

[`Patterns.Weighted.LongPattern.Retains.shorter`](Patterns/LongPatternList.lean) 说明，表以外的竞争者只可能有两种处境。有一个表内更短的串严格胜过它，或它恰好取到 $D$，表内有同值代表，且同一列从某处起恒等于 $D$。

* **全部并列最优中心都在表内。** 后一种情况由 [`Patterns.Weighted.LastShift.flat_failure`](Patterns/LastShiftWitness.lean) 导出同列较短的严格失效，故该竞争者不可能最优。[`Patterns.Weighted.LastShift.compact_complete`](Patterns/LastShiftList.lean) 处理紧集，[`Patterns.Weighted.Ray.whole_axis`](Patterns/RayCap.lean) 在许可区间无界时也给出共用表。[把长串公式往前推一步](IntegerSearch.zh-CN.md#constant)就足够，无需[已有的二阶符号](Second.zh-CN.md#signs)。[二阶项本身在一般参数处不消失](../two-run/critical-function/04-rigidity.md)仍是独立的外部证明。
* 回到**所有得分都参与**的成立集 $E$。[`Patterns.Weighted.Ray.finite_pairs`](Patterns/RayContacts.lean) 证明，在整条权重轴上，权重 $z\in E$ 与达到 $D$ 且 $k\le J$ 的有限中心组成的二元组只有有限多个。取共用串长上界 $N$ 后，由 [`Patterns.Weighted.LongPattern.ties_count`](Patterns/LongPatternContacts.lean)，不同的权重至多有 $24N^3(2N+1)$ 个。
* 若给出一列两两不同的有效取等权重，任取相应的取等中心，其得分都趋于无穷，见 [`Patterns.Weighted.Ray.escape`](Patterns/RayContacts.lean)。这里无需假设权重收敛。

<a name="all"></a>

## 3　怎样去掉得分上界

写 $E_J=\{z\ge0:\Gamma_J(z)=D(z)\}$。由 [`Patterns.Weighted.Ray.test`](Patterns/RayCap.lean)，只需检查 $z\in C$ 和表内各项。[`Patterns.Weighted.Ray.pieces`](Patterns/RayCap.lean) 说明整个 $E_J$ 由有限个实代数切点分段。切点本身单独判断，以保留孤立的有效权重。

[`Patterns.Weighted.LongPattern.window_anti`](Patterns/LongPatternStable.lean) 和 [`Patterns.Weighted.LongPattern.valid_iff_windows`](Patterns/LongPatternScores.lean) 给出

$$
 E_{J+1}\subseteq E_J,\qquad E=\bigcap_{J\ge j} E_J .
$$

要用一个 $J$ 判定所有得分，须另证这列集合从某处起不再变化。[`Patterns.Weighted.Ray.stabilizes_iff`](Patterns/RayDetect.lean) 证明，在任意权重集合上，这等价于存在[一张正确的串长表](LocalAxis.zh-CN.md#table)。对整条权重轴，[`Patterns.Weighted.Ray.global_test`](Patterns/RayDetect.lean) 列出[无穷远处所需的额外条件](Ray.zh-CN.md#scores)。

**全局最小值的条件结论。** 给定[高得分估计和低密度处的严格改进](Bulk.zh-CN.md#columns)，[`Patterns.Weighted.LongPattern.full`](Patterns/LongPatternFull.lean) 把上面的有限最小值公式推广到整个 $C\cap[0,U]$ 上的全部得分，两个上界 $J,N$ 同时存在。[`Patterns.Weighted.LongPattern.full_cap`](Patterns/LongPatternFull.lean) 在 $j>P$ 时取整个 $C$。若 $16U\le\max(16,P+2)^2$，[`Patterns.Weighted.LongPattern.full_small`](Patterns/LongPatternFull.lean) 只需高得分估计。[`Patterns.Weighted.LastShift.full_list`](Patterns/LastShiftList.lean) 说明在这些假设下还保留所有并列最优中心。

<a name="check"></a>

## 复算

[专项测试](ScoreBandsTest.lean)覆盖 $P=2,\ K=4,\ J=5$ 的整段归约，$P=7,\ K=4$ 的任意紧区间，以及 $P=2$ 时 $K=57,58$ 两个相反的二阶符号。

~~~sh
lake build
lake env lean ScoreBandsTest.lean
lake env lean LongPatternTest.lean
lake env lean InventoryTest.lean
python3 -B -E -S -X utf8 ../two-run/check_index.py
~~~
