# 用恢复点检验双区间

[English](LocalAxis.md) · [Lean 导航](README.md#critical) · [原始模型](Axis.zh-CN.md) · [有限列的来源](Bulk.zh-CN.md) · [全参数证明稿](../two-run/critical-function/25-axis.md)

**什么时候需要第二段？** 随权重从零向右移动，先经过一段失效区间，然后第一次重新满足全部比较。每次这样的恢复都开始一个新分支。Lean 证明，对任意正整数 $P,K$，至多两段等价于至多一个恢复点。孤立的有效点也算一次恢复。

[何时只查有限串](#table) · [怎样逐点检验](#probe) · [何时能排除第三段](#transfer) · [复算](#check)

记 $E$ 为有效权重集。它是非负半轴上的闭集，包含 $[0,1]$。在 $E$ 内，每个受支持的有限中心都满足 $G\ge D$。写

$$
R(S)=\{t\in S:\exists\,0\le a<t,\ (a,t)\cap S=\varnothing\}.
$$

[`Patterns.Weighted.LocalAxis.returns_iff`](Patterns/LocalShape.lean)对任意具有上述闭性和包含关系的集合成立。若两个失效点之间有一个有效点，取闭集内右侧的第一个点就能找到一次恢复。[`Patterns.Weighted.LocalAxis.initial_iff`](Patterns/LocalShape.lean)给出单段判据，即 $R(E)=\varnothing$。

<a name="table"></a>

## 什么时候存在有限表？

取 $j$ 为首个保留的奇数得分。用 $C$ 表示一阶修正允许的范围。若 $j>P$，则 $C=[0,W]$，其中 $W$ 是[一阶修正的唯一正根](Axis.zh-CN.md)。其余情形 $C=[0,\infty)$。用 $F_N(z)$ 表示存在一个串长 $n\le N$ 的中心严格失效，即有正支持且 $G<D$。在集合 $S$ 上，一张正确的表满足

$$
\forall z\in S,\qquad z\in E\quad\Longleftrightarrow\quad z\in C\ \land\ \neg F_N(z).
$$

**唯一的检测条件。** 在任意有效点的任意一侧，若 $C$ 内有任意靠近该点的失效权重，就能找到任意靠近该点的失效例子，其模式参数 $p$ 和得分 $k$ 共同有界。界可依赖点和方向，串长不受限。下面的等价和蕴含均由 Lean 证明。

| 已知或目标 | Lean 结论 |
|---|---|
| 任意正整数 $P,K$ | [`Patterns.Weighted.LocalAxis.compact_iff`](Patterns/LocalCompact.lean)把检测条件与每个紧集都有一张正确的表联系起来，两者等价。 |
| 另有 $j>P$ | [`Patterns.Weighted.LocalAxis.global_iff`](Patterns/LocalCompact.lean)把检测条件与整个权重轴共用一张表联系起来，两者等价。 |
| 已有全轴表 | [`Patterns.Weighted.LocalAxis.Table.pieces`](Patterns/LocalPieces.lean)给出有限个代数分点。每个开区间内真值不变，分点本身单独检验。 |
| 只知道有限列控制最优值 | [`Patterns.Weighted.LocalAxis.Rectangles.detects`](Patterns/LocalApplications.lean)使用[有限列能严格改进表外反例的条件](Bulk.zh-CN.md#columns)推出检测条件。 |

**关键在根的左侧。** [`Patterns.Weighted.LocalAxis.strict_near`](Patterns/LocalUniform.lean)在任一有效点 $t$ 附近，对给定的 $p,k$ 界及 $z\ne t$、$z\in C$，证明全部充分长串都严格通过。即使 $t=W$ 且二阶项为零也成立。把目标列相对列极限的差乘以 $n$，它在根处非负，在根附近关于权重的斜率严格为负，见[`Patterns.Weighted.LocalAxis.strict_root`](Patterns/LocalRoot.lean)。因此[`Patterns.Weighted.LocalAxis.witness`](Patterns/LocalWitness.lean)能从反复出现的有界列中提取一个固定的有限中心。它在该点取等，并在该侧整个小区间失效。

[`Patterns.Weighted.LocalAxis.unbounded_iff`](Patterns/LocalTrace.lean)给出另一种情形。若一个恢复点没有这样的固定见证，则从左边靠近它时，所有失效中心的 $n$ 和 $\max(p,k)$ 都一致趋于无穷。

<a name="probe"></a>

## 给定一张表后，怎样检验？

1. **列出候选点。** 保留正支持、$n\le N$、$p+2\le n$、$k\le 2n$ 的中心。四种方向各自只需一种拆分，见[`Patterns.Weighted.LocalAxis.cuts_iff`](Patterns/LocalSplit.lean)和[`Patterns.Weighted.LocalAxis.bounded_iff`](Patterns/LocalSplit.lean)。取所有满足 $G(t)=D(t)$ 的非负权重的并集 $A_N$。这一步保留在其他中心处失效的取等点。
2. **每点左边取一个有理数。** 给 $t\in A_N$ 选 $0<q_t<t$，使 $[q_t,t)$ 不含 $A_N$ 中的点。[`Patterns.Weighted.LocalAxis.probes`](Patterns/LocalProbe.lean)证明总可选取。[`Patterns.Weighted.LocalAxis.Probe.failure`](Patterns/LocalProbe.lean)证明 $F_N$ 在此区间不变。任何变号都要经过实际取等点。
3. **标记恢复。** 只保留满足下式的 $t$。若检验窗口为 $[0,U]$，还要求 $t\le U$。

$$
t\in C,\qquad \neg F_N(t),\qquad F_N(q_t).
$$

[`Patterns.Weighted.LocalAxis.Table.probe_iff`](Patterns/LocalFinite.lean)证明这些标记恰好给出恢复点。[`Patterns.Weighted.LocalAxis.Table.test`](Patterns/LocalFinite.lean)适用于 $U\ge1$，[`Patterns.Weighted.LocalAxis.Table.full_test`](Patterns/LocalFinite.lean)适用于全轴。**标记至多一个，恰好等价于至多两个闭区间。** 在上一式中，只检查左边而不要求右边也有效，所以能计入单点和右端点。作为对照，若 $E=[0,1]\cup\{2\}$，则 $R(E)=\{2\}$，截在 $1$ 时标记为空。

| 上界 | 依据 |
|---|---|
| 至多 $8N^3$ 项比较 | [`Patterns.Weighted.LocalAxis.test_count`](Patterns/LocalCount.lean)分别记录两个方向位、模式参数、串长和得分。 |
| $\#A_N\le24N^3(2N+1)$ | [`Patterns.Weighted.LocalAxis.cuts_count`](Patterns/LocalCount.lean)利用[单个中心至多有 $3(k+1)$ 个取等权重](Contacts.zh-CN.md#bounds)。 |
| $t>1$，且 $t$ 为代数数 | [`Patterns.Weighted.LocalAxis.cuts_algebraic`](Patterns/LocalCuts.lean)对全部候选点成立。若 $P\ge2$，由[`Patterns.Weighted.LocalAxis.cuts_degree`](Patterns/LocalCuts.lean)知次数小于 $N$。 |

这些界只计数比较项和权重。定理要求先证明表对所选范围正确。它没有给出一般参数的可用串长界，也没有实现代数根隔离器。

<a name="transfer"></a>

## 只排除新增的恢复点

对 $1\le P\le55$，保留原来的 $D$，先取 $S=C\cap E_+$，其中 $E_+$ 只比较实际 $p\ge55$ 的中心。于是 $E\subseteq S$。[`Patterns.Weighted.LocalAxis.two_intervals`](Patterns/LocalTwo.lean)在下面三项输入下证明至多两段。

| 输入 | 需要验证的内容 |
|---|---|
| [长模式子族](Patterns/AxisRecovery.lean) | 在 $C$ 内，$E_+$ 包含全部权重，或由 $z\le u$ 或 $v\le z$ 刻画，$0<u<v$。 |
| [短模式接触](Patterns/LocalRestore.lean) | 只在 $t\in E$ 检查。任一固定的 $p<55$ 取等中心在左侧足够近时通过。邻域可以因中心而异。 |
| [高得分](Patterns/LocalRestore.lean) | 对每个 $t\in E$ 和固定的 $P\le p<55$，在左侧足够近的 $S$ 内，所有充分高的得分都通过。 |

[`Patterns.Weighted.LocalAxis.no_new_return`](Patterns/LocalRestore.lean)证明后两项蕴含 $R(E)\subseteq R(S)$。若存在间隙，则[`Patterns.Weighted.LocalAxis.return_iff`](Patterns/LocalTwo.lean)表明，第二段出现当且仅当 $v\in E$，且起点只能为 $v$。这条路线只判定区间数和恢复点。[原来的分解](Axis.zh-CN.md#reduction)还描述了初段如何截住整个长模式子族。

**若只给前两项。** [`Patterns.Weighted.LocalAxis.counterexample`](Patterns/LocalObstruction.lean)表明，第三段将迫使某个固定 $p<55$ 在新增恢复点的左侧反复失效。附近每个失效中心的得分和串长都必须趋于无穷。[密度估计](Bulk.zh-CN.md#side)进一步说明在高得分尾界下，这种现象要求什么条件。以上解析输入仍要另证。

<a name="check"></a>

## 复算

[专项测试](LocalAxisTest.lean)核对孤立点、空候选表、全轴判据和发散的最短反例。[公理审计](README.md#what-the-audit-checks)覆盖所有公开定理。

~~~sh
lake build
lake env lean LocalAxisTest.lean
lake env lean BulkTest.lean
lake env lean InventoryTest.lean
python3 -B -E -S -X utf8 ../two-run/check_index.py
~~~
