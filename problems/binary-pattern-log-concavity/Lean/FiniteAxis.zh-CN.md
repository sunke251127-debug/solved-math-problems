# 双区间的两张有限表

[English](FiniteAxis.md) · [模型](Axis.zh-CN.md#model) · [短串定理](ShortWords.zh-CN.md) · [给定截断的检验](LocalAxis.zh-CN.md#probe) · [Lean 导航](README.md#critical)

**Lean 证明的等价式。** 固定正整数 $P,K$。权重 $z$ 有效，是指所有模式参数 $p\ge P$、中心得分 $k\ge K$ 和串长 $n$ 的正支撑中心都满足 $G\ge D$。设有效集为 $E$。取整数 $0\le M\le N$。在 $[0,U]$ 上考察以下交替。

| $0\le a<b<c<d\le U$ | 要查的表 | 条件 |
|---|---|---|
| $a,c$ | 串长至 $M$ | 各有一个严格失效的中心。两者可以不同 |
| $b,d$ | 串长至 $N$ | 两处都没有严格失效的中心 |

记这样的四点存在为 $A(P,K,M,N,U)$。[`Patterns.Weighted.FiniteAxis.criterion`](Patterns/FiniteAxisCriterion.lean) 给出以下结论，其中 $\#\pi_0$ 记连通分支数。

$$
 \#\pi_0(E)\le2
 \quad\Longleftrightarrow\quad
 \forall M\ \exists N\ge M,\quad \neg A(P,K,M,N,M).
$$

**量词不能省略。** 两张表都只用有限串，无须先有统一有效的串长上界。若 $E$ 有第三段，[`Patterns.Weighted.FiniteAxis.persists`](Patterns/FiniteAxisCriterion.lean) 证明只要 $M$ 充分大，对每个 $N$ 都能找到交替。反向由紧性和有限取样得到。[`Patterns.Weighted.FiniteAxis.clears`](Patterns/FiniteAxisCriterion.lean) 甚至允许把 $U$ 与 $M$ 分开。一个给定的 $M,N$ 通过只证明该次检验。完整的[全参数论证](../two-run/critical-function/25-axis.md)仍使用外部分析与区间证书。

<a name="box"></a>

## 1　每个检验只需有限多个参数

一个正支撑中心若有 $G\le D$，额外模式必须放得进串，且得分 $k+1$ 处的计数必须为正。[`Patterns.Weighted.FiniteAxis.upper_row`](Patterns/FiniteAxisSupport.lean)、[`Patterns.Weighted.FiniteAxis.short_support`](Patterns/FiniteAxisSupport.lean) 和 [`Patterns.Weighted.FiniteAxis.triangle`](Patterns/FiniteAxisTriangle.lean) 进一步给出

$$
 p+2\le n,\qquad
 \begin{cases}
 3(k+1)\le2n & p=1,\\
 2(k+1)\le n,\quad 2k+p\le n+4 & p\ge2.
 \end{cases}
$$

最后一项来自[`Patterns.Weighted.FiniteAxis.row_const`](Patterns/FiniteAxisTriangle.lean)。一次额外命中用跨度 $p$ 代替两个普通步。若最小邻项 $k-1$ 也放不下这个替换，三个计数全等于零权重时的计数，必定严格通过。由 [`Patterns.Weighted.FiniteAxis.Mixed.small`](Patterns/FiniteAxisUniversal.lean)，只需枚举

$$
 1\le P\le M-2,\qquad
 1\le K\le
 \begin{cases}
 \lfloor 2M/3\rfloor-1 & P=1,\\
 \min\{\lfloor M/2\rfloor-1,\lfloor (M+4-P)/2\rfloor\} & P\ge2.
 \end{cases}
$$

记这些参数对组成的集合为 $B_M$。当所有参数都没有交替时称这对表通过。[`Patterns.Weighted.FiniteAxis.universal_iff`](Patterns/FiniteAxisUniversal.lean) 和 [`Patterns.Weighted.FiniteAxis.universal_counts`](Patterns/FiniteAxisUniversal.lean) 证明，全参数双区间命题等价于对每个 $M$ 都能找到**同一个** $N\ge M$ 让整个 $B_M$ 通过。[`Patterns.Weighted.FiniteAxis.Cleared.mono`](Patterns/FiniteAxisUniversal.lean) 保证减小 $M$ 或增大 $N$ 都保持通过。[`Patterns.Weighted.FiniteAxis.cofinal`](Patterns/FiniteAxisUniversal.lean) 允许只验证无上界的一列规模。

<a name="sample"></a>

## 2　有限取样怎样保留单点

固定 $P,K$。把串长至 $L$ 的严格失效集记为 $F_L$。在正权重轴上，支撑不变，清除正分母后只需判断整数多项式的符号。各中心的失效集都是开集。接触候选点是各中心取等处，见[有限接触数界](LocalAxis.zh-CN.md#probe)。

1. 在每个 $M$ 表候选点左边，取与它之间没有其他候选点的一个正有理数。仅保留失效者。
2. 在 $N$ 表候选点本身检验通过性，只保留不超过 $U$ 的通过点。
3. 对每个保留的有理数，找它右侧第一个保留的通过点。找不到就跳过。对所选通过点去重，得到标记集 $R_{M,N}(U)$。

[`Patterns.Weighted.FiniteAxis.sample_iff`](Patterns/FiniteAxisPairs.lean) 与 [`Patterns.Weighted.FiniteAxis.marks_eq`](Patterns/FiniteAxisSlots.lean) 证明这个做法等价于找出 $F_N$ 的所有开区间分支，选择那些与 $F_M$ 相交且右端点不超过 $U$ 的分支，并标记其右端点。两段开区间若仅有端点相接，必须保留中间的通过单点。例如 $(1,\sqrt2)\cup(\sqrt2,3)$ 的两个右端点都要查。[`Patterns.Weighted.FiniteAxis.marks_iff`](Patterns/FiniteAxisMarks.lean) 与 [`Patterns.Weighted.FiniteAxis.marks_bound`](Patterns/FiniteAxisSlots.lean) 给出

$$
 \neg A(P,K,M,N,U)\ \Longleftrightarrow\ |R_{M,N}(U)|\le1,\qquad
 |R_{M,N}(U)|\le24M^3(2M+1).
$$

<a name="limit"></a>

## 3　为什么要先增加复核长度

保持 $M,U$ 不变，增加 $N$，两段失效区间可能合并，标记也可能越过右界，标记总数不会增加。反过来，保持 $N$ 不变时，增加 $M$ 或 $U$ 不会减少标记。见 [`Patterns.Weighted.FiniteAxis.fewer`](Patterns/FiniteAxisMonotone.lean)、[`Patterns.Weighted.FiniteAxis.more`](Patterns/FiniteAxisMonotone.lean)。

称 $t\in E$ 为恢复点，若它的紧左侧有一段非空失效区间。保留不超过 $U$ 且前一空隙中已有 $M$ 表失效见证的真实恢复点。[`Patterns.Weighted.FiniteAxis.exact_count`](Patterns/FiniteAxisExact.lean) 证明所有充分大的 $N$ 都给出它们的准确个数。[`Patterns.Weighted.FiniteAxis.positions`](Patterns/FiniteAxisPositions.lean) 还证明对任意 $\varepsilon>0$，从某个长度起可以按顺序一一匹配，真实点 $t$ 对应的表中标记在 $(t-\varepsilon,t]$ 内。

证明的关键在于 [`Patterns.Weighted.FiniteAxis.probe_intervals`](Patterns/FiniteAxisExact.lean)。两个固定的有理失效点之间若没有有效权重，这个闭区间会被有限多个失效邻域覆盖。对有限取样中的全部点对以及最右端同时应用，就能防止临时通过点长期分隔同一个真实空隙。

| 想判断的性质 | 对每个 $M$ 能否找到 $N\ge M$ 使得 | 定理 |
|---|---|---|
| 只有一段 | $R_{M,N}(M)=\varnothing$ | [`Patterns.Weighted.FiniteAxis.initial_criterion`](Patterns/FiniteAxisCount.lean) |
| 至多两段 | $\lvert R_{M,N}(M)\rvert\le1$ | [`Patterns.Weighted.FiniteAxis.count_criterion`](Patterns/FiniteAxisMarks.lean) |
| 至多 $r$ 个恢复点 | $\lvert R_{M,N}(M)\rvert\le r$ | [`Patterns.Weighted.FiniteAxis.count_all`](Patterns/FiniteAxisCount.lean) |

若真实恢复点有限，[`Patterns.Weighted.FiniteAxis.eventually_exact`](Patterns/FiniteAxisCount.lean) 给出先让 $N$ 充分大、再增大 $M$ 的最终准确计数。若无限，[`Patterns.Weighted.FiniteAxis.unbounded`](Patterns/FiniteAxisCount.lean) 证明每个固定上界最终都会被超过。

<a name="check"></a>

## 4　复算一个有限范围

在本目录运行 [Lean 测试](FiniteAxisTest.lean)，再到 [critical-function](../two-run/critical-function/README.zh-CN.md) 运行纯 Python 的独立检查。

~~~sh
lake build
lake env lean FiniteAxisTest.lean
cd ../two-run/critical-function
python3 -B -E -S -X utf8 check_alternation.py
python3 -B -E -S -X utf8 alternation.py 1 2 8 8 --upper 14 --details
python3 -B -E -S -X utf8 universal_tables.py 24
~~~

[按参数检查](../two-run/critical-function/alternation.py)的四个整数依次为 $P,K,M,N$，权重上限默认为 $M$。[共享计数](../two-run/critical-function/universal_tables.py)先检查 $M=N$，可以用 `--through` 指定进一步增大复核长度的上限。[`Patterns.Weighted.FiniteAxis.monotone`](Patterns/FiniteAxisOrder.lean) 允许复用每个中心的比较，在较强的参照下已经通过时跳过较弱的比较。

| $M=N=U$ | 候选参数对 | 有失效的参数对 | 有标记的参数对 |
|---:|---:|---:|---:|
| 24 | 174 | 14 | 0 |
| 50 | 698 | 34 | 0 |
| 100 | 2,656 | 80 | 0 |
| 150 | 5,865 | 120 | 0 |

上表为独立复算。程序用[整系数多项式与有理隔离区间](../two-run/critical-function/interval_roots.py)处理开区间，重根和公共端点要用精确运算判定。[测试](../two-run/critical-function/check_alternation.py)另从二进制串直接枚举。Lean 内核另行证明了[串长至 15 的全权重结论](ShortWords.zh-CN.md)。不能由上表推出任意串长的有效集只有一段。
