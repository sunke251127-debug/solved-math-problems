# 什么时候必须无穷次切换最优串长？

[English](CriticalOrder.md) · [模型与参照](Axis.zh-CN.md#model) · [整数选点](IntegerSearch.zh-CN.md) · [Lean 导航](README.md#switches)

在[得分至 7 的例子](IntegerSearch.zh-CN.md#example)中，取 $P=2,K=4,z=35$。串长 $461$ 首次失效，串长 $913$ 才使间隙最小。若让权重下降到临界点，两个长度会怎样变？一共有多少次切换？短串恰好碰到基准时，还能预测谁最优吗？

[有限例外](#list) · [切换判据](#switch) · [长度与折点](#rates) · [全得分的前提](#full) · [复核](#check)

**结论。** 在任意固定得分范围内，只有从右侧趋近一个有效的一阶根，才可能需要无穷多个有理公式。此时只需考虑两组候选。第一组来自一张固定的有限表，第二组来自方向 IV 的长串。最短失效由两组中最先失效的长度决定，最优值取两组的较小值。以下 Lean 证明允许有限接触相切，也允许二阶修正为零。

取正整数 $P,K$，设 $j$ 是不小于 $K$ 的最小奇数。保留四个方向、所有 $p\ge P$、所有拆分和正支撑整数串长，只将中心得分限制为 $K\le k\le J$，其中 $j\le J$。记下确界为 $\Gamma_J$，基准为 $D$。中心 $d$ 含串长，列允许串长变化。$G_d<D$ 称为失效。一个权重有效当且仅当没有中心失效。

[从一阶根到整条权重轴](Ray.zh-CN.md#formula)给出共用一张有限表的全局判据，并解释为什么最优中心集合最终会固定。

<a name="list"></a>

## 1　把最短失效与最优值分开

设 $t>0$ 是方向 IV、$p=P,k=j$ 的一阶修正项的根。这样的根恰在 $j>P$ 时存在，且唯一。先假设 $\Gamma_J(t)=D(t)$。取所有在 $t$ 取等、又在某个紧右邻域内一直失效的中心，组成集合 $F_J$。

* [`Patterns.Weighted.CriticalOrder.early_table`](Patterns/CriticalOrderEarly.lean) 证明这批中心全部在权重 $t$ 的整数搜索表内。[`Patterns.Weighted.CriticalOrder.search_iff`](Patterns/CriticalOrderContacts.lean) 只检查表内的中心和有限取等处的右侧符号。每个固定中心的比较能化成有理系数多项式的符号。判据允许每个中心有各自的邻域。
* 设 $L(z)$ 是目标列长串中首次失效的长度，$M(z)$ 是其中最短的最优长度，$V(z)$ 是该列长串最小值。这里长串指 $n\ge N$，证明一次选定 $N$，对整个右邻域使用同一个界。

在同一个充分小的右邻域内，[`Patterns.Weighted.CriticalOrder.Switches.split`](Patterns/CriticalOrderEarly.lean) 给出全部失效中心，[`Patterns.Weighted.CriticalOrder.Split.least_iff`](Patterns/CriticalOrderEnvelope.lean) 给出最小值，[`Patterns.Weighted.CriticalOrder.Split.winners`](Patterns/CriticalOrderEnvelope.lean) 保留两组之间的并列。

$$
\begin{aligned}
\{d:G_d(z)<D(z)\}
 &=F_J\ \sqcup\ \{d:\mathrm{IV},\ p=P,\ k=j,\ n\ge L(z)\},\\
\Gamma_J(z)&=\min\big(\{V(z)\}\cup\{G_d(z):d\in F_J\}\big).
\end{aligned}
$$

如果 $F_J$ 非空，[`Patterns.Weighted.CriticalOrder.Split.first`](Patterns/CriticalOrderEnvelope.lean) 把最短失效定位在其中，且这些中心全都比 $L(z)$ 短。若 $F_J$ 为空，[`Patterns.Weighted.CriticalOrder.AtWeight.earliest`](Patterns/CriticalOrderFamily.lean) 和 [`Patterns.Weighted.CriticalOrder.AtWeight.winners`](Patterns/CriticalOrderFamily.lean) 给出最短失效和所有最优者。目标列的不同拆分给出相同的计数，每次说长度唯一都保留这些拆分。

<a name="switch"></a>

## 2　怎样判定无穷切换？

这里的无穷切换指在所看一侧的任何邻域内，都没有有限多个实系数有理函数可供逐点选择以表示下确界。每次使用的分母须非零。有限表允许在不同权重选不同公式。

[`Patterns.Weighted.CriticalOrder.band_left`](Patterns/CriticalOrderLocation.lean) 在每个正权重的左侧给出有限表。[`Patterns.Weighted.CriticalOrder.right_location`](Patterns/CriticalOrderLocation.lean) 把右侧的唯一可能性限制到前节所说的有效根。在这个根处，[`Patterns.Weighted.CriticalOrder.Switches.infinite_iff`](Patterns/CriticalOrderCriterion.lean) 给出充要条件

$$
 \forall\delta>0\quad\exists z\in(t,t+\delta)\quad
                  \forall d\in F_J,\qquad V(z)<G_d(z).
$$

这里要求严格胜过。若每个充分近的权重都有一个有限例外至少追平，最优值就可以用一个固定中心表示。判据只要求在任意小邻域里找到一个严格胜出的权重。若要每个充分大整数长度都有独自最优区间，[`Patterns.Weighted.CriticalOrder.Switches.beats_winners`](Patterns/CriticalOrderCriterion.lean) 给出的充分条件是整个紧右邻域都严格胜出。$F_J$ 为空时自动满足。

**为什么有限公式能归结为同一个中心？** 只要右侧每个权重都取到最小值，[`Patterns.Weighted.CriticalOrder.Literal.formulas_iff`](Patterns/CriticalOrderFormula.lean) 就对任意指定的中心族成立。固定一个有理公式，它与某个中心的间隙若只在孤立点相等，交叉相乘得到的非零多项式只有有限多个根。中心可数，可以在每个开区间内避开这些例外。对恒等的公式各选[一个代表](Patterns/JointRational.lean)。由连续性补回例外权重，再用有限多个中心之间的多项式比较固定次序。全得分形式见 [`Patterns.Weighted.CriticalOrder.global_formulas`](Patterns/CriticalOrderFormula.lean)。

<a name="rates"></a>

## 3　长串的整数切换和极限

本节只要求目标列在根处的每个合法串长都通过。[`Patterns.Weighted.CriticalOrder.positive_order`](Patterns/CriticalOrderSign.lean) 从[排除恒等尾部](IntegerSearch.zh-CN.md#constant)推出首个非零修正项存在且为正。设它是 $b/n^r$，一阶修正系数随权重变化的斜率为 $-a$。Lean 中的阶数参数是 $e=r-1$。令

$$
 2\le r\le2(j+1),\qquad a,b>0,\qquad
 s=(z-t)^{1/e},\qquad H=(rb/a)^{1/e}.
$$

[`Patterns.Weighted.CriticalOrder.Leading.expansion`](Patterns/CriticalOrderExpansion.lean) 比较长度 $n$ 与极限，再比较 $n$ 与 $n+1$。令 $u=1/n$，$v=u/(1+u)$，分别除以 $u$ 和 $u-v$。两个检验都精确写成

$$
 u^e B(z,u)-(z-t)A(z,u),\qquad A(t,0)=a,\qquad B(t,0)\in\{b,rb\}.
$$

两个 $B(t,0)$ 依次为 $b$ 和 $rb$。在所需的正数范围，取正的 $e$ 次根，比较 $u B^{1/e}$ 与 $s A^{1/e}$。由此恢复简单的过零比较。[`Patterns.Weighted.CriticalOrder.switches`](Patterns/CriticalOrderSwitches.lean) 同时构造首次失效阈值 $v_n$ 与相邻长度交点 $w_n$，以下都用原权重。在足够靠近根的右侧

$$
 \begin{aligned}
 L(z)&=\min\{n\ge N:v_n<z\},&
 M(z)&=\min\{n\ge N:w_n\le z\},\\
 sL(z)&\longrightarrow (b/a)^{1/e},&
 sM(z)&\longrightarrow H,\\
 \frac{M(z)}{L(z)}&\longrightarrow r^{1/e},&
 \frac{V(z)-D(z)}{s^r}&\longrightarrow-\frac{ea}{rH}.
 \end{aligned}
$$

在 $(w_{n+1},w_n)$ 上只有 $n+1$ 最优。在 $w_n$ 处只有 $n,n+1$ 两个长度最优。由 [`Patterns.Weighted.CriticalOrder.Switches.chosen_ratio`](Patterns/CriticalOrderCounts.lean) 并列时任选一个都不影响比例极限。最优值极限见 [`Patterns.Weighted.CriticalOrder.Switches.value_rate`](Patterns/CriticalOrderValue.lean)。当 $r=2$ 时比例为 2，可继续读[取整误差](Turning.zh-CN.md#rates)。此证明允许 $r>2$，未给出这种整数参数实例。[排除二阶消失的分析论证](../two-run/critical-function/04-rigidity.md)未用作 Lean 前提。

**折点和间距。** 两个序列严格递减到根。由 [`Patterns.Weighted.CriticalOrder.Switches.fail_spacing`](Patterns/CriticalOrderRates.lean) 和 [`Patterns.Weighted.CriticalOrder.Switches.swap_spacing`](Patterns/CriticalOrderRates.lean)，

$$
 n^r(v_n-v_{n+1})\longrightarrow eb/a,\qquad
 n^r(w_n-w_{n+1})\longrightarrow erb/a.
$$

[`Patterns.Weighted.CriticalOrder.Switches.next_slope`](Patterns/CriticalOrderSlopes.lean) 证明交点处相邻曲线的导数差乘以 $n(n+1)$ 趋于 $-a$。[`Patterns.Weighted.CriticalOrder.Switches.description`](Patterns/CriticalOrderCorners.lean) 证明 $V$ 连续且仅在这些交点不可微。取足够大的 $q$，由 [`Patterns.Weighted.CriticalOrder.Switches.count`](Patterns/CriticalOrderCounts.lean)，对 $t<z\le w_q$，半开区间 $(z,w_q]$ 恰有 $M(z)-q$ 个折点。

<a name="full"></a>

## 4　哪些结论可以用于全部得分？

**有限列覆盖**要求在所看的一侧，用固定有限多列匹配或改进每个严格失效的值，每列仍允许所有串长。有左覆盖时，[`Patterns.Weighted.CriticalOrder.global_left`](Patterns/CriticalOrderTransfer.lean) 给出有限多个左侧公式。有右覆盖时，[`Patterns.Weighted.CriticalOrder.global_switching_iff`](Patterns/CriticalOrderSwitching.lean) 给出如下充要条件。右侧需要无穷多个公式，当且仅当 $t$ 是全局有效的一阶根，并且

$$
 \forall d,\quad G_d(t)=D(t)\ \Longrightarrow\quad
 \forall\delta>0\quad\exists z\in(t,t+\delta),\qquad V(z)<G_d(z).
$$

这里只取符合参数和支撑条件的中心。不同中心可以选择不同的权重。[`Patterns.Weighted.CriticalOrder.Switches.global_envelope`](Patterns/CriticalOrderCover.lean) 还给出等价的有限例外版本，得分上限由覆盖决定。[`Patterns.Weighted.CriticalOrder.two_sides`](Patterns/CriticalOrderLocal.lean) 只用一个包含该点的高得分尾界和该点的[密度改进](Bulk.zh-CN.md)就能推出两侧的覆盖。这两项估计仍须另证。

若最短失效长度趋于无穷，还可逐项区分下列条件。每项都指某个紧右邻域。

| 想要的结论 | 精确条件 | Lean |
|---|---|---|
| $V$ 给出全局最小值 | 有有限列覆盖 | [`Patterns.Weighted.CriticalOrder.Switches.cover_iff`](Patterns/CriticalOrderGlobal.lean) |
| 目标列的最优者已列全所有并列 | 已有覆盖时，全部最优中心的模式参数和得分有界 | [`Patterns.Weighted.CriticalOrder.Switches.winners_iff`](Patterns/CriticalOrderGlobal.lean) |
| 目标列中从 $L(z)$ 起的长串恰为所有失效中心 | 所有失效中心的得分有界 | [`Patterns.Weighted.CriticalOrder.Switches.failures_iff`](Patterns/CriticalOrderGlobal.lean) · [`Patterns.Weighted.CriticalOrder.limited_iff`](Patterns/CriticalOrderBounds.lean) |

<a name="check"></a>

## 5　如何复核

在本目录中运行。[专项用例](CriticalOrderTest.lean)固定了上面的量词和并列约定。[完整公理核对](README.md#what-the-audit-checks)另可逐条运行。本文的公式切换判据与[双区间定理](../two-run/critical-function/25-axis.md)中的成立区间数是两个问题。

~~~sh
lake build
lake env lean CriticalOrderTest.lean
python3 check_axioms.py --batch
~~~
