# 密度何时降到 1？哪些得分可以排除？

[English](Barrier.md) · [模型与参照](Axis.zh-CN.md#model) · [紧集上的最小值](Bulk.zh-CN.md) · [整数搜索](IntegerSearch.zh-CN.md) · [Lean 导航](README.md#critical)

**先看两个数。** 权重不超过 $1187190.2024$ 时，任何半径、任何模式的连续密度都严格大于 $1$。权重到 $1187190.20276$ 时，额外模式长度 $57$ 已经能使密度严格低于 $1$。这两个结论只用连续密度公式。要把它们用于有限串，最后还需要一条[高得分估计](#tail)。

[临界值](#contact) · [下界证明](#cost) · [上界证书](#witness) · [得分范围](#region) · [整数结论和前提](#tail)

<a name="contact"></a>

## 1　首次接触和真正的下降

固定正整数 $P,K$。对额外模式长度 $p+2$，取 $p\ge P$，原始权重 $z>0$，生成函数半径 $0<x<1$。用[字面计数的极限生成函数比](Patterns/DensitySharp.lean)的两个对数导数定义 $H_p=\mu^2/V$。记

$$
h_P(z)=\min\bigl(\{1\}\cup\{H_p(x,z):p\ge P,\ 0<x<1\}\bigr).
$$

**固定长度。** [长度界](Patterns/DensityLength.lean)排除了 $p\le13$。每个 $p\ge14$ 有唯一的临界权重 $Z_p$。下表的等价关系见 [`Patterns.Density.Barrier.fixed`](Patterns/BulkCritical.lean)。

| 权重 | 等价条件 |
|---|---|
| $z<Z_p$ | 所有半径上 $H_p(x,z)>1$ |
| $z=Z_p$ | $1$ 是实际取到的最小值 |
| $z>Z_p$ | 某个半径上 $H_p(x,z)<1$ |

**允许任意长度。** [`Patterns.Density.Barrier.firstWeight_min`](Patterns/BulkGlobal.lean) 和 [`Patterns.Density.Barrier.bulk_eq`](Patterns/BulkGlobal.lean) 给出

$$
Z_{\ge P}=\min_{p\ge\max(P,14)}Z_p,\qquad
h_P(z)=1\ \Longleftrightarrow\ z\le Z_{\ge P}.
$$

在临界点，[`Patterns.Density.Barrier.touch`](Patterns/BulkFirst.lean) 保证有实际的模式和半径取到 $1$。越过临界点，$h_P$ [严格下降](Patterns/BulkDescent.lean)。临界权重的唯一性不要求最优半径或长度唯一。

**为什么能越过临界点？** 令 $U=x(1-x^p)/(1-x)$，固定 $e=U/\sqrt{U^2+4zx^p}$。若 $H_p\le1$，则在更大权重下总能[在更小半径处保持同一个分数](Patterns/BulkTransport.lean)。由 [`Patterns.Density.Barrier.gap_order`](Patterns/BulkOrder.lean)，$\mu^2-V$ 严格减小，且 $\mu$ 不增。因此密度[严格减小](Patterns/BulkDescent.lean)。另一方面，[`Patterns.Density.Barrier.compact_hit`](Patterns/BulkPatch.lean) 把有界权重内能达到任意给定水平 $h\le1$ 的集合写成有限个紧集的并。只要该水平能达到，就有[最小的达到权重](Patterns/BulkFirst.lean)。这些结论也适用于任意指定的模式参数集合。

<a name="cost"></a>

## 2　下降越深，权重的下界越大

[`Patterns.Density.Barrier.depth_bound`](Patterns/BulkBarrier.lean) 对 $d\ge0$ 证明

$$
B(p)=72p^2\exp(70/p+800/p^2),\qquad
(1+d)H_p(x,z)\le1\ \Longrightarrow\ z>B(p)\exp(5.89d).
$$

在允许的整数中，[`Patterns.Density.Barrier.window_le`](Patterns/BulkWindow.lean) 用 $p=\max(51,P)$ 给出 $B$ 的最小值。记该值为 $L_P$。[`Patterns.Density.Barrier.million`](Patterns/BulkMillion.lean)、[`Patterns.Density.Barrier.rational`](Patterns/BulkMillion.lean) 和 [`Patterns.Density.Barrier.words_strict`](Patterns/BulkMillion.lean) 给出易用的界

$$
L_P>10^6,\qquad L_P\ge72(P+35)^2+145800,\qquad
0<z\le L_P\ \Longrightarrow\ H_p(x,z)>1.
$$

<details>
<summary>下界中的常数从哪里来？</summary>

**保留截断误差。** 记 $R=x^p/(1-x^p)$，$M=1/(1-x)-pR$。由 [`Patterns.Density.Barrier.balance`](Patterns/BulkBalance.lean)，

$$
\begin{aligned}
\mu^2-V={}&(1+e)e^2M^2+(1+e)(1+p(1-e^2))M\\
&-(1-e)(e^2+2e-1)p^2/4+(p+1+e)pR.
\end{aligned}
$$

**把深度放入不等式。** 取 $y=p/M$，$a=y(1-e)/(1+e)$，$s=1/p$。由 [`Patterns.Density.Barrier.mean_square`](Patterns/BulkReserve.lean)，$\mu^2\ge(1+e)^2(1-e)pM$。在上式左边加上 $d\mu^2$，利用和仍非正以及最后一项为正，整理得 [`Patterns.Density.Barrier.reserve`](Patterns/BulkReserve.lean)。

$$
8+\frac2a+2a+\frac{a^2}y+\frac{2a}{y^2}
  +\left(4+\frac{2y}a+\frac{2a}y\right)s+8d<y+\frac4y.
$$

**估计半径。** [`Patterns.Density.Barrier.Budget.lower`](Patterns/BulkScale.lean) 推出 $y>11.656+26s$。令 $Y=p(1-x)$，由 $(y-Y)(x^{-p}-1-Y)=Y^2$ 和指数函数下界得到 [`Patterns.Density.Barrier.close`](Patterns/BulkOmission.lean)，即 $y-Y\le1/450$。把对数展开到第五项，结合 $U\ge xM$，由 [`Patterns.Density.Barrier.penalty_le`](Patterns/BulkMass.lean) 和 [`Patterns.Density.Barrier.mass`](Patterns/BulkMass.lean) 得

$$
z\ge p^2\frac{a}{y(y-a)^2}
  \exp\bigl(y-1/450+44.5s+640s^2+6700s^3\bigr).
$$

**合并。** 在 $(y,a)=(12,0.68)$ 对指数前的分式作[下估计](Patterns/BulkAnchor.lean)。对上面的不等式配平方，由 [`Patterns.Density.Barrier.Reserve.cost`](Patterns/BulkSquare.lean) 得

$$
8.0035+28.3s-82s^2+5.89d\le0.73998y+0.17667a-0.68/a.
$$

由 $2.8-242s+6700s^2>0$ 吸收三次项，再用 [`Patterns.Density.Barrier.Reserve.estimate`](Patterns/BulkEstimate.lean)。以上小数都是精确的有理数。

</details>

<a name="witness"></a>

## 3　用有理数检查上界

若在试探半径 $x$ 处有 $\mu^2-V\le0$，且下式成立，那么 [`Patterns.Density.Barrier.upper_test`](Patterns/BulkWitness.lean) 给出 $Z_p<z$。原因是左边在零处为正，故有更小的半径实现所选的 $e$，此时密度严格低于 $1$。

$$
(1-e^2)(1-x^p)^2-4e^2zx^{p-2}(1-x)^2<0.
$$

- [`Patterns.Density.Barrier.fifty_five`](Patterns/BulkWitness.lean) 取 $p=55$，$x=0.77431075$，$e=0.87256908170515$ 和 $z=1187190.20276$。[`Patterns.Density.Barrier.small_bracket`](Patterns/BulkWitness.lean) 因而给出 $P\le55$ 时的 $L_P<Z_{\ge P}<1187190.20276$。
- 对 $p\ge300000$，取 $x=1-12.013/p$，$e=0.8925$。[`Patterns.Density.Barrier.test_powers`](Patterns/BulkBracket.lean) 给出 $1/164980\le x^p\le1/160000$。[`Patterns.Density.Barrier.bracket`](Patterns/BulkCritical.lean) 得到 $B(p)<Z_p<73p^2$，[`Patterns.Density.Barrier.tail_bracket`](Patterns/BulkGlobal.lean) 也给出所有更长模式的首次接触范围。

请区别两个整数。$51$ 使光滑下界最小。[用有理数逐项控制全部半径](Peak.zh-CN.md)得到真实的首次接触发生在 $55$，其次是 $56$。该证明也保留了随 $d$ 增长的指数因子。

为下面两节记 $L_P^*=\max(L_P,T_P)$。由[改进的下界](Patterns/PeakWindow.lean)，当 $p\ge P$、$d\ge0$ 且 $(1+d)H_p(x,z)\le1$ 时，有 $z>L_P^*\exp(5.89d)$。其中

$$
T_P=\begin{cases}
1187190.2024 & P\le55,\\
1187224.0945 & P=56,\\
1187300 & P\ge57.
\end{cases}
$$

<a name="region"></a>

## 4　参照与连续密度之间有多大余量？

记 $j$ 为不小于 $K$ 的最小奇数，$t=z/P^2$。沿用[参照的定义](Patterns/AxisWords.lean)，其中 $C_0=C_1=1$，$C_{i+2}=C_{i+1}+tC_i$。

$$
Q_i=\frac{i+1}{i+2},\qquad
O_i(t)=Q_i\left(1-\frac{(i+1)t^i}{C_i(t)^2}\right),\qquad
D=\min(Q_K,O_j(t)).
$$

**参数检验。** 如果存在奇数 $i\ge\max(K,89)$ 使 $((i+1)P)^2\le112.5L_P^*$，称条件 [Region](Patterns/BulkRegion.lean) 成立。[`Patterns.Density.Barrier.Region.test`](Patterns/BulkRegion.lean) 给出纯整数的充分条件

$$
(j+1)P\le\max(11556,90(P+35)).
$$

| 允许的参数 | 可以直接取 |
|---|---|
| 任意 $P$，$K\le89$ | $i=89$ |
| $P\le55$，$K\le209$ | $i=209$ |
| $P=1$，$K\le11555$ | $i=11555$ |

**结论。** 若上述条件成立，[`Patterns.Density.Barrier.margin`](Patterns/BulkMargin.lean) 对所有正权重给出同一个相对余量。对于任意 $P,K$，在 $0<z\le L_P^*$ 上也有此结论。

$$
\delta_K=\frac{1}{\max(10000,K+3)},\qquad D<(1-\delta_K)h_P(z).
$$

**证明思路。** 当 $h_P=1$ 时，用 $D\le Q_K$。否则取到最小值，令 $d=1/h_P-1$，$m=i+1$，$r=m/\sqrt t$。下界给出 $m^2\exp(5.89d)\le112.5t$。由 [`Patterns.Density.Barrier.odd_loss`](Patterns/BulkRate.lean) 得 $t^i/C_i(t)^2\ge4\exp(-r)$。在 $m\ge90$ 时，[`Patterns.Density.Barrier.wide`](Patterns/BulkWide.lean) 给出

$$
d+0.0002-1/m<(1+d)m\cdot4\exp(-r).
$$

因此 $(1+d)O_i(t)<0.9999$。再用[所有允许奇数列的上界](Patterns/FiniteAxisOrder.lean) $D\le O_i(t)$，就得到 [`Patterns.Density.Barrier.Region.dip`](Patterns/BulkSeparation.lean)。这一比较只涉及连续密度和参照。

<a name="tail"></a>

## 5　回到整数串还需要什么？

以下将 $U$ 用作权重上界。假定 Region 成立或 $U\le L_P^*$。对每个 $z\in[1,U]$ 和每个符合参数、中心计数为正且得分 $k>J$ 的中心 $c$，只需这一条 [Tail](Patterns/BulkTail.lean) 估计

$$
G_c(z)\ge(1-\delta_K)h_P(z).
$$

这是**外部假设**。只需控制这一种误差。[解析证明](../two-run/envelope-effective.md)给出高得分控制，导出这条估计的过程尚未在 Lean 中完成。权重不超过 $1$ 的部分已有[无条件证明](Patterns/AxisWords.lean)。给定上述输入，下面的结论覆盖整个 $[0,U]$。

- [`Patterns.Density.Barrier.locate`](Patterns/BulkCases.lean) 把所有 $G_c(z)\le D$ 限定在 $k\le J$、$p<\max(5,\lceil32(J+3)^2U\rceil)$。权重失效时也成立。
- [`Patterns.Density.Barrier.finite_test`](Patterns/BulkCases.lean) 用[逐列搜索表](IntegerSearch.zh-CN.md#search)判定成立性。[`Patterns.Density.Barrier.solve`](Patterns/BulkTail.lean) 用同一个 $J$ 求全局下确界并保留全部取等者。若只知道任意精度的尾界存在，则 [`Patterns.Density.Barrier.uniform_search`](Patterns/BulkTail.lean) 给出统一截断的存在性。
- [`Patterns.Density.Barrier.switches`](Patterns/BulkAxis.lean) 对 $0\le t<U$ 给出[无穷切换的充要条件](CriticalOrder.zh-CN.md#full)。这里 $t$ 表示待检验的原始权重。
- [`Patterns.Density.Barrier.two`](Patterns/BulkAxis.lean) 在 $P\le55$ 时把高得分部分接入[恢复点证明](LocalAxis.zh-CN.md)。此处只需对大于 $1$ 的每个有效权重分别提供截至该点的估计。长模式子族的区间结构和短模式的接触符号仍是独立假设。

[见回归用例](BarrierTest.lean)及 [GitHub Actions 的构建和公理审计](../../../.github/workflows/verify.yml)。
