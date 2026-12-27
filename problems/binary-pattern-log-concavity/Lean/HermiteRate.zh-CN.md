# 三步比较的归一化损失能有多大？

[English](HermiteRate.md) · [高分估计](../two-run/global-tail.md#hermite-rate) · [示例](HermiteRateTest.lean)

对 $a>0$ 约定 $E_{-1}=0$，定义两种 [Hermite 极限](../two-run/hermite.md)

$$
E_m=[t^m]\exp(at+t^2),\qquad B_m^{(0)}=E_m,\qquad B_m^{(1)}=E_{m-1}+2aE_m.
$$

取 $m\ge3$，令 $B=B^{(\epsilon)}$，考察带符号的归一化损失

$$
L_\epsilon(m,a)=4a^2\frac{B_{m-3}B_{m+3}-B_m^2}{B_m^2}.
$$

<a name="peaks"></a>
## 1　遍历全部指标的锐界

| 情况 | 上确界 | 能逼近上确界的指标 | 其余指标的上确界 |
|---|---|---|---|
| 无边界修正，$\epsilon=0$ | $2/3$ | $m=3,5$ | $3/5$，对应 $m=7$ |
| 有边界修正，$\epsilon=1$ | $40/147$ | $m=10$ | $15/56$，对应 $m=12$ |

表中每个上确界在 $a>0$ 时都是严格上界。允许指标随序列改变，损失趋于上确界的**充要条件**仍是 $a\to0^+$，且从某项起只出现表中指定的指标。第一行允许 $3$ 与 $5$ 交替出现。

* [`Patterns.Weighted.HermiteRate.sharp`](Patterns/HermiteRateSharp.lean) · [`Patterns.Weighted.HermiteRate.strict`](Patterns/HermiteRateSharp.lean) · [`Patterns.Weighted.HermiteRate.outside`](Patterns/HermiteRateSharp.lean)
* [`Patterns.Weighted.HermiteRate.optimal_iff`](Patterns/HermiteRateSequences.lean) · [`Patterns.Weighted.HermiteRate.second`](Patterns/HermiteRateMaximum.lean)

<a name="proof"></a>
## 2　边界修正改变了哪一项？

写 $D_m=B_m^2-B_{m-3}B_{m+3}$。它的[非常数项系数](Patterns/HermiteThreshold.lean)都非负。除 $m=2h+1+\epsilon$、$h\ge1$ 以外，常数项为正。对余下情形，

$$
D_m(0)=-\frac1{(h-1)!(h+2)!},\quad
B_m(0)=0,\qquad [a]B_m=\frac1{h!}\begin{cases}1&\epsilon=0,\\(h+3)/(h+1)&\epsilon=1.\end{cases}
$$

边界项 $2aE_m$ 对一次项有贡献。将 $B_m$ 除以 $a$，所得多项式的系数都非负，二次项系数严格为正，因而在非负轴上严格递增。将 $D_m$ 换成零点处的值，就得到递减的上界，且它的极限就是原式的右极限

$$
\lim_{a\downarrow0}L_\epsilon(2h+1+\epsilon,a)=
\begin{cases}
4h/((h+1)(h+2))&\epsilon=0,\\
4h(h+1)/((h+2)(h+3)^2)&\epsilon=1.
\end{cases}
$$

Lean 文件采用 $r=h-1$。有边界修正时，直接核对 $h=1,2,3,4$。对 $h=5+s$ 通分比较上界 $15/56$，剩下 $15s^3+121s^2+176s\ge0$。这给出表中与其余指标的统一间隔。对每个能逼近上确界的指标，用递减的上界就能推出 $a\to0^+$。

* [`Patterns.Weighted.HermiteRate.singular`](Patterns/HermiteRateOrigin.lean) · [`Patterns.Weighted.HermiteRate.initial`](Patterns/HermiteRateSign.lean) · [`Patterns.Weighted.HermiteRate.ratio`](Patterns/HermiteRateBound.lean)
* [`Patterns.Weighted.HermiteRate.limit`](Patterns/HermiteRateLimit.lean) · [`Patterns.Weighted.HermiteRate.decreases`](Patterns/HermiteRateLimit.lean) · [`Patterns.Weighted.HermiteRate.best_iff`](Patterns/HermiteRateMaximum.lean)

<a name="scope"></a>
## 3　这是哪个极限？

在[三位模式问题](../two-run/global-tail.md)中，$a=\sqrt{k/(4z)}$，$m$ 表示加倍后的长度余量。表中研究的是固定余量对应的极限比值，不能当成每个有限串的上界。[有界余量证明](Excess.zh-CN.md)从精确计数出发，覆盖所有正权重。[增长余量](../two-run/global-tail.md)需要单独估计。[符号检验](Patterns/HermiteSharp.lean)中的指标 $7,20$ 回答的是严格对数凹性首次失效的位置。
