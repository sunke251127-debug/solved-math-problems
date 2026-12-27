# 一条短串何时排除所有更大的权重？

[English](Slope.md) · [计数模型](Axis.zh-CN.md#model) · [充分大的权重](Ray.zh-CN.md#scores) · [使用示例](SlopeTest.lean)

取 $P,K\ge1$，令 $j$ 为不小于 $K$ 的最小奇数。记参照函数为 $D$，它等于**全部**允许得分的下确界的权重集合为 $E$。若 $E$ 无界，则

$$
 j\le P,\qquad (P,K)\notin\{(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)\}.
$$

[`Patterns.Weighted.Slope.necessary`](Patterns/SlopeExceptions.lean) 证明这条必要条件。若条件不满足，[`Patterns.Weighted.Slope.fixed_failure`](Patterns/SlopeExceptions.lean) 给出**同一个固定中心**，其得分至多为 $j$，且它在全部充分大的权重处都失效。[研究稿中的充分性](../two-run/critical-function/03-last.md)还须控制所有更高得分。 对任意 $J\ge j$，[固定得分范围内的充分性](Recovery.zh-CN.md#rule)无需额外假设。

<a name="six"></a>
## 1　六组具体交点

若 $j>P$，[一阶上界](Axis.zh-CN.md)与[固定得分范围的最终二分](Patterns/RayDetect.lean)已经够用。下表六组参数的一阶符号允许**全部**权重。取方向 III，$p=P$，拆分为 $(p,0)$，串长为 $n=2k+p-3$。三项计数对应得分 $k-1,k,k+1$。交点 $t$ 严格介于 $q/10^{12}$ 和 $(q+1)/10^{12}$ 之间。

| $(P,K)$ | $(k,n)$ | 三项计数 | 间隙 $G$ | $q$ | Lean |
|---|---|---|---|---:|---|
| $(5,4)$ | $(5,12)$ | $(495+21z,66,1)$ | $(23166-126z)/4356$ | $504318170538311$ | [`Patterns.Weighted.Slope.root5_4`](Patterns/SlopeFive.lean) |
| $(5,5)$ | $(5,12)$ | $(495+21z,66,1)$ | $(23166-126z)/4356$ | $504318170538311$ | [`Patterns.Weighted.Slope.root5_5`](Patterns/SlopeFive.lean) |
| $(6,4)$ | $(4,11)$ | $(462+10z,165,11)$ | $(110715-550z)/27225$ | $434844533678239$ | [`Patterns.Weighted.Slope.root6_4`](Patterns/SlopeSix.lean) |
| $(6,5)$ | $(5,13)$ | $(1287+21z,286,13)$ | $(390390-1638z)/81796$ | $610824596014112$ | [`Patterns.Weighted.Slope.root6_5`](Patterns/SlopeSix.lean) |
| $(7,4)$ | $(4,12)$ | $(924+10z,495,66)$ | $(920205-3300z)/245025$ | $840330481009685$ | [`Patterns.Weighted.Slope.root7_4`](Patterns/SlopeSeven.lean) |
| $(7,6)$ | $(6,16)$ | $(8008+36z,1820,120)$ | $(16460080-30240z)/3312400$ | $31656392277482638$ | [`Patterns.Weighted.Slope.root7_6`](Patterns/SlopeSeven.lean) |

例如 $(P,K)=(6,4)$ 时，违例中心的串长为 $11$，超过 $434.844533678240$ 的权重全部失效。区间左端只检验了这个中心。其他中心可能更早失效，要确定 $\max E$ 还需独立的下界。

[`Patterns.Weighted.Slope.from_counts`](Patterns/SlopeRows.lean) 把整数系数表还原为原始计数。[`Patterns.Weighted.Slope.Descends.crossing`](Patterns/SlopeCrossing.lean) 给出代数接触点 $t>1$，且两侧都有严格比较。该中心恰在 $z>t$ 时失效，故 [`Patterns.Weighted.Slope.Crossing.bound`](Patterns/SlopeCrossing.lean) 给出 $E\subseteq[0,t]$。各区间两端只需有理数运算。

<a name="rate"></a>
## 2　参照函数的最优下降界

记 $Q_i=(i+1)/(i+2)$，令

$$
 R=\frac{4}{(j+2)P^2},\qquad T=P^2\frac{(j-1)(j+3)}{12},\qquad I=Q_j+RT.
$$

[`Patterns.Weighted.Slope.fall`](Patterns/SlopeOptimal.lean) 和 [`Patterns.Weighted.Slope.corrected_limit`](Patterns/SlopeAsymptote.lean) 给出

$$
 0\le D(x)-D(y)\le R(y-x)\quad(0\le x\le y),\qquad
 Q_K\le D(z)+Rz \ \nearrow\ I\quad (z\to\infty).
$$

由 [`Patterns.Weighted.Slope.optimal`](Patterns/SlopeOptimal.lean) 和 [`Patterns.Weighted.Slope.least_intercept`](Patterns/SlopeAsymptote.lean) 得到两个常数都最优。$j>1$ 时，修正后的函数严格递增，跨过参照换支处也成立。$j=1$ 时它是常数。

设合法中心在每个 $z\ge0$ 处都有正支撑，间隙为 $a-bz$。[`Patterns.Weighted.Slope.classify`](Patterns/SlopeParallel.lean) 处理全部 $b\ge R$ 的情形。

* 若 $b>R$，或 $b=R$ 且 $a<I$，恰有一个交点，两侧严格不等号反向。
* 若 $b=R$ 且 $a\ge I$，即使渐近线完全重合，有限权重处的间隙仍始终严格高于参照。
* 对 $0\le b<R$，[`Patterns.Weighted.Slope.separation`](Patterns/SlopeOptimal.lean) 给出始终严格高于参照的充分条件 $Q_j+bT<a$。常数中心的完整分类还用到[额外的整数不等式](../two-run/critical-function/02-flat.md)。

<a name="pair"></a>
## 3　为什么两个常数恰好最优

设 $j=2l+1$、$t=z/P^2$，在 $z>0$ 时取 $x=1/t$。对递推 $C_0=C_1=1,\ C_{i+2}=C_{i+1}+tC_i$，[`Patterns.Weighted.Slope.reverse_pair`](Patterns/SlopePair.lean) 给出

$$
 U_l=x^lC_{2l}(1/x)=1+xF_l,\qquad
 V_l=x^lC_{2l+1}(1/x)=l+1+xA_l.
$$

从 $F_0=A_0=0$ 出发，取 $F_{l+1}=F_l+V_l,\ A_{l+1}=A_l+F_{l+1}$。交叉相乘可证 $U_l/V_l$ 随 $x$ 非减。因此 $V_l/V_{l+1}$ 非增，上述两个递推同除以 $V_{l+1}$ 后，由 [`Patterns.Weighted.Slope.rest_anti`](Patterns/SlopeOrder.lean) 得到 $F_l/V_l$ 和 $A_l/V_l$ 也非增。

由 [`Patterns.Weighted.Slope.error_eq`](Patterns/SlopeLoss.lean) 得

$$
 t-(l+1)^2\frac{t^j}{C_j(t)^2}
 =\frac{A_l}{V_l}\left(1+\frac{l+1}{V_l}\right).
$$

右边非负且随 $x$ 非增。它在 $x=0$ 处的值为 $l(l+2)/3=T/P^2$。乘 $4/(j+2)$ 再加 $Q_j$，即为修正后的奇数分支。与 $Q_K+Rz$ 取较小值得到 $D(z)+Rz$。权重为零时直接用原递推，无需求倒数。
