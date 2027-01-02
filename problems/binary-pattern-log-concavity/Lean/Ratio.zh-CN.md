# 哪些有限中心曾经低于参照？

[English](Ratio.md) · [计数](Axis.zh-CN.md#model) · [最优中心](Ray.zh-CN.md) · [六组例外](Slope.zh-CN.md#six) · [Lean 示例](RatioTest.lean) · [最优极限斜率](../two-run/fixed-rate.zh-CN.md)

取 $P,K\ge1$，记 $j$ 为不小于 $K$ 的首个奇数。保留中心得分 $K\le k\le J$，其中 $j\le J$。沿用原参照 $D$，只考虑中项为正的情形。一个中心指定方向、拆分、串长 $n$ 和得分，权重可以变动。

<a name="axis"></a>
## 1　整条权重轴上的有限性

**表中每条有限性都等价于 $j\le P$。** 考虑全部非负权重，包括已经有其他中心失效的权重。这里的取等指与参照相等，不要求达到下确界。

| 有限集合 | Lean |
|---|---|
| 曾出现 $G<D$ 的中心 | [`Patterns.Weighted.Ratio.finite_iff`](Patterns/RatioDichotomy.lean) |
| 曾出现 $G\le D$ 的中心 | [`Patterns.Weighted.Ratio.all_weights`](Patterns/RatioAxis.lean) · [`Patterns.Weighted.Ratio.violation_subset`](Patterns/RatioDichotomy.lean) |
| 满足 $G_c(z)=D(z)$ 的二元组 $(z,c)$ | [`Patterns.Weighted.Ratio.pairs_iff`](Patterns/RatioDichotomy.lean) |

例如取 $K=4,J=9$。当 $P=5$ 时，曾经失效的中心只有有限多个，但一个串长为 $12$ 的中心就已[排除所有充分大的权重](Slope.zh-CN.md#six)。当 $P=4$ 时，曾经失效的中心有无穷多个。这个判据计算的是**中心数**，单凭它无法判定区间数。

对 $j>P$，任取超过[一阶根](Axis.zh-CN.md)的权重。[`Patterns.Weighted.Ratio.length_escape`](Patterns/RatioDichotomy.lean) 给出每个充分大串长在得分 $j$ 的违例。由 [`Patterns.Weighted.Ratio.contact_before`](Patterns/RatioDichotomy.lean)，每个违例中心都在更小的正权重处取过等号。无穷多个二元组本身不保证权重各异。

对 $j\le P$，一阶修正始终严格为正。[`Patterns.Weighted.Ratio.compact_strict`](Patterns/RatioAxis.lean) 用有限覆盖排除有界权重区间上的长串。其余射线用下一节。每个固定中心只有[有限个取等权重](Contacts.zh-CN.md#bounds)。

<a name="length"></a>
## 2　大权重段的显式串长上界

设 $j\le P$。记铺法下标为 $r=k+\rho$，二项式下标为 $s=k+d$，边界偏移为 $\epsilon$。方向记号沿用[计数递推](Patterns/JointWords.lean)。令

$$
 H=\epsilon+\lfloor r/2\rfloor p+s+
   \mathbf1_{\{r\ \mathrm{odd},\ \epsilon=0\}}.
$$

由 [`Patterns.Weighted.Ratio.needed_iff`](Patterns/RatioSupport.lean)，中项在次数 $\lfloor r/2\rfloor$ 处的系数为正恰好等价于 $n\ge H$。当这一项存在时，[`Patterns.Weighted.Ratio.strict_at_top`](Patterns/RatioFixed.lean) 证明每个固定中心最终满足 $G>D$。再用长串的[联合极限](Ray.zh-CN.md#corner)和[模式截断](Uniform.zh-CN.md) $B$，[`Patterns.Weighted.Ratio.band_strict`](Patterns/RatioBand.lean) 将其推广为整个得分范围内的一致结论。

在每个充分大的权重处，得分范围内**所有**满足 $G\le D$ 的中心都在 [`Patterns.Weighted.Ratio.table`](Patterns/RatioTable.lean) 和 [`Patterns.Weighted.Ratio.finite`](Patterns/RatioTable.lean) 给出的显式有限集合内。额外限制为

$$
 3\le p<B,\qquad n<H\le \lfloor(J+1)/2\rfloor(B-1)+J+3 .
$$

当 $p\le2$ 时，右邻有支撑会迫使 $n\ge H$。对 $(P,K)=(5,4)$，已知见证 $k=5,n=12$ 对应 $H=16$，因此被保留。串长和模式上界有显式公式，起效的权重只证明存在。推广到全部得分仍需控制无界的 $k$。

[两种余长](Space.zh-CN.md#strips)进一步缩小这张表。[整数判定](Space.zh-CN.md#test)每列最多用到 $k$ 个串长。

<a name="product"></a>
## 3　二项式比值的直接估计

关键是奇数行 $r=2m+1$。取 $t=s+1$ 和 $x=n-\epsilon-mp-s$，右邻最高次项非零要求 $x>p$。令 $a=\binom{x-1}p$、$b=\binom{x+t-1}p$。对任意整数 $w\le\min(t,p+2)$ 且 $wp\ge2$，[`Patterns.Weighted.Ratio.bound`](Patterns/RatioChoose.lean) 证明

$$
 A_{p,t}(x)=\frac{4tab}{x(x+1)(b-a)^2}<\frac{4}{wp^2}.
$$

为了看清 $t=p+2$ 处的严格性，记 $F(v)=\prod_{i=1}^p(1+v/(x-i))$、$L(y)=y+1/y-2$。有 $F(t)=b/a$。

1. 将 $F(w)$ 的每个因子拆成 $w$ 个单位步。分母为 $x-i+h$，其中 $0\le h<w$。将矩形中中心对称的分母配对，每对平均值至多为 $x$，由 [`Patterns.Weighted.Ratio.rectangle`](Patterns/RatioProduct.lean) 得 $F(w)\ge(1+1/x)^{wp}$。
2. 当 $y>1$、$M\ge2$ 时，[`Patterns.Weighted.Ratio.powers`](Patterns/RatioPower.lean) 通过 $L(y^M)$ 的二阶差分给出 $L(y^M)>M^2L(y)$。
3. $F$ 与 $1/F$ 从横坐标零点出发的割线斜率均非减。由 [`Patterns.Weighted.Ratio.secant`](Patterns/RatioSecant.lean) 的 $L(F(t))/t\ge L(F(w))/w$，即可把估计从 $w$ 推广到 $t$。

取 $w=\min(s+1,p+2)$。由[三个最高次系数](Patterns/RatioThree.lean)和 [`Patterns.Weighted.Ratio.leading`](Patterns/RatioLeading.lean)，四个方向可一起比较。所需因子不等式为 $(k+1)s(j+2)\le4(m+1)^2w$。[大权重论证](../two-run/critical-function/03-last.md)的这一部分因此可以省去不同取整串长间的比较。
