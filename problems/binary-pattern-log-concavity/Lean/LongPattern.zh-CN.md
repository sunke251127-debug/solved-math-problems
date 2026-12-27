# 得分有界时，模式可以有多长？

[English](LongPattern.md) · [模型与参照](Axis.zh-CN.md#model) · [串长的有限归约](ScoreBands.zh-CN.md) · [密度与高得分](Bulk.zh-CN.md#columns) · [Lean 导航](README.md#critical)

得分固定后，[另一个显式界](Uniform.zh-CN.md)可将权重从截断公式中消去。给定权重时，两种截断可取较小者。

**显式截断。** 末位为 1 的二进制串允许重叠命中。基本模式取 01 或 10，额外模式取 $0^a1^b$ 或 $1^a0^b$，每次额外命中乘 $z\ge0$。设 $p=a+b-2\ge P\ge1$。记串长 $n\ge1$、得分 $k\ge K\ge1$ 处的加权计数为 $b_k>0$，写 $G=(k+1)(1-b_{k-1}b_{k+1}/b_k^2)$，[两项参照](Axis.zh-CN.md#model)为 $D$。在四个方向和每种拆分中，Lean 证明

$$
p\ge5,\qquad 32(k+3)^2z\le p
\quad\Longrightarrow\quad
G\ge D+\frac{k+1-D}{(k+3)n}\ge D+\frac{1}{3n}.
$$

[`Patterns.Weighted.LongPattern.reference_margin`](Patterns/LongPatternReference.lean) 和 [`Patterns.Weighted.LongPattern.third`](Patterns/LongPatternReference.lean) 包括临界等号，且允许模式比串还长。因此当 $k\le J,\ 0\le z\le U$ 时，凡是失效、与参照取等或达到全局最小值的中心，必有

$$
 p<R(J,U),\qquad R(J,U)=\max\{5,\lceil32(J+3)^2U\rceil\}.
$$

例如得分为 1、权重为 2 时，从 $p=1024$ 起全部排除。若只知 $k\le8,\ z\le3$，从 $p=11616$ 起全部排除。这里是充分条件。给定得分上界，[另一条定理](ScoreBands.zh-CN.md#compact)还给出串长上界的存在性，适用于[一阶修正非负的全部权重](Ray.zh-CN.md#corner)。

<a name="rows"></a>

## 1　把计数除以总质量

固定 $n$。对每个相邻得分 $i$，令 $s=i+d,\ r=i+\rho$。依次取四种方向的偏移 $(e,\rho,d)=(1,1,0),(1,0,0),(0,0,0),(0,0,1)$。$e$ 同时是起始位移和第一步的边界权重。用 $u$ 记当前位移，定义

$$
 f(u)=\binom{n-u}{s}_+,\qquad
 A_v f(u)=\frac{v f(u)+\sum_{\ell=1}^p f(u+\ell)}{p+v}.
$$

上标不足 $s$ 时二项式为零，包括 $s=0$ 而上标为负的情形。令 $C_0=1,\ C_1=p+e,\ C_{r+2}=pC_{r+1}+zC_r$。由[加权计数递推](Patterns/WeightedBridge.lean)和 [`Patterns.Weighted.LongPattern.two`](Patterns/LongPatternRecursion.lean)，

$$
\begin{aligned}
 F_0&=f,\qquad F_1=A_e f,\qquad b_i=C_rF_r(e),\\
 F_{r+2}(u)&=(1-q)A_0 F_{r+1}(u)+q F_r(u+p),\qquad
 q=\frac{zC_r}{C_{r+2}}\le\frac z{p^2}.
\end{aligned}
$$

每次固定 $s$ 再做递推。把 $z$ 换成 0，记同一递推的归一化结果为 $H_r$。它是单步平均的迭代，非负且随位移非增。

<a name="pair"></a>

## 2　比较一个双格和两个单格

令 $M=k+3$，要求 $s+1\le M$ 且 $u+(r+2)p\le Mp$。比较 $X=H_{r+2}(u)$ 与 $Y=H_r(u+p)$。在两次正位移中，有 $p(p-1)/2$ 对的和不超过 $p$。这些项都至少为 $Y$，平均的分母至多为 $p(p+1)$。故 $p\ge5$ 时有 $Y\le3X$，见 [`Patterns.Weighted.LongPattern.pair_three`](Patterns/LongPatternAvoid.lean)。

两个单格的总位移与 $p$ 相差至多 $p$。若 $a\le Mp,\ b\le a+p$，则 [`Patterns.Weighted.LongPattern.shift_scaled`](Patterns/LongPatternBinomial.lean) 给出 $(n-2Mp)f(a)\le n f(b)$。这是帕斯卡公式逐项作差的结果，左端系数为负时也成立。每个单步平均都保留这个不等式。交换两边的位移再平均，[`Patterns.Weighted.LongPattern.compare_pair`](Patterns/LongPatternAvoid.lean) 给出

$$
 (n-2Mp)Y\le nX,\qquad (n-2Mp)X\le nY,
 \qquad n|Y-X|\le6MpX .
$$

## 3　把误差传到任意行

取 $\beta=8Mz/p$。假设保证 $M\beta\le1/4$。[`Patterns.Weighted.LongPattern.perturb`](Patterns/LongPatternPerturb.lean) 用归纳法证明，只要 $r\le M,\ s+1\le M,\ u+rp\le Mp$，就有

$$
 n|F_r(u)-H_r(u)|\le r\beta H_r(u).
$$

前两行完全相同。递推到 $r+2$ 时，第一项的误差常数至多为 $(r+1)\beta$，第二项用上一步比较换到同一基准 $X$ 后至多为 $3r\beta+6Mp$。由 $3r\beta\le2Mp$ 和 $qp^2\le z$，

$$
 (1-q)(r+1)\beta+q(3r\beta+6Mp)
 \le(r+1)\beta+8qMp\le(r+2)\beta .
$$

这个证明从未除以基准计数。对 $i=k-1,k,k+1$ 都有 $r\le k+2$，所以 [`Patterns.Weighted.LongPattern.words_ratio`](Patterns/LongPatternWords.lean) 可同时取误差半径 $\delta=(k+2)/(4(k+3))$，即

$$
 (n-\delta)H_r(e)\le n F_r(e)\le(n+\delta)H_r(e).
$$

<a name="gain"></a>

## 4　保留有限串的严格差距

在中心及其两邻，把归一化计数写成 $x,y,w$，零权重下写成 $X,Y,W$。由上界和 $y>0$ 知 $Y>0$。设 $s=k+d,\ v=n-e+1-s$。[零权重的有限交叉不等式](Patterns/AvoidBridge.lean)经 [`Patterns.Weighted.LongPattern.avoid_bound`](Patterns/LongPatternCross.lean) 归一化为

$$
 1\le v\le n,\qquad (s+1)vXW\le s(v-1)Y^2 .
$$

取 $\alpha=1-4\delta=1/(k+3)$。在共同分母下，有限长度的修正足够抵消三个计数的误差，因为

$$
\begin{aligned}
 v(n-\delta)^2-(v-1)(n+\delta)^2
   &=(n+\delta)^2-4n\delta v\\
   &\ge\alpha n^2\ge\frac{\alpha}{n}v(n-\delta)^2 .
\end{aligned}
$$

于是 [`Patterns.Weighted.LongPattern.transfer`](Patterns/LongPatternTransfer.lean) 给出 $(s+1)xw\le s(1-\alpha/n)y^2$，即使一个邻项为零也成立。记本列极限为 $g$，原缩放和次数缩放的乘子分别为 $T=k+1$ 和 $T=s+1$。由总质量公式，$T-g=T s C_{r-1}C_{r+1}/((s+1)C_r^2)>0$。[`Patterns.Weighted.LongPattern.margin`](Patterns/LongPatternMargin.lean) 证明相应的差距至少为

$$
 g+\frac{T-g}{(k+3)n}>g.
$$

原缩放下有 [列极限下界](Patterns/EnvelopeColumns.lean) $g\ge D$，右式随 $g$ 单调。若 $k=1$ 则 $D\le2/3$，若 $k\ge2$ 则 $D\le1$，故 $(k+1-D)/(k+3)\ge1/3$。

<a name="scope"></a>

## 应用与复算

* [`Patterns.Weighted.LongPattern.below`](Patterns/LongPatternBound.lean) 给出有限截断，包含所有与参照取等的情形。[`Patterns.Weighted.LongPattern.optimizer_lt`](Patterns/LongPatternBound.lean) 对实际最优中心直接给出 $p<R(k,z)$。
* [`Patterns.Weighted.LongPattern.pattern_tail`](Patterns/LongPatternBound.lean) 无条件证明了[矩形归约](Bulk.zh-CN.md#columns)中的长模式前提。[`Patterns.Weighted.LongPattern.rectangles`](Patterns/LongPatternApplications.lean) 只需高得分估计和低密度处的严格改进。若 $16U\le\max(16,P+2)^2$，则 [`Patterns.Weighted.LongPattern.small`](Patterns/LongPatternApplications.lean) 在 $[0,U]$ 只需高得分估计。
* [`Patterns.Weighted.LongPattern.uniform_minimum`](Patterns/LongPatternApplications.lean) 在上述两条分析假设下保留任意有界权重区间上的全部最优中心，矩形内的串长仍可无界。[按得分截断](ScoreBands.zh-CN.md)解释何时可进一步只用有限串长。

~~~sh
lake build
lake env lean LongPatternTest.lean
lake env lean ScoreBandsTest.lean
lake env lean InventoryTest.lean
~~~
