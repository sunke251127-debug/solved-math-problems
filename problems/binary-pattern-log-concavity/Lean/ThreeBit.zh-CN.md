# 最短额外模式为三位时，谁最终取到最小值？

[English](ThreeBit.md) · [全参数的最终公式](../two-run/critical-function/03-last.md) · [示例](ThreeBitTest.lean)

<a name="formula"></a>
## 1　用一个奇数读出答案

取 $P=1$、$K\ge2$，记 $j$ 为不小于 $K$ 的首个奇数。任意固定 $J\ge j$。在所有充分大的 $z$ 上，遍历 $K\le k\le J$ 的**全部**正支撑中心，恰有以下位置取到最小值。

$$
p=1,\qquad k=j,\qquad \{(10,100),(10,110)\}.
$$

下表给出串长 $n$ 和这个得分范围内最小值的极限斜率大小 $c_*=\lim_{z\to\infty}(-\Gamma_J(z)/z)$。

| 首个奇数得分 | $n$ | $c_*$ |
|---|---|---|
| $j=3$ | $10$ | $24/25$ |
| $j=5$ | $12$ | $6/7$ |
| $j\ge7$ | $(3j+7)/2$ | $2(j+4)/(3(j+2))$ |

例如 $K=100$ 时，不管 $J=101$ 还是 $J=150$，最终得分都是 $101$，串长都是 $155$。这里的起效权重 $z$ 可以依赖 $J$。$K=1$ 时，[恢复定理](Recovery.zh-CN.md#rule)给出每个有限中心最终严格高于参照。

* [`Patterns.Weighted.ThreeBit.winners`](Patterns/ThreeBitBand.lean) · [`Patterns.Weighted.ThreeBit.infimum`](Patterns/ThreeBitBand.lean)
* [`Patterns.Weighted.ThreeBit.limit`](Patterns/ThreeBitBand.lean) · [`Patterns.Weighted.ThreeBit.exact_value`](Patterns/ThreeBitMargin.lean)

<a name="proof"></a>
## 2　为什么只留下这几个串长？

对全部 $p\ge2$，用 [$(2,1)$ 的严格恢复](Patterns/ThreeBitStrict.lean)一起排除。该参照的斜率大小为 $1/3$，而表中候选均大于 $2/3$。在 $p=1$ 下，只有奇数行指标 $r=k+\rho$ 才可能有正的下降速率。方向 I 取 $\rho=1$，其余取零。令 $d\ge0$ 为右邻达到最高次数后多出的长度。方向 IV 满足

$$
n=\lfloor r/2\rfloor+r+3+d,\qquad
A(r,d)=\lim_{z\to\infty}\frac{-G(z)}z
=\frac{4(d+1)(d+r+3)}{(d+2)(d+3)(r+2)}.
$$

其余方向在相同 $r,d$ 下严格较小。固定 $d$，上式随 $r$ 严格递减，只剩 $r=j$。略去正因子，在 $j=3$ 时，最大值减去候选值为 $(d-2)(d-3)$。在 $j\ge5$ 时，这个差为 $(d-1)((j-2)d-6)$。由此读出全部取等情形。

逐个固定中心比较以后，借助[大权重下的有限表](Ray.zh-CN.md#formula)，才能统一处理得分范围内的所有模式长度和串长。

* [`Patterns.Weighted.ThreeBit.Position.rate`](Patterns/ThreeBitPosition.lean) · [`Patterns.Weighted.ThreeBit.few`](Patterns/ThreeBitCompare.lean)
* [`Patterns.Weighted.ThreeBit.optimum`](Patterns/ThreeBitMaximum.lean) · [`Patterns.Weighted.ThreeBit.select`](Patterns/ThreeBitSelection.lean)

<a name="ties"></a>
## 3　两处最高次项并列

两组中都是较长串在**每个** $z>0$ 下的间隙严格较小。即便两者都还没有取得最小值，这个比较也成立。记三项计数为 $L,M,R$，用撇号表示较长串。通分后比较

$$
L'R'M^2-LR(M')^2.
$$

以下按 $z$ 的升幂列出系数，省去末尾的零。

| $j$ | $n,n+1$ | $[z^i]$ |
|---|---|---|
| $3$ | $9,10$ | `32725, 429450, 2465925, 6546400, 5488000` |
| $5$ | $11,12$ | `0, 280, 14084, 289156, 2928660, 15995616, 48324192, 71265600, 33784128` |

Lean 用带支撑条件的二项式递推计算系数表。另有[独立核对](../two-run/check_index.py)逐位读入，跟踪匹配后缀，对两个拆分分别复算这些系数。

* [`Patterns.Weighted.ThreeBit.third`](Patterns/ThreeBitTies.lean) · [`Patterns.Weighted.ThreeBit.fifth`](Patterns/ThreeBitTies.lean) · [`Patterns.Weighted.ThreeBit.resolve`](Patterns/ThreeBitTies.lean)

<a name="all"></a>
## 4　取消得分上界还差什么？

固定表中最优位置的任一拆分。它的两个拆分最终恰是全部最优者，**当且仅当**不存在 $z,k\to\infty$ 的序列，使得每一步都持平或胜过该位置。[解析尾界](../two-run/global-tail.md)足以排除这种序列。Lean 的传递定理只需保留 $p\ge2$ 的尾界假设。

估计中的常数 $2/3$ 无法降低。取奇数得分 $r$ 和 $d=1$，极限速率为 $2(r+4)/(3(r+2))$。依次增大得分和权重，可使实际速率从上方趋近 $2/3$。这个方向无需尾界。

* [`Patterns.Weighted.ThreeBit.all_iff`](Patterns/ThreeBitAll.lean) · [`Patterns.Weighted.ThreeBit.all_of_estimate`](Patterns/ThreeBitAll.lean)
* [`Patterns.Weighted.ThreeBit.all_limit`](Patterns/ThreeBitAll.lean) · [`Patterns.Weighted.ThreeBit.sharp`](Patterns/ThreeBitSharp.lean)

<a name="cap"></a>
## 5　仅限三位模式时的精确上界

去掉得分 $k$ 的上界，同时固定 $p=1$。对每个 $K\ge1$，精确上确界为

$$
U_K=\sup_{\substack{p=1,\ k\ge K,\ n\ge1\\ z>0,\ b_k>0}}\frac{-G}{z}
=\begin{cases}
4/3&K=1,\\
24/25&j=3,\\
2(j+4)/(3(j+2))&j\ge5.
\end{cases}
$$

**有限正权重一律取不到这个值。** 由[严格有限不等式](../two-run/dimer-sign.zh-CN.md#result)，每个正损失都严格小于该文 (1) 的首项比值。去掉边界修正并把 $k,s$ 提大到 $r,r+1$，可将比值放大至 $A(r,d)$，其中 $d=w-1$。固定 $d$ 后速率随 $r$ 下降。从 $j=3$ 起表中实例就给出锐界。在 $j=1$ 时有

$$
A(1,d)=4/3-8/(3(d+2)(d+3))
$$

在方向 IV 先令 $z\to\infty$，再令 $d\to\infty$，即得锐性。

**有限判据。** 当 $K\ge2$ 时，$U_{j+1}<U_K$。在给定权重，只要有一个中心满足 $-G/z\ge U_{j+1}$，就能排除全部 $k>j$ 的三位中心，因为它们的间隙严格较大。表中最优者最终满足这个判据。结合 $J=j$ 的有界得分定理可知，**固定 $p=1$、得分不限上界时，最终仍恰是同两个拆分最优**。第 4 节的 $P=1$ 还包含更长模式。

* [`Patterns.Weighted.DimerSign.cap_bound`](Patterns/DimerSignCeiling.lean) · [`Patterns.Weighted.ThreeBit.cap_lub`](Patterns/ThreeBitCap.lean) · [`Patterns.Weighted.ThreeBit.cap_omitted`](Patterns/ThreeBitCap.lean)
* [`Patterns.Weighted.ThreeBit.above_cap`](Patterns/ThreeBitTail.lean) · [`Patterns.Weighted.ThreeBit.restricted`](Patterns/ThreeBitRestricted.lean) · [`Patterns.Weighted.ThreeBit.from_longer`](Patterns/ThreeBitRestricted.lean)
