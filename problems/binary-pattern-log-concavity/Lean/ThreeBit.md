# Eventual minimum when the shortest extra pattern has three bits

[中文](ThreeBit.zh-CN.md) · [Last branch for all parameters](../two-run/critical-function/03-last.md) · [Examples](ThreeBitTest.lean)

<a name="formula"></a>
## 1. Read off the answer from one odd score

Fix $P=1$, $K\ge2$ and let $j$ be the first odd integer at least $K$. Fix any $J\ge j$. For all sufficiently large $z$, the minimum among **all** supported centers with $K\le k\le J$ is attained exactly at

$$
p=1,\qquad k=j,\qquad \{(10,100),(10,110)\}.
$$

The table gives the word length $n$ and the limiting rate $c_*=\lim_{z\to\infty}(-\Gamma_J(z)/z)$ of the minimum in this band.

| First odd score | $n$ | $c_*$ |
|---|---|---|
| $j=3$ | $10$ | $24/25$ |
| $j=5$ | $12$ | $6/7$ |
| $j\ge7$ | $(3j+7)/2$ | $2(j+4)/(3(j+2))$ |

For instance, with $K=100$ the score is $101$ and the length is $155$, whether $J=101$ or $J=150$. The threshold in $z$ can depend on $J$. At $K=1$ the [recovery theorem](Recovery.md#rule) gives strict comparison with the reference instead.

* [`Patterns.Weighted.ThreeBit.winners`](Patterns/ThreeBitBand.lean) · [`Patterns.Weighted.ThreeBit.infimum`](Patterns/ThreeBitBand.lean)
* [`Patterns.Weighted.ThreeBit.limit`](Patterns/ThreeBitBand.lean) · [`Patterns.Weighted.ThreeBit.exact_value`](Patterns/ThreeBitMargin.lean)

<a name="proof"></a>
## 2. Why only those lengths?

All $p\ge2$ are excluded together by [strict recovery at $(2,1)$](Patterns/ThreeBitStrict.lean). That reference has rate $1/3$, while the displayed candidates all have rate greater than $2/3$. For $p=1$ only an odd row index $r=k+\rho$ can contribute a positive rate. Here $\rho=1$ for direction I and zero otherwise. Write $d\ge0$ for the length left over when the right neighbor first reaches its maximum degree. In direction IV,

$$
n=\lfloor r/2\rfloor+r+3+d,\qquad
A(r,d)=\lim_{z\to\infty}\frac{-G(z)}z
=\frac{4(d+1)(d+r+3)}{(d+2)(d+3)(r+2)}.
$$

The other directions give strictly smaller rates for the same $r,d$. At fixed $d$ this expression decreases strictly with $r$, leaving only $r=j$. Up to a positive factor, the deficit from the maximum at $j=3$ is $(d-2)(d-3)$. At $j\ge5$ it is $(d-1)((j-2)d-6)$. The equality cases are therefore explicit.

The [finite table near infinity](Ray.md#formula) is what makes these pointwise comparisons uniform over all pattern and word lengths in the band.

* [`Patterns.Weighted.ThreeBit.Position.rate`](Patterns/ThreeBitPosition.lean) · [`Patterns.Weighted.ThreeBit.few`](Patterns/ThreeBitCompare.lean)
* [`Patterns.Weighted.ThreeBit.optimum`](Patterns/ThreeBitMaximum.lean) · [`Patterns.Weighted.ThreeBit.select`](Patterns/ThreeBitSelection.lean)

<a name="ties"></a>
## 3. Two ties in the leading rate

In both pairs the longer word has the strictly smaller gap at **every** $z>0$. This comparison holds even before either word is optimal. Write $L,M,R$ for the three counts and use a prime for the longer word. The cleared difference

$$
L'R'M^2-LR(M')^2.
$$

Its coefficients in increasing powers of $z$, omitting trailing zeros, are

| $j$ | $n,n+1$ | $[z^i]$ |
|---|---|---|
| $3$ | $9,10$ | `32725, 429450, 2465925, 6546400, 5488000` |
| $5$ | $11,12$ | `0, 280, 14084, 289156, 2928660, 15995616, 48324192, 71265600, 33784128` |

Lean computes the lists by the guarded binomial recurrence. A separate [check](../two-run/check_index.py) reads bits one by one, tracks the matched suffix and recovers these coefficients for both splits.

* [`Patterns.Weighted.ThreeBit.third`](Patterns/ThreeBitTies.lean) · [`Patterns.Weighted.ThreeBit.fifth`](Patterns/ThreeBitTies.lean) · [`Patterns.Weighted.ThreeBit.resolve`](Patterns/ThreeBitTies.lean)

<a name="all"></a>
## 4. What is left at unbounded scores?

Fix either split of the winning center. Its two splits are eventually the only global minimizers **if and only if** no sequence with $z,k\to\infty$ can tie or beat its gap at each step. The [analytic tail estimate](../two-run/global-tail.md) suffices. In the Lean transfer that estimate remains a hypothesis.

The constant $2/3$ in the estimate cannot be lowered. At odd score $r$ and $d=1$ the limiting rate is $2(r+4)/(3(r+2))$. Choosing successively larger scores and weights gives a sequence approaching $2/3$ from above. This direction uses no tail estimate.

* [`Patterns.Weighted.ThreeBit.all_iff`](Patterns/ThreeBitAll.lean) · [`Patterns.Weighted.ThreeBit.all_of_estimate`](Patterns/ThreeBitAll.lean)
* [`Patterns.Weighted.ThreeBit.all_limit`](Patterns/ThreeBitAll.lean) · [`Patterns.Weighted.ThreeBit.sharp`](Patterns/ThreeBitSharp.lean)
