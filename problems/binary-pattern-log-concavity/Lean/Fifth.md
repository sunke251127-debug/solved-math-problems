# Why does length 461 cross the limit first, while 913 wins?

[简体中文](Fifth.zh-CN.md) · [Counting model](Axis.md#model) · [Septic equation](Axis.md#fifth) · [Original argument (中文)](../two-run/critical-function/05-switches.md) · [Run the checks](#check)

Pair `10` with `1000`, `1100` or `1110` and fix score five. At a given weight $z$, which lengths with positive central count minimize $G_{n,5}$? All three splits give the same answer.

**Two comparisons.** At $z=35$, length $461$ gives the [first gap below the long-word limit](Patterns/FifthLengths.lean). The gaps keep decreasing through length $913$, where the [minimum for the column](Patterns/FifthComparison.lean) is about $-2.879836872$. Lean verifies both positions.

| Weight $z$ | Unique minimizing length | Proof |
|---:|---:|---|
| $35$ | 913 | [`Patterns.Weighted.Fifth.Steps.at_35`](Patterns/FifthExamples.lean) |
| $34.5$ | 5,537 | [`Patterns.Weighted.Fifth.Steps.length_5537`](Patterns/FifthLengths.lean) |
| $34.41$ | 83,735 | [`Patterns.Weighted.Fifth.Steps.length_83735`](Patterns/FifthLengths.lean) |
| $34.404$ | 1,529,099 | [`Patterns.Weighted.Fifth.Steps.length_1529099`](Patterns/FifthLengths.lean) |
| $34.403653$ | 1,039,011,070 | [`Patterns.Weighted.Fifth.Steps.length_1039011070`](Patterns/FifthLengths.lean) |

The [range theorem](Patterns/FifthWindow.lean) goes further. For $0\le z\le35$, every $n\ge913$ wins alone on an open interval, and no shorter length can even tie. The proof needs only two neighboring comparisons for each candidate in the table.

<a name="rule"></a>

## Rounding at any weight

Write $t=34.40365248857920037\ldots$ for the positive root of the septic and $g(z)$ for the limit at score five.

* For $0\le z\le t$, every finite supported gap strictly exceeds $g(z)$. No length attains the infimum. The [endpoint proof](Axis.md#fifth) includes the root itself.
* For $z>t$, the minimum lies strictly below $g(z)$. Let $X(z)$ be the unique positive real root of the equation in the next section. The least minimizing length is $12+\lceil X(z)\rceil$. The next length ties exactly when $X(z)$ is an integer.

[`Patterns.Weighted.Fifth.Steps.rounding`](Patterns/FifthReal.lean) gives all minimizing lengths for each of the three splits. The function $X$ is continuous and strictly decreases from infinity to $(7+\sqrt{241})/2\in(11,12)$. Thus every $n\ge24$ wins alone on some open interval. For $z\ge686$, only length 24 wins.

Let $z_n$ be the unique weight at which $n$ and $n+1$ tie. These weights decrease strictly to $t$. In Lean, `switch i` denotes $z_{i+24}$. Assign each tie to the shorter length to put each $z>t$ into exactly one interval.

| Least minimizing length | Weight interval | At the left endpoint |
|---|---|---|
| $24$ | $[z_{24},\infty)$ | 24 and 25 tie |
| $n\ge25$ | $[z_n,z_{n-1})$ | $n$ and $n+1$ tie |

[Partition](Patterns/FifthMinimum.lean) · [Ties and uniqueness](Patterns/FifthWinners.lean) · [Continuity and limits](Patterns/FifthLimits.lean) · [Rational bounds for the first switch and the switches around 35](Patterns/FifthExamples.lean)

<a name="sign"></a>

## Why adjacent comparisons suffice

Starting at length $12$, put $x=n-12$ and $u=1/z$. Multiply the left, center and right counts by $5!,6!,7!$ respectively to obtain $A_x,B_x,C_x$. Lean derives this identity from the word counts.

$$
 A_{x+1}C_{x+1}B_x^2-A_xC_xB_{x+1}^2=4z^9 R(x,u).
$$

For $z>0$, $R$ has the sign of $G_{n,5}-G_{n+1,5}$ and the opposite sign to $F$ in the [original proof](../two-run/critical-function/05-switches.md). Shorter supported lengths have the same value as length 12. [`Patterns.Weighted.Fifth.Steps.identity`](Patterns/FifthDifference.lean) verifies the polynomial identity and [`Patterns.Weighted.Fifth.Steps.all_lengths`](Patterns/FifthSequence.lean) covers every length.

1. In increasing powers of $x$, the 23 rows of $R$ have coefficients $q_0(u),\ldots,q_{22}(u)$. Each is nondecreasing in $u\ge0$ and the constant row increases strictly. Thus at every fixed $x\ge0$, $R$ decreases strictly as the weight increases.
2. The first 16 rows stay positive. For consecutive rows thereafter, $q_i(u)\le0\Rightarrow q_{i+1}(u)\le0$. Six rational cuts separate the sign changes of adjacent rows. Lean checks the [coefficients and signs](Patterns/FifthRows.lean) in the kernel.
3. Evaluate by Horner's rule from the highest degree down. If $R(x,u)\le0$ at some $x>0$, then the polynomial is strictly negative at every larger argument. [`Patterns.Weighted.Fifth.Steps.later`](Patterns/FifthRows.lean) applies this to the comparison. As soon as the gaps stop decreasing, every subsequent step goes up.

At a positive root, [`Patterns.Weighted.Fifth.Steps.simple`](Patterns/FifthSlope.lean) gives $\partial_x R<0$ and $\partial_u R>0$. At a tie, [`Patterns.Weighted.Fifth.Steps.transversal`](Patterns/FifthCorner.lean) proves the two derivatives in the weight differ. By [`Patterns.Weighted.Fifth.Steps.value_continuous`](Patterns/FifthLocal.lean) and [`Patterns.Weighted.Fifth.Steps.value_diff_iff`](Patterns/FifthLocal.lean), the infimum for this column is continuous for $z>t$ and fails to be differentiable precisely at the switches.

<a name="rate"></a>

## How fast do the lengths grow near the threshold?

Divide the equation by $X^{22}$. The top coefficient contains the septic. Removing its zero at $t$ leaves a strictly positive factor. The [reversed polynomial](Patterns/FifthReverse.lean) and [factorization](Patterns/FifthScale.lean) give the expansions below. [FifthSpeed](Patterns/FifthSpeed.lean) defines $c,d$ exactly.

$$
 X(z)=\frac{c}{z-t}+d+O(z-t),\qquad
 z_n=t+\frac{c}{n-12-d}+O(n^{-3}).
$$

| Result | Lean |
|---|---|
| $531.37186119469<c<531.37186119470$ | [`Patterns.Weighted.Fifth.Steps.speed_bracket`](Patterns/FifthConstant.lean) |
| After rounding, $(z-t)(12+\lceil X(z)\rceil)\to c$ | [`Patterns.Weighted.Fifth.Steps.integer_speed`](Patterns/FifthSpacing.lean) |
| $n^2(z_n-z_{n+1})\to c$ | [`Patterns.Weighted.Fifth.Steps.spacing`](Patterns/FifthSpacing.lean) |
| Both normalized errors have finite limits | [`Patterns.Weighted.Fifth.Steps.X_linear`](Patterns/FifthError.lean) · [`Patterns.Weighted.Fifth.Steps.switch_cubic`](Patterns/FifthAsymptotic.lean) |

<a name="scope"></a>

## What remains for a comparison across patterns?

The preceding results follow from counts. [`Patterns.Weighted.Fifth.Steps.obstruction`](Patterns/FifthComparison.lean) also proves that for $0\le z\le35$, $P=2$ and $1\le K\le5$, the infimum of this column lies strictly below the full reference exactly when $K\in\{4,5\}$ and $z>t$. A higher cutoff excludes this score.

For $P\ge2,\ K\ge1$, the cross-pattern results [`Patterns.Weighted.Fifth.Steps.classification_35`](Patterns/FifthFamily.lean) and [`Patterns.Weighted.Fifth.Steps.exceptional`](Patterns/FifthFamily.lean) require `OtherColumns`. This says every other admissible finite center strictly exceeds its own column limit. That estimate relies on the [four-letter starting case](../two-run/critical-function/01-zeta2.md) and separate certificates. Here the infinitely many switches record which length minimizes a column. The two-interval theorem counts intervals where the full infimum equals the reference.

<a name="check"></a>

## Run the checks

Follow the [Lean setup](README.md), then run these commands in this directory.

~~~sh
lake build Patterns.FifthOptimal Patterns.FifthLengths Patterns.FifthLocal
lake build Patterns.FifthWindow Patterns.FifthAsymptotic Patterns.FifthConstant
lake env lean FifthTest.lean
python -B -E -S -X utf8 ../two-run/check_index.py
~~~

The [tests](FifthTest.lean) give concrete examples to reuse. The [independent integer program](../two-run/critical-function/switch2.py) uses a different polynomial expansion. See the [audit instructions](Axis.md#check) for the full axiom check.
