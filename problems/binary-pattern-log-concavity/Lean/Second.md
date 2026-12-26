# At the first-order root, which side wins?

[中文](Second.zh-CN.md) · [The word model](Axis.md#model) · [First roots](../two-run/critical-function/04-discrete.md) · [Analytic sign theorem](../two-run/critical-function/06-second.md) · [Checks](#check)

Let $j$ be the first odd score at least $K$. If $j>P$, the shortest descending patterns have a unique positive first-order root $W$. Every weight above it fails. **The root itself can fail too.** For example, at $P=2$ the answer from the long words changes between scores 57 and 59. Each score is tested at its own root.

<a name="scope"></a>
## What follows for the full validity set

Write $E$ for the weights where the long-word reference is the true infimum over all four orientations, all $p\ge P$, all scores at least $K$ and all supported lengths. Lean proves the following strict bounds.

| $P$ | Cutoffs $K$ | First odd score $j$ | Conclusion |
|---:|---|---|---|
| 1 | $10\le K\le31$ | $11,13,\ldots,31$ | $1\le\max E<W$ |
| 2 | $58,59$ | $59$ | $1\le\max E<W$ |
| 3 | $690,691$ | $691$ | $1\le\max E<W$ |

[`Patterns.Weighted.Second.strict_endpoint`](Patterns/SecondEndpoints.lean) gives a common length threshold for every split of the shortest descending pattern at $W$. Beyond it every center at the indicated score is positive and strictly below the reference. The strict inequality for the maximum uses [closedness](Patterns/AxisClosed.lean), the [upper bound](Patterns/AxisFailure.lean) and validity on $[0,1]$. It gives no formula for the maximum.

With the opposite sign, [`Patterns.Weighted.Second.above_endpoint`](Patterns/SecondEndpoints.lean) proves that all sufficiently long words in this column lie strictly above the reference. For instance, this holds for $P=2,\ 2\le K\le57$. Finite lengths and other columns still have to be checked before including the root in $E$. For all 486 cutoff pairs of positive sign, the next step is [the integer switching law on the tail](Turning.md). For a complete single-column example see [score five](Fifth.md).

<a name="formula"></a>
## Second order for all four orientations

Fix an admissible pattern, a weight $z\ge0$ and a score $k\ge1$. Put $g=\lim_nG_{n,k}$ and $M=k+1-g$. Let $d$ be the [first correction](Patterns/EventualRate.lean). The asymptotic formula in [`Patterns.Weighted.Second.gap_error`](Patterns/SecondGap.lean) is
$$
 G_{n,k}=g+M\left(\frac d n+\frac{S_2-d^2/2}{n^2}\right)+O(n^{-3}).
$$
[`Patterns.Weighted.Second.gap_expansion`](Patterns/SecondGap.lean) also gives convergence after multiplying the remainder by $n^3$. No uniformity in a varying score or weight is needed here.

The proof expands the [shifted binomial counts](Patterns/SecondRows.lean) through two orders. Write $s$ for the degree, $a$ for the offset, and $y,v$ for the mean and variance of the tiling cost at the shifted score. The [moment recurrence](Patterns/SecondMoments.lean) accounts for the boundary. The quadratic coefficient in the logarithm of the normalized count is
$$
 B_k=\frac12\left[s(s-1)v-s\left(a+y+\frac{s-1}{2}\right)^2-\frac{s(s^2-1)}{12}\right],
 \qquad S_2=2B_k-B_{k-1}-B_{k+1}.
$$
[`Patterns.Weighted.Second.words`](Patterns/SecondWords.lean) obtains this coefficient by polynomial identities. This avoids taking a logarithm of a zero count. The cross term $-d^2/2$ enters when the neighboring product is divided by the squared center.

At the critical odd score, $d=0$ and $g=D_K(W/P^2)$. Thus [`Patterns.Weighted.Second.critical_limit`](Patterns/SecondCritical.lean) gives
$$
 \lim_{n\to\infty}n^2(G_{n,j}-g)=(j+1-g)S_2.
$$
The factor $j+1-g$ is positive. The symbol $S_2$ here uses the score $j$. The [research note](../two-run/critical-function/06-second.md) indexes the same quantity by $m=j+1$.

<a name="signs"></a>
## Which signs were checked?

| Range | Positive | Negative | Lean |
|---|---|---|---|
| Odd $3\le j\le31$, every $1\le P<j$ | $P>1$ or $j\le9$ | $P=1,\ j\ge11$ | [`Patterns.Weighted.Second.Bounds.small_sign`](Patterns/SecondSmall.lean) |
| $P=2$, odd $33\le j\le59$ | $j\le57$ | $j=59$ | [`Patterns.Weighted.Second.Bounds.two_sign`](Patterns/SecondExamples.lean) |
| $P=3$, two individual checks | $j=689$ | $j=691$ | [`Patterns.Weighted.Second.Bounds.three_sign`](Patterns/SecondExamples.lean) |

There are 243 positive and 13 negative results. These 256 checks do not establish one sign change for every $P$. The [analytic proof](../two-run/critical-function/06-second.md) and [nonvanishing argument](../two-run/critical-function/04-rigidity.md) cover additional cases.

For each row, [`Patterns.Weighted.Second.Bounds.locate`](Patterns/SecondCertificate.lean) proves $W\in(A/D,(A+1)/D]$ with $D=10^{14}$. The [integer recurrence](Patterns/SecondKernel.lean) scales mass, total cost and total squared cost at score $k$ by $(6D)^k$. Clearing positive denominators writes the numerator of $S_2$ as a difference of two nondecreasing expressions. [`Patterns.Weighted.Second.Bounds.certify`](Patterns/SecondCertificate.lean) compares the lower bound for one with the upper bound for the other. Lean reduces the integer tests with `decide +kernel`.

<a name="check"></a>
## Reproduce the result

Run from this directory. The [Python check](check_second.py) uses only the standard library and recomputes the moments by conditioning on the number of dimers. The [Lean tests](SecondTest.lean) also reject a wrong sign and a shifted bracket.

~~~sh
python3 check_second.py
lake build Patterns.SecondEndpoints
lake env lean SecondTest.lean
~~~

For installation, the full build and the axiom audit see the [Lean guide](README.md#reproduce-the-checks).
