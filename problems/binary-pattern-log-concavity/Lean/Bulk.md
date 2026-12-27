# From the density profile to finitely many columns

[中文](Bulk.zh-CN.md) · [Lean index](README.md#critical) · [Two-interval test](LocalAxis.md) · [Optimal lengths](Turning.md) · [Analytic argument in Chinese](../two-run/envelope-effective.md)

**For an explicit cutoff**, see the [threshold proof](Barrier.md). A dip requires $z>72p^2\exp(70/p+800/p^2)>10^6$. The [first threshold](Peak.md) lies strictly between $1187190.2024$ and $1187190.20276$. For $K\le89$ and [further parameters](Barrier.md#region), the reference lies strictly below the capped minimum for all positive weights. In that range [one high-score estimate](Barrier.md#tail) suffices for the search below.

**Which pattern lengths can matter?** For every actual pattern parameter $p\ge1$, radius $0<x<1$ and weight $z>0$, Lean proves

$$
H_p(x,z)\le1\quad\Longrightarrow\quad p\ge14,\qquad (p+2)^2<16z .
$$

Up to weight $U$, only lengths $16\le p+2<4\sqrt U$ can give a density dip. Lean proves the [first three steps](#proof) for the continuous function in full. [Returning to integer counts](#columns) needs a high-score estimate and a strict improvement in a specified case. [The pattern cutoff](LongPattern.md) is now explicit. Here $x$ is the generating function radius and $z$ is the original weight.

[Length bound](#proof) · [Finite scores](#pressure) · [Large weights](#share) · [Separating interval](#strip) · [Strict separation](#separation) · [Global optimum](#columns) · [Two intervals](#side) · [Reproduction](#check)

<a name="proof"></a>

## 1. A length bound from geometric sums

Use the [profile](Patterns/DensityKernel.lean) $H_p=\mu^2/V$, where $\mu,V$ are the first two logarithmic derivatives of the log of the positive-root generating function. See the [connection with word generating functions](Patterns/DensitySharp.lean). Write $S_\ell=\sum_{i=0}^{\ell-1}x^i$, $S=S_p$, $T=(1-x)^{-1}$, let $m$ be the mean on $0,\ldots,p-1$ weighted by $x^i$, and put $e=xS/\sqrt{(xS)^2+4zx^p}$.

**Step one.** Pairing the outer terms gives $xS_\ell^2\ge\ell^2x^\ell$. For $\ell=2p$ this yields $2px^p\le S_{2p}$, equivalently $S\le2(1+m)$. Together with $S\le T$ this gives $S^2\le2T(1+m)$ in [`Patterns.Weighted.LocalAxis.series_bound`](Patterns/LocalGeometric.lean). For any positive integer split $r+s=p$, use the first $r$ and the first $s$ terms respectively and multiply to get $(rs)^2x^p\le x^2S^4$ in [`Patterns.Weighted.LocalAxis.series_fourth`](Patterns/LocalGeometric.lean).

**Step two.** The [short-pattern theorem](Patterns/DensityLength.lean) excludes $p\le13$. For the remaining parameters set $M=e(1-e^2)(p/2-1-m)^2$. The truncated geometric variance is at most $m(1+m)$, while $\mu\ge T+1/2+m$ and $0\le2m\le p-1$. [`Patterns.Weighted.LocalAxis.diagonal`](Patterns/LocalSpread.lean) and [`Patterns.Weighted.LocalAxis.mixed`](Patterns/LocalSpread.lean) give

$$
\mu^2-V\ge2T(1+m)+1/4-M,\qquad M(xS)^2\le(p-2)^2zx^p.
$$

Thus $H_p\le1$ forces $(rs)^2x^p\le x^2S^4<(p-2)^2zx^p$. Taking $r=\lfloor p/2\rfloor,\ s=\lceil p/2\rceil$ and using $4rs\ge(p+2)(p-2)$ gives [`Patterns.Weighted.LocalAxis.weight_bound`](Patterns/LocalProfile.lean). Keeping [`Patterns.Weighted.LocalAxis.split_bound`](Patterns/LocalProfile.lean) can help. For $p=15$ and $z=37/2$, the inequality $56^2>13^2z$ rules out a dip.

**Step three.** Write $d=(p-2)^2$. If $H_p\le1$ and $z\le U$, then [`Patterns.Weighted.LocalAxis.dip_radius`](Patterns/LocalRadius.lean) gives

$$
\frac{1}{1+dU}\le x\le\frac{d}{1+d}.
$$

The left bound uses $S\ge1$ and $x^p\le x^3$, and the right uses $T-1\le d$. Both avoid the singular endpoints. For $P\ge1$ define

$$
h_P(z)=\inf\big(\{1\}\cup\{H_p(x,z):p\ge P,\ 0<x<1\}\big).
$$

[`Patterns.Weighted.LocalAxis.compact_least`](Patterns/LocalFloor.lean) gives a minimum over finitely many closed radius intervals together with the constant $1$. By [`Patterns.Weighted.LocalAxis.bulk_continuous`](Patterns/LocalTube.lean), $h_P$ is continuous at every positive weight. If $16z\le\max(16,P+2)^2$, [`Patterns.Weighted.LocalAxis.bulk_one`](Patterns/LocalBelow.lean) gives $h_P(z)=1$, including equality.

<a name="pressure"></a>

## From finite comparisons to the density

Fix $P,K\ge1$ and $z>0$. Write $D$ for the [original reference](Axis.md). By [`Patterns.Weighted.AxisPressure.valid_bound`](Patterns/AxisPressureWitness.lean),
$$
 z\in E(P,K)\quad\Longrightarrow\quad D\le h_P(z).
$$
If $h_P(z)<D$, [`Patterns.Weighted.AxisPressure.high_failure`](Patterns/AxisPressureWitness.lean) gives a finite failure above every score ceiling in direction III. This argument leaves equality undecided.

**Length recurrence.** Fix $p\ge2$ and a radius $0<x<1$. Use [the literal pattern](Patterns/AxisPressureLiteral.lean) with run lengths $p+1,1$. Let $B(x)$ be the [positive base](Patterns/DensityRoot.lean), $t=1/B(x)$ and $F_n=\sum_k b_{n,k}t^k$. The [extra row](Patterns/AxisPressureRows.lean) has one more free slot. Its sum $A_n$ and the [main sum](Patterns/AxisPressureTotal.lean) satisfy, for $n\ge p$,
$$
 A_{n+1}=A_n+F_n,\qquad
 F_{n+1}=F_n+t\sum_{i=1}^{p}F_{n-i}+zt^2 A_{n-p}.
$$
The pair $F_n=x^{-n}$, $A_n=x^{1-n}/(1-x)$ solves the recurrence. Compare at lengths $1,\ldots,p+1$ and use [positive coefficients](Patterns/AxisPressureCompare.lean) to get [fixed bounds](Patterns/AxisPressureBounds.lean) $0<c\le x^nF_n\le C$.

**Maximizing score.** Take any maximizing score $r_n(x)$ in the finite sum. Its term is at least $F_n/(n+1)$. On any subsequence with $r_n(x)/n\to a$, evaluating the same term at a second radius shows that $\log y-a\log B(y)$ is [maximal at](Patterns/AxisPressureStationary.lean) $y=x$. Hence [`Patterns.Weighted.AxisPressure.score_limit`](Patterns/AxisPressureConvergence.lean) gives
$$
 r_n(x)/n\to 1/\mu(x),\qquad \mu(x)=xB'(x)/B(x).
$$

**Two radii.** Suppose that all supported scores from $K$ onwards satisfy $G\ge D>0$. Put $R_k=b_{n,k+1}/b_{n,k}$. Then $(k+1)(R_{k-1}-R_k)\ge D R_{k-1}$ at these positive ratios. At $x<y$ put $r=r_n(x)$ and $s=r_n(y)$. Eventually $s\ge K$. For $r>s$ use $R_s\le B(y)$ and $R_{r-1}\ge B(x)$, then [sum the drops](Patterns/AxisPressureSensitivity.lean). The resulting bound also holds for $r\le s$.
$$
 D B(x)(r-s-1)\le r(B(y)-B(x)).
$$
Divide by length and [pass to the limit](Patterns/AxisPressureSecant.lean). Differentiate from the right at $y=x$ to obtain $D x\mu'(x)\le\mu(x)^2$. This is [the density test](Patterns/AxisPressureProfile.lean). Nonpositive targets follow from positivity. The profile at $p=1$ exceeds one.

<a name="share"></a>

## A necessary slope at large weights

Take any $p\ge\max(P,55)$ and $z\ge2000p^2$. Write $j$ for the first odd score at least $K$, $t=z/P^2$ and $S=-tO_j'(t)$ for the odd branch's logarithmic drop. Every valid point has $D<23/25$ and $S>1/4$ by [`Patterns.Weighted.AxisPressure.trial_bound`](Patterns/AxisPressureUpper.lean) and [`Patterns.Weighted.AxisPressure.large_drop`](Patterns/AxisPressureLarge.lean). If $S\le1/4$, there are finite violations at arbitrarily high scores.

**Choose the fraction first.** The [trial radius](Patterns/AxisPressureTrial.lean) $x_*=1-40/(3p)$ satisfies $x_*^p\ge1/4600000$. The equation
$$
196zx^{p-2}(1-x)^2=15(1-x^p)^2
$$
has a solution $0<x\le x_*$ by the [intermediate value theorem](Patterns/AxisPressureChoose.lean). It selects $e=7/8$ exactly. Put $a=1/(p(1-x))$, $d=1/p$ and $q=x^p/(1-x^p)$. Then $a\le3/40$, $d\le1/55$ and $q\le1/10000$. The [scaled comparison](Patterns/AxisPressureScaled.lean) gives
$$
\left(\frac{15a}{8}+\frac1{16}-\frac{7q}{8}\right)^2<
\frac{23}{25}\left(\frac{15a(a-d)}8-\frac{7q(1+q)}8+\frac{105}{512}(1/2-a+q)^2\right).
$$
Thus this profile is strictly below $23/25$.

**Bound the reference.** If $S\le1/4$, the [exponential lower bound](Patterns/AxisPressureSeventh.lean) forces $(j+1)/\sqrt t>7$. Differentiating the [two-step recurrence](Patterns/AxisPressureVelocity.lean) and using the sign of the conjugate power yields
$$
(1+4t)tE_j'(t)\ge ((j+1)\sqrt{1+4t}-1)E_j(t),\qquad E_j(t)=t^j/C_j(t)^2.
$$
Since $t\ge2000$, the loss in value on the odd branch is [at most](Patterns/AxisPressureRadial.lean) $3/40$. Both reference branches now exceed $23/25$. This gives a [strict dip](Patterns/AxisPressureLarge.lean) and hence the finite violations above. The slope at valid points by itself does not settle the number of intervals.

<a name="strip"></a>

## A closed interval of failures

For $P\ge55$, $K\ge278$, set $t=z/P^2$. Every positive valid weight satisfies one of the following by [`Patterns.Weighted.AxisPressure.separate`](Patterns/AxisPressureSeparate.lean).

* $t<506$ and $S<3/100$.
* $t>756$ and $S>1/4$.

At every $506\le t\le756$ and every score ceiling $N$, [`Patterns.Weighted.AxisPressure.excluded_strip`](Patterns/AxisPressureSeparate.lean) gives a finite witness in direction III with $p=P$, $k>N$. This separates the two possible ranges. It leaves the [connectedness tests](Axis.md#hole) inside them open.

**Upper bound from four radii.** Use the preceding equation at $p=P$ and replace the trial radius by $1-c/P$. For $8\le c\le15$ its [shifted power](Patterns/AxisPressureShifted.lean) with exponent $P-2$ increases with $P$. The [four rational checks](Patterns/AxisPressureFour.lean) make the left side of the equation at least $15$ at that radius whenever $t\ge u$. At the selected root we have $a\le1/c$, $q\le10^{-5}$. The [quadratic comparison](Patterns/AxisPressureQuadratic.lean) at the upper corner then gives a profile strictly below $r$.

| $u$ | $c$ | $r$ |
|---:|---:|---:|
| $506$ | $1000/79$ | $0.980$ |
| $600$ | $1000/78$ | $0.964$ |
| $702$ | $2500/193$ | $0.952$ |
| $756$ | $4000/307$ | $0.944$ |

**Lower bound on the reference.** Write $m=j+1$. For $t=s(s+1)$ the two characteristic roots are $s+1,-s$. Up to $s=27$, the [power bound](Patterns/AxisPressureMonomial.lean) reduces $m^2(s/(s+1))^m$ to its value at $m=280$. At $s=22$ this bounds the [initial drop](Patterns/AxisPressureEntrance.lean). At $s=24,26,27$ it gives [lower bounds](Patterns/AxisPressureFloors.lean) for the reference through $t=600,702,756$, respectively, matching the first three targets. Beyond the last threshold, if $S\le1/4$, [two successive estimates](Patterns/AxisPressureBootstrap.lean) give $m/\sqrt t>8$ and then $m/\sqrt t>9.7$. The loss in value is at most $25/484$, which suffices for the fourth target.

<a name="separation"></a>

## A strict gap from pointwise estimates

Let $D$ be the [fixed-column reference](Axis.md) and $G_c$ the actual gap at a finite center $c$. We want some $G_c<h_P$ at each weight. If $D<h_P$, [approximation by literal observations](Patterns/AxisWords.lean) suffices. Since $D<1$, only $h_P\le D$ requires a [separate strict improvement](Patterns/LocalBelow.lean). An interior density minimum then exists. If some sequence of admissible values satisfies $k(G_k-h_P)\to a<0$, [`Patterns.Weighted.LocalAxis.improvement_of_limit`](Patterns/LocalBelow.lean) gives the strict comparison. This limit uses a separate [saddle-point argument](../two-run/density-onset.md).

[`Patterns.Weighted.LocalAxis.uniform_sample`](Patterns/LocalMargin.lean) proves that on any compact set of positive weights, pointwise separation gives a single integer $N$ such that at each weight a finite center satisfies

$$
p,k,n\le N,\qquad G_c(z)+\frac1{N+2}<h_P(z).
$$

The selected center can change with the weight. In particular this holds on $[1,16]$ for all $P,K\ge1$ without extra assumptions.

<a name="columns"></a>

## From a score bound to the global optimum

Take $1\le z\le U$. Once strict separation is known, the high-score estimate is the only external input in the next step. The fixed-score estimate holds for every word length by a direct comparison with zero weight.

| Range | Estimate and status | Lean consequence |
|---|---|---|
| [High scores](../two-run/envelope-tail.md) | For each $m\ge0$, all sufficiently high scores satisfy $G_c\ge(1-1/(m+2))h_P$, uniformly in weights, patterns and word lengths. | [`Patterns.Weighted.LocalAxis.ScoreTail.cut`](Patterns/LocalScore.lean) uses $m=N$ to beat every high score with a bounded observation. High scores may still violate the reference. |
| [Long patterns at fixed scores](LongPattern.md) | Lean proves $G_c\ge D+1/(3n)$ when $p\ge5$ and $32(k+3)^2z\le p$. | [`Patterns.Weighted.LongPattern.pattern_tail`](Patterns/LongPatternBound.lean) discharges the pattern bound in the rectangle argument. |

[`Patterns.Weighted.LongPattern.rectangles`](Patterns/LongPatternApplications.lean) combines strict improvement at low density with the high-score estimate. Each value outside the rectangle at or below the reference is strictly beaten inside it by a center with bounded word length. Write the rectangle as $p,k\le B$. On any bounded interval $[0,U]$, [`Patterns.Weighted.LocalAxis.Rectangles.uniform_minimum`](Patterns/LocalMinimum.lean) gives a common $B$ such that

$$
\Gamma_{P,K}(z)=\min\big(\{D(z)\}\cup
 \{G_c(z):P\le p\le B,\ K\le k\le B,\ b_{n,k}>0\}\big).
$$

Every finite optimizer lies in the rectangle. If only the reference term realizes the minimum, the infimum over literal observations may be unattained. This formula allows unrestricted word lengths. [On the first-order cap](ScoreBands.md#all), [`Patterns.Weighted.LongPattern.full`](Patterns/LongPatternFull.lean) also gives a common finite list of lengths on each compact interval. If $16U\le\max(16,P+2)^2$, only the high-score estimate is needed there. [`Patterns.Weighted.LocalAxis.Rectangles.failures`](Patterns/LocalApplications.lean) further shows that if the shortest failing length diverges to the right of a root, **every** failure sufficiently close on that side lies inside the rectangle. This supplies the stronger input for the [length-switch criterion](Turning.md#global).

<a name="side"></a>

## Which estimates enter the two-interval question?

At a valid weight $t>1$, every finite value is at least $D(t)$. Strict separation therefore gives $D(t)<h_P(t)$. Continuity and the high-score estimate rule out all sufficiently high failing scores immediately to the left of $t$ by [`Patterns.Weighted.LocalAxis.ScoreTail.left`](Patterns/LocalScoreSide.lean). [`Patterns.Weighted.LocalAxis.two_of_estimates`](Patterns/LocalScoreSide.lean) combines this fact with the [return criterion for short patterns](LocalAxis.md#transfer). This route uses the shape of the long subfamily, the left sign at short contacts, strict improvement at valid weights and the high-score estimate. The explicit cutoff in the second row is unnecessary for this step.

With only the shape of the long subfamily, the sign at short contacts and the high-score estimate, [`Patterns.Weighted.LocalAxis.Obstruction.dip`](Patterns/LocalDip.lean) shows that a new return $t$ must satisfy

$$
16t>\max(16,P+2)^2,\qquad h_P(t)\le D(t)<1.
$$

The finite ranges above locate the interior density minimum in this case. The high-score asymptotic estimate, the sign of the saddle correction and the interval computations in the full two-interval proof remain outside Lean.

<a name="check"></a>

## Reproduction

The [focused tests](BulkTest.lean) cover the boundary $p=14,\ z=16$, the improved split at $p=15$, a genuine interior dip and the finite-column conclusion.

~~~sh
lake build
lake env lean AxisPressureTest.lean
lake env lean BulkTest.lean
lake env lean LocalAxisTest.lean
lake env lean InventoryTest.lean
python3 -B -E -S -X utf8 ../two-run/check_index.py
~~~
