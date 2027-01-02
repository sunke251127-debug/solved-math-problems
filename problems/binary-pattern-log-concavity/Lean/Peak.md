# Why does length 57 reach the threshold first?

[中文](Peak.zh-CN.md) · [Definition of the threshold](Barrier.md#contact) · [Density formula](../two-run/density-shape.md) · [Lean index](README.md#critical)

For extra pattern length $p+2$, let $Z_p$ be the first original weight at which the continuous density reaches $1$ at some radius. This happens only for $p\ge14$. We study the continuous density obtained from the generating functions of literal word counts. Attainment of the infimum by finite words requires [further analysis](../two-run/density-onset.md).

| Rank | Parameter | Extra length | Strict lower bound | Strict upper bound |
|---|---|---|---:|---:|
| First | $55$ | $57$ | $1187190.2024$ | $1187190.20276$ |
| Second | $56$ | $58$ | $1187224.0945$ | $1187224.09485$ |
| All others | $p\ge14,\ p\notin\{55,56\}$ | $p+2$ | $1187300$ | |

[`Patterns.Density.Peak.bounds`](Patterns/PeakOrder.lean) gives the first two rows and [`Patterns.Density.Peak.others`](Patterns/PeakOrder.lean) excludes all other parameters. Thus $Z_{55}$ is uniquely first and $Z_{56}$ uniquely second. For the restriction $p\ge P$, [`Patterns.Density.Peak.first_iff`](Patterns/PeakOrder.lean) and [`Patterns.Density.Peak.second_iff`](Patterns/PeakOrder.lean) give

$$
Z_{\ge P}=Z_{55}\iff P\le55,\qquad
Z_{\ge P}=Z_{56}\iff P=56.
$$

**How to use the result.** At $z\le1187224.0945$, any $H_p(x,z)\le1$ forces $p=55$ by [`Patterns.Density.Peak.only_first`](Patterns/PeakWindow.lean). Up to $1187300$ the only additional possibility is $p=56$ by [`Patterns.Density.Peak.dip_location`](Patterns/PeakWindow.lean). There is also a uniform estimate for lower levels. By [`Patterns.Density.Peak.depth`](Patterns/PeakWindow.lean) and [`Patterns.Density.Peak.universal`](Patterns/PeakWindow.lean), for all $p\ge1$, $d\ge0$, $0<x<1$, $z>0$,

$$
(1+d)H_p(x,z)\le1\quad\Longrightarrow\quad
z>1187190.2024\,\exp(5.89d).
$$

This extends the [relative margin of at least one part in ten thousand](Barrier.md#region) to $P\le55,K\le209$. The [return to finite words](Barrier.md#tail) still requires a high-score estimate.

<a name="proof"></a>

## How does the proof cover every radius?

**Start with the infinite ranges.** The [smooth lower bound](Barrier.md#cost) decreases over the positive integers $p\le50$ and increases for $p\ge51$. By [`Patterns.Density.Peak.outside`](Patterns/PeakOuter.lean), checking $36$ and $75$ leaves only $37\le p\le74$ for the finer estimate. For each upper bound one point suffices, as in the [witness for 55](Patterns/BulkWitness.lean) and [`Patterns.Density.Peak.fifty_six`](Patterns/PeakSecond.lean). A lower bound must exclude every possible radius.

**Change variables.** Put $U=x(1-x^p)/(1-x)$ and $e=U/\sqrt{U^2+4zx^p}$, then set

$$
y=p(1-x),\quad a=y\frac{1-e}{1+e},\quad q=x^p,\quad s=1/p.
$$

Assume $(1+d)H_p\le1$. It suffices to consider $z\le1187300\exp(5.89d)$. By [`Patterns.Density.Peak.radius_depth`](Patterns/PeakDepth.lean), [`Patterns.Density.Peak.tiny`](Patterns/PeakTail.lean) and [`Patterns.Density.Peak.tilt_le`](Patterns/PeakPrice.lean),

$$
y\ge12+8d,\qquad q\le0.000003,\qquad 0<a\le2.
$$

[`Patterns.Density.Peak.identity`](Patterns/PeakPrice.lean) gives the exact weight. Retaining the first-order contribution of the geometric tail in [`Patterns.Density.Peak.scaled_gap`](Patterns/PeakGap.lean) gives

$$
z=p^2\frac{a}{y(y-a)^2}x^{2-p}(1-q)^2,\qquad f(y,a)+qg(y,a)+7d\le0,
$$

$$
\begin{aligned}
f(y,a)&=8+\frac2a+2a+\frac{a^2}y+\frac{2a}{y^2}
 +\left(4+\frac{2y}a+\frac{2a}y\right)s-y-\frac4y,\\
g(y,a)&=\frac{(y-2)^2}a+\frac{(a-2)^2}y-\frac4a-\frac4y-5y+8+3a.
\end{aligned}
$$

<a name="row"></a>

## How is one row checked?

Each row supplies three rationals $A,B,m$. For example, [`Patterns.Density.Peak.lower55`](Patterns/PeakRows47.lean) uses

$$
(A,B,m)=(12.412908656,\ 0.844715693,\ 1.056968748).
$$

Set $r=1-A/p$, $t=r^p$, $u=y-A$ and $v=a-B$. The trial point need not be feasible or exactly stationary. By [`Patterns.Density.Peak.support_le`](Patterns/PeakSupport.lean),

$$
\begin{aligned}
z_0&=p^2\frac B{A(A-B)^2}r^{2-p},\\
\log(z/z_0)&\ge L=1-\frac Ba+1-\frac yA+2\left(1-\frac{y-a}{A-B}\right)\\
&\qquad +(p-2)\left(\frac u{p-A}+\frac{u^2}{4p^2}\right)-2.00001q.
\end{aligned}
$$

The positive $u^2$ term comes from [applying a log tangent to a square root](Patterns/PeakLog.lean). Put $J=L+m(f+qg)$. Since $m\ge0.95$, we have $L\ge J+5.89d$. Write $J_0=mf(A,B)+t(mg(A,B)-2.00001)$.

[`Patterns.Density.Peak.base_support`](Patterns/PeakSquare.lean) and [`Patterns.Density.Peak.tail_support`](Patterns/PeakSquare.lean) use the supporting plane of $b^2/a$ and the exact second-order remainder of a reciprocal. [`Patterns.Density.Peak.nearby`](Patterns/PeakTail.lean) and [`Patterns.Density.Peak.at_anchor`](Patterns/PeakTail.lean) give $|q-t|\le0.000003|u|$ and $q\ge t-(t/r)u$. Substitution in [`Patterns.Density.Peak.step`](Patterns/PeakError.lean) yields

$$
J\ge J_0+\alpha u+\beta v+Y u^2+V v^2-C|u||v|.
$$

The [coefficients](Patterns/PeakTerms.lean) are rational functions of the trial data. Each row must pass the checks below and the [remaining sign and range conditions](Patterns/PeakCertificate.lean).

$$
|\alpha|,|\beta|\le10^{-8},\qquad
Y\ge0.0005+C^2/4,\qquad V\ge1.05.
$$

Completing squares in [`Patterns.Density.Peak.complete`](Patterns/PeakQuadratic.lean) gives $J\ge J_0-10^{-12}$. Hence

$$
z\ge z_0(1+J_0-10^{-12})\,\exp(5.89d).
$$

**Last comparison.** [`Patterns.Density.Peak.certify`](Patterns/PeakCertificate.lean) requires $z_0(1+J_0-10^{-12})$ to exceed the claimed bound strictly. The [row check](Patterns/PeakArithmetic.lean) normalizes rational numbers in Lean, independently of the program used to propose the trial points. Rounded trial data suffice whenever every inequality passes. The conclusion covers all real radii.

[37–46](Patterns/PeakRows37.lean) · [47–55](Patterns/PeakRows47.lean) · [56–64](Patterns/PeakRows56.lean) · [65–74](Patterns/PeakRows65.lean) · [Ranking](Patterns/PeakOrder.lean) · [Regression examples](PeakTest.lean)
