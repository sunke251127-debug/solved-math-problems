# Which centers ever violate the reference?

[中文](Ratio.zh-CN.md) · [Counts](Axis.md#model) · [Minimizers](Ray.md) · [Six exceptions](Slope.md#six) · [Lean examples](RatioTest.lean) · [Optimal limiting slopes](../two-run/fixed-rate.md)

Let $P,K\ge1$ and let $j$ be the first odd score at least $K$. Keep center scores $K\le k\le J$ with $j\le J$. Use the original reference $D$ and all positive middle counts. A center specifies a direction, a split, a length $n$ and a score. It does not specify a weight.

<a name="axis"></a>
## 1. A finite set on the whole axis

**Each condition in the table is equivalent to $j\le P$.** We include all nonnegative weights, even those where some other center has already failed. A tie here means equality to the reference, regardless of the infimum.

| The finite set | Lean |
|---|---|
| Centers with $G<D$ somewhere | [`Patterns.Weighted.Ratio.finite_iff`](Patterns/RatioDichotomy.lean) |
| Centers with $G\le D$ somewhere | [`Patterns.Weighted.Ratio.all_weights`](Patterns/RatioAxis.lean) · [`Patterns.Weighted.Ratio.violation_subset`](Patterns/RatioDichotomy.lean) |
| Pairs $(z,c)$ with $G_c(z)=D(z)$ | [`Patterns.Weighted.Ratio.pairs_iff`](Patterns/RatioDichotomy.lean) |

For instance, take $K=4,J=9$. At $P=5$ only finitely many centers ever fail, yet the length-$12$ center already [rules out all sufficiently large weights](Slope.md#six). At $P=4$ infinitely many centers fail. This counts **centers**. Bounding the number of intervals requires more information.

For $j>P$ choose any weight above the [first-order root](Axis.md). Every sufficiently large length gives a violation at score $j$ by [`Patterns.Weighted.Ratio.length_escape`](Patterns/RatioDichotomy.lean). Every violating center has a contact at a smaller positive weight by [`Patterns.Weighted.Ratio.contact_before`](Patterns/RatioDichotomy.lean). Infinitely many pairs need not mean infinitely many distinct weights.

For $j\le P$ the first correction stays strictly positive. On bounded weight intervals [`Patterns.Weighted.Ratio.compact_strict`](Patterns/RatioAxis.lean) excludes long words using a finite cover. The next section covers the remaining ray. Each fixed center has only [finitely many contact weights](Contacts.md#bounds).

<a name="length"></a>
## 2. An explicit length cutoff for sufficiently large weights

Suppose $j\le P$. Write $r=k+\rho$ for the tiling index, $s=k+d$ for the binomial index and $\epsilon$ for the boundary shift. Use the same direction conventions as in the [count recurrence](Patterns/JointWords.lean). Put

$$
 H=\epsilon+\lfloor r/2\rfloor p+s+
   \mathbf1_{\{r\ \mathrm{odd},\ \epsilon=0\}}.
$$

The coefficient at degree $\lfloor r/2\rfloor$ of the middle count is positive exactly when $n\ge H$, by [`Patterns.Weighted.Ratio.needed_iff`](Patterns/RatioSupport.lean). If that degree is present, [`Patterns.Weighted.Ratio.strict_at_top`](Patterns/RatioFixed.lean) gives $G>D$ eventually for each fixed center. [`Patterns.Weighted.Ratio.band_strict`](Patterns/RatioBand.lean) makes the conclusion uniform in the whole band, using the [joint limit](Ray.md#corner) for long words and the [pattern cutoff](Uniform.md) $B$.

At every sufficiently large weight, **every** center in the band satisfying $G\le D$ lies in the explicit finite set of [`Patterns.Weighted.Ratio.table`](Patterns/RatioTable.lean) and [`Patterns.Weighted.Ratio.finite`](Patterns/RatioTable.lean). The additional restrictions are

$$
 3\le p<B,\qquad n<H\le \lfloor(J+1)/2\rfloor(B-1)+J+3 .
$$

The upper neighbor forces $n\ge H$ when $p\le2$. For $(P,K)=(5,4)$ the witness at $k=5,n=12$ has $H=16$ and survives the cutoff. The length and pattern bounds are explicit. The weight at which they take effect is existential. To pass to all scores one still needs control of unbounded $k$.

[Two residual lengths](Space.md#strips) reduce this table further. For each column the [integer test](Space.md#test) needs at most $k$ word lengths.

<a name="product"></a>
## 3. A direct estimate for the binomial quotient

The main difficulty is the odd row $r=2m+1$. With $t=s+1$ and $x=n-\epsilon-mp-s$, a nonzero top term in the upper neighbor requires $x>p$. Let $a=\binom{x-1}p$ and $b=\binom{x+t-1}p$. For every integer $w\le\min(t,p+2)$ with $wp\ge2$, [`Patterns.Weighted.Ratio.bound`](Patterns/RatioChoose.lean) proves

$$
 A_{p,t}(x)=\frac{4tab}{x(x+1)(b-a)^2}<\frac{4}{wp^2}.
$$

To see the strictness even at $t=p+2$, set $F(v)=\prod_{i=1}^p(1+v/(x-i))$ and $L(y)=y+1/y-2$. Then $F(t)=b/a$.

1. Split each factor of $F(w)$ into $w$ unit steps. Pair opposite corners of the rectangle of denominators $x-i+h$ with $0\le h<w$. Each pair has average at most $x$, so [`Patterns.Weighted.Ratio.rectangle`](Patterns/RatioProduct.lean) gives $F(w)\ge(1+1/x)^{wp}$.
2. For $y>1$ and $M\ge2$ the second difference of $L(y^M)$ gives $L(y^M)>M^2L(y)$ by [`Patterns.Weighted.Ratio.powers`](Patterns/RatioPower.lean).
3. The secants of both $F$ and $1/F$ from the origin are nondecreasing. Thus [`Patterns.Weighted.Ratio.secant`](Patterns/RatioSecant.lean) extends the bound from $w$ to $t$ by $L(F(t))/t\ge L(F(w))/w$.

Take $w=\min(s+1,p+2)$. The [three leading coefficients](Patterns/RatioThree.lean) and [`Patterns.Weighted.Ratio.leading`](Patterns/RatioLeading.lean) now compare all four orientations at once. The elementary factor inequality is $(k+1)s(j+2)\le4(m+1)^2w$. This part of the [large-weight argument](../two-run/critical-function/03-last.md) no longer needs a comparison between different rounded lengths.
