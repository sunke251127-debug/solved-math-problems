# How long can the pattern be at a bounded score?

[中文](LongPattern.zh-CN.md) · [Model and reference](Axis.md#model) · [Bounding the word length](ScoreBands.md) · [Density and high scores](Bulk.md#columns) · [Lean index](README.md#critical)

At a fixed score, a [second bound](Uniform.md) removes the weight from the cutoff. The smaller of the two cutoffs works at every weight.

**Explicit cutoff.** Binary words end in 1 and occurrences may overlap. The base pattern is 01 or 10. Each hit of the extra pattern $0^a1^b$ or $1^a0^b$ contributes a factor $z\ge0$. Let $p=a+b-2\ge P\ge1$. For word length $n\ge1$ and score $k\ge K\ge1$, let $b_k>0$ be the weighted count, $G=(k+1)(1-b_{k-1}b_{k+1}/b_k^2)$ and $D$ the [two-term reference](Axis.md#model). Lean proves the following for all four orientations and every split.

$$
p\ge5,\qquad 32(k+3)^2z\le p
\quad\Longrightarrow\quad
G\ge D+\frac{k+1-D}{(k+3)n}\ge D+\frac{1}{3n}.
$$

[`Patterns.Weighted.LongPattern.reference_margin`](Patterns/LongPatternReference.lean) and [`Patterns.Weighted.LongPattern.third`](Patterns/LongPatternReference.lean) include equality in the hypothesis. The pattern may be longer than the word. For $k\le J,\ 0\le z\le U$, every strict failure, every tie with the reference and every global optimizer therefore satisfies

$$
 p<R(J,U),\qquad R(J,U)=\max\{5,\lceil32(J+3)^2U\rceil\}.
$$

For example, at score 1 and weight 2 the exclusion starts at $p=1024$. If all we know is $k\le8,\ z\le3$, it starts at $p=11616$. These are sufficient cutoffs. Given a score bound, [a second theorem](ScoreBands.md#compact) also gives existence of a word-length bound on the [entire set of weights with nonnegative first correction](Ray.md#corner).

<a name="rows"></a>

## 1　Normalize by the total mass

Fix $n$. At each neighboring score $i$ set $s=i+d,\ r=i+\rho$. The four orientations have shifts $(e,\rho,d)=(1,1,0),(1,0,0),(0,0,0),(0,0,1)$ in order. Here $e$ is both the starting shift and the boundary weight of the first step. Write $u$ for the current shift and define

$$
 f(u)=\binom{n-u}{s}_+,\qquad
 A_v f(u)=\frac{v f(u)+\sum_{\ell=1}^p f(u+\ell)}{p+v}.
$$

The binomial is zero for top index below $s$, including negative top indices at $s=0$. Set $C_0=1,\ C_1=p+e,\ C_{r+2}=pC_{r+1}+zC_r$. The [weighted counting recurrence](Patterns/WeightedBridge.lean) and [`Patterns.Weighted.LongPattern.two`](Patterns/LongPatternRecursion.lean) give

$$
\begin{aligned}
 F_0&=f,\qquad F_1=A_e f,\qquad b_i=C_rF_r(e),\\
 F_{r+2}(u)&=(1-q)A_0 F_{r+1}(u)+q F_r(u+p),\qquad
 q=\frac{zC_r}{C_{r+2}}\le\frac z{p^2}.
\end{aligned}
$$

The recurrence runs at fixed $s$. Write $H_r$ for its normalized result with $z$ set to 0. It is an iteration of single-step averages, nonnegative and nonincreasing in the shift.

<a name="pair"></a>

## 2　Compare a double step with two single steps

Set $M=k+3$ and suppose $s+1\le M$ and $u+(r+2)p\le Mp$. Compare $X=H_{r+2}(u)$ with $Y=H_r(u+p)$. There are $p(p-1)/2$ ordered pairs of positive shifts with sum at most $p$. Each contributes at least $Y$ and the denominator of the average is at most $p(p+1)$. Thus $Y\le3X$ for $p\ge5$ by [`Patterns.Weighted.LongPattern.pair_three`](Patterns/LongPatternAvoid.lean).

The sum of the shifts differs from $p$ by at most $p$. When $a\le Mp,\ b\le a+p$, [`Patterns.Weighted.LongPattern.shift_scaled`](Patterns/LongPatternBinomial.lean) gives $(n-2Mp)f(a)\le n f(b)$. This follows by summing Pascal differences and still holds if the left coefficient is negative. Single-step averages preserve this inequality. Using both orders of the shifts and averaging, [`Patterns.Weighted.LongPattern.compare_pair`](Patterns/LongPatternAvoid.lean) gives

$$
 (n-2Mp)Y\le nX,\qquad (n-2Mp)X\le nY,
 \qquad n|Y-X|\le6MpX .
$$

## 3　Propagate the error through all rows

Put $\beta=8Mz/p$. The hypothesis gives $M\beta\le1/4$. By induction [`Patterns.Weighted.LongPattern.perturb`](Patterns/LongPatternPerturb.lean) proves that whenever $r\le M,\ s+1\le M,\ u+rp\le Mp$,

$$
 n|F_r(u)-H_r(u)|\le r\beta H_r(u).
$$

The first two rows agree exactly. At step $r+2$ the first term has error constant at most $(r+1)\beta$. By the pair comparison the second term costs at most $3r\beta+6Mp$ relative to the same baseline $X$. Using $3r\beta\le2Mp$ and $qp^2\le z$ gives

$$
 (1-q)(r+1)\beta+q(3r\beta+6Mp)
 \le(r+1)\beta+8qMp\le(r+2)\beta .
$$

This proof never divides by the baseline count. At all three scores $i=k-1,k,k+1$ we have $r\le k+2$, so [`Patterns.Weighted.LongPattern.words_ratio`](Patterns/LongPatternWords.lean) allows one radius $\delta=(k+2)/(4(k+3))$ for all three,

$$
 (n-\delta)H_r(e)\le n F_r(e)\le(n+\delta)H_r(e).
$$

<a name="gain"></a>

## 4　Keep a strict finite-length margin

Let $x,y,w$ denote the three normalized counts in score order and $X,Y,W$ their zero-weight counterparts. The upper bound and $y>0$ imply $Y>0$. Put $s=k+d,\ v=n-e+1-s$. By [`Patterns.Weighted.LongPattern.avoid_bound`](Patterns/LongPatternCross.lean) the [finite cross inequality at weight zero](Patterns/AvoidBridge.lean) becomes

$$
 1\le v\le n,\qquad (s+1)vXW\le s(v-1)Y^2 .
$$

Put $\alpha=1-4\delta=1/(k+3)$. After clearing denominators, the finite-length correction absorbs the errors of all three counts since

$$
\begin{aligned}
 v(n-\delta)^2-(v-1)(n+\delta)^2
   &=(n+\delta)^2-4n\delta v\\
   &\ge\alpha n^2\ge\frac{\alpha}{n}v(n-\delta)^2 .
\end{aligned}
$$

Hence [`Patterns.Weighted.LongPattern.transfer`](Patterns/LongPatternTransfer.lean) gives $(s+1)xw\le s(1-\alpha/n)y^2$, even with a zero neighbor. Write $g$ for the limit of this column. The original scale uses $T=k+1$ and the degree scale uses $T=s+1$. The mass formula gives $T-g=T s C_{r-1}C_{r+1}/((s+1)C_r^2)>0$. By [`Patterns.Weighted.LongPattern.margin`](Patterns/LongPatternMargin.lean) the gap in the corresponding scale is at least

$$
 g+\frac{T-g}{(k+3)n}>g.
$$

For the original scale, the [column bound](Patterns/EnvelopeColumns.lean) gives $g\ge D$ and the expression is increasing in $g$. At $k=1$ we have $D\le2/3$, and at $k\ge2$ we have $D\le1$. Thus $(k+1-D)/(k+3)\ge1/3$.

<a name="scope"></a>

## Uses and verification

* [`Patterns.Weighted.LongPattern.below`](Patterns/LongPatternBound.lean) gives the finite cutoff including all ties with the reference. [`Patterns.Weighted.LongPattern.optimizer_lt`](Patterns/LongPatternBound.lean) gives $p<R(k,z)$ directly for a global optimizer.
* [`Patterns.Weighted.LongPattern.pattern_tail`](Patterns/LongPatternBound.lean) proves the long-pattern input to the [rectangle reduction](Bulk.md#columns) unconditionally. [`Patterns.Weighted.LongPattern.rectangles`](Patterns/LongPatternApplications.lean) needs only the high-score estimate and strict improvement at low density. If $16U\le\max(16,P+2)^2$, [`Patterns.Weighted.LongPattern.small`](Patterns/LongPatternApplications.lean) needs only the high-score estimate on $[0,U]$.
* Under those two analytic hypotheses [`Patterns.Weighted.LongPattern.uniform_minimum`](Patterns/LongPatternApplications.lean) retains every optimizer on any bounded weight interval. Word lengths in this rectangle can still be unbounded. The [score band argument](ScoreBands.md) explains when finitely many lengths suffice.

~~~sh
lake build
lake env lean LongPatternTest.lean
lake env lean ScoreBandsTest.lean
lake env lean InventoryTest.lean
~~~
