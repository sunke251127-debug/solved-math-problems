# Positive hit weights for two-run pairs

[中文总览](overview.zh-CN.md) · [Fixed limits](../Lean/Patterns/WideCutoff.lean) · [Sign test](../Lean/Patterns/WideSigns.lean) · [Exact checks](verify_wide.py)

**摘要。** 额外命中权重允许超过 1。每个截断的最小固定列极限只用查前四列，且有时必须查到第四列。普通严格对数凹最终是否对整行成立，可以用一次或三次多项式判断，包括临界点。阶乘加权后，若从某行、某列起全部严格成立，正权重必须为 $p+1$，且两模式起始位不同。三位额外模式在该点满足全长严格性，任意正截断的最佳常数为 1。

For the sharp gap over finite lengths at fixed activity and sufficiently large cutoff, see the [length-16 transition](density.md). That question can give a different answer from minimizing fixed-column limits.

The fixed-column computation extends the [Fibonacci leading-term approach](PRIOR_ART.md#binary). The four-column rule concerns limits. For eventual strictness the critical and moving columns need separate estimates. [Source comparison](../../../CONTRIBUTIONS.md#wide)

## 1. Three questions

Count overlapping occurrences in binary words of length $n$ ending in 1. Each occurrence of either pattern contributes one to the score $k$. Each occurrence of the extra pattern also contributes a multiplicative weight $z$, so a word with $J$ extra hits has weight $z^J$. Let $b_{n,k}$ be the sum at score $k$. We take $a,b\ge1$, $p=a+b-2\ge1$. All results are invariant under splitting $p+2$ between the two runs in another way. Unless stated otherwise $z>0$ is fixed and has no upper bound.

| Type | Base | Extra | $\epsilon$ | $\rho$ | $d$ |
|---|---|---|---:|---:|---:|
| I | $10$ | $0^a1^b$ | 1 | 1 | 0 |
| II | $01$ | $1^a0^b$ | 1 | 0 | 0 |
| III | $01$ | $0^a1^b$ | 0 | 0 | 0 |
| IV | $10$ | $1^a0^b$ | 0 | 0 | 1 |

Only compare $n,k\ge1$ with $b_{n,k}>0$. Put $r=k+\rho,\ s=k+d$ and
$$
 \widehat G_{n,k}=(s+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),
 \qquad G_{n,k}=\frac{k+1}{s+1}\widehat G_{n,k}.
$$
Here are the three questions, in increasing order of the amount of finite-length information needed.

1. **Which fixed columns give the smallest limit?** For any positive cutoff $K$ and either scale, the minimum of the limits over $k\ge K$ occurs among $K,\ldots,K+3$. The first two suffice whenever $K\ge3$, $p\ge3$, or the two patterns start with the same bit. At $10,011$ with $z=20$ and $K=1$, column 4 beats all three earlier columns. See §2.
2. **When is every sufficiently long row strictly log-concave?** The table in §3 is necessary and sufficient. The most sensitive column can differ from the column minimizing the limit at a larger weight. For instance, in type I the threshold comes from column 2 for every $p$. At the threshold its limit vanishes but its finite gap is eventually positive.
3. **Can removing finitely many rows and columns make $s!\,b_{n,k}$ strictly log-concave?** For positive $z$ this requires type I or II and $z=p+1$. For $p=1$ this condition is also sufficient, even without removing any rows or positive scores. Both scales have sharp infimum 1 on every score and length tail. See §4.

The first question is entirely formalized. For the second, Lean proves the sign test on **all fixed-column limits**, the eventual reversal for a negative test and the eventual strict inequality at any given fixed column for a positive test. Section 3 gives the additional analytic proof for the zero test and the moving columns. For the third, Lean covers the necessity for every $p$, the complete $p=1$ classification and the zero-weight results. The proof here of sufficiency at $z=p+1$ is restricted to $p=1$.

There is a distinction between minimizing fixed-column limits and taking an infimum over all finite positions. For $0\le z\le1$ the [finite comparison](uniform.md) proves equality of those two quantities. No such general identity for larger activities is assumed here.

## 2. At most four columns, sharply

### Exact limits

Write
$$
 U=x+\cdots+x^p,\qquad W_0=1,\qquad W_1=U+\epsilon,\qquad
 W_{j+2}=U W_{j+1}+zx^p W_j .
$$
Let $C_j=W_j(1)$, so $C_0=1,\ C_1=p+\epsilon,\ C_{j+2}=p C_{j+1}+z C_j$. From [the literal decomposition](../Lean/Patterns/WeightedBridge.lean),
$$
 b_{n,k}=\sum_i [x^i]W_r\,\binom{n-\epsilon-i}{s},
 \qquad b_{n,k}\sim\frac{C_r}{s!}n^s.
$$
A negative upper argument gives zero. In Lean one can now set an explicit upper bound $Z$ on the activity in `Family Z`, including $Z=z$ itself. The default remains 1. The fixed-column argument needs no contraction hypothesis.

With $D_r=C_r^2-C_{r-1}C_{r+1}=(-z)^{r-1}[\epsilon(p+\epsilon)-z]$,
$$
 \gamma_k=\lim_{n\to\infty}\widehat G_{n,k}=1+\frac{sD_r}{C_r^2},
 \qquad g_k=\lim_{n\to\infty}G_{n,k}=\frac{k+1}{s+1}\gamma_k .
$$
Use $c=0$ or $d$ and put $f_k=\sigma_k\gamma_k,\ \sigma_k=(k+1)/(k+1+c)$. The exact claim is
$$
 \boxed{\ \min_{k\ge K}f_k=\min_{0\le j\le3} f_{K+j}.\ } \tag{1}
$$
Any larger number fails as a uniform bound in one of these four columns at **every sufficiently large length**. See [the limit and witness](../Lean/Patterns/WideCutoff.lean).

### Growth on the negative parity

We prove $f_{k+2}\ge\min(f_k,f_{k+1})$ whenever $k\ge3$ or $p\ge3$ or $\epsilon=0$. When $D_r\ge0$ this follows from $D_{r+1}=-zD_r,\ D_{r+2}=z^2D_r$ and monotonicity of $\sigma$. Otherwise put $R=C_{r+2}/(z C_r)$. It suffices that
$$
 R^2\ge\frac{\sigma_{k+2}(s+2)}{\sigma_k s}.
$$
The right side is at most $(1+1/k)^2$. To see this, clear denominators. The difference has coefficients
$$
 1+2(d-c),\quad 4+3(d-c)+6d,\quad 3cd+c+10d+3,\quad cd+3d
$$
in descending powers of $k$, all nonnegative. When $d=0$ the weaker condition $R\ge(3k+4)/(3k+1)$ suffices, since
$k(3k+4)^2-(k+2)(3k+1)^2=3k-2$. See [the two scale comparisons](../Lean/Patterns/WideScale.lean).

**Even $r$.** Here $D_r<0$ implies $\epsilon=1$ and $z<p+1\le2p^2$. We have $p C_{r+1}\ge z C_r$. Otherwise $C_r^2<C_{r-1}C_{r+1}$ would give $p C_r< z C_{r-1}$ and then $C_{r+1}>2p C_r$, a contradiction. Thus $R\ge2$.

**Odd $r=2i+1$.** An induction gives
$$
 C_{2i+1}\le ((i+1)p+\epsilon) C_{2i}.
$$
Indeed, in $C_{2i+3}=pC_{2i+2}+zC_{2i+1}$ use the induction hypothesis and $zC_{2i}\le C_{2i+2}$. Therefore
$$
 R=1+\frac{p^2}z+\frac{p C_{r-1}}{C_r}
 >1+\frac p{(i+1)p+\epsilon}. \tag{2}
$$
We have $i+1\le k$, and $i+2\le k$ when $k\ge3$. Thus $R>1+1/k$ if $k\ge3$ or $\epsilon=0$. In the remaining case with $p\ge3,\epsilon=1$, use $d=0$ and $R>1+1/(k+1/3)$. These are [mass estimates](../Lean/Patterns/WideMass.lean) and [their application](../Lean/Patterns/WideGrowth.lean). This proves the [two-column step](../Lean/Patterns/WidePair.lean). Applying it from $K+2$ proves (1).

### Exact choice in the exceptional cases

Here $d=0$. Among $K,K+1$ let $l$ be the first column whose determinant is nonpositive. If the determinant is zero, every limit equals 1. Otherwise (1) reduces to $l,l+2$. Put $r=l+\rho$. A direct subtraction gives
$$
 (\gamma_{l+2}-\gamma_l)C_r^2 C_{r+2}^2
 =-D_r\big(l C_{r+2}^2-(l+2)z^2 C_r^2\big). \tag{3}
$$
The sign of the parenthesis decides between the two, including exact ties. See [the selector](../Lean/Patterns/WideSelector.lean).

Only $p=1,2$ can have a strict skip beyond the first two. For $z\le p+1$ any negative determinant here is at an even index and the even argument above applies. For $z>p+1$ it is at an odd index. Thus the only possibilities are the following.

| Type | $K$ | Competing columns | $R$ at the earlier one | Later wins if |
|---|---|---|---|---|
| I | 1 or 2 | 2 and 4 | $1+p^2/z+p[p(p+1)+z]/[p^2(p+1)+(2p+1)z]$ | $R<\sqrt2$ |
| II | 1 | 1 and 3 | $1+p^2/z+p/(p+1)$ | $R<\sqrt3$ |

Each ratio decreases strictly from above its target at $p+1$ to below it at infinity for $p=1,2$. There is one switch in each case. The first switch weights for $p=1$ are approximately 17.65915 and 4.30940, respectively. At $10,011,\ z=20$ the fourth limit equals $-2121359/758641$. [Tests](../Lean/WideTest.lean) also include $p=2,\ z=400$ and a reversal that the first column alone misses.

## 3. Ordinary strict log-concavity of all sufficiently long rows

Define $Z_s(p)$ for $s=2,3$ as the unique real root larger than $p+1$ of
$$
 T_s(p,z)=[p^2(p+1)+(2p+1)z]^2-s z^2(z-p-1)=0 .
$$
Indeed after dividing by $z^2$ the first squared term strictly decreases, and the subtracted linear term strictly increases. The following table is exact, including equality.

| Type | Every sufficiently long row is strictly log-concave iff | Column with zero limit at equality |
|---|---|---:|
| I | $z\le Z_2(p)$ | 2 |
| II, $p=1$ | $z\le Z_3(1)$ | 3 |
| II, $p\ge2$ | $z\le(p+1)(p+2)$ | 1 |
| III | $z\le p^2$ | 1 |
| IV | $z\le p^2/2$ | 1 |

For $p=1$, the four thresholds are approximately $7.35299,5.73765,1,1/2$. The type I threshold at $p=3$ is exactly 36. The theorem allows the starting length to depend on both $p$ and $z$.

### Fixed-column sign test

By (1) we can work on the degree scale. For III and IV, $D_1=-z$ and $D_2\ge0$, so only the first column needs checking. For I and II, the even indices $r=2,4$ give strictly positive limits for $k\le4$. Indeed
$$
 8z(p+1-z)\le(p+1+z)^2\le[p(p+1)+z]^2=C_2^2,\qquad C_4\ge zC_2.
$$
The first difference is $(p+1-3z)^2$. The numerator $C_r^2\gamma_k$ at $r=3$ is $T_s(p,z)$.

In I this leaves $r=5$ for $k=4$. If $T_2\ge0$ then $z<10p^2$. Otherwise $C_3/z\le (p+1)/10+2p+1\le 7p/2$, whereas $2(z-p-1)\ge16p^2$, a contradiction. From (2),
$$
 \frac{C_5}{z C_3}>1+\frac1{10}+\frac13=\frac{43}{30}>\sqrt2 .
$$
Thus $C_5^2-4z^4(z-p-1)>0$ when $T_2\ge0$. See [the fifth mass](../Lean/Patterns/WideFifth.lean).

In II the first column gives the additional test $z\le(p+1)(p+2)$. At this weight $C_3/z=3p-1+4/(p+2)$, which is smaller than $\sqrt3(p+1)$ for $p=1$ and larger for $p\ge2$. For $p=2$ compare $6$ with $3\sqrt3$, and for $p\ge3$ use $3p-1\ge2(p+1)$. This gives the two rows of the table. The [formal test](../Lean/Patterns/WideSigns.lean) retains the minimum of the two polynomial tests and so avoids radicals.

For $k\ge3$ a negative determinant gives $R>1+1/k$ by the same odd estimate or by $R\ge2$. Thus $\gamma_{k+2}>\gamma_k$ on that parity. A zero limit at an allowed endpoint can therefore occur only in the listed column. Above each threshold a strictly negative limit gives a strict reversal in every sufficiently long row.

### A zero limit still gives a strict finite inequality

Let $m_r=W'_r(1)/C_r$, $\mu=(p+1)/2$ and $\delta_i=\mu-(m_{i+1}-m_i)$. The recurrence at $x=1$ and its derivative give
$$
 \delta_0=\epsilon/2,\qquad
 \delta_{i+1}=\frac{z C_i}{C_{i+2}}(1-\delta_i),\qquad 0\le\delta_i<1.
$$
This is also the mean delay in the [coupled walk](long-walk.md), with no restriction on the activity. For fixed $k$, the first correction of the binomial sum is
$$
 b_{n,k}=\frac{C_r n^s}{s!}
 \left[1-\frac{Y_k}{n}+O(n^{-2})\right],
 \qquad Y_k=s(m_r+\epsilon)+\frac{s(s-1)}2 .
$$
It follows that
$$
 \widehat G_{n,k}=\gamma_k+\frac{s C_{r-1}C_{r+1}}{C_r^2 n}
 \left[p+2-(s+1)\delta_r+(s-1)\delta_{r-1}\right]+O(n^{-2}). \tag{4}
$$
The bracket is $Y_{k-1}-2Y_k+Y_{k+1}$. For $s\le2$ it is positive because $p\ge1$ and $\delta_r<1$. The only remaining zero has $p=1,r=s=3$, in II. There $z<6$ and
$$
 \delta_3\le z C_2/C_4=\frac{z(2+z)}{2+5z+z^2}<\frac34
$$
by $z^2-7z-6<0$. Again the bracket is positive. This settles every fixed column at the endpoint.

### No moving column can spoil ordinary strictness

Here $p,z$ are fixed. To make the uniformity precise, suppose that strictness fails along a sequence $n\to\infty$. Pass to a subsequence with fixed $k$ or with $k\to\infty$. The fixed case has just been treated.

For $p\ge2$ use the [length saddle estimate](length-saddle.md). Its proof works for any fixed finite $z>0$ with constants allowed to depend on $z$. Specifically, replace the bound $4zx^p/U^2\le4$ by $4zx^p/U^2\le4z$, and the root ratio bound by
$$
 q_z=\frac{\sqrt{1+4z}-1}{\sqrt{1+4z}+1}<1 .
$$
In the small complex neighborhood take a bound strictly between $q_z$ and 1, reducing the radius if needed. The geometric-series derivative bounds acquire a factor depending only on $z$. Nonnegative coefficients still give the same bound off the central arc. The variance lower bound comes from $x/(1-x)$ alone. These changes justify the expansion for fixed $z$, including the two ends. Away from $k/n=1/2$, $G=H+O(1/k)$ with $H=\mu_x^2/V_x$ positive and bounded below, where $\mu_x,V_x$ are the first two log derivatives of the dominant base. At $k/n\to0$, $H\to1$. At $k/n\to1/2$, the last-column estimate gives $G\to\infty$, whether the excess length stays bounded or grows.

For $p=1$ use the [three-letter saddle estimate](row-saddle.md). At fixed positive $z$ the amplitude is positive, the bounded-radius ratio of the two roots stays strictly below 1, and the large-radius estimate uses a positive constant proportional to $1/\sqrt z$. The path polynomial has nonnegative coefficients also when $z>1$ since the exceptional dimer has weight 1 or $z$. Thus the same proof gives the positive interior limit, the limit 1 at zero density, and divergence at the right end, including the bounded excess case. Taking a subsequence along which $k/n$ converges now contradicts the assumed failure. This proves the eventual-row table.

These estimates concern a fixed activity. There is no claim here that the same onset works with $z$ growing with $n$ or $k$.

## 4. The isolated positive activity

For fixed $z>0$ with $\epsilon(p+\epsilon)\ne z$, the determinants alternate strictly. Given any $K\ge1$, the two fixed columns $K,K+1$ have limiting degree-scaled gaps strictly on opposite sides of 1. They both have positive support at every sufficiently large length. In particular, no score and length cutoffs can guarantee even $\widehat G\ge1$.

Thus an eventual factorial inequality requires $\epsilon=1$ and $z=p+1$. Then $C_j=(p+1)^j$ and every fixed-column limit on either scale equals 1. See [the literal obstruction](../Lean/Patterns/ResAlternation.lean). The limit alone does not determine which side of 1 the finite values lie on.

When $p=1$, the [path argument](weighted-caps.md) does give strictness at every positive center. With path index $R=k+1+\rho$ the first dimer has weight 1, later dimers have weight 2. Put $X_R=\sum_i A_R(i)f_i$ for their tile counts $A_R(i)$ and $f_i=\binom{n-i}{k}$. The [two-step Cassini bound](../Lean/Patterns/ResCassini.lean) yields
$$
 X_R^2-X_{R-1}X_{R+1}\ge
 \begin{cases}
 0 & R\ \text{even},\\
 -2\cdot4^h f_{h+2}(f_{h+1}-f_{h+2}) & R=2h+3.
 \end{cases}
$$
If $E=n-\lceil R/2\rceil-k$ and the right neighbor is positive, then $E\ge1$. In the odd case
$$
 X_R\ge2^h(h+3)f_{h+2},\qquad
 E(f_{h+1}-f_{h+2})\le k f_{h+2},\qquad (h+3)^2>2k .
$$
Consequently $E X_{R-1}X_{R+1}<(E+1)X_R^2$ on both parities. The two reverse minors and the vertical Newton inequality give
$$
 (k+1)(E+1)b_{n,k-1}b_{n,k+1}\le k E X_{R-1}X_{R+1}.
$$
The right neighbor zero case is immediate. Combining the two estimates proves $\widehat G=G>1$ at every finite supported center. See [the comparison](../Lean/Patterns/ResNewton.lean) and [the literal theorem](../Lean/Patterns/ResWords.lean).

For every $N,K\ge1$,
$$
 \inf_{\substack{n\ge N,\ k\ge K\\ b_{n,k}>0}}\widehat G_{n,k}=1
$$
by letting $n$ grow in column $K$. [The formal infimum](../Lean/Patterns/ResSharp.lean) includes both scales. In the notation of [nested chains](nested-lean.md), this proves the complete two-pattern classification for positive weights at first width one, including both choices of which coordinate to increase.

### The zero endpoint

At $z=0$ use $0^0=1$. For any nested chain with at least one extra, a nonzero contribution must avoid the first extra. It then avoids all the later extras. The [formal reduction](../Lean/Patterns/ResZero.lean) proves equality of all counts via their first-bit recurrences, allowing arbitrary gaps between thresholds. Thus the [zero-weight theorem](../Lean/Patterns/ResAvoid.lean) gives $\widehat G>1$ at every supported positive center and infima $1$ and $(K+1)/(K+1+d)$ for the two scales, respectively.

## 5. Reproduction

From this directory run

~~~sh
python3 -B -E -S verify_wide.py
cd ../Lean
lake build
lake env lean ResTest.lean
lake env lean WideTest.lean
lake env lean Audit.lean
~~~

The [Python check](verify_wide.py) compares 275,968 tails of exact limits on the two scales, including 42 strict skips in this grid. It matches 338,256 coefficient values against an independent word automaton and checks 7,620 finite centers at $z=p+1$. The larger $p$ cases in this last finite sample are checks only. It also checks 288 positive finite determinants at zero limiting gap. The [two-pattern tests](../Lean/ResTest.lean) include literal counts 53 and 36 at $n=7,k=2$, the arbitrary-cutoff formula and zero-weight chains. The [limit tests](../Lean/WideTest.lean) include integer and fractional activities above 1, a cubic endpoint, and an explicit fourth-column minimum.
