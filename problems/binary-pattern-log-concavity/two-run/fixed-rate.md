# Optimal score constants after taking the weight limit

[中文](fixed-rate.zh-CN.md) · [Orientations](envelope.md) · [Finite signs](small-pattern-sign.md) · [Two remainders](../Lean/Space.md) · [Independent checks](verify_fixed_rate.py)

<a name="result"></a>
## 1　Take the weight limit first

A center fixes the orientation, the two run lengths, the word length $n$ and the central score $k\ge1$. Denote it by $c$. The extra pattern has length $p+2$, with $p\ge2$ on this page. We consider only centers with a positive middle count. Write $b_i=b_{n,i}(z)$ and $G_c=(k+1)(1-b_{k-1}b_{k+1}/b_k^2)$. Define

$$
 L(c)=\lim_{z\to\infty}\frac{-G_c(z)}z,\qquad
 H(c)=(k+2)L(c),\qquad
 M(P,K)=\sup_{p\ge P,\ k\ge K,\ c} H(c).
$$

Here $P\ge2,K\ge1$. First fix the center and take the limit. Only then optimize over all admissible centers. For simultaneous variation of $z,k,n,p$ see the [uniform tail estimate](global-tail.md). Equation (3) gives the support. The two lengths enter only through $p$.

Put $S_p(u)=1+u+\cdots+u^{p-1}$ and define

$$
 C_p=\max_{0\le u\le1}\frac{4u^{p-2}}{S_p(u)^2},\qquad
 B(k)=\frac{36(k+1)(k+2)(k-2)(2k-3)}
 {(2k+1)^2(2k+2)^2(2k+3)}.
$$

**Theorem.** Every $L(c)$ exists and is nonnegative. The optimal constants are given below.

| Cutoffs | $M(P,K)$ | Attained at a finite center? |
|---|---|---|
| $P=2$ | $C_2=4$ | No |
| $P=3$ | $C_3$ | No |
| $P=4,5$ | $1/2$ | No |
| $P=6,\ 1\le K\le11$ | $B(\max(6,K))$ | Yes, at the positions below |
| $P=6,\ K\ge12$ or $P\ge7$ | $C_P$ | No |

In the attainment case all optimizers have $p=6$, orientation III, $k=\max(6,K)$ and $n=2k+3$, with any split. In particular, $K\le6$ gives $864/5915$. For $p\ge3$, finding $C_p$ requires solving just one equation

$$
 2u S_p'(u)=(p-2)S_p(u),\qquad 0<u<1 .
 \tag{1}
$$

Use weights $u^i$ on $0,\ldots,p-1$. The quantity $u S_p'/S_p$ is the mean. Its derivative with respect to $\log u$ is a strictly positive variance. The endpoint means are $0$ and $(p-1)/2$, so the solution is unique. The sequence $C_p$ is strictly decreasing in $p$ and satisfies

$$
 \frac4{p^2}<C_p\le\frac4{(p-1)^2}.
 \tag{2}
$$

The strict lower bound holds since $u=1$ is not a maximizer. For the upper bound apply AM–GM in $S_p$ to its first $p-1$ terms. In particular $C_3>1/2$ (use $u=1/2$) and $C_4<1/2$.

<a name="support"></a>
## 2　Only two kinds of center can give a positive limit

The values of $(\epsilon,\rho,d)$ in orientations I through IV are $(1,1,0),(1,0,0),(0,0,0),(0,0,1)$. Write $r=k+\rho,\ s=k+d$. By the [word expansion](global-tail.md), the coefficient with index $i$ is positive precisely when

$$
 2i\le r,\qquad
 n\ge s+r+(p-2)i+\epsilon\,{\bf1}_{2i=r}.
 \tag{3}
$$

The adjacent entries replace $k$ by $k\pm1$. If the right entry vanishes then $L=0$. Otherwise all three are supported. Write $l,m,h$ for their degrees. If $l+h\le2m$ then $L=0$.

**Full degree.** If $m=\lfloor r/2\rfloor$, a positive limit requires $r=2m+1$ and room for $m+1$ dimers on the right. Then $l=m,\ h=m+1$.

**Below full degree.** If $m<\lfloor r/2\rfloor$ and $l+h>2m$, necessarily

$$
 \begin{gathered}
 p\ge5,\quad l=m+1,\quad h=m,\quad r\ge2m+3,\\
 n=s+r+(p-2)m+b,\qquad b=p-4+v\ge2,\qquad v\in\{0,1\}.
 \end{gathered}
 \tag{4}
$$

See the [two-remainder argument](../Lean/Patterns/SpaceStrip.lean). For $p=2$, right support implies full degree. Otherwise put $\ell=p-2$. One more dimer at the center is impossible, so $0\le b\le\ell$ and $r\ge2m+3$ implies $b<\ell$. The right entry allows at most $m$ dimers. For $\ell\ge3$ the left entry allows at most $m+1$. If $\ell=1,2$, two extra dimers require $r\ge2m+5$ and hence $b<\ell$. Use $l\le m+\lfloor(b+2)/\ell\rfloor$ and $h\le m+\lfloor(b-2)/\ell\rfloor$ to see $l+h\le2m$ in that case. A single extra dimer on the left and $m$ dimers on the right require $r\ge2m+3$ and $2\le b<\ell$, so $\ell\ge3$. Finally, the extra dimer requires $b+2\ge\ell$, proving (4).

In both cases $l+h=2m+1$ and $L$ equals $k+1$ times the product of the leading neighbor coefficients divided by the squared middle coefficient. Condition (4) may also include a vanishing candidate on the left. With its product set to zero the bounds still apply.

<a name="full"></a>
## 3　The sharp envelope at full degree

Suppose $r=2m+1$ and the right entry allows $m+1$ dimers. Put $D=n-\epsilon-(m+1)p-s-1\ge0$, $x=D+p+1$ and $t=s+1$. Write

$$
 Q=\binom{D+p+t}t,\qquad Q_0=\binom{D+t}t,\qquad
 R=Q/Q_0=\prod_{j=1}^p\left(1+\frac{t}{x-j}\right).
$$

By the [three leading terms](../Lean/Patterns/RatioThree.lean) and Pascal's identity, the left, middle and right terms are

$$
 \frac{s t Q}{x(x+1)},\quad
 (m+1)(Q-Q_0)+\epsilon Q\frac{t}{x},\quad Q_0 .
$$

The last contribution in the middle comes from the optional boundary step. Put $\psi(R)=R+R^{-1}-2$. Drop that nonnegative contribution and use $k+1\le2(m+1)$ and $s\le k+1$ to get

$$
 H\le \frac{(k+1)(k+2)s}{4(m+1)^2 t}
       \frac{4t^2}{x(x+1)\psi(R)}
 < \frac{4t^2}{x^2\psi((1+t/x)^p)}
 = \frac{4u^{p-2}}{S_p(u)^2},\qquad
 u=\frac{x}{x+t}.
 \tag{5}
$$

The strict step uses $R>(1+t/x)^p>1$. Conversely fix $0<u<1$, take orientation IV with odd $k\to\infty$ and let $D/t\to u/(1-u)$. The prefactor is one, $\epsilon=0$, and each factor of the product tends to $1/u$. Thus the right side of (5) can be approached. At even scores use orientation I. The prefactor tends to one, and the boundary term divided by the main term is $\epsilon t/[x(m+1)(1-1/R)]\to0$. After any lower score cutoff the supremum at full degree is $C_p$ and is never attained. For $p=2$ take $u\downarrow0$ afterwards.

**Corollary for positive weights.** By the [finite sign theorem](small-pattern-sign.md#top), for $2\le p\le4$ a determinant that can become negative has a full-degree limit. The loss $-G_c(z)/z$ at every $z>0$ is strictly below that positive limit. Thus

$$
 2\le p\le4,\quad z>0
 \quad\Longrightarrow\quad -(k+2)G_c(z)/z<C_p .
 \tag{6}
$$

Each constant is sharp. Use a sequence approaching (5), then choose a sufficiently large weight separately at each center.

<a name="short"></a>
## 4　The half bound below full degree

Use (4). Put $q=r-2m\ge3,\ N=q+m,\ T=s+q=2N+d-\rho$. Write $W(T,b)=\binom{T+b}b$ and $A(T,b)=(T+1)(T+2)W(T,b)$. For the left, middle and right entries the following give an upper, a lower and an upper bound, respectively.

$$
 \binom{N-2}{m+1} W(T-4,v),\qquad
 \binom{N-1}m W(T,b),\qquad
 \binom{N+1}m W(T+2,b-2).
$$

The unused length is below $p-2$ in all three rows, so the part bounds are inactive. At a boundary, use Pascal's identity and the smaller or larger tiling count as appropriate. See the [binomial bounds](../Lean/Patterns/RecoveryBracket.lean). The ratio of the three tiling factors is

$$
 \frac{(q-1)(q-2)N(N+1)}{(m+1)(N-1)q(q+1)}
 \le\frac{N-2}{m+1}
$$

because $q\le N$. Substituting $W(T+2,b-2)/W(T,b)=b(b-1)/((T+1)(T+2))$ yields

$$
 H\le \frac{(k+1)(k+2)}{m+1}(N-2)
       W(T-4,v)\frac{b(b-1)}{A(T,b)} .
 \tag{7}
$$

Since $k\le N+m,\ m\le N-3$, the first fraction is at most $(N+1)(N+2)$. Also $2N\le T+1$ and $W(T-4,v)\le T-3$. Hence

$$
 8H\le (T+3)(T+5)(T-3)^2\,\frac{b(b-1)}{A(T,b)}<4 .
 \tag{8}
$$

For strictness it suffices to check $b=2,3$. Starting at $b=3$, increasing the slack by one multiplies the bound by $(b+1)^2/((b-1)(T+b+1))\le1$ because $T\ge5$. After cancellation the two cases are

$$
 (T+3)(T+5)(T-3)^2 < (T+1)^2(T+2)^2,\qquad
 9(T+5)(T-3)^2 < (T+1)^2(T+2)^2 .
$$

Substitute $T=5+y$. In each difference, right minus left, all coefficients are nonnegative and the constant is positive. For $b\ge3$ the same ratio gives $H<9/(2(T+3))$. If $v=0$, use $W(T-4,0)=1$ in (7) to get $H<1/(2(T-3))$. Since $T\ge k+3$, only $p=5,v=1$ allows a nonzero normalized limit at large scores.

Take orientation III with $p=5,m=0,n=2k+2$. Direct substitution gives

$$
 H=\frac{(k+2)(k-2)(2k-3)}{(k+1)(2k+1)^2}
 >\frac12-\frac2{k+1}\qquad(k\ge4).
 \tag{9}
$$

This makes $1/2$ the sharp bound below full degree. Together with (2) and (5) this proves the first three rows of the theorem.

<a name="wide"></a>
## 5　From eight bits onward only one column can beat the full-degree envelope

In (7) take $p\ge6$. First use the larger bound obtained by putting $v=1$. Write $b'=p-3$. When the original remainder has $v=0$, the old bound divided by the new one is

$$
 \frac{(b-1)(T+b+1)}{(b+1)^2(T-3)}\le\frac34,\qquad b=p-4\ge2.
$$

It suffices to take $T=5$ and use $b^2-4b+15>0$. Now abbreviate $b'$ to $b$. Set $e=\rho$ and $t=2N-e$. Define

$$
 F_b(N,e)=
 \frac{(N+1-e)(N+2-e)(N-2)(t-3)b(b-1)}{A(t,b)} .
$$

Since $T\ge t\ge5$ and $(T-3)/A(T,b)$ decreases in $T$ by its adjacent ratio, we get

$$
 H\le\lambda F_b(N,e),\qquad
 \lambda=\frac{(N+m+1-e)(N+m+2-e)}
 {(m+1)(N+1-e)(N+2-e)} .
$$

For $m=0$ we have $\lambda=1$. For $m\ge1$ we have $\lambda\le3/4$. Substitute $e=1,N=m+3$ since each factor is nonincreasing in $N-e$. After clearing denominators the difference is $26x+17x^2+3x^3$ where $x=m-1$.

The four rational inequalities below have short polynomial checks. For indices starting at $N_0$, multiply the denominator by the target bound, subtract the numerator and substitute $N=N_0+x$. Every coefficient is positive. Check the remaining integers from $N=3$ by substitution. The [script](verify_fixed_rate.py) uses integer arithmetic.

| $(b,e)$ | Strict upper bound on $F_b(N,e)$ | $N_0$ |
|---|---|---|
| $(3,0)$ | $4/27$ | $7$ |
| $(3,1)$ | $4/27$ | $6$ |
| $(4,0)$ | $4/49$ | $5$ |
| $(4,1)$ | $3/35$ | $5$ |

For $b\ge4,\ t\ge6$, the expression $(b+3)^2F_b$ decreases with $b$ because

$$
 (b+3)^2(b-1)(b+7)-(b+4)^2(b+1)^2
 =17+108x+29x^2+2x^3>0,\qquad x=b-4.
$$

The sole case $t=5$ has $N=3,e=1$. Here $(b+3)^2 F_b<4$ follows directly. Clear denominators to get

$$
 4\cdot42\prod_{i=1}^5(b+i)-24\cdot120(b+3)^2b(b-1)>0,
$$

Every coefficient after $b=4+x$ is positive. Consequently if $m\ge1$ or $v=0$, the table and factor $3/4$ show that $p=6$ gives $H<1/9$ and $p\ge7$ gives $H<4/p^2$.

**The case $m=0,v=1$.** Here $N=k+\rho$. If $k=2$, only $t=5$ is possible and for $p=6$ direct substitution also gives $H<1/9$. For $k\ge3$,

$$
 H\le F_{p-3}(k,0),
 \tag{10}
$$

with equality precisely in orientation III. The leading left terms in the four orientations are

$$
 (k-2)(2k-3)+(k-1),\quad (k-2)(2k-5),\quad
 (k-2)(2k-3),\quad(k-2)(2k-2).
$$

See the [counts by orientation](../Lean/Patterns/PermanentCounts.lean). The middle and right terms are $W(T,b),W(T+2,b-2)$. Orientation II has the same $T=2k$ as III but a smaller left term. For I and IV, $T=2k+1$, so it suffices to compare I with III. Since $b\ge3$, the ratio is at most

$$
 \frac{(k-2)(2k-3)+(k-1)}{(k-2)(2k-3)}
 \frac{(2k+1)^2}{(2k+3)(2k+4)}<1.
$$

After clearing the denominator the difference is $25+130x+96x^2+16x^3$ for $x=k-3$. The table and monotonicity show that $p\ge7$ still gives $H<4/p^2$.

<a name="eight"></a>
## 6　The switch at eight bits

When $p=6$, the right side of (10) is $F_3(k,0)=B(k)$. It increases strictly from $k=3$ to $6$ and then decreases strictly. Check the first three steps directly. For $k=6+x$, the numerator of $B(k)-B(k+1)$ over the common denominator has strictly positive coefficients in $x$.

It remains to bound $C_6$. Write $f_p(u)=4u^{p-2}/S_p(u)^2$. For one direction substitute a rational argument. For the other put $x=1-u$, so for $0<u\le1$ we have

$$
 S_6(u)/u^2= u^{-2}+u^2+u^{-1}+u+1+u^3
 \ge5+5x^2+u^3\ge6-3x+7x^2\ge159/28>\sqrt{32}.
$$

It follows that

$$
 B(12)<f_6(5/6)\le C_6<1/8<B(11).
$$

This proves the strict switch between $K=11$ and $K=12$ and identifies all cases of equality. All comparisons concern limits at fixed centers. The order of the two limits is preserved.

<a name="lean"></a>
## 7　Verification scope

[The main Lean statements](../Lean/Patterns/FixedRateMaximum.lean) are `best_lub` for the supremum, `attained_iff` for attainment, and `best_iff` for the complete list of centers. The formal definition of $C_P$ uses the supremum of the right side of (5) with parameter $1/u>1$. The proof below also identifies the maximum on the closed unit interval. Estimate (6) for all positive weights uses a separate sign argument.

| Step | Lean sources |
|---|---|
| Start with binary word counts | [Existence](../Lean/Patterns/FixedRateClassification.lean) · [Limit and normalization](../Lean/Patterns/FixedRateScore.lean) |
| Full degree, every cutoff | [Strict bound](../Lean/Patterns/FixedRateFull.lean) · [Rounding](../Lean/Patterns/FixedRateApproximation.lean) · [Supremum](../Lean/Patterns/FixedRateCap.lean) · [Endpoint](../Lean/Patterns/FixedRateEndpoint.lean) |
| Add the two short remainders | [Half bound](../Lean/Patterns/FixedRateSpeed.lean) · [Cutoffs $P=2,3$](../Lean/Patterns/FixedRateLow.lean) · [Cutoffs $P=4,5$](../Lean/Patterns/FixedRateSharp.lean) |
| Isolate the eight-bit family | [Positive degree](../Lean/Patterns/FixedRatePositive.lean) · [Degree zero](../Lean/Patterns/FixedRateFlat.lean) · [All short centers for $p\ge6$](../Lean/Patterns/FixedRateWide.lean) |
| Locate the switch | [Orientation](../Lean/Patterns/FixedRateOrientation.lean) · [Peak](../Lean/Patterns/FixedRateEight.lean) · [Comparison](../Lean/Patterns/FixedRateSix.lean) · [Attaining centers](../Lean/Patterns/FixedRateCandidate.lean) · [Dichotomy](../Lean/Patterns/FixedRateSwitch.lean) |
| Evaluate the curve maximum | [Critical point equation](../Lean/Patterns/FixedRateEquation.lean) · [Bounds and strict decrease](../Lean/Patterns/FixedRateOptimizer.lean) |

<a name="moment"></a>
### A single root gives the unique maximum

Take $p\ge3$ and $m=p-2$. Rewrite (1) as $M(u)=\sum_{i=0}^{p-1}(2i-m)u^i=0$. Since $M(0)=-m$ and $M(1)=p$, there is an [interior root](../Lean/Patterns/FixedRateMoment.lean). For $q\ge0$ and an integer $i\ge0$, the [power comparison](../Lean/Patterns/FixedRateTangent.lean) gives

$$
 q^{2i}\ge q^m(1+(2i-m)(q-1)).
$$

If $q\ne1$, the term at $i=0$ is strict. Multiply by $u^i$ and sum. The linear term cancels, so $S_p(q^2u)>q^m S_p(u)$. Given $v\ge0,\ v\ne u$, take $q=\sqrt{v/u}$ to obtain $f_p(v)<f_p(u)$. Thus [every interior root is the unique maximizer](../Lean/Patterns/FixedRateVariational.lean), proving uniqueness of the root as well.

### Another proof for short rows

The formal proof takes a shortcut in `5. For $m\ge1$ it uses

$$
 2(k+1)(k+2)\le (N+2)(N+3)(m+1).
$$

At $k=N+m$ the difference factors as $(m-1)(N^2+N-2m-2)$. This [pair estimate](../Lean/Patterns/FixedRatePair.lean) lets the proof reuse the tiling ratios. When $v=1$, the [three initial checks](../Lean/Patterns/FixedRateStarts.lean) have $b=3,4,5$ at height $2N-1$. The [two inductions](../Lean/Patterns/FixedRateGain.lean) extend the comparison to larger slack and height. When $v=0$ the missing factor $T-3$ suffices. At $m=0$ the proof instead keeps the exact left boundary contribution.

[Lean examples](../Lean/FixedRateTest.lean) exercise both sides of the switch. The independent [integer script](verify_fixed_rate.py) checks the four polynomial bounds in `5 and compares the formula with finite word counts.
