# Which three-bit counts can lose log-concavity?

[中文](dimer-sign.zh-CN.md) · [Counting paths](weighted-three.md) · [High scores](global-tail.md) · [Exact checks](verify_global_activity.py) · [Four to six bits](small-pattern-sign.md)

A finite calculation answers two questions. At a fixed score and length, how often can the sign change as the weight increases? How large can the loss be, even when both the score and the length vary? The proof uses coefficient comparisons for the original counts.

<a name="result"></a>
## 1　The sign and the sharp bound at a fixed center

Use either three-bit extra pattern in each of the [four orientations](envelope.md), so $p=1$. Put $r=k+\rho$, $s=k+d$, $N=n-\epsilon$ and $m=2n-2s-r-\epsilon$.

| Orientation | I | II | III | IV |
|---|---|---|---|---|
| $(\epsilon,\rho,d)$ | $(1,1,0)$ | $(1,0,0)$ | $(0,0,0)$ | $(0,0,1)$ |

For $n,k\ge1$ set $b_i=b_{n,i}(z)$, where $z>0$ weights every extra hit. Assume $b_k>0$, a condition independent of the positive weight. Write

$$
\Delta(z)=b_k^2-b_{k-1}b_{k+1},\qquad G=(k+1)\Delta(z)/b_k^2.
$$

**Theorem.** All coefficients $[z^t]\Delta$ with $0\le t<r$ are nonnegative. The only possible negative coefficient is the top one, at $t=r$.

* If $r$ is even or $m<3$, then $\Delta(z)>0$ on the whole positive axis.
* Otherwise write $r=2l+1$ and $w=N-s-l-1=(m-1-\epsilon)/2\ge1$. There is exactly one positive root $Z$. It is simple. The sign of $\Delta$ is positive before it and negative after it. The loss $-G/z$ increases strictly on $[Z,\infty)$, and on the entire positive axis it satisfies

$$
-\frac Gz <
\frac{(k+1)s\,w(s+w+1)}
 {(s+1)(w+1)(w+2)\big(l+1+\epsilon(s+w+1)/(w+1)\big)^2}.
\tag{1}
$$

The right side is the exact limit as $z\to\infty$. For instance, in orientation IV with $k=3$ and $w=2$, it is $14/15$. This explains why the asymptotic constant $2/3$ is too small for a uniform bound at finite scores.

**Consequences.** In all orientations, for $m\ge3$ and every $z>0$,

$$
\boxed{\displaystyle -\frac Gz < \frac4{k+1}+\frac8{m+4}.}
\tag{2}
$$

Thus if $k,m\to\infty$, the upper limit of the loss is at most zero. Also $Z/k\to\infty$ whenever the root exists in this regime. These conclusions need no restriction on the growth of the weight. Section 6 gives an explicit lower bound on $Z$.

<a name="layers"></a>
## 2　Move the degrees, keeping the tiling lengths fixed

[Lean statement of (4)](../Lean/Patterns/DimerSignMove.lean) · [Integer levels](../Lean/Patterns/DimerSignLevels.lean) · [Reflection and unimodality](../Lean/Patterns/DimerSignWeights.lean)

Set $D_s(v)=\binom{s+v}{s}$ with zero value for $v<0$. Write $W(a,i)=\binom{a-i}{i}$ on $0\le2i\le a$ and zero otherwise. The [tiling expansion](../Lean/Patterns/ExcessRows.lean) gives

$$
F_{a,s}=\sum_{i\in\mathbb Z}W(a,i)D_s(N-s-a+i)z^i,\qquad
b_{k+q}=F_{r+q,s+q}+\epsilon F_{r+q-1,s+q},\quad q=0,\pm1 .
\tag{3}
$$

Every sum is finite. In particular $F_{-1,s}=0$. Write $\preceq$ for coefficientwise comparison. For $L,d'\ge0$ and $s\ge1$ we claim

$$
 F_{L,s-1}F_{L+d',s+1}\preceq F_{L,s}F_{L+d',s}.
\tag{4}
$$

Fix the total degree $t$. Put $j=t-i$, $U_i=W(L,i)W(L+d',j)$, $A_i=N-s-L+i$, $B_i=N-s-L-d'+j$. Use $H_i=D_s(A_i)D_{s+1}(B_i)$. Pascal's identity, with its zero extensions, gives

$$
D_{s-1}(A_i+1)D_{s+1}(B_i-1)-D_s(A_i)D_s(B_i)=H_{i+1}-H_i.
\tag{5}
$$

Each nonempty positive superlevel set of $U_i$ is an integer interval $[u,v]$. Indeed the adjacent ratio for $W(L,i)$ is $(L-2i)(L-2i-1)/((i+1)(L-i))$, decreasing on its positive range. The same log-concavity holds after reflection and multiplication. Furthermore $u+v\ge t-d'$. To see this, if $i<j-d'$ and $U_i>0$, reflect to $j-d'$. The reflected weight is at least $U_i$ since

$$
\frac{W(L+d',b+d')}{W(L,b)}
=\prod_{q=0}^{d'-1}\frac{L-2b-q}{b+1+q}
$$

decreases between $b=i$ and $b=j-d'$ whenever the numerator at the latter is positive. Apply this at the left endpoint.

On this interval the unweighted sum in (5) is $H_{v+1}-H_u\le0$. In fact $A_{v+1}>B_u$ and $B_{v+1}<A_u$. Hence the two arguments at $v+1$ are farther apart at the same total. The product $D_s(A)D_s(B)$ cannot increase by log-concavity, and the extra factor $(s+1+B)/(s+1)$ decreases strictly when both products are positive. The difference is strictly negative if $H_u>0$. Sum over the integer levels $1,\ldots,\max U_i$ to prove (4).

<a name="cassini"></a>
## 3　Move the tiling lengths, keeping the degrees fixed

[Lean statement of (6)](../Lean/Patterns/DimerSignLength.lean) · [One change of sign](../Lean/Patterns/DimerSignCrossing.lean) · [Alternating mass identity](../Lean/Patterns/DimerSignCassini.lean) · [Paired difference](../Lean/Patterns/DimerSignExchange.lean) · [Weighted sign test](../Lean/Patterns/DimerSignOrder.lean)

For $a\ge1$, $h=0,1$, the second comparison is

$$
[z^t] F_{a-1,s}F_{a+h+1,s}\ \le\ [z^t] F_{a,s}F_{a+h,s}
\quad (0\le t<a,\ \text{or }t=a\text{ even}).
\tag{6}
$$

Again write $j=t-i$ and sum over all integers $i$. On the left use indices $i-1,j+1$, on the right $i,j$. Both products now have the same factor

$$
 f_i=D_s(N-s-a+i)D_s(N-s-a-h+j).
$$

This factor is symmetric under $i\leftrightarrow j-h$ and decreases weakly away from the center. Put $x=i$, $y=j-h$. The remaining weight difference, left minus right, is

$$
T(x,y)=
\binom{a-x}{x-1}\binom{a-y}{y+h+1}
-\binom{a-x}{x}\binom{a-y}{y+h}.
\tag{7}
$$

As before, a binomial coefficient is zero unless its lower entry lies between zero and its upper entry. The total difference before multiplication by $f_i$ is $-(-1)^a\mathbf1_{t=a}$. Indeed $C_a(z)=\sum W(a,i)z^i$ satisfies $C_{a+2}=C_{a+1}+zC_a$ and $C_0=C_1=1$. Both $C_a C_{a+h}-C_{a-1}C_{a+h+1}$ equal $(-z)^a$ by the recurrence. In particular the total is nonpositive in (6).

**One change of sign.** Group (7) in pairs $x\le y$, with a singleton at equality. As $\delta=y-x$ increases, the grouped differences can only change from negative to positive, ignoring zeros. First suppose $0\le x\le y\le a/2$. Set

$$
\begin{gathered}
g(b)=\frac{a-2b+1}{b+h+1}
 \frac{\binom{a-b}{b+h}}{W(a,b)},\quad
 A=2a+h+3,\quad B=(h+1)(2a+2-t+h)>0 .
\end{gathered}
$$

Here $g$ is nonnegative and nonincreasing. The last fraction is $1$ or $(a-2b)/(b+1)$. Adjacent binomial ratios in (7) give

$$
T(x,y)+T(y,x)=
\frac{W(a,x)W(a,y)}{2(a-2x+1)(a-2y+1)}
\big((A\delta-B)g(x)-(A\delta+B)g(y)\big).
\tag{8}
$$

To check the numerator of $T(x,y)$, use $x(a-2y-h)-(a-2x+1)(y+h+1)=-(A\delta+B)/2$. As long as $A\delta<B$ the sign is nonpositive. Thereafter divide the bracket by $A\delta+B$. Its first term increases weakly and its second decreases weakly before subtraction.

If $y>a/2$ or $x<-h$, both subtracted terms vanish. The remaining boundary case is $h=1,x=-1,y=t$. For $t\ge1$ its difference is $(a+1)W(a-1,t-1)-W(a,t)\ge0$, using the ratio $t/(a-2t+1)$ when $W(a,t)>0$. For $t=0$, (6) follows directly by comparing $f_1$ with $f_0$. This proves the sign assertion. Since $f_i$ decreases outward, multiplying every pair by its common $f_i$ preserves a nonpositive total. Indeed one may replace all factors by the value at the first positive pair to obtain an upper bound. This proves (6).

<a name="combine"></a>
## 4　The four products and the boundary coefficient

[Four products](../Lean/Patterns/DimerSignDet.lean) · [Lower coefficients](../Lean/Patterns/DimerSignPositive.lean) · [Boundary identity](../Lean/Patterns/DimerSignEdge.lean) · [All signs](../Lean/Patterns/DimerSignSigns.lean)

Expand (3). For each product in $b_{k-1}b_{k+1}$ the first two entries below are its tiling lengths, with degrees $s-1,s+1$. Apply (4) and then (6) where needed. The last two entries are the resulting lengths in $b_k^2$, both with degree $s$.

| Left | Right | First middle | Second middle | $(a,h)$ in (6) |
|---|---|---|---|---|
| $r-1$ | $r+1$ | $r$ | $r$ | $(r,0)$ |
| $r-2$ | $r$ | $r-1$ | $r-1$ | $(r-1,0)$ |
| $r-1$ | $r$ | $r-1$ | $r$ | — |
| $r-2$ | $r+1$ | $r-1$ | $r$ | $(r-1,1)$ |

Only the first row occurs if $\epsilon=0$. A left length of $-1$ gives zero. In each use of (6) the product degrees are at most $a$. Thus all lower coefficients are settled except possibly $t=r-1$ when $\epsilon=1$ and $r$ is even.

In this case write $r=2l$, $w=N-s-l$, $X=s+w$, so $l\ge1$, $s=2l-\rho$ and $w\ge0$ by positive support. Divide the coefficient by $D_s(w)^2$. Reading just the top two terms of each factor in (3) gives

$$
\frac{[z^{r-1}]\Delta}{D_s(w)^2}=
\frac{l(l+1)w}X+2l-
\frac{sw}{(s+1)(w+1)}
\left(\frac{l(l+1)(w-1)}X+\frac{X+1}{w+2}+l+
\frac{(l+1)(X+1)(w-1)}{X(w+2)}\right).
\tag{9}
$$

Multiply by $X(s+1)(w+1)(w+2)$. The following matrices give the coefficients of $(l-1)^i w^j$, with rows indexed by $i$ and columns by $j$ starting at zero, in order $\rho=0,1$.

$$
\begin{pmatrix}24&60&18&0\\64&132&33&1\\56&92&19&1\\16&20&4&0\end{pmatrix},
\qquad
\begin{pmatrix}8&32&18&2\\32&92&33&1\\40&80&17&1\\16&20&4&0\end{pmatrix}.
$$

Both constant terms are positive. This completes the lower coefficients. For even $r$ the coefficient at $r$ is positive too, since only $b_k^2$ reaches that degree and the top middle term is positive. For any $r$, if $m<3$ then $b_{k+1}=0$ by (3).

<a name="limit"></a>
## 5　The only negative term

[Strict penultimate coefficient](../Lean/Patterns/DimerSignStrict.lean) · [Top degree](../Lean/Patterns/DimerSignLast.lean)

Suppose $r=2l+1$ and $m\ge3$. In the first row of the table, at $t=r-1$ the weights from (4) are supported at $i=l-1,l$ with heights $\binom{l+1}{2},\binom{l+2}{2}$, treating the first as zero for $l=0$. In particular the singleton $i=l$ contributes strictly in (5), since $A_l=w+1$, $B_l=w-1$. This proves $[z^{r-1}]\Delta>0$. The top terms are

$$
\begin{aligned}
 [z^r]\Delta&=-H,\qquad H=D_{s-1}(w+2)D_{s+1}(w-1)>0,\\
 [z^l]b_k&=C=(l+1)D_s(w)+\epsilon D_s(w+1)>0 .
\end{aligned}
$$

Consequently $\Delta(z)/z^r$ has strictly negative derivative for $z>0$, with limits $+\infty$ and $-H$ at the two ends. This proves the assertion about the root. For $z\ge Z$, the nonnegative numerator of

$$
 -G/z=(k+1)\frac{-\Delta(z)/z^r}{(b_k/z^l)^2}
$$

increases strictly and its positive denominator is nonincreasing. The limiting value $(k+1)H/C^2$ simplifies to (1). On the other side of the root the loss is negative. Since $2(l+1)\ge k+1$, $s\le k+1$ and $2(w+1)\ge m$, using $w(w+3)\le(w+1)(w+2)$, the right side of (1) is at most

$$
 \frac4{k+1}\frac{s+w+1}{w+3}
 \le \frac4{k+1}+\frac4{w+3}
 \le \frac4{k+1}+\frac8{m+4}.
$$

This proves (2). In particular, the [bounded-excess sequence test](../Lean/Excess.md#result) extends to arbitrary excess. A sequence approaching either positive sharp constant must have bounded excess, since an unbounded sequence would contain a subsequence tending to infinity.

<a name="root"></a>
## 6　A quantitative bound on the sign change

Keep the assumptions of Section 5 with $l\ge1$. In the first row take $t=r-2$. The only possible indices in (4) are $l-2,l-1,l$, with weights $\binom{l+2}{4}$, $\binom{l+1}{2}\binom{l+2}{2}$, $\binom{l+3}{4}$ respectively. Thus exactly $M=l(l+1)(l+2)(5l+3)/24$ levels consist of the singleton $i=l-1$. Here $A_i=w$, $B_i=w-1$. Hence

$$
 \frac{H_i-H_{i+1}}{H_i}=\frac{2s+w+1}{(w+1)(s+w)}\ge\frac1{w+1},
 \qquad
 \frac{H_i}{H}=\frac{(w+1)(w+2)}{s(s+w+1)}.
$$

All other levels and comparisons at this degree contribute nonnegatively. Retaining just these levels and using strict positivity at $r-1$ gives

$$
 Z^2>\frac{[z^{r-2}]\Delta}{H}
 \ \ge\ \frac{l(l+1)(l+2)(5l+3)(w+2)}{24s(s+w+1)} .
\tag{10}
$$

Dividing by $k^2$, the right side grows at least as fast as a positive constant times $\min(k,w)$ for large $k,w$. This proves $Z/k\to\infty$. The bound suffices for the ordinary sign question in [the three-bit argument](hermite.md). Estimates for a prescribed positive gap require additional work.

<a name="score"></a>
## 7　An explicit score cutoff

Fix the boundary bit. The correction below works for all $z>0$ and all lengths, with no upper bound on the excess.

| $\epsilon$ | $f_\epsilon(w)$ | $C_\epsilon=\max_{w\ge1} f_\epsilon(w)$ | Maximizing set $\mathcal M_\epsilon$ of $m$ | Best remaining value $B_\epsilon$ |
|---|---|---|---|---|
| $0$ | $4w/((w+1)(w+2))$ | $2/3$ | $3,5$ | $3/5$ |
| $1$ | $4w(w+1)/((w+2)(w+3)^2)$ | $40/147$ | $10$ | $15/56$ |

The maximum is over integers. At a positive loss we have odd $r$, $m=2w+1+\epsilon$ and $w\ge1$. To compare (1) with the table, use

$$
\frac{s(s+w+1)}{s+1}\le k+1+w,\qquad
2\left(l+1+\epsilon\frac{s+w+1}{w+1}\right)
 \ge (k+1)\left(1+\frac{2\epsilon}{w+1}\right).
$$

The first inequality follows from $s\le k+1$, the second from $s\ge k$ and $2l+1\ge k$. The right side of (1) is therefore at most $f_\epsilon(w)(1+w/(k+1))$. Since $wf_\epsilon(w)\le4$, the [integer maxima](../Lean/Patterns/HermiteRateMaximum.lean) give

$$
-\frac Gz<C_\epsilon+\frac4{k+1},\qquad
-\frac Gz<B_\epsilon+\frac4{k+1}\quad
(m\notin\mathcal M_\epsilon).
\tag{11}
$$

Both bounds hold also when the loss is nonpositive. To guarantee $-G/z<u$ it suffices to check $(k+1)(u-C_\epsilon)\ge4$. For example, without a boundary correction, $k\ge119$ suffices for $u=7/10$.

[Finite correction](../Lean/Patterns/DimerSignCorrection.lean) · [Index conversion](../Lean/Patterns/DimerSignProfile.lean) · [Explicit cutoff](../Lean/Patterns/DimerSignPeak.lean)

## Verification scope

This is a finite combinatorial proof. The [independent checks](verify_global_activity.py) test instances with exact arithmetic. The [Lean results on bounded excess](../Lean/Excess.md) cover a separate limiting argument.

The Lean files isolate the [telescoping identity](../Lean/Patterns/DimerSignKernel.lean), the [endpoint comparison](../Lean/Patterns/DimerSignEndpoint.lean), the [two boundary matrices](../Lean/Patterns/DimerSignBoundary.lean) and the [reduction from (1) to (2)](../Lean/Patterns/DimerSignRate.lean).

For the literal bound, start with the [row expansion](../Lean/Patterns/DimerSignRows.lean) and the [determinant identity](../Lean/Patterns/DimerSignLiteral.lean). The [strict finite inequality](../Lean/Patterns/DimerSignFinite.lean) yields [the bound on the original counts](../Lean/Patterns/DimerSignBound.lean). The [crossing criterion](../Lean/Patterns/DimerSignCross.lean) includes a negative derivative and [the exact limiting rate](../Lean/Patterns/DimerSignLimit.lean). The quantitative root estimate (10) uses the separate argument in Section 6.
