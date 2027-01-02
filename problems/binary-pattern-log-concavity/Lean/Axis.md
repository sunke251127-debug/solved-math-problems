# Which parts of the two-interval theorem does Lean verify?

[简体中文](Axis.zh-CN.md) · [Full argument (中文)](../two-run/critical-function/25-axis.md) · [Discrete proof](../two-run/critical-function/04-discrete.md) · [Lean index](README.md) · [Run the checks](#check)

**Proved from counts.** The validity set is closed and contains $[0,1]$. When the first retained odd score satisfies $j>P$, a unique long-word root $W$ excludes all $z>W$. For each $P$, two neighboring odd scores suffice to certify the least first-correction root. At $P=2$, the fifth score in direction IV admits a proof through the root itself for every finite length and all three splits.

**Separate inputs.** The [all-parameter theorem](../two-run/critical-function/25-axis.md) also uses short-word estimates, a classification for the long extras and interval computations. Given the local hypotheses below, Lean proves the intersection formula and interval count in Section 2 of that argument.

**Lean draft, pending verification.** The proof covers [all starting widths](#uniform-cutoff) for $K\ge10^{18}$ and the entire nonnegative ray for [$(1,1)$](#first-ray) and [$(2,1)$](#second-ray). The remaining range is $1\le K<10^{18}$, $P\ge1$, $P\ge3\ \lor\ K\ge2$.

**Checking the draft.** The [large-cutoff proof](#large-cutoff) uses [root decay](#root-decay), [integral errors](#outer-track) and the [minimum share](#negative-ratio). Check the build, examples and axiom audit for the same commit in [PR #10](https://github.com/sunke251127-debug/solved-math-problems/pull/10/checks).

**Checking just the number of intervals?** The [return criterion](LocalAxis.md) gives a second conditional reduction. With a proven word-length table each candidate needs only a test at the weight itself and one rational probe to its left. [Density and finite columns](Bulk.md) explains which tail estimates ensure such a table exists.

<a name="model"></a>

## From binary words to validity

Words of length $n\ge1$ end in 1. Pair $10$ or $01$ with $1^a0^b$ or $0^a1^b$, where $a,b\ge1$. Count every hit, including overlaps. A word with $h$ hits of the extra pattern has weight $z^h$. Write $b_{n,k}$ for the total weight at score $k$. Require $p=a+b-2\ge P,\ k\ge K$ and $b_{n,k}>0$. Both neighbors use the original counts.

$$
G=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right).
$$

Let $j$ be the first odd score at least $K$, $x=z/P^2$ and $Q_i=(i+1)/(i+2)$. The reference takes the smaller of two terms,

$$
C_0=C_1=1,\quad C_{i+2}=C_{i+1}+x C_i,\qquad
D=\min\left\{Q_K,Q_j\left(1-\frac{(j+1)x^j}{C_j^2}\right)\right\}.
$$

In [AxisCenter](Patterns/AxisCenter.lean), `Center.a` and `Center.b` are one less than the exponents above. Direction IV means `base = start = true`, giving $10$ with $1^a0^b$. The terms `reference P K z` and `valid P K` denote $D$ and the validity set $E$. The definition uses `IsGLB` to say that $D$ is the greatest lower bound of all admissible finite gaps. A reformulation using real `sInf` must retain the bounded-below condition.

| Question | Checked statement | Entry points |
|---|---|---|
| Why do pointwise comparisons suffice? | Every number above $D$ fails along an entire tail of one fixed column. Thus validity is equivalent to $G\ge D$ at every finite center. | [`Patterns.Weighted.Axis.sharp_tail`](Patterns/AxisWords.lean) · [`Patterns.Weighted.Axis.valid_iff`](Patterns/AxisWords.lean) |
| Can support change at zero? | For $p\ge2$, a single integer inequality detects three positive counts at every weight. At any $P,K$ a strict witness persists nearby. | [`Patterns.Weighted.Axis.Center.three_iff`](Patterns/AxisFamilies.lean) · [`Patterns.Weighted.Axis.witness_open`](Patterns/AxisClosed.lean) |
| What forces a third interval? | $[0,1]\subseteq E$ and $E$ is closed. A third interval requires four increasing weights with two failures alternating with two successes. | [`Patterns.Weighted.Axis.unit_valid`](Patterns/AxisWords.lean) · [`Patterns.Weighted.Axis.valid_closed`](Patterns/AxisClosed.lean) · [`Patterns.Weighted.Axis.valid_shape_iff`](Patterns/AxisShape.lean) |

## First corrections and integer arithmetic

Fix direction IV, $p=P$ and an odd score $j$. Let $g$ denote the column limit. The first correction $d_j$ satisfies

$$
n(G_{n,j}-g)\longrightarrow(j+1-g)d_j(P,z).
$$

| Checked statement | Entry points |
|---|---|
| The limit follows from literal counts. The coefficient $d_j$ decreases strictly with the original weight and has a unique positive root exactly when $j>P$. | [`Patterns.Weighted.Axis.first_limit`](Patterns/AxisRatio.lean) · [`Patterns.Weighted.Axis.root_iff`](Patterns/AxisRoot.lean) |
| At the first retained odd score, if $j>P$ every shortest split fails at all sufficiently large lengths for $z>W$. If $j\le P$, this coefficient gives no finite cap. | [`Patterns.Weighted.Axis.endpoint`](Patterns/AxisFailure.lean) · [`Patterns.Weighted.Axis.cap_unbounded`](Patterns/AxisFailure.lean) |
| A least root exists. Two neighbors suffice to test minimality. Strict signs certify uniqueness. | [`Patterns.Weighted.Axis.first_exists`](Patterns/AxisMinimum.lean) · [`Patterns.Weighted.Axis.sole_iff`](Patterns/AxisMinimum.lean) |
| Four integer signs prove a bracket and a unique optimal score. The kernel rechecks [25 rows](../two-run/critical-function/verification/critical.txt). | [`Patterns.Weighted.Axis.IntegerTest.correct`](Patterns/AxisInteger.lean) · [`Patterns.Weighted.Axis.IntegerTest.certify`](Patterns/AxisBracket.lean) · [`Patterns.Weighted.Axis.IntegerTest.table_correct`](Patterns/AxisTable.lean) |

This minimum concerns the first correction for long words in direction IV. For general $P$ the [common endpoint for all finite centers](../two-run/critical-function/03-window-full.md) requires further comparisons. The [general exclusion of ties](../two-run/critical-function/04-rigidity.md) uses separate elimination and interval calculations.

<a name="fifth"></a>

## An endpoint that can be included at score five for $P=2$

For $10$ paired with $1000$, $1100$ or $1110$, the first correction at score five vanishes at the unique positive root $t$ of

$$
9t^7-120t^6-5328t^5-37376t^4-123392t^3-215040t^2-188416t-65536=0.
$$

The [rational enclosure](Patterns/FifthRoot.lean) is $34.40365248857920037<t<34.40365248857920038$. For $n\ge12$, substitute the [three counts](Patterns/FifthWords.lean) into $G$, clear denominators and put $x=n-12$. The leading term cancels and the $x^{11}$ term vanishes at the root. The remainder has nonnegative coefficients in $x,z,35-z$ and a positive constant term. The [polynomial certificate](Patterns/FifthCertificate.lean) proves strictness. At shorter supported lengths the right neighbor is zero.

* [`Patterns.Weighted.Fifth.tail_iff`](Patterns/FifthEndpoint.lean) gives the exact statement for any minimum length $N$. Throughout $0\le z\le t$ the column limit is the greatest lower bound and no finite length attains it. For $z>t$ every sufficiently long length falls strictly below it.
* [`Patterns.Weighted.Fifth.columns_iff`](Patterns/FifthOptimal.lean) determines when each fixed odd column eventually beats its own limit. The length cutoff may depend on the column.
* [`Patterns.Weighted.Fifth.failure`](Patterns/FifthRoot.lean) excludes weights above $t$ for $K=4,5$. Sufficiency across the entire family through $t$ also uses the [remaining scores and orientations](../two-run/critical-function/01-zeta2.md).

Read on in [Optimal lengths and switch spacing](Fifth.md).

<a name="band"></a>

## Three contacts forced by a third interval

Fix $P,K\ge1$ and let $j$ be the first odd score at least $K$. Write $E_J$ for the set where every supported center with $K\le k\le J$ passes. There is no bound on either length. Take $J\ge j$. Every success of $E$ belongs to $E_J$.

**An exact test.** If $E$ has more than two components, one can fix two weights $b,d\in E$ such that for every sufficiently large $J$ there are
$$
                  1<u\le b\le v<w\le d.
$$
All three marked weights $u,v,w$ belong to $E_J$. Immediately to the left of $u,w$ the band fails. Immediately to the right of $v$ it fails as well. At each mark a finite center attains the band minimum both there and throughout a neighborhood on the failing side. The center can depend on the mark and on $J$. The marks are algebraic and each selected score is [at least four](Patterns/AxisBandScores.lean). The case $u=v$ includes a singleton.

**Why the same two weights?** Take points $a<b<x<d$ that fail, pass, fail and pass for the full problem. The two finite violations persist as the ceiling grows. In the [closed band](Patterns/AxisBandClosed.lean), take the first pass after $a$, the last pass before $x$ and the first pass after $x$. The later success keeps the failing sides inside the first-order cap. Its [finite table](Ray.md) and one-sided constancy of rational comparisons give [`Patterns.Weighted.AxisBand.minimizing`](Patterns/AxisBandEdge.lean). This proves [`Patterns.Weighted.AxisBand.persist`](Patterns/AxisBandTriple.lean).

Conversely a single such $J$ suffices. Pick a failure just before $u$ and one between $v$ and $d$. Together with the two **unrestricted** successes they violate the four-point criterion. See [`Patterns.Weighted.AxisBand.criterion`](Patterns/AxisBandUniversal.lean). The remaining step for the conjecture is to exclude these configurations. Two successes of the band alone do not imply the unrestricted conclusion.

<a name="slope"></a>

### Derivative order at the first two marks

Write $T_c(z)=-zG_c'(z)$ and $S(z)=-z\,dO_j(z/P^2)/dz$. At a return $u$ the minimizing gap agrees with the reference and is smaller just to the left. At a departure $v$ the same comparison holds on the right. Test each smooth branch equal to the minimum at the mark. This gives the following [one-sided inequalities](Patterns/AxisBandContact.lean), including both rows at a tie.

| Active branch | Return at $u$ | Departure at $v$ |
|---|---|---|
| Constant | $T_i(u)\le0$ | $T_m(v)\ge0$ |
| Odd | $T_i(u)\le S(u)$ | $T_m(v)\ge S(v)$ |

**Why the drop increases.** Write $j=2r+1$, $x=z/P^2>0$, $y=1/x$ and $A_r(y)=y^r C_{2r+1}(1/y)$. The [consecutive ratios](Patterns/AxisBandFactor.lean) satisfy $F_0=2+y$ and $F_{r+1}=2+y-1/F_r$. Each is positive and increasing with decreasing derivative. Thus $L_r=A_r'/A_r$ is a sum of nonnegative decreasing functions. Differentiating the [reversed loss](Patterns/AxisBandResponse.lean) gives
$$
 S(z)=Q_j(j+1)\frac{x+2L_r(y)}{A_r(y)^2}.
$$
As $z$ grows, the numerator strictly increases and the denominator does not increase. This proves [`Patterns.Weighted.AxisBand.drop_strict`](Patterns/AxisBandOdd.lean). The bound $yL_r(y)\le r$ also gives $S\le j(Q_j-O_j)$. The constant branch can be active only when $S\le j(Q_j-Q_K)<1/4$, by [`Patterns.Weighted.AxisBand.switch_bound`](Patterns/AxisBandSwitch.lean).

For $u\le v$ we obtain $T_i(u)\le T_m(v)$. If $u<v$ and $T_i(u)>0$, the odd branch must already be strictly active at the return. The inequality is then strict. [`Patterns.Weighted.AxisBand.necessary`](Patterns/AxisBandOrder.lean) retains these restrictions with the two fixed successes. It remains to rule out the ordered drops for the actual word counts.

<a name="moments"></a>

### Checking the slopes from words

Fix a center and $z>0$ with three positive rows. In each score row, give a word with $h$ extra hits probability proportional to $z^h$. Let $a_i,V_i$ be the mean and variance of the hit count at score $i$. Write $\delta^2 a=a_{k-1}+a_{k+1}-2a_k$ and use the same notation for the variances. [Termwise differentiation](Patterns/AxisBandMoment.lean) gives $z b_i'=a_i b_i$ and [the derivative of the mean](Patterns/AxisBandMean.lean) gives $z a_i'=V_i$. Consequently
$$
 T=(k+1-G)\delta^2 a,\qquad
 zT'=(k+1-G)\big((\delta^2 a)^2+\delta^2 V\big).
$$
See [`Patterns.Weighted.AxisBand.gap_deriv`](Patterns/AxisBandGap.lean) and [`Patterns.Weighted.AxisBand.tilt_deriv`](Patterns/AxisBandCurvature.lean). At a tie all three rows are positive and $G=D$. A departure requires $\delta^2 a\ge0$. A return on the constant branch requires $\delta^2 a\le0$. [The combined test](Patterns/AxisBandSlopes.lean) allows different scores at the two marks.

**The ordinary derivatives are ordered too.** Set $E=x^j/C_j(x)^2$ and $\mu=xE'/E$. Along with $1\le\mu\le j$, [the reciprocal calculation](Patterns/AxisBandGrowth.lean) gives $x\mu'\ge1-\mu$ and $x(xE')'\ge E(\mu^2-\mu+1)$. In particular $E'$ increases strictly for $j\ge3$. Applying the branch comparisons after dividing by the respective weights gives $G_m'(v)\le G_i'(u)$. If $K\ge2$, $u<v$ and $G_i'(u)<0$, the order is strict by [`Patterns.Weighted.AxisBand.Edge.ordinary_strict`](Patterns/AxisBandOrdinary.lean).

<a name="shorter"></a>

### Computing a derivative using shorter words

Write $b_{n,i}$ for score $i$ at length $n$, with orientation and run lengths held fixed. In the [row recurrence](Patterns/AxisFlowBoundary.lean), let $F_{n,i}$ be the boundary summand with one fewer tile slot. Let $\rho=1$ in orientation I and $\rho=0$ otherwise. The corrected count of ordinary tiles is
$$
 U_{n,i}=(i+\rho)b_{n,i}-2zb'_{n,i}-F_{n,i}.
$$
For $z\ge0$ it is nonnegative. Marking a double tile and [subtracting at lengths a block apart](Patterns/AxisFlowDifference.lean) gives $b'_{n+p,i+1}-b'_{n,i+1}=U_{n,i}$. At lengths $1$ through $p$ this derivative vanishes. At a positive weight and a supported score, telescoping gives
$$
 a_{i+1}=\frac{z}{b_{n,i+1}}\sum_{1\le l\le (n-1)/p}U_{n-lp,i}.
$$
[`Patterns.Weighted.AxisFlow.mean_sum`](Patterns/AxisFlowShares.lean) lists these lengths in increasing order. For $k\ge2$ and three positive rows, apply this to each mean in the formula for $T$. The individual means are sums of nonnegative terms. Their second difference still needs a separate sign argument.

<a name="first-hit"></a>

### A necessary hit at the central score

Let $d$ be the degree shift, $\rho$ the row shift and $e$ the boundary indicator. Write $T=2k+d+\rho$ in this subsection only. For $p\ge8$, $z\ge0$ and $G\le D$, [`Patterns.Weighted.AxisFlow.first_hit`](Patterns/AxisFlowFirst.lean) gives $[z]b_{n,k}>0$. The exact length test for this coefficient is
$$
 2\le k+\rho,\qquad
 n\ge T+p-2+e\,\mathbf1_{k+\rho=2}.
$$
This applies to ties and strict violations, without assuming a minimum over lengths. When $z>0$, [`Patterns.Weighted.AxisFlow.shorter_witness`](Patterns/AxisFlowPositive.lean) gives a strictly positive term in the sum of ordinary tiles at the lower score.

**Why a constant central row cannot work.** With a single slot, the reference and gap are affine, and the endpoint tests at zero and at infinity suffice. With more slots, either all three rows are constant or only the lower row can vary. In the latter case the spare length is $b=n-T\in\{p-4,p-3\}$ and $G(z)=G(0)-sz$. The [binomial comparison](Patterns/AxisFlowSpeed.lean) and [intercept estimate](Patterns/AxisFlowHeight.lean) give
$$
 s(k+3)p^2<4,\qquad s(k+3)p^2(b+3)<48,\qquad
 G(0)>1+\frac{4k(k+4)}{(k+3)(b+3)}.
$$
The first bound controls the slope beyond the displacement in the [upper line for the odd branch](Patterns/SlopeReference.lean). The other two keep the gap above one up to that displacement. [`Patterns.Weighted.AxisFlow.no_flat`](Patterns/AxisFlowNoFlat.lean) combines them for every $P,K\ge1$.

<a name="length-minor"></a>

### Four- and five-letter patterns at every activity

Fix $p=2,3$, a split and either orientation of each pattern. For $z\ge0$, [`Patterns.Weighted.AxisFlow.length_minor`](Patterns/AxisFlowLengthMinor.lean) gives
$$
 b_{u,k}b_{n,k+1}\le b_{n,k}b_{u,k+1}\qquad(1\le n\le u,\quad k\ge0).
$$
Thus $b_{n,k+1}/b_{n,k}$ is nondecreasing in length at positive denominators. The key step is [log-concavity in length for a pair of slots](Patterns/AxisFlowPairKernels.lean). The [path polynomial](Patterns/AxisFlowRegular.lean) then gives the order for an arbitrary number of slots, including the [first-slot correction](Patterns/AxisFlowTileOrder.lean).

To use it at a fixed length, let $Y_i$ be the row at $i$ slots with $c$ free legs. Write $T_i(c,N)=Y_i(N)^2-Y_{i-1}(N)Y_{i+1}(N)$. Pairing the two orders of the shifts in the double sum gives [`Patterns.Weighted.AxisFlow.descend_many`](Patterns/AxisFlowDescent.lean),
$$
 T_i(c,N)\ge z^{2m} T_{i-2m}(c+2m,N-mp),\qquad 0\le2m<i.
$$
Here a negative remaining length contributes zero in the shifted rows. This reduces the determinant bound to one or two slots.

<a name="first-short"></a>

### Why only six or more bits remain at the first cutoff

Fix $p=2,3$, $k\ge4$ and $z\ge1$. For all lengths and orientations, [`Patterns.Weighted.AxisFlow.short_bound`](Patterns/AxisFlowShort.lean) gives
$$
 G\ge-\frac{2z}{3}.
$$
After removing $m$ pairs, [counting placements](Patterns/AxisFlowSurvive.lean) keeps the residual count and an additional $m$ copies of the term ending with an ordinary tile. [One remaining slot](Patterns/AxisFlowOddSlots.lean) then needs only a square estimate. With [two slots](Patterns/AxisFlowEvenSlots.lean), a marked first slot can cost an extra term. When $m=1,2$, [eight integer comparisons](Patterns/AxisFlowPrefix.lean) bound this term at the first length to check. The [length order](Patterns/AxisFlowPropagate.lean) carries the bound to every larger length. For $m\ge3$ a square estimate suffices again.

At $P=K=1$ the reference $2/3-4z/3$ is strictly lower for $z>1$. The unit interval, the three low scores and $p=1$ have separate proofs. Hence [`Patterns.Weighted.AxisBand.six_iff`](Patterns/AxisBandSix.lean) reduces membership to $p\ge4,\ k\ge4$ with three supported rows and $2k+p\le n+4$.

<a name="first-window"></a>

### A weight interval and a finite range of pattern lengths

At $P=K=1$, [`Patterns.Weighted.AxisBand.first_window`](Patterns/AxisBandFirstWindow.lean) gives $[0,5/4]\subseteq E(1,1)$. Even at the right endpoint every supported finite center satisfies a strict inequality.

For $p\ge4$ write $A$ for the ordinary tile, $B$ for the double tile and $H=A^2+tB$ for their generating series, with $t\ge0$. [All adjacent minors except one](Patterns/AxisFlowCrest.lean) are nonnegative for every $t$. The remaining one is
$$
 H_{p+1}^2-H_pH_{p+2}=\frac{(p-1)(p-2)}{12}\big(p(p-1)-2(p-3)t\big).
$$
The path factors use $0\le t\le4z$. Thus [`Patterns.Weighted.AxisFlow.regular_iff`](Patterns/AxisFlowThreshold.lean) gives the exact criterion for the whole family of pairs. Under $8(p-3)z\le p(p-1)$ the [replacement of a double tile](Patterns/AxisFlowReplacement.lean) yields [`Patterns.Weighted.AxisFlow.regular_gap`](Patterns/AxisFlowRegularFloor.lean),
$$
 k^2(6p-14)G\ge-4(k+1)z.
$$
At $k\ge4$ this implies $G\ge-z/8$. For integers $p\ge4$, $(p-5)(p-6)\ge0$ gives the stated interval. For larger weights [`Patterns.Weighted.AxisBand.first_window_iff`](Patterns/AxisBandFirstWindow.lean) keeps only $p(p-1)<8(p-3)z$, hence $p+2<8z$. The score and word length remain unbounded. Sharpness at $p=5,6$ concerns the pair criterion alone.

<a name="hole"></a>

## One column per interval of failure

Fix the orientation, split and score. A [column contact](Patterns/AxisBandColumn.lean) is a tie at a weight in the cap where all supported lengths in that column pass, and a single length fails just to one side. Every contact has [score $k\ge4$](Patterns/AxisBandScores.lean) and minimizes the gap over all supported lengths. [Both neighboring lengths](Patterns/AxisBandNeighbors.lean) have positive middle rows, even for $p=1$.

[`Patterns.Weighted.AxisBand.pairs`](Patterns/AxisBandHole.lean) gives an equivalent test for a third component. There are two fixed weights $b,d\in E(P,K)$ such that for every sufficiently large $J$ there are
$$
  1<a<u\le b\le v<w\le d .
$$
One column fails throughout $(a,u)$, another throughout $(v,w)$. At each interior weight some length fails in the specified column. The length can vary. Both ends are column contacts. The returns at $u,w$ also pass the entire score band and minimize it just to the left. The columns need not be distinct.

To obtain $v$, keep the column that returns at $w$. Take its [last pass](Patterns/AxisBandResize.lean) between $b$ and the last interval of failure before $w$. Uniform shortening supplies a finite length witnessing the departure at $v$. Conversely two interior failures and the successes $b,d$ violate the four-point test. This includes $u=b=v$.

**What remains to exclude.** The [slope comparison at $b$](Patterns/AxisBandPivot.lean) now uses the same pattern at $v,w$. Write $j$ for the first odd score and use $S,T$ above. By [`Patterns.Weighted.AxisBand.obstruction`](Patterns/AxisBandObstruction.lean) a counterexample requires the last row or, for all sufficiently large $J$, at least one of the first three.

| Case | Necessary condition |
|---|---|
| Short pattern | A return with $p<55$ at or before $d$. |
| Small drop | At a return $u\le b$, $p\ge55$, $u\le2000P^2$, $S(u)<3/100$ and $T_i(u)<3/100$. |
| Large drop | At the departure $v\ge b$ in the column returning at $w$, $p\ge55$, $S(v)>1/4$ and $T_m(v)>1/4$. |
| Intermediate success | $S(b)\le1/4$ and either $S(b)\ge3/100$ or $b>2000P^2$. |

The last row concerns all scores. It can occur for some cutoffs.

**For $P\ge55$, $K\ge278$**, the [closed interval of failures](Bulk.md#strip) rules out the last row. The first row is impossible by the length cutoff. By [`Patterns.Weighted.AxisPressure.remaining`](Patterns/AxisPressureCases.lean) one of the two remaining tests must apply for all large $J$. A single valid $b$ fixes which one. A small drop requires $b<506P^2$, a large drop requires $b>756P^2$. The [analytic proof](../two-run/critical-function/10-axis.md) excludes these contacts. Their unconditional exclusion in Lean remains open.

<a name="high"></a>

### The same separation for any starting parameter at high cutoffs

Set $M=\max(P,55)$ and assume $K\ge278$ and $(P\ge55\ \text{or}\ PK\ge45000)$. For every $z$ in
$$
 [506M^2,756M^2]
$$
[`Patterns.Weighted.AxisPressure.full_strip`](Patterns/AxisPressureOffsetStrip.lean) gives finite violations with $p=M$ and arbitrarily high scores. This excludes the entire closed interval. For $P<55$ the witnesses use $p=55$ but the reference uses $z/P^2$. The two quantities cannot be interchanged.

For the smaller starting parameters take $a=1513/P$ and $m=j+1$. The [power estimate](Patterns/AxisPressureOffsetPower.lean)
$$
 \frac{a}{a+1}\le(1599/1600)^P,\qquad m^2(1599/1600)^{Pm}<1/500
$$
and the [odd loss formula](Patterns/AxisPressureOffsetLoss.lean) give $S<1/100$ and $D\ge0.98$ up to the upper endpoint at positive weights. This suffices for the first trial at the lower endpoint and throughout the interval.

[`Patterns.Weighted.AxisPressure.high_separation`](Patterns/AxisPressureOffsetSeparate.lean) puts every positive valid weight on the left with $S<3/100$ or on the right with $S>1/4$. If there are three components, [`Patterns.Weighted.AxisPressure.high_obstruction`](Patterns/AxisPressureHigh.lean) requires a return at $p<55$ or one of the following two contacts at $p\ge55$.

| Side | Value and slope | Comparison at the same weight |
|---|---|---|
| Return | $G>0.966$, $T<3/100$, $z/p^2<506$ | $G(n)\le G(n-1)$ |
| Departure | $G<0.944$, $T>1/4$ | $G(n)\le G(n+1)$ |

Both require $2k+p\le n+2$ and a positive linear coefficient in the central row. At all cutoffs, [`Patterns.Weighted.AxisPressure.negative_reference`](Patterns/AxisPressureNegative.lean) gives $D<0$ for $k\ge124$ and $z/p^2\ge k^2/36$. Thus a nonnegative contact must lie strictly below this weight threshold. Excluding the remaining contacts is still open in Lean.

<a name="reserve"></a>

## Conditional variance on long rows

For fixed slot count $i$, length $n$ and offset $a$, let $F_s$ be the [weighted row](Patterns/AxisFlowZone.lean) of binomial order $s$. A tiling of cost $c$ receives its own weight times $\binom{n-a-c}{s}$. The [mean and variance](Patterns/AxisFlowSpread.lean) of the remaining length $n-a-c-s$ are
$$
 H_s=(s+1)F_{s+1}/F_s,\qquad V_s=H_s(H_{s+1}+1-H_s).
$$

Take a common index bound $R$ with
$$
 p\ge4,\qquad R\ge1,\qquad i,s\le R,\qquad a+(i+2R)p\le n.
$$
[`Patterns.Weighted.AxisFlow.variance_bound`](Patterns/AxisFlowInterlace.lean) gives $0\le V_s\le ip^2/4$ for all nonnegative marking and boundary weights. If the length condition holds also at $a+d$, [`Patterns.Weighted.AxisFlow.offset_bounds`](Patterns/AxisFlowInterlace.lean) gives $11d/12\le H_s(a)-H_s(a+d)\le d$.

The induction alternates two steps.

1. At order zero, shifting by one reduces the mean by one. At higher orders [Pascal's identity](Patterns/AxisFlowDefect.lean) gives
$$
 (1-H_{s+1}(a)+H_{s+1}(a+1)) H_s(a+1)(H_s(a+1)+s+1)=(s+1)V_s(a+1).
$$
The variance bound and $H_s\ge R(2p-1)$ bound the defect by $1/12$ whenever $s+1\le R$ and both offsets fit.
2. The next slot has branches with means between the previous means at $a+p$ and $a$. The two-slot jump lies in this interval by [interlacing](Patterns/AxisFlowBranches.lean) at the preceding step. Testing second moments at the [common midpoint](Patterns/AxisFlowMixing.lean) costs at most $p^2/4$ per step.

<a name="diagonal"></a>

## Three adjacent rows at a common binomial order

Write $B_i^s=F_s$ at slot count $i$, leaving the offset implicit. Take $1\le r,s\le R$ and $p\ge4$. When $n\ge a+(r+1+2R)p$, [`Patterns.Weighted.AxisFlow.diagonal`](Patterns/AxisFlowDiagonal.lean) gives
$$
 (s+1)B_{r-1}^{s-1} B_{r+1}^{s+1}
 <s\left(1-\frac{p}{8n}\right)B_{r-1}^s B_{r+1}^s.
$$

To see the margin, each ordinary branch has at least [three sevenths](Patterns/AxisFlowRetention.lean) of the mass of any other. Pairing opposite shifts gives a [mean displacement](Patterns/AxisFlowReflected.lean) of at least $3p/10$. After the Pascal correction the mean drops by at least $11p/40$ over two rows. Changing the order costs at most $p/7$ beyond the unit change, leaving [more than](Patterns/AxisFlowCharge.lean) $p/8$.

When $n\ge a+(r+2+2R)p$, the [ratio order](Patterns/AxisFlowLikelihood.lean) of neighboring rows gives the [Cassini inequality](Patterns/AxisFlowCassini.lean) for $r\ge3$,
$$
 D_r(a)\ge z^2 D_{r-2}(a+p),\qquad
 D_r(a)=(B_r^s)^2-B_{r-1}^s B_{r+1}^s.
$$
The index in `deltaRow` is $r-1$. The [odd and even endpoints](Patterns/AxisFlowDescentLong.lean) include the boundary weight in the even case. The remaining comparison is between these endpoint terms and the reference value.

<a name="odd-margin"></a>

## The margin covers the odd residual

Let $p\ge55$, $r\ge279$ odd, $0\le s\le r+1$, $n\ge(3r+4)p$ and $x=z/p^2\le506$. Here $n$ is the length after the direction-dependent offset, and the starting offset in the row is zero. [`Patterns.Weighted.AxisFlow.pay_odd`](Patterns/AxisFlowCapacity.lean) proves
$$
 (1-p/(8n)) B_{r-1}^s B_{r+1}^s
 \le (1+E_r(x))(B_r^s)^2,\qquad E_r(x)=x^r/C_r(x)^2.
$$

Set $\alpha=1-2s/n$. A reflected pair of ordinary steps has [mean cost](Patterns/AxisFlowHalfSum.lean) at most one unit above the rounded target. A two-slot jump lands exactly at that target. [Induction](Patterns/AxisFlowRounded.lean) gives
$$
 B_r^s\ge(p\alpha)^r C_r(x/\alpha^2)
 \binom{n-\lfloor rp/2\rfloor}{s}.
$$
[Log concavity at integer midpoints](Patterns/AxisFlowMidpoints.lean) bounds the product in the odd residual by the square of the same binomial coefficient. Thus the same-order error is at most $E_r(x/\alpha^2)$. Since $\alpha\ge163/165$, the shifted argument is at most $22.3\cdot23.3$. The [square-tail estimate](Patterns/AxisFlowExpense.lean) yields $(r+1)^2 E_r(x/\alpha^2)\le3/2$. [Monotonicity of the denominator](Patterns/AxisFlowContraction.lean) then bounds the change by $6/n$, less than $p/(8n)$. This comparison uses the actual odd slot count, before any change of reference index.

<a name="long-words"></a>

## Which long words can still give equality?

Fix any positive reference bounds $P,K$, actual width $p\ge P$, score $k\ge K$, and $z\ge0$. Use the [orientation shifts](Patterns/AxisCenter.lean). Throughout this subsection assume
$$
 N=n-\epsilon,\qquad r=k+\rho,\qquad N\ge(3r+4)p.
$$
The following are strict comparisons $G_{n,k}>D_K(z/P^2)$ for the original word counts, in all four orientations.

* [`Patterns.Weighted.AxisFlow.long_even`](Patterns/AxisFlowLongWords.lean) covers even $r$ at $p\ge49$. The possible [boundary error](Patterns/AxisFlowEvenFactor.lean) is at most $1/(r(r+2))$ and is absorbed by the score normalization. When the order exceeds the score, the boundary vanishes.
* [`Patterns.Weighted.AxisFlow.wider_strict`](Patterns/AxisFlowRemaining.lean) covers $p\ge49$ with $p>P$ at all weights. For odd $r$ alone, [`Patterns.Weighted.AxisFlow.wider_odd`](Patterns/AxisFlowWider.lean) works already at $p\ge4$. Indeed the reduced width $p(1-2s/N)$ is still at least $P$.
* [`Patterns.Weighted.AxisFlow.long_strict`](Patterns/AxisFlowLongWords.lean) covers $p\ge55$, $k\ge278$ and $z\le506p^2$, including $p=P$.

Consequently any long word at or below the reference with $p\ge55$ and $k\ge278$ must have
$$
 p=P,\qquad r\text{ odd},\qquad z>506p^2.
$$
[`Patterns.Weighted.AxisFlow.remaining`](Patterns/AxisFlowRemaining.lean) applies this directly to the [high-cutoff obstruction](#high). It excludes all long front contacts. Shorter words and the indicated long back contacts still require analysis, as do the smaller parameters.

<a name="long-cap"></a>

## Width and score bounds independent of the activity

Let $j$ be the first odd score at least $K$. With the same notation and $N\ge(3r+4)p$, suppose $G_{n,k}\le D_K(z/P^2)$ for any positive $P,K$ and any $z\ge0$. Then [`Patterns.Weighted.AxisFlow.long_width`](Patterns/AxisFlowLongCap.lean) gives $p<32(j+1)$. For $p\ge49$, [`Patterns.Weighted.AxisFlow.long_remainder`](Patterns/AxisFlowLongCap.lean) also gives
$$
 p=P,\qquad r\text{ odd},\qquad 3P(r-j)<4(r+2),\qquad
 (r-j)N<4s(r+2).
$$
In particular, if $r>j$ then $N<2s(r+2)$. Only $r=j$ can retain an unbounded length in this range.

The key comparison is useful separately. For odd $j\le r$ and $0\le x\le y$, [`Patterns.Weighted.AxisFlow.odd_index`](Patterns/AxisFlowOddIndex.lean) gives
$$
 (j+2)y\le(r+2)x \quad\Longrightarrow\quad O_j(x)\le O_r(y).
$$
Use the [reversed odd polynomial](Patterns/AxisFlowInverseSum.lean). Its coefficient of order $i$ at index $2l+1$ is $\binom{l+i+1}{2i+1}$. The ratio of two [successive terms](Patterns/AxisFlowInverseStep.lean) contains $(l+1)^2-(i+1)^2$, which gives the comparison after normalizing by $l+1$. Applying it with $y=x/(1-2s/N)^2$ yields the length bound. For the remaining first odd index the [relative loss estimate](Patterns/AxisFlowRelativeLoss.lean) works at $p\ge32s$ and gives the stated ceiling.

This section bounds long words only. It does not truncate the set of actual scores for shorter words.

<a name="long-band"></a>

## A lower bound for the length of a long contact

Use the [long-word notation](#long-cap). Suppose $p\ge49$, $N\ge(3r+4)p$ and $z\ge0$. For every allowed pair of cutoffs, a gap at most the reference requires
$$
 (s-1)(p-1)(p-3)<12N,\qquad
 (r-j)(p-1)(p-3)<48(r+4).
$$
The first inequality is [`Patterns.Weighted.AxisFlow.long_lower`](Patterns/AxisFlowCompensated.lean). Combining it with the upper bound for $r>j$ gives the [second inequality](Patterns/AxisFlowQuadraticCap.lean). In particular, $24(j+6)\le(p-1)(p-3)$ forces $r=j$. Several orientations can still have this slot count.

**Why the single-tile comparison improves.** For the empty row $F_s(a)=\binom{N-a}{s}$, take $u=\lfloor p/2\rfloor$, $v=p-u$. Pair the interior offsets $t,p-t$. By [two Pascal differences](Patterns/AxisFlowBendCost.lean), their sum exceeds or equals the sum at $u,v$ plus
$$
 (u-t)(v-t) F_{s-2}(a+u+2).
$$
The [quadratic factors](Patterns/AxisFlowDisplacements.lean) for $1\le t<p$ sum to at least $p(p-1)(p-3)/12$. When $12N\le(s-1)(p-1)(p-3)$, this pays for the unpaired endpoint $p$. The [two nearest integer offsets](Patterns/AxisFlowTwinRows.lean) then preserve the full weight of each ordinary tile, so the [odd comparison](Patterns/AxisFlowTwinBoost.lean) uses $z/p^2$ without an increase.

<a name="effective"></a>

## When the interior offsets cover part of the loss

For $p\ge4$, odd $r$, $2\le s\le r+1$ and $N\ge(3r+4)p$, put
$$
 B=\frac{(s-1)(p-1)(p-3)}{12N},\qquad
 u=p\left(1-\frac{(1-B)s}{2(N-rp-s)}\right).
$$
When $B\le1$, this gives $u>0$. For the three rows $F_i$ at the **same** order $s$ and offset zero, [`Patterns.Weighted.AxisFlow.effective_odd`](Patterns/AxisFlowEffective.lean) proves
$$
 F_{r-1}F_{r+1}\le\bigl(1+E_r(z/u^2)\bigr)F_r^2.
$$
The ordinary weight $u$ applies only to the comparison polynomial. All three actual rows keep the original weights. The [mean bound](Patterns/AxisFlowFreeFloor.lean) uses the largest total shift $rp$. The [two Pascal differences](Patterns/AxisFlowPascalPrice.lean) recover the fraction $B$ of the endpoint estimate at each [single step](Patterns/AxisFlowPartialCredit.lean). The word counts still require a separate change of order.

<a name="actual-cap"></a>

## The first correction at the actual index

Suppose $p\ge55$, $k\ge278$, $N\ge(3r+4)p$, $z\ge0$ and $G\le D$ for any admissible $P,K$. With $j$ the first odd score at least $K$, [`Patterns.Weighted.AxisFlow.sharp_index`](Patterns/AxisFlowSeparateIndex.lean) gives
$$
 3(r-j)p^2<13(r+2),\qquad 200(r+1)\le201(j+1).
$$
Either $r=j$ or $j\ge20(p+2)$. Indeed the [remaining step cost](Patterns/AxisFlowDebitBound.lean) satisfies $2(1-u/p)p^2\le13/3$. A larger separation of the indices would already pay for changing the argument of the [odd limit](Patterns/AxisFlowOddIndex.lean).

Write $d_i(p,z)$ for the first correction in direction IV at odd score $i$. Under the same hypotheses, [`Patterns.Weighted.AxisFlow.actual_cap`](Patterns/AxisFlowActualCap.lean) gives
$$
 d_j(P,z)\ge0\quad\Longrightarrow\quad d_r(p,z)\ge d_j(P,z).
$$
In fact $p=P$ here. For $j\ge50$ and $j\ge10(p+2)$, [propagation of the sign and the lower bound](Patterns/AxisFlowProfileRise.lean) holds at every later odd index for every $z\ge0$. The proof bounds the lower branch of the [rational recurrence](Patterns/AxisFlowProfileFloor.lean) by $j\,\mathrm{lower}_j\ge11/10$, then [compares the two adjacent differences](Patterns/AxisFlowProfileContract.lean) at consecutive indices. The correction controls the limiting expansion. A finite-length comparison is still required.

<a name="mean-test"></a>

## A single comparison of conditional means

At a [restricted contact](#tight) for $P\ge1$, $K\ge278$, with positive first correction, take a long word with $p\ge55$, $N\ge(3r+4)p$. Let $F_i^s$ denote the count at zero offset, with the actual boundary and binomial order $s$. Put $H_i^s=(s+1)F_i^{s+1}/F_i^s$. Let $A_i$ be the total mass at full reserve and $C_i$ the corresponding mean consumption. [`Patterns.Weighted.AxisFlow.Tight.misses_mean`](Patterns/AxisFlowTightMean.lean) shows that a long contact requires
$$
 N(H_{r-1}^{s-1}-H_{r+1}^s)\le (C_{r+1}-C_{r-1}+1)(N-3ps/2).
$$
Thus a **strict reverse inequality** would exclude this case. The reduction to this inequality has four parts.

1. With zero boundary, $\mu_i=2C_i-ip$ is the mean number of singles. For odd $r$, let $T_r=\mu_r E_r/(1+E_r)$ at the original scaled weight. [Cassini for the count of singles](Patterns/AxisFlowPremium.lean) gives $T_r=2C_r-C_{r-1}-C_{r+1}$. The [first correction](Patterns/AxisFlowCorrection.lean) is exactly $C_{r+1}-C_{r-1}+1-(r+1)T_r$.
2. The actual boundary may change the two means. [Removing its contribution](Patterns/AxisFlowEdgeCorrection.lean) gives $sT_r\le C_{r+1}-C_{r-1}+1$ at the actual boundary since a positive boundary forces $s\le r$.
3. The [low reference test](Patterns/AxisFlowMeanTest.lean) and the [index bound](#actual-cap) imply $\mu_r\le8p/5$ for the unmarked model. Above $10^{28}$ this uses the density comparison. Below that threshold, a [power estimate](Patterns/AxisFlowRootPower.lean) suffices.
4. At $u=p(1-\delta)$ the [comparison mass](Patterns/AxisFlowTangent.lean) is at least $(1-\delta\mu_r)A_r$ in the unmarked model. The [quadratic term](Patterns/AxisFlowQuadraticDebit.lean) in the cost of this shift yields the factor $N-3ps/2$. [Restoring the two orders](Patterns/AxisFlowMeanRows.lean) then gives the claimed [necessary inequality](Patterns/AxisFlowMeanContact.lean).

<a name="long-exclusion"></a>

## Long rows can be removed

For **every** $P,K\ge1$, a center with $p\ge55$, $k\ge278$ and $N\ge(3r+4)p$ satisfies $G>D$ at every valid weight. In fact [`Patterns.Weighted.AxisFlow.long_screen`](Patterns/AxisFlowScreen.lean) only needs the first correction to be nonnegative, $z\ge0$ and, when $P\ge55$ and $K\ge278$, the following tests with $x=z/P^2$.
$$
 x<506 \quad\text{or}\quad (x>756,\ D<944/1000,\ x\ge10^{28}\Rightarrow D<1/5).
$$
If $K<278$, the [index bound](#actual-cap) alone excludes such a row. Otherwise a putative contact forces $p=P$ and $x>506$, so only the second branch needs the [mean comparison](#mean-test).

Here is why the strict reverse inequality holds. Write $t=ps/N\le1/4$, $d_i=C_{i+1}-C_i$ and $e_i=H_i^s-H_{i+1}^s-d_i$. The [conditional proportion](Patterns/AxisFlowFractionDistance.lean) of singles controls the error in a [recursion for these means](Patterns/AxisFlowChanges.lean). The recursion reverses the sign of the preceding error. With $(1+xv)v=1$, $v>0$ and $L=3pt+pt^2/v$, [induction](Patterns/AxisFlowAlternating.lean) gives $e_i\ge-L$ for even $i$ and $e_i\le L$ for odd $i$. At the last step the small proportion of singles cancels the denominator $v$. The [last two slots](Patterns/AxisFlowOddAdvance.lean) cost at most $4pt/5$, the [change of order](Patterns/AxisFlowTightVariance.lean) costs at most $3pt/8$, and $47/40<3/2$ gives the [strict margin](Patterns/AxisFlowEnough.lean).

[`Patterns.Weighted.AxisFlow.valid_restricted`](Patterns/AxisFlowScreenRows.lean) gives equality of the two sets of weights after these tests and the [short-row test](#short-words). [`Patterns.Weighted.AxisFlow.universal_restricted`](Patterns/AxisFlowScreenRows.lean) transfers the conjecture to this smaller family. It still includes unbounded scores.

<a name="tilt-length"></a>

## A length comparison from one geometric tilt

Write $F$ for a positive linear combination of offsets $a$, and $B_s(n)$ for the same combination of $\binom{n-a}{s}$, with zero below the support. The [cost distribution](Patterns/AxisFlowTiltRows.lean) gives all four rows. Suppose $s\ge256$, $9/10\le q<1$, $M=s/(1-q)$ and $F(q^a)>0$. Test a single length,
$$
  s F\big(q^a(n-a+1/2-M)^2\big)\le(12/25)M^2 F(q^a).
$$
[`Patterns.Weighted.AxisFlow.Concentrated.length`](Patterns/AxisFlowTiltLength.lean) gives
$$
 B_{s+2}(n) B_{s+2}(n+2)<B_{s+2}(n+1)^2.
$$
To see the effect of the tilt, put $H(j)=q^j\binom js$, $J=\lfloor M\rfloor$, $L=s(j+1/2-M)^2/M^2$. The [successive differences](Patterns/AxisFlowTiltBoth.lean) give $H(j)\ge(1-5L/8)H(J)$ and $H(j)\le4H(J)/5$ when $L\ge29/50$. Hence [$(L-1/2)H(j)\le(4/5)(L-12/25)H(J)$](Patterns/AxisFlowTiltTail.lean). Summing gives [conditional variance](Patterns/AxisFlowTiltConditional.lean) at most $M^2/(2s)$. The [change in the free mean](Patterns/AxisFlowTiltRise.lean) at order $s+1$ is between $3/8$ and $1$. Pascal's identity gives the displayed strict inequality. Checking the hypothesis for a family of rows is a separate step.

<a name="middle-length"></a>

## A half-width allowance for each slot

For a row with zero boundary, width $p\ge55$, slot count $i\le s+2$ and binomial order $s\ge258$, [`Patterns.Weighted.AxisFlow.middle_length`](Patterns/AxisFlowGeoRange.lean) gives, at any nonnegative activity,
$$
   100ip+47(s-2)p\le200n
   \quad\Longrightarrow\quad B_s(n)B_s(n+2)<B_s(n+1)^2 .
$$
Here the slot count stays fixed. Passing from this inequality to the score comparison requires an additional argument.

Apply the [geometric test](#tilt-length) at order $h=s-2$. Choose $M$ by [continuity](Patterns/AxisFlowGeoSolution.lean) so the tilted mean cost plus $M$ equals $n+1/2$ at $q=1-h/M$. Then $M\ge47ph/200$. Let $d$ be half the width minus the mean cost of a tilted single, and $w$ its variance. The [path factorization](Patterns/AxisFlowGeoPath.lean) bounds the total variance by
$$
   2ix^2+\ell(w+2d^2-4xd)
$$
for every real $x$, where $\ell$ is the expected number of singles. The total mean is $ip/2-\ell d$. At $(1+q)/(2p(1-q))\le17/40$, the [rational bounds](Patterns/AxisFlowGeoMiddle.lean) give $w+2d^2\le732pd/1000$. Choose $x=p/10$. Above this range use $x=d$ and $w,2d^2\le p^2/12$. The [common bound](Patterns/AxisFlowGeoMargin.lean) is $12M^2/(25h)$.

<a name="middle-minor"></a>

## Changing the slot count at fixed order

Write $B_i(a)$ for the row with $i$ slots, offset $a$ and fixed order $s$. Allow any nonnegative initial boundary weight. For $p\ge55$, $s\ge258$, $i+1\le s+2$, $a\le b$ and $200b+100(i+2)p+47sp\le200n$, [`Patterns.Weighted.AxisFlow.Inside.minor`](Patterns/AxisFlowInsideMinor.lean) gives
$$
 B_i(a)B_{i+1}(b)\le B_{i+1}(a)B_i(b).
$$
For zero boundary, the [mean with one extra slot](Patterns/AxisFlowInsideOrder.lean) lies between the previous means at offsets $a$ and $a+p$ whenever both comparisons have enough room. The two comparisons imply each other at successive slot counts. Two steps consume just $p$. A [marked row](Patterns/AxisFlowInsideMark.lean) is a positive combination of neighboring unmarked rows.

Now take $s\ge278$, $|r-s|\le1$, $3rp\le4n$, $n\le(3r+4)p$. For odd $r$ and $x=z/p^2$, [`Patterns.Weighted.AxisFlow.Central.odd`](Patterns/AxisFlowCentral.lean) gives
$$
 B_{r-1}(0) B_{r+1}(0)\le(1+x^r/C_r(x)^2) B_r(0)^2.
$$
[Pair removal](Patterns/AxisFlowInsideDescent.lean) reduces the possible deficit to a product of two binomial coefficients. The [midpoint bound](Patterns/AxisFlowKernelRows.lean) applies even beyond the binomial support. This comparison still needs the change of order to give a score inequality.

<a name="middle-order"></a>

## The change of order in the middle band

Take $p\ge55$, $k\ge278$ and $3rp/4\le n\le(3r+4)p$ with actual slot count $r$, order $s$ and usable length $n$. [`Patterns.Weighted.AxisFlow.Central.diagonal`](Patterns/AxisFlowCentralDiagonal.lean) proves
$$
 (s+1)B_{r-1}^{s-1}B_{r+1}^{s+1}<sB_{r-1}^s B_{r+1}^s .
$$
The superscripts indicate binomial orders. Combined with the [odd comparison](#middle-minor), this gives [`Patterns.Weighted.AxisFlow.central_odd`](Patterns/AxisFlowCentralGap.lean). Every odd-slot row in this band is strictly above the reference for every nonnegative activity and all compatible cutoffs.

Let $H,V$ be the free mean and variance at $r-1$ slots and order $s-1$. Write $T=\min((H+s)/s,23p/50)$. The [two variance estimates](Patterns/AxisFlowCentralBounds.lean) give $sV\le(57/100)H(H+s)$ and $V\le(114/1000)sp^2$. Thus [changing the order](Patterns/AxisFlowCentralLimit.lean) costs at most $(57/100)T$. At order $s$ each extra unit of length increases the mean by [at least $43/100$](Patterns/AxisFlowCentralRise.lean). The [average ordinary distance](Patterns/AxisFlowCentralMass.lean) is at least $2T/3$ throughout the two steps.

Two singles therefore provide $(43/75)T$. A double step provides at least three single-step gains. The branches starting with a single then a double have [no greater total mass](Patterns/AxisFlowCentralAdvance.lean) than the branches starting with a double. The extra gain covers the missing single and $43/75-57/100=1/300$.

<a name="only-short"></a>

## A short-length reduction for every pair of cutoffs

Let $p$ and $k$ be the actual width and score, $r$ the slot count and $n$ the usable length. For $p\ge55$ and $k\ge278$, [`Patterns.Weighted.AxisFlow.central_strict`](Patterns/AxisFlowCentralStrict.lean) excludes
$$
    3rp/4\le n\le(3r+4)p
$$
at every nonnegative weight. In even parity a boundary term remains. Shifting by $p$ units costs at most [$(1+5/p)^p\le243$](Patterns/AxisFlowCentralBinomial.lean). The endpoint has the right sign if $z\ge5p^2$ or the initial weight vanishes. Otherwise $6z/5\le p^2+z$, so [even pairs](Patterns/AxisFlowCentralPowers.lean) absorb the error up to $1/(r(r+2))$. That allowance is available in both orientations with a nonzero boundary.

Combine this with the long-word test. [`Patterns.Weighted.AxisFlow.above_valid`](Patterns/AxisFlowOnlyShort.lean) gives strict comparison whenever $4n\ge3rp$ at any valid weight. More precisely, after imposing the same necessary conditions on the weight, [`Patterns.Weighted.AxisFlow.valid_reduced`](Patterns/AxisFlowOnlyShortRows.lean) retains only rows satisfying
$$
    4n<3rp,\qquad z/P^2<85(k+1)(j+2)
$$
in this range, with $j$ the first odd integer at least $K$. For $P\ge55$ and $K\ge278$ this applies to all rows. [`Patterns.Weighted.AxisFlow.universal_reduced`](Patterns/AxisFlowOnlyShortRows.lean) is an equivalence. The short rows and the smaller widths and scores still require an argument.

<a name="short-floor"></a>

## A lower bound on the length of a remaining row

Write $L$ for the original word length, including the offset. Suppose $z\ge0$, $k\ge2$ and $G\le D$ at a row. For **every** integer $2\le t\le p$, [`Patterns.Weighted.AxisFlow.floor_of_le`](Patterns/AxisFlowShortFloor.lean) gives
$$
    (p-t)(2k-2)<L\log\!\left(16(k+2)^2(1+z/\binom t2)\right).
$$
At $p\ge55$, $k\ge278$ we can combine $t=\lfloor p/4\rfloor$ with the preceding short-word restriction. [`Patterns.Weighted.AxisFlow.above_floor`](Patterns/AxisFlowShortLog.lean) thus gives a weight-independent test
$$
    p(2k-2)<8L\log(k+2).
$$
Both are part of the [equivalent criterion](Patterns/AxisFlowOnlyShortRows.lean).

To see the estimate, let $x=(2k-2)/L$. With positive neighbors, $0\le x\le1$. The case $px<2$ follows from the constant in the logarithm. Otherwise remove the upper bound on single steps. [Telescoping](Patterns/AxisFlowShortWalk.lean) controls the error from a step that was too long. For a dimer, [reserve two of the first $t$ sites](Patterns/AxisFlowShortPair.lean) and use the remaining shift for geometric decay. The [finite sums](Patterns/AxisFlowShortSeries.lean) compare each of the three counts with the corresponding ordinary binomial. If $16(k+2)^2(1+z/\binom t2)(1-x)^{p-t}\le1$, the [two-step binomial minor](Patterns/AxisFlowShortMargin.lean) leaves enough margin for [`Patterns.Weighted.AxisFlow.unit_gap`](Patterns/AxisFlowShortUnit.lean) to give $G>1$.

<a name="dilation"></a>

## What a length minimum says about the derivative

At a positive contact let $b_i$ be the count at the original length, $N$ the length less the initial offset, $d_i$ the sum of slots and free degree, and $\mu_i=zb_i'/b_i$. Use the three scores $i=k-1,k,k+1$. Put
$$
    R_i=N-p\mu_i,\qquad S_i=N+1-d_i-(p-2)\mu_i.
$$
[Both are nonnegative](Patterns/AxisFlowDilationMean.lean). Let $q_i,v_i$ be the ratios of the preceding and following counts to $b_i$, respectively. Write $J_i$ for the leading boundary count plus $p$ times the derivative with one additional slot and one more letter in the offset. Put $E_i=pzq_i'+J_i/b_i$ and $F_i=(p-2)zv_i'-J_i^+/b_i$, with the superscript denoting the next length. [`Patterns.Weighted.AxisFlow.dilate_counts`](Patterns/AxisFlowDilationWord.lean) gives [two exact identities](Patterns/AxisFlowDilationLaws.lean)
$$
    R_iq_i=S_i-1+E_i,\qquad S_iv_i=R_i+1+F_i.
$$

At a length minimum $q_{k-1}q_{k+1}\le q_k^2$ and likewise for $v$. Multiplying by the corresponding reserves gives [`Patterns.Weighted.AxisFlow.back_bound`](Patterns/AxisFlowDilationBack.lean) and [`Patterns.Weighted.AxisFlow.ahead_bound`](Patterns/AxisFlowDilationAhead.lean). They are linear in $B=\mu_{k-1}+\mu_{k+1}-2\mu_k$, where $-zG'=(k+1-G)B$. They still contain the first and second score differences of $E_i,F_i$. A numerical slope bound requires further estimates.

<a name="speed"></a>

## Dividing by the two coefficients

Let $L$ denote the original length and $\epsilon$ the offset. For any nonnegative weight and actual score $k\ge132$, [`Patterns.Weighted.AxisFlow.speed_counts`](Patterns/AxisFlowSpeedCount.lean) proves
$$
    4(L-\epsilon)\le3rp
    \quad\Longrightarrow\quad
    p\big(b_k(L+1)-b_k(L)\big)\ge(21/10)b_k(L+1).
$$
Here $L\ge1$ and $r$ is the slot count. For a single step the [two finite sums](Patterns/AxisFlowSpeedPrefix.lean) use nonnegative second differences of the count. For the free part the estimate follows by [completing a square](Patterns/AxisFlowSpeedBase.lean).

Thus at $4N<3rp$ the two coefficients $p(1-q_k)-2$ and $(p-2)v_k-p$ are each [at least $1/10$](Patterns/AxisFlowSpeedSign.lean). At a positive contact with $p\ge2$, [`Patterns.Weighted.AxisFlow.slope_range`](Patterns/AxisFlowSpeedSlope.lean) bounds $-zG'$ between `lowerFall` and `upperFall`. For $P\ge55$, $K\ge278$ a third component would require a front contact with the former below $3/100$ or a back contact with the latter above $1/4$. [`Patterns.Weighted.AxisFlow.length_witness`](Patterns/AxisFlowSpeedWitness.lean) keeps the original cutoffs and both length restrictions. Neither possibility has yet been excluded by these bounds.

<a name="pair-order"></a>

## How does the extra-hit count change with length?

Let $U_h(L)$ denote the coefficient of weight degree $h$ at a fixed score and orientation, and let $s$ be the free order. For $p\ge24$, $s\ge2$ and $L+1\le(s-1)p$, [`Patterns.Weighted.AxisFlow.term_length`](Patterns/AxisFlowStairLength.lean) gives
$$
    U_i(L+1)U_j(L)\le U_i(L)U_j(L+1)\qquad(i\le j).
$$
The two sides remain defined even for zero coefficients. With positive weight and positive totals at both lengths, [the mean number of extra hits](Patterns/AxisFlowStairCounts.lean) is nondecreasing.

To replace two ordinary steps by one dimer, [factor out the number of tilings](Patterns/AxisFlowStairTerm.lean). The remaining comparison uses an offset row and its first difference. Both have ordered successive ratios and lose at least $1/(p+1)$ of their value per step. In [the quadratic bound](Patterns/AxisFlowStairQuad.lean), let $y=p-u-v$ for two independent uniform steps $u,v\in\{1,\ldots,p\}$. The [mean of the quadratic](Patterns/AxisFlowStairAverage.lean) is
$$
    \mathbb E[y(4p-1+y)]=(p^2-24p+11)/6\ge0.
$$

In particular, take $k\ge12$, $4N<3rp$, $L\ge2$ and $p\ge24$. For every score $i\ge k-1$ with positive current count at positive weight, [`Patterns.Weighted.AxisFlow.Below.rate_signs`](Patterns/AxisFlowStairShort.lean) gives $zq_i'\le0\le zv_i'$. These signs alone do not bound the second differences in the slope estimate.

<a name="arc-slope"></a>

## Can the slope be read from integer lengths alone?

Yes. At a positive contact with $k\ge2$, use the two integer neighbors of the current length. [`Patterns.Weighted.AxisFlow.ArcSeries.scan`](Patterns/AxisFlowArcExtract.lean) extracts a real sequence from its generating function on every circle of radius $0<x<1$,
$$
  \frac1{2\pi}\int_{-\pi}^{\pi} F(xe^{it})e^{-int}\,dt = f_n x^n .
$$
[Counts and marked counts](Patterns/AxisFlowArcWords.lean) use the same circle. Multiplication by $X/x$ or $x/X$ gives the [preceding or following length](Patterns/AxisFlowArcShift.lean). The factor for the following length needs a zero constant term, which holds at positive scores.

Choose any $a>0$ and put $f_i=a^{k-i}b_i/b_k$. Let $Q_i$ be the preceding count divided by $xb_i$ or the following count multiplied by $x/b_i$. Put
$$
  g_i=A f_i(Q_i-1),\qquad h_i=f_i(\mu_i-u-vi)+w g_i,\qquad A>0 .
$$
A length mark may also be centered at the extracted length. For $f,g,h$, compute the middle value, the scaled symmetric difference and the scaled antisymmetric difference. The [two combinations](Patterns/AxisFlowArcCollect.lean) are taken before integration. Their [bilinear form](Patterns/AxisFlowArcCoordinates.lean) is
$$
  D(f,g)=s^2\big(f_kg_k-(f_{k-1}g_{k+1}+g_{k-1}f_{k+1})/2\big),\qquad s>0 .
$$
[`Patterns.Weighted.AxisFlow.ArcPanel.gap`](Patterns/AxisFlowArcBounds.lean) gives $G=(k+1)D(f,f)/s^2$. Compare $-zG'$ with
$$
  \frac{k+1}{s^2}\left(2(h_kD(f,f)-D(f,h))
       -\frac wA(D(g,g)-g_k^2D(f,f))\right).
$$
This is a [lower bound](Patterns/AxisFlowArcBounds.lean) for $w\ge0$ and an upper bound for $w\le0$. Only the product comparison $Q_{k-1}Q_{k+1}\le Q_k^2$ is needed. [`Patterns.Weighted.AxisFlow.arc_witness`](Patterns/AxisFlowArcWitness.lean) applies the bounds at $P\ge55$, $K\ge278$. Numerical enclosures strong enough to exclude both kinds of contact are still needed.

<a name="saddle"></a>

## Which circle needs to be checked?

Write $N=n-\epsilon$ for the usable length and $r$ for the number of slots. If all three scores occur, $p\ge3$ and $z>0$, [the radius](Patterns/AxisFlowSaddleWord.lean) is the unique $0<x<1$ such that
$$
 r\,x\partial_x\log B(x,z)=N+1,\qquad
 B(x,z)=\frac{x}{1-x}\frac{S+\sqrt{S^2+4zx^p}}2,\qquad
 S=\sum_{i=1}^p x^i.
$$
The speed increases strictly by positivity of the variance. Put $e=S/\sqrt{S^2+4zx^p}$ and $d=p/2-xS'/S$. If $p\ge55$, $k\ge2$ and $4N<3rp$, then [the displacement difference](Patterns/AxisFlowSaddleLoss.lean) satisfies $d\ge3p/25$.

Use the operator $z\partial_z-(2d)^{-1}x\partial_x$ with its coefficient frozen at the chosen radius. It [preserves the monomer fraction to first order](Patterns/AxisFlowSaddleShare.lean). Call its value on $\log B$ at radius $y$ the rate $L(y)$, and write $\beta=-xL'(x)>0$. After subtracting $rL(x)$ from $rL(y)$, add either $r\beta(y/x-1)$ or $-r\beta(x/y-1)$. [Both expressions](Patterns/AxisFlowSaddleAdjust.lean) vanish at $y=x$ together with their first derivatives. The two corrections come from the previous and next integer lengths.

For $P\ge55$, $K\ge278$, a third component would force [one of two numerical inequalities](Patterns/AxisFlowSaddleWitness.lean) at this radius. The test uses the actual parameters only. The candidate also satisfies
$$
 (k+2)^{10}x^p>1,\qquad -p\log x<10\log(k+2).
$$
[The proof](Patterns/AxisFlowSaddleLimit.lean) compares the ordinary steps with the dimer mass. A smaller radius would give $n(1-x)\le2k+3$. The binomial comparison with density $(1-x)(1-x/5)$ would then give $G>1$. The two numerical inequalities still need to be excluded.

<a name="wave-tail"></a>

## How much of the circle can be omitted?

For a [candidate at high cutoffs](Patterns/AxisFlowSaddleRange.lean) let $s$ be the central binomial order and $a,b$ the orientation offset and boundary weight. Use the positive root $R$ at the real radius $x$ and put
$$
 M=\frac{x^{a+s}}{(1-x)^{s+1}}R^r(1+b/R),\qquad
 \sigma=\sqrt{r\,\mathrm{spread}},\qquad
 U(\theta)=\frac{1-x}{|1-xe^{i\theta}|}.
$$
Here the spread is the logarithmic derivative of the speed. The nine [coefficient integrals](Patterns/AxisFlowWaveIntegral.lean) cover the count, the shifted difference and the marked response, each at the central value and in both difference coordinates. The error below is measured **before division by the central count**.

The [polynomial recurrence](Patterns/AxisFlowWaveBody.lean) works at every angle. [Splitting it into two roots](Patterns/AxisFlowWaveResult.lean) factors each difference when the roots are distinct. The [absolute bound](Patterns/AxisFlowWaveEnvelope.lean) is valid even at a double root. For each of the nine integrands its modulus is at most $76(k+3)^3M U(\theta)^{k-1}$. Two powers integrate to $2\pi(1-x)/(1+x)$ by the [constant coefficient](Patterns/AxisFlowWaveWidth.lean).

Keep the symmetric arc of half-width
$$
 u=\min\{\pi,3\pi(1-x)/(8\sqrt{x})\}.
$$
On the omitted arcs $U(\theta)\le4/5$. For $k\ge278$, [the rational comparison](Patterns/AxisFlowWaveFifth.lean) gives $10^{12}\cdot76(k+3)^5(4/5)^{k-3}\le1$. Thus [`Patterns.Weighted.AxisFlow.SaddlePoint.truncate`](Patterns/AxisFlowWaveSpan.lean) bounds the change in each circle average by $3\cdot10^{-12}M/\sigma$. The central arc and a lower bound on the normalizing count still require estimates.

<a name="centered-roots"></a>

## What can be removed from the central calculation?

For the [high-cutoff candidates](Patterns/AxisFlowSaddleRange.lean), multiply the nine circle averages by $\sigma/M$. [Clearing the positive center](Patterns/AxisFlowCoreForms.lean) gives a quadratic gap test and a quartic slope test. A third component for $P\ge55,\ K\ge278$ requires [one of two sign patterns](Patterns/AxisFlowCoreWitness.lean) somewhere in a box of radius $3\cdot10^{-12}$ around the nine retained averages in these units. The signs still have to be ruled out.

Write $\mu=(N+1)/r$, $V=\sigma^2/r$, $u=\sigma\theta$ and $\rho=(1-e)/(1+e)$. Multiply each of the two original roots by
$$
 \frac{T e^{-i\mu\theta}}{R},\qquad
 T=\frac{e^{i\theta}(1-x)}{1-xe^{i\theta}}.
$$
Order the new roots $A,B$ by distance to one, nearest first. The [centered one-slot and two-slot terms](Patterns/AxisFlowPhaseMixture.lean) have opposite weighted drifts. Their second moments give
$$
 |A-1|+|B-1|\ge1+\rho,\qquad
 |A-1||B-1|\le (1+\rho)V\theta^2/2 .
$$
For $k\ge278$ and $|u|\le10$ this implies [uniform separation](Patterns/AxisFlowPhaseWindow.lean),
$$
 |A-1|\le 2u^2/(3r),\qquad |A-B|\ge 1/2 .
$$
The [exact integrand divided by the mass](Patterns/AxisFlowFrameSlice.lean) is the sum of two contributions. If $e\ge1/4$, then $|B|\le4/5$. For each of the nine integrands the [second contribution](Patterns/AxisFlowSecondMain.lean) has modulus at most $10^{-16}$ in these units. This is a pointwise bound on the stated central interval. For smaller fractions keep both contributions.

The first contribution has the factor $A^{r-1}$. Even for unbounded scores the [30-term logarithmic polynomial](Patterns/AxisFlowFramePolynomial.lean) gives
$$
 \left|A^{r-1}-\exp\left((r-1)(A-1)
 \sum_{j=0}^{29}\frac{(1-A)^j}{j+1}\right)\right|\le 2\cdot10^{-17}.
$$
The [combined error](Patterns/AxisFlowFrameEstimate.lean) includes the modulus of the remaining amplitude. These estimates leave the evaluation of the retained integrals open.

<a name="root-decay"></a>

## Decay of the two roots

Let $S(X)=\sum_{j=1}^p X^j$ and $Z=e^{-ip\theta/2}S(X)/S(x)$. Rotating a physical root by the same phase and dividing by the positive real root gives $Y$. The [quadratic equation](Patterns/AxisFlowEllipseRotate.lean) and the [loss estimate](Patterns/AxisFlowEllipseComplex.lean) give
$$
 Y^2=(1-\rho)ZY+\rho,\qquad
 1-|Y|^2\ge e\left(1-|Z|^2+(1-e^2)(\Im Z)^2\right).
$$
The imaginary part accounts for the variance of the choice between the two tile types. Pairing lengths $j$ and $p-j$ gives a [lower bound for its magnitude](Patterns/AxisFlowEllipseImaginary.lean). Averaging the cosine difference over [two independent lengths](Patterns/AxisFlowEllipsePairs.lean) gives the ordinary tile variance. Combining them with the free geometric factor gives, for $p|\theta|\le2\pi$ and either $L=A$ or $L=B$,
$$
 |L|^2\left(1+V\left(\frac{\sin(p|\theta|/2)}{p/2}\right)^2\right)\le1 .
$$
The [bound](Patterns/AxisFlowEllipseWindow.lean) holds even at a double root. If $k\ge278$, $p|\theta|\le2$ and $|u|\ge10$, a [uniform power estimate](Patterns/AxisFlowEllipseUniform.lean) then gives
$$
 |L|^{r-1}(u/10)^{46}\le5\cdot10^{-14}.
$$
This [last estimate](Patterns/AxisFlowEllipseOutside.lean) applies to the powers alone. Bounding the amplitude and covering the remaining angles are separate steps.

<a name="outer-track"></a>

## A first integral error for the nine readings

In the high-cutoff saddle range write $u=\sigma\theta$, $a=p/\sqrt V$ and $b=\sigma\,\mathrm{waveSpan}(x)$. Each normalized reading on the retained arc is exactly
$$
 \frac1\pi\int_0^b f(u)\,du,\qquad b\ge18 .
$$
Here $f$ is the real part of the reading at angle $u/\sigma$. [Reflection](Patterns/AxisFlowTrackMirror.lean) follows from the real coefficient series, so the [integral identity](Patterns/AxisFlowTrackIntegral.lean) uses no continuity of a chosen root.

When $p|\theta|\le2$, order the physical roots $U,W$ by decreasing modulus. Write $R$ and $D_0$ for the positive root and root difference at zero angle. The [rotated roots](Patterns/AxisFlowBranchOrder.lean) have real parts of opposite signs. They give [separation](Patterns/AxisFlowBranchBounds.lean) and [variation bounds](Patterns/AxisFlowBranchTurn.lean)
$$
 |U-W|\ge D_0/2,\qquad
 \max(|U-R|,|U-W-D_0|)\le p|\theta|R .
$$
In the rate mode the linear terms of the ordinary and free steps cancel the displacement term. The [remaining mark](Patterns/AxisFlowMarkCancel.lean) has modulus at most $18u^2$. All nine [amplitudes of the larger root](Patterns/AxisFlowMarkCeiling.lean) are bounded by
$$
 2(1+2a|u|)^2(18u^2+74+15a|u|).
$$

Suppose $e\ge1/4$ and put $v=\max(10,\min(b,2\sigma/p))$. The [other root](Patterns/AxisFlowBranchRetain.lean) contributes at most $10^{-13}/(k+3)$ pointwise on this interval when it has positive length. The [integrated estimate](Patterns/AxisFlowTrackShoulder.lean) is
$$
 \left|\int_{10}^v f(u)\,du\right|
 \le 5\cdot10^{-14}\left(1+\frac{20}{41}(1+20a)^2(1874+150a)\right).
$$
When $a\le10$, [keeping only](Patterns/AxisFlowTrackCut.lean) $[0,10]$ and $[v,b]$ costs at most $1.1\cdot10^{-6}$ per normalized reading, including the original truncation. These two intervals and the smaller shares still require bounds.

<a name="large-circle"></a>

## One bounded integral at large scores

Keep the high-cutoff saddle hypotheses above. Write $H=\mu^2/V$ for the pressure profile, $Q=p^2(1-x)^2/x$ and $U(\theta)=(1-x)/\lvert1-xe^{i\theta}\rvert$. The [tilt bound](Patterns/AxisFlowOuterScale.lean) gives $Q^{11}\le55^{22}(k+2)^2$. For $k\ge5\,000\,000$ it follows that $Q^2\le512(k+3)$. At the angle $2/p$ the [chord estimate](Patterns/AxisFlowOuterCosine.lean) gives $U(2/p)^2(1+3.9/Q)\le1$. Grouping the steps into [200 blocks](Patterns/AxisFlowOuterFast.lean) yields
$$
 10^{12}\cdot76(k+3)^5 U(2/p)^{k-3}\le1 .
$$
For **every** share, [stopping the integral](Patterns/AxisFlowOuterLimit.lean) at $2\sigma/p$ costs at most $3\cdot10^{-12}$ per reading. With $e\ge1/4$ and $a\le10$, [stopping at ten](Patterns/AxisFlowOuterCenter.lean) costs at most $1.1\cdot10^{-6}$ in total.

For the three count coordinates, assume just $e\ge1/4$ in addition to the large score. Their [errors at ten](Patterns/AxisFlowFocusRead.lean) are at most $23\cdot10^{-12}(1+H)$ each. Write $f_0,f_2$ for the middle and curvature integrands. An [arithmetic mean bound](Patterns/AxisFlowFocusArithmetic.lean) on the adjacent counts gives this [necessary condition](Patterns/AxisFlowFocusSigned.lean)
$$
 \int_0^{10}\big(2f_2(u)-qf_0(u)\big)\,du
 \le69\cdot10^{-12}(1+H)\pi .
$$
Use $q=1$ at every candidate or $q=0.948$ if $G<0.944$. The next section supplies a lower bound in one range.

<a name="profile-test"></a>

## Which large-score contacts can be excluded?

For a [candidate saddle](Patterns/AxisFlowSaddleRange.lean) with $k\ge10^{18}$ and $e\ge1/4$, the [profile bound](Patterns/AxisFlowBellGap.lean) gives
$$
 H<1.0073,\qquad G<0.944\ \Longrightarrow\ H<0.9514 .
$$
Here $H=\mu^2/V$ is evaluated at the actual saddle. When $H\ge0.0073$ we also have $G>(H-0.0073)Q_k$. But for $e\le0.41$, a [direct estimate](Patterns/AxisFlowBellLower.lean) gives $H\ge1.01$. Thus [the entire interval](Patterns/AxisFlowBellExclude.lean) $1/4\le e\le0.41$ is excluded. The bounds use the integer score itself, without passing to a limit.

**How the error is paid for.** Put $h=p\theta$, $u=\sigma\theta$ and $v=u^2/r$. The [tilt estimate](Patterns/AxisFlowBellThreshold.lean) yields $400000p\le\sigma$. On $0\le u\le10$, the [leading root](Patterns/AxisFlowBellRoot.lean) satisfies $\lvert A-1+v/2\rvert\le8hv$. Telescoping the difference of [two powers](Patterns/AxisFlowBellPower.lean) preserves Gaussian decay. For $0\le q\le1$ the [signed integrand](Patterns/AxisFlowBellPoint.lean) differs from
$$
 \frac{1+e}{2}(Hu^2-q)\exp(-u^2/2)
$$
by at most
$$
 \frac{1+H}{400000}(18u^4+50u^2+20)u\exp(-u^2/3)+3\cdot10^{-16}.
$$
The [polynomial times the Gaussian](Patterns/AxisFlowBellPrimitive.lean) integrates to at most $741$. For $H\ge q$, the [model integral](Patterns/AxisFlowBellIntegral.lean) is at least $25(H-q)/48-H/10^5$. Combining with the count test for $G\le qQ_k$ gives $H<q+0.0073$.

The next section removes the assumption on the share in the same score range.

<a name="negative-ratio"></a>

## How small can the ordinary-tile share be?

For a [candidate saddle](Patterns/AxisFlowSaddleRange.lean) with $k\ge10^{18}$ the draft proves
$$
 e>0.41,\qquad H<1.0073,\qquad G<0.944\ \Longrightarrow\ H<0.9514 .
$$
In particular [`Patterns.Weighted.AxisFlow.thin_wide`](Patterns/AxisFlowThinProfile.lean) confines a possible failure for $P\ge55$, $K\ge10^{18}$ to such a candidate. The share bound is a conclusion. The [previous test](#profile-test) supplies the last step once the following argument rules out $e\le1/4$.

**Keeping both roots.** Write $M,C$ for the full normalized middle and curvature counts. Let $r$ be the slot count and $j$ the first odd integer at least $k$. Put $\eta=(1+1.9e)^{1-r}$. On $0\le p\theta\le0.01$, [the second power](Patterns/AxisFlowThinBoth.lean) satisfies $\lvert B\rvert^{r-1}\le\eta\lvert A\rvert^{r-1}$. This comparison retains the dependence on the share even when the two moduli approach each other. With
$$
 L=\frac{1+e}{2}\int_0^{10}\exp(-u^2/2)\,du,\qquad
 E(g,y)=0.005(1+g)+1.005y,
$$
the [two integral estimates](Patterns/AxisFlowThinApproximation.lean) give
$$
 \lvert\pi M-L\rvert\le L E(0,\eta),\qquad
 \lvert 2\pi C-LH\rvert\le L E(H,4r\eta).
$$

**Using the odd column.** For $e\le0.01$, pairing the powers with exponents $i,p-i$ gives [a lower bound](Patterns/AxisFlowThinWeight.lean) of $0.55$ on $ze^2/p^2$. This allows the [trial](Patterns/AxisFlowThinChoice.lean) $w=(1+1.4e)^{-j-1}\ge1.02\eta$. Otherwise use $w=0$ and $r\eta\le0.001$. The [necessary inequality](Patterns/AxisFlowThinFull.lean) is
$$
 (1-w)2C+\big(4(r-1)w-1.1\big)M\le0 .
$$
For $H\ge1.2$ the [lower bound on the same expression](Patterns/AxisFlowThinMargin.lean) is positive. For $e\le1/4$ a [direct estimate](Patterns/AxisFlowThinLower.lean) gives $H\ge1.3$, which is impossible.

The build and axiom audit are pending. The remaining shares enter the [slope comparison](#slope-errors). The result does not cover every score.

<a name="radial"></a>

## Width and the leading expression for the slope

Assume the [saddle range](Patterns/AxisFlowSaddleRange.lean) with $p\ge55$ and $k\ge10^{18}$. Write $a=1/[p(1-x)]$, $b=1/p$, $q=x^p/(1-x^p)$ and $d=1/2-a+q$. Divide the speed by $p$ and the variance by $p^2$ to get
$$
 v=a(a-b),\quad s=v-q(1+q),\quad A=v+es,\quad f=e(1-e^2),
 \qquad m=a+1/2-ed,\quad V_0=A+fd^2 .
$$
The [difference identity](Patterns/AxisFlowRadialDifference.lean)
$$
 m^2-V_0=a+(1/2-ed)^2+e\big((ed)^2-1/4\big)+(1+e)ab
$$
and $H=m^2/V_0<1.0073$ give $a<0.09$ and $d>0.41$. The [tail estimate](Patterns/AxisFlowRadialTail.lean) gives $300q(1+q)(1+2q)\le v$. At $z/p^2<506$, the [activity identity and the bound on the omitted powers](Patterns/AxisFlowRadialBand.lean) also imply $a>0.055$ and $e>1/2$.

Define
$$
 B=\frac{(1+e)(2a-b)v-eq(1+q)(1+2q)-2fds}{2d},
 \qquad T=\frac{HA}{dm}-\frac{HB}{V_0}.
$$
The [proposed slope bound](Patterns/AxisFlowRadialLower.lean) gives $T<0.165$ throughout this range and $T>0.0029$ if $z/p^2<506$. These inequalities concern the algebraic expression $T$. The [integral estimates](#large-cutoff) compare it with the slope of the finite row. The Lean build and axiom audit are pending.

<a name="slope-errors"></a>

## How large must the signed errors be?

For $P\ge1$, $K\ge90000$ and $0<z\le506\max(P,55)^2$, the [reference drop](Patterns/AxisFlowPreciseEntrance.lean) at the first retained odd index is below $10^{-12}$. Split the index plus one in half. Both powers now fall within the range of the [quadratic power bound](Patterns/AxisFlowPreciseDrop.lean).

For $K\ge10^{18}$, [`Patterns.Weighted.AxisFlow.precise_witness`](Patterns/AxisFlowPreciseWitness.lean) reduces a third component to a contact with $p<55$ or a saddle satisfying one of the following tests. Here $L$ and $R$ denote the two finite-row bounds in [the definition of the discrepancy](Patterns/AxisFlowPreciseContact.lean).
$$
 \begin{aligned}
 z/p^2<506,\quad L<10^{-12},\quad T-L&>0.0028,\\
 G<0.944,\quad R>1/4,\quad R-T&>0.085 .
 \end{aligned}
$$
When $P\ge55$, [`Patterns.Weighted.AxisFlow.precise_wide`](Patterns/AxisFlowPreciseWitness.lean) removes the small-length alternative. This reduction is pending compilation. The [last step](#large-cutoff) addresses both errors.

**Normalization.** Multiplying just the move readings by $\sqrt V/p$ changes the quartic coefficient to $\pm\beta/V$. The [finite-row slope](Patterns/AxisFlowSlopeScale.lean) remains unchanged. For the same candidates the [frequency bounds](Patterns/AxisFlowSlopeFrequency.lean) are
$$
 p/\sigma\le1/4000000,\qquad z/p^2<506\ \Longrightarrow\ p/\sigma\le1/100000000 .
$$

<a name="slope-tolerance"></a>

## Nine integral targets suffice

Write $g=\mu/\sqrt V$, $h=\beta/\sqrt V$, $o=\pm1$ and $D=(p^2B-o\beta)/(2V)$. In the table the three rows denote count, normalized move and rate. A single real multiplier is used on all nine readings.

$$
 \begin{array}{c|ccc}
  &\mathrm{mid}&\mathrm{curv}&\mathrm{skew}\\\hline
  F&1&g^2/2&0\\
  G&0&0&-og\\
  H&D&3g^2D/2-gh&0
 \end{array}
$$

For $10^{-10}\le E\le1/100$, if the nine absolute errors are at most $E$, the [signed slope error](Patterns/AxisFlowSlopeStability.lean) is at most $7E$. Factoring the [two quartic differences](Patterns/AxisFlowSlopeBlocks.lean) preserves the cancellation of the shared mass before estimating the error. The count in the central column is at least $0.99$, which controls the fourth power in the denominator.

For $P\ge55$, $K\ge10^{18}$, the [obstruction](Patterns/AxisFlowSlopeObstruction.lean) requires a coordinate error greater than $1/2500$ on the first side or greater than $1/100$ on the second. The [central estimate](#large-cutoff) addresses both cases. Build and axiom checks are pending.

The [outer integral bound](Patterns/AxisFlowSlopeCentral.lean) reduces each normalized reading to $0\le u\le10$ with absolute error at most $1/5000000$ before the common multiplier. For the retained root, $\sqrt r\lvert Y-1\rvert\le8u$ on the intermediate arc. This bound removes the dependence on $p/\sqrt V$ from the tail budget.

<a name="large-cutoff"></a>

## Two intervals for long patterns and large cutoffs

The proposed theorem [`Patterns.Weighted.AxisFlow.large_cutoff`](Patterns/AxisFlowLargeCutoff.lean) has exactly the following hypotheses and conclusion.

```lean
theorem large_cutoff {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K) :
    AtMostTwo (valid P K)
```

The draft includes the analytic estimates. It requires no external interval certificates. Compilation, examples and the axiom audit are pending. The statement leaves out $P<55$ or $K<10^{18}$.

**From the roots to the readings.** Set $u=\sigma t$, $v=pt$, $W=\exp(-u^2/3)$. The [third centered moment](Patterns/AxisFlowCubicMoment.lean) and the [reciprocal root difference](Patterns/AxisFlowCubicReciprocal.lean) give the [rate approximation](Patterns/AxisFlowCubicMain.lean)
$$
 |\mathrm{waveMain}-Du^2|\le 11vu^2 .
$$
For each mode and reading the [principal root error](Patterns/AxisFlowCentralReadingError.lean) is at most $R(u)vW$. After projection the other root contributes at most $10^{-16}$. The [antiderivative](Patterns/AxisFlowCentralPrimitive.lean) gives
$$
 R(u)=(1+u^2)(8u^4+70u^2+240),\qquad
 \int_0^{10}uR(u)W\,du\le5805 .
$$

**One denominator.** The [Gaussian moments](Patterns/AxisFlowCentralGaussian.lean) reduce to a common mass and two endpoint terms. Write $J=\exp(-u^2/2)$ and $M=(1+e)\int_0^{10}J\,du/2\ge5/12$. For a normalized reading $A$ with target $a$, the [combined estimate](Patterns/AxisFlowCentralTolerance.lean) is
$$
 |\pi A-Ma|\le5805\,p/\sigma+10^{-6}.
$$
With the relevant tolerance $E$, the frequency satisfies $p/\sigma\le E/40000$. Thus $|\pi A/M-a|\le E$ on all nine coordinates, contradicting the [obstruction](#slope-tolerance).

<a name="remote-weights"></a>

## Where a counterexample with a large cutoff would have to occur

The draft of [`Patterns.Weighted.AxisFlow.small_parameter_alternatives`](Patterns/AxisFlowRemoteObstacle.lean) takes $P\ge1$, $K\ge10^{18}$ and a failure of the two-interval property. It gives a crossing at $z>1$ with actual length parameter $P\le p\le54$. Write $G$ for the finite-row gap, $j$ for the least odd integer at least $K$ and $t=z/P^2$. The two cases are defined in [`AxisFlowRemoteContact.lean`](Patterns/AxisFlowRemoteContact.lean).

* **Entry.** $z<1530650$, $G>1-2/10^{12}$, $\mathrm{fall}(G,z)<10^{-12}$.
* **Exit.** $18\le P$, $j<\exp(129)$, $10^{32}<t$, $(j+1)^2\le129^2t$, $1600t<j^2$, $G<137/1000$, $\mathrm{fall}(G,z)>1/4$.

At an exit the [trial pattern](Patterns/AxisFlowRemoteTrial.lean) has parameter $330$ and share $19/20$. The [density lower bound](Patterns/AxisFlowCompactFloor.lean) $H\ge2/13$ at the actual saddle then forces $H-G>1/60$. The [index estimate](Patterns/AxisFlowRemoteRange.lean) restricts the cutoff, leaving only entry when $P\le17$ or $K\ge\exp(129)$. The actual score can still exceed the index bound. These necessary conditions are pending verification.


<a name="compact-long"></a>

## Long rows at a large score

Let $r$ be the slot count and $N$ the usable length. The draft [`Patterns.Weighted.AxisFlow.compact_long`](Patterns/AxisFlowCompactLong.lean) uses the actual score $k$ and the actual pattern parameter $p$ of the center. For any admissible threshold pair,
$$
 p\ge4,\quad k\ge10^{18},\quad N\ge(3r+4)p,\quad 1\le z\le1530650
 \quad\Longrightarrow\quad G>D_{P,K}(z).
$$

The [two-step recurrence](Patterns/AxisFlowCompactPolynomial.lean) yields $(r+1)^2\mathrm{loss}_r(x)\le1/1000$ for $r\ge10^{18}$, $0\le x\le1530650$. At odd order the [shift](Patterns/AxisFlowCompactExpense.lean) costs at most $1/(2N)$. At even order the [boundary estimate](Patterns/AxisFlowCompactBoundary.lean) keeps the same offset as the comparison row. This costs at most $128\mathrm{loss}_r(x)\le 1/(r(r+2))$.

In the [crossing alternatives](Patterns/AxisFlowCrossingLength.lean) this leaves a long entry only for $p\le3$. At a long exit the [first coefficient](Patterns/AxisFlowRemoteLong.lean) is positive at the actual slot count, $p=P$, $r$ is odd and $25(r+2)<27(j+2)$. These deductions await the build and axiom audit.


<a name="all-widths"></a>

## An absolute length bound for entry

The draft [`Patterns.Weighted.AxisFlow.deep_compact_long`](Patterns/AxisFlowCompactLong.lean) extends the [long comparison](#compact-long) to all positive widths. Put $q=\max(p,4)$. For a center above both cutoffs,
$$
 k\ge10^{18},\quad N\ge(3r+4)q,\quad 1\le z\le1530650
 \quad\Longrightarrow\quad G>D_{P,K}(z).
$$

The [reserve](Patterns/AxisFlowDeepRoom.lean) at offset $a$ for $i$ slots becomes $a+ip+2Rq\le N$. It coincides with the earlier condition for $p\ge4$. The lower bound on the free mean is $R(2q-1)$, while the variance still costs at most $ip^2/4$. In particular, the [diagonal comparison](Patterns/AxisFlowDiagonal.lean) still saves $p/(8N)$. This covers the [shift](Patterns/AxisFlowCompactExpense.lean) even for $p=1$.

Hence, for $K\ge10^{18}$, a candidate entry with $p\le54$ must have $N<(3r+4)q$. Since $r\le k+1$ and $n\le N+1$, the [original length](Patterns/AxisFlowCompactLength.lean) satisfies $n\le162k+378<163k$. The short rows and the high-weight exit remain open. Build and axiom audit pending.


<a name="forbidden"></a>

## A closed interval of excluded weights

The draft [`Patterns.Weighted.AxisFlow.entry_forbidden`](Patterns/AxisFlowEntryForbidden.lean) applies directly to the valid set. For $1\le P\le55$, $K\ge10^{18}$, it gives
$$
 [1187800,10^{32}P^2]\cap\mathrm{valid}(P,K)=\varnothing.
$$

* At width $55$ and share $3493/4000$, the [trial polynomial](Patterns/AxisFlowEntryTrial.lean) has a root in $(0,24/31]$ whenever $z\ge1187800$. The mean of the geometric distribution is at most $24/7$, so the [density ratio](Patterns/AxisFlowEntryRatio.lean) is below $99999/100000$.
* For $z/P^2\le10^{32}$, the odd-column loss gives $D>1-2/10^{12}$. Validity would require the density ratio to be at least $D$.

For $1\le P\le54$ the [second range](Patterns/AxisFlowEntryRegions.lean) also disappears if $P\le17$ or $K\ge\exp(129)$. Under either condition every valid weight is below $1187800$. The number of components inside each remaining range is still open. Verification pending.


<a name="packed"></a>

## An upper bound on variance at small widths

Let $1\le p\le54$, $0<x<1$, $0<z\le1187800$. Write $e$ for the share, $g=x/(1-x)$, $\mu$ for the slope and $V$ for the spread. The [draft proof](Patterns/AxisFlowCompactMargin.lean) gives
$$
 \mu^2-V\ge\frac{(1+e)(1+g)}{2048},\qquad \frac{\mu^2}{V}>1.
$$
The bound on the density profile is independent of the cutoff. Finite word counts still require an error estimate. Compilation and axiom audit are pending.

The [algebraic identity](Patterns/AxisFlowPackSurplus.lean) handles width $1$ separately. For $2\le p\le54$, [119 intervals](Patterns/AxisFlowPackAll.lean) cover $g\ge0$. Put $t=z/1187800$, choose $U>0$, $Y=gU$ and consider the [homogeneous form](Patterns/AxisFlowPackInput.lean)
$$
 tK(A+tF)^2+(R+tS)\big(2W(A+tF)-(R+tS)\big)\ge0.
$$
Here $K$ is a coefficient. Put $L=W^2+tK$ and $M=A+tF$. The [share identity](Patterns/AxisFlowPackActivity.lean) gives $e^2L=W^2$. Rewrite the displayed inequality as $LM^2\ge(R+tS-WM)^2$. Since $WM\ge0$, we get $e(R+tS)\le(1+e)WM$. [Cancel the positive scale](Patterns/AxisFlowPackMargin.lean) to obtain the variance bound.

1. Write $g=(a+cX)/(b+dX)$ on each subinterval, with $X\ge0$. The final interval has $d=0$.
2. Write the cubic in $t$ in the [degree-four Bernstein basis](Patterns/AxisFlowPackBernstein.lean). The five numerators are polynomials in $X$ with integer coefficients.
3. For each signed polynomial, [compare](Patterns/AxisFlowPackProof.lean) two natural polynomials. Evaluation at $1$ bounds every digit. Evaluation at $2^{w+1}$ bounds the degree. One guard bit per digit records the sign of each difference.


<a name="single-test"></a>

## One integral for the three finite counts

For positive weight and three supported rows, [the radius](Patterns/AxisFlowFullRadius.lean) exists and is unique for every $p\ge1$ and satisfies $r\mu=N+1$. Here $r$ counts the slots and $N$ is the usable length. The speed starts at $3/2$ for $p=1$ and at $2$ otherwise.

Write the adjacent counts as $L,M,R$. Suppose $k\ge10^{18}$, $G\le b\le1$, $0\le b$. For any scale $a>0$ the [test integral](Patterns/AxisFlowTestWave.lean) has real part
$$
 x^n\big((2r-b-10^{-12})M-r(aL+R/a)\big)<0.
$$
The [arithmetic mean estimate](Patterns/AxisFlowAverageScore.lean) costs at most $1/r$. At the saddle choose the scale from the positive root.

* For a [compact entry](Patterns/AxisFlowCompactScan.lean) with $1\le p\le54$, $1<z<1187800$, $n<163k$ we can take $b=1$. At this radius $x\le163/164$ and $\mu^2/V>1+3/5000000$.
* For a [remote exit](Patterns/AxisFlowScanAlternatives.lean) take $b=\max(D,0)$. Here $\mu^2/V>b+1/60$.

Fix $K\ge10^{18}$. If $P\le17$ or $K\ge\exp(129)$, every counterexample requires the compact case. These are necessary conditions. Ruling out negative integrals and checking the Lean draft are still pending.


<a name="edge-spacing"></a>

## Distances from the shortest supported length

Assume $k\ge10^{18}$. The [binomial comparison](Patterns/AxisFlowEdgeGap.lean) gives $G>1$ for $n\le2k+d$. For a contact with $G\le1$ and positive weight, the [saddle bounds](Patterns/AxisFlowEdgeSpacing.lean) give $n>2k+d$ and $rV\ge rx>B$.

| Width | Weight | $d$ | $B$ | Proof draft |
|---|---|---|---|---|
| $4\le p\le54$ | $0\le z\le1187800$ | $4000$ | $1300$ | [Fourth width](Patterns/AxisFlowEdgeRule.lean) |
| $5\le p\le54$ | $0\le z\le1187800$ | $10^7$ | $3\cdot10^6$ | [Larger widths](Patterns/AxisFlowEdgeRule.lean) |
| $18\le p\le54$ | $0\le z\le4k^2$ | $10^{13}$ | $3\cdot10^{12}$ | [Quadratic weight](Patterns/AxisFlowEdgeRemote.lean) |

The [complementary index](Patterns/AxisFlowEdgeReverse.lean) replaces the index of a binomial coefficient by its distance from the upper argument. The error condition then uses $16(d+2)E\le1$. The bounds on the finite counts also apply above width $54$. The upper limit is used only for the radius estimates. Verification pending.


At $p=3$, a dimer consumes one unit of excess. The [binomial sum](Patterns/AxisFlowTripleSeries.lean) puts the same factor $z+2$ in the three rows. It cancels in their comparison. The [width-three draft](Patterns/AxisFlowTripleGap.lean) gives $G>1$ for $z\ge0$ and $n\le2k+10^5$. At a contact with $G\le1$ and $0<z\le1187800$, [total variance](Patterns/AxisFlowEdgeTotal.lean) satisfies $rV>49000$. Verification pending.

At $p=2$ the shortest two singles have the same length as a dimer. Write $t=(1+\sqrt{1+4z})/2$, $e=1/(2t-1)$. Multiplying the coefficient at excess $j$ by $j!$ gives an [exact recurrence](Patterns/AxisFlowDoubleRecurrence.lean). For $s\ge10^6$, $r\ge50000$, $0\le j\le100004$ and $0\le z\le1187800$, the [moment bounds](Patterns/AxisFlowDoubleBound.lean) use bases $s+er\pm(10^5+2j)$ and a common scale $et^{r+1}$ with relative error at most $10^{-9}$ in the scale. The [comparison](Patterns/AxisFlowDoubleGap.lean) gives $G>1$ for $n\le2k+10^5$. At a positive-weight contact with $G\le1$ this forces $rV>49000$ in the saddle notation. Verification pending.

At $p=1$ use the doubled length. Under $0\le z\le1187800$ and $2n\le3k+6000$ the [matching sum](Patterns/AxisFlowUnaryLeading.lean) has ratio at most $1/5500$ after its first feasible term. The number of singles in that term falls by three between successive rows. The [three-step comparison](Patterns/AxisFlowUnaryGap.lean) gives $G>1$.

**All widths in the compact scan.** With $1<z<1187800$, the [common lower bound](Patterns/AxisFlowCompactTotal.lean) on the remaining candidates is $rV>1199$. Here $r$ is the central slot count. Proving nonnegativity of the finite integral on the remaining range is still open in Lean. Verification pending.

<a name="scaled-test"></a>

## One normalized integral for both weight ranges

Write $\sigma=\sqrt{rV}$, $t=u/\sigma$ and let $b$ be the comparison threshold. The [exact identity](Patterns/AxisFlowPulseIntegral.lean) is

$$
\sigma\pi\,\mathrm{testAt}(b)=M\int_0^{\pi\sigma}\Re W(b+10^{-12},u/\sigma)\,du,\qquad M>0.
$$

The [polynomial form](Patterns/AxisFlowPulseValue.lean) of $W$ works even at a double root. Its [global bound](Patterns/AxisFlowPulseGlobal.lean) for thresholds in $[0,2]$ is $8r((1-x)/|1-xe^{it}|)^s$, where $s$ is the central binomial order. If the two scaled roots $A,B$ are distinct, the [split expression](Patterns/AxisFlowPulseBranch.lean) uses the factor $-r(Y-1)^2-(b+10^{-12})Y$ for $Y=Ae^{i\mu t}$ and its counterpart for $B$.

For $K\ge10^{18}$ a [third component](Patterns/AxisFlowPulseCases.lean) would force a negative integral with $\sigma>34$ and $H>b+3/5000000$. The compact branch uses $b=1$. The remote branch uses $b=\max(D,0)$. On $|u|\le100$ the [nearer root](Patterns/AxisFlowPulseCentral.lean) satisfies $|A-1|\le2u^2/(3r)$ and $|A-B|\ge1/2$. The sign of the full integral is still needed. Verification pending.

<a name="root-decay"></a>

## Decay of both roots on the semicircle

For an angle $t$, put $X=xe^{it}$ and let $U,V_0$ be the ordinary roots with $U+V_0=X+\cdots+X^p$ and $-UV_0=zX^p$. Compare a dimer of length $p$ with the two shortest singles of total length $2$. The [modulus identity](Patterns/AxisFlowAngleIdentity.lean) and [phase comparison](Patterns/AxisFlowAngleCosine.lean) give a bound for either root, without dividing by the root difference. With $e$ the share and $\lambda$ the positive root at angle zero, the [estimate](Patterns/AxisFlowAngleSuppression.lean) is

$$
\frac{|U|}{\lambda}\le 1-\frac{e(1-e)}4(1-x)^2(1-\cos((p-2)t)).
$$

In the compact scan, if $x\le10^{-9}$, the [scaled roots](Patterns/AxisFlowAnglePowers.lean) satisfy $|A|^{r-1}\le\exp(-u^2/13)$ and $|B|^{r-1}\le\exp(-\sigma^2/10)$ throughout $|t|\le\pi$, where $u=\sigma t$ and $A$ is the root closer to one. Verification pending.

For $x\le10^{-9}$ the [pointwise bound](Patterns/AxisFlowCircleWhole.lean) on the compact branch is

$$
|\Re W(1+10^{-12},u/\sigma)|\le H\big((8u^2+4)e^{-u^2/13}+12\sigma^2e^{-\sigma^2/10}\big).
$$

The [tail integral](Patterns/AxisFlowCircleBudget.lean) from $16$ to $\pi\sigma$ has absolute value at most $H/50000$. A negative full integral therefore requires the integral on $[0,16]$ to be less than $H/50000$. The [radius bound](#tiny-exclusion) below rules this out. Verification pending.

<a name="tiny-expansion"></a>
### Cubic error at small radii

Suppose $x\le10^{-9}$ on the compact branch and $0\le t\le1$. Write $S=A+B$, $Z=-AB$ and $v=(1+q)t^2 V$. The [centered equation](Patterns/AxisFlowTinyAverage.lean) satisfies

$$
|S+Z-1+v/2|\le tv/2.
$$

The [third absolute moment](Patterns/AxisFlowTinyMoment.lean) separates the length-two tile from the remaining lengths. The [drift estimate](Patterns/AxisFlowTinyPrice.lean) keeps the original weights, so the error stays uniform through width $54$. Verification pending.

For $0\le u\le8$ the [leading power](Patterns/AxisFlowTinyWindow.lean) satisfies

$$
|A^{r-1}-e^{-u^2/2}|\le (u/68+1/1000)u^2 e^{-u^2/3}.
$$

The same argument gives $|A^{r-1}|\le e^{-u^2/4}$ through $u=16$. Verification pending.

In the same interval $0\le u\le8$, remove the final clock $e^{-i\mu t}$ from the boundary amplitude and call the resulting factor $M$. Its two boundary contributions form a [convex combination](Patterns/AxisFlowTinyMix.lean). With $t=u/\sigma$, the [bounds](Patterns/AxisFlowTinyEnvelope.lean) are $|M|\le1.01$ and $|M-1|\le2.01t+10^{-4}$. Verification pending.

<a name="tiny-exclusion"></a>
### Excluding compact radii up to one billionth

The [radius bound](Patterns/AxisFlowTinyExclude.lean) says that every compact candidate has $x>10^{-9}$. To see the contradiction for smaller radii, let $f(u)$ be the real integrand, with the threshold increased by $10^{-12}$. The [two pointwise bounds](Patterns/AxisFlowTinyCentral.lean) are

$$
\frac{f(u)}H\ge
\begin{cases}
u^2 e^{-u^2/2}-E(u), & 0\le u\le8,\\
-1/1000, & 8\le u\le16,
\end{cases}
\qquad
E(u)=\frac{22+(16u+77u^3+16u^5)e^{-u^2/3}}{1000}.
$$

On $[0,8]$ the [Gaussian second moment](Patterns/AxisFlowTinySecond.lean) is at least $11/10$ and the [error integral](Patterns/AxisFlowTinyPrimitive.lean) is at most $1957/2000$. Thus the integral on $[0,16]$ is at least $H/10$, contradicting the strict upper bound $H/50000$. Other radii and the other branches of the conjecture still need proofs. Verification pending.

<a name="broad-arc"></a>
### The remaining compact arc

Choose $m=54$ if $1+\operatorname{geom}(x)\le54$ and $m=164$ otherwise. The [two scale estimates](Patterns/AxisFlowBroadSize.lean) give

$$
(m/\sigma)^2\le 3\cdot10^{-6},\qquad r(m/\sigma)^2\le2916 H.
$$

The [outer arc](Patterns/AxisFlowBroadOutside.lean) has $mt\ge1/20$. On the [inner arc](Patterns/AxisFlowBroadResidual.lean), retain only the leading branch. The omitted contribution on either arc is bounded in absolute value by $12r\exp(-r/(8\cdot10^{15}))$. Its [integral bound](Patterns/AxisFlowBroadDecay.lean) over the entire semicircle is $10^{-12}$. Verification pending.

Put $d=mt$ and $v=t^2 V$. When $0\le d\le1/20$ the [leading root](Patterns/AxisFlowBroadRoot.lean) satisfies

$$
|A-1+v/2|\le8dv/3,\qquad |\Re(A-1+v/2)|\le9d^2v.
$$

The first estimate gives $|A^{r-1}|\le e^{-u^2/3}$. The absolute value of the [tail integral](Patterns/AxisFlowBroadBudget.lean) from $10$ to $\pi\sigma$ is at most $H/10^9$. A compact counterexample would force the integral on $[0,10]$ below $H/10^9$. Verification pending.

Write $M$ for the amplitude with the last rotation removed, $E=A^{r-1}M-e^{-u^2/2}$ and $W=e^{-u^2/3}$. On $0\le u\le10$ the [second order power estimate](Patterns/AxisFlowBroadTaylor.lean) and the [boundary estimate](Patterns/AxisFlowBroadAmplitude.lean) give the [two bounds](Patterns/AxisFlowBroadEnvelope.lean)

$$
|E|\le(8+3u^2)dW,\qquad |\Re E|\le(40+31u^2+5u^4)d^2 W.
$$

Verification pending.

<a name="cutoff-reduction"></a>
### Reduction to two ranges of cutoffs

**Draft, pending verification.** The [direct result](Patterns/AxisFlowCompactExclude.lean) is the original interval count for positive $P$ and $K\ge10^{18}$ whenever $P\le17$, $P\ge55$ or $K\ge e^{129}$. In particular, $K\ge2\cdot10^{56}$ suffices for every positive $P$.

The [intermediate equivalence](Patterns/AxisFlowCompactReduction.lean) splits the remaining proof into two ranges. [The high-weight argument below](#uniform-cutoff) handles the second.

| Starting width | Cutoff |
|---|---|
| $P\ge1$ | $1\le K<10^{18}$ |
| $18\le P\le54$ | $10^{18}\le K<e^{129}$ |

In the second range a counterexample must satisfy the high-weight conditions in [the remaining alternative](Patterns/AxisFlowCompactExclude.lean). The compact branch is excluded by comparing two bounds on the same integral. For $0\le u\le10$ the [pointwise error](Patterns/AxisFlowBroadEstimate.lean) in the leading real contribution is at most

$$
(H+1)(m/\sigma)^2(91u^2+143u^4+50u^6+5u^8)e^{-u^2/3}.
$$

The [integral](Patterns/AxisFlowBroadIntegral.lean) of the polynomial times the Gaussian is at most $75000$. For $H\ge2$ use the uniform scale bound. For $H<2$ use $r(m/\sigma)^2\le2916H$. The resulting [central lower bound](Patterns/AxisFlowBroadExclude.lean) is $H/10^8$, which contradicts the required strict upper bound $H/10^9$.

<a name="high-share"></a>
### High weights and the two root contributions

**Draft, pending verification.** For $K\ge10^{18}$, [the reduction](Patterns/AxisFlowFarShort.lean) assigns any violation to a [candidate](Patterns/AxisFlowFarCandidate.lean) with a long or short word. Write $r$ for the slot count, $x$ for the saddle radius and $\eta$ for the monomer share. In the short case the draft forces

$$
r\eta<10^5,\quad x>1/10,\quad \eta\le10^{-13},\quad r\le10^{63}.
$$

If the product were larger or equal, the [secondary root and exterior arc](Patterns/AxisFlowFarCost.lean) would cost at most $(H+1)10^{-12}$ in total, where $H$ is the profile. The [central lower bound](Patterns/AxisFlowFarLower.lean) would then exceed the [tail budget](Patterns/AxisFlowFarTail.lean).


The [short-word prefactor](Patterns/AxisFlowFarExponential.lean) also has an additive bound. Put $j=\min\{i\ge K:i\text{ odd}\}$ and $L=j\,\mathrm{loss}(j,z/P^2)$. The [signed comparison level](Patterns/AxisFlowFarLevel.lean) is $1001/1000-L$. The [word sum](Patterns/AxisFlowFarWords.lean) keeps the final power after pairing the other terms, giving $2\sqrt z\,\eta\ge P-3/25$. In combination with the first odd index this yields

$$
4r\exp(-2(r-1)\eta)\le L+8/25.
$$

This controls the coefficient before integrating the second branch.

For the angle estimate, the [variance comparison](Patterns/AxisFlowFarVariance.lean) gives $H\ge1.43$. The [root product](Patterns/AxisFlowFarProduct.lean) retains both geometric factors. With the signed level above, [the second branch](Patterns/AxisFlowFarBranch.lean) has magnitude at most $(L+17/50)\exp(-u^2/2)$ on $0\le u\le10$. On the full inner arc the bound is $4\exp(-u^2/3)$.

The [signed test](Patterns/AxisFlowFarSigned.lean) forces the area to be negative. The two losses [cancel pointwise](Patterns/AxisFlowFarCenter.lean), leaving a comparison level of $1.341$ below the profile floor. The [central integral](Patterns/AxisFlowFarPositive.lean) is at least $(H+1)/100$, while the [absolute tail](Patterns/AxisFlowFarIntegral.lean) is at most $(H+1)/10^8$. This contradiction excludes the short case.

The [resulting reduction](Patterns/AxisFlowFarExclude.lean) requires every remaining violation for $K\ge10^{18}$ to supply a [long word](Patterns/AxisFlowRemoteLong.lean) of width $p=P$ with an odd slot count satisfying $j\le r$ and $25(r+2)<27(j+2)$.

<a name="high-long"></a>
### Long words at high weight

**Draft, pending verification.** Let $r$ be the slot count, $s$ the binomial order and $n$ the usable length. The [range](Patterns/AxisFlowHighRange.lean) is $p\ge18$, $r,s\ge10^{18}$, $|r-s|\le1$ and $n\ge(3r+4)p$. Put $t=ps/n$ and

$$
b=\frac{s}{2n}\left(1-\frac{11}{25}t\right),\qquad p'=p(1-b).
$$

A [cubic lower bound](Patterns/AxisFlowHighDifferences.lean) for a binomial coefficient follows from the signs of three successive remainders. [Averaging over a single step](Patterns/AxisFlowHighMidpoint.lean) keeps its second difference and accounts for the half-step at odd width. The [same bound at every offset](Patterns/AxisFlowHighSingle.lean) allows the recursion to use one corrected width.

Write $C_i^s$ for the row with $i$ slots and fixed order $s$. For odd $r$ the [common-order comparison](Patterns/AxisFlowHighCassini.lean) is

$$
C_{r-1}^s C_{r+1}^s\le (1+\mathrm{loss}(r,z/(p')^2))(C_r^s)^2.
$$

The original neighboring rows have orders $s-1$ and $s+1$. Restoring them requires an additional estimate.


The [actual high-weight row](Patterns/AxisFlowHighModel.lean) has an unmarked mean monomer count of at most $1.33p$. A [tangent inequality](Patterns/AxisFlowHighTangent.lean) bounds the activity change at that mean, and the [first coefficient](Patterns/AxisFlowHighLoss.lean) limits its cost.

For the two neighboring orders write $U$ for the free mean of the right row at order $s$, $V$ for that of the left row at order $s-1$, and $B$ for the unweighted difference in mean consumption plus one. [Two sufficient inequalities](Patterns/AxisFlowHighCriterion.lean) are

$$
U\le n-0.49ps,\qquad V-U\ge B-0.05pt.
$$

The [obstruction theorem](Patterns/AxisFlowHighContact.lean) produces a row failing at least one of them from any violation at $K\ge10^{18}$.

The [first mean inequality](Patterns/AxisFlowHighVariance.lean) follows from a [second-moment induction](Patterns/AxisFlowHighInduction.lean). At each intermediate even row the [single-step fraction](Patterns/AxisFlowHighRare.lean) is at most $10^5/r$. A dimer leaves the centered consumption unchanged. This gives variance at most $4\cdot10^{10}p^2$ and a mean displacement of at most $2\cdot10^5p$ from the center, independently of the slot count.

The same variance controls [a change of order](Patterns/AxisFlowHighOrder.lean) and [an offset](Patterns/AxisFlowHighShift.lean). Moving $d\le p$ sites lowers the free mean by between $(1-10^{-7}t)d$ and $d$, with $t=ps/n$. If $q$ is the conditional single-step probability and $q_0$ its zero-order value, [the difference](Patterns/AxisFlowHighDistance.lean) satisfies $\lvert q-q_0\rvert\le6tq$. The factor $q$ is needed at the final even row.

Let $e_i$ be the difference between the conditional and zero-order mean decrements at slot $i$. The [recurrence](Patterns/AxisFlowHighError.lean) cancels a fraction $1-q$ of the previous error. Its [inductive bound](Patterns/AxisFlowHighAccumulation.lean) is $\lvert e_i\rvert\le(6+10^{-7}i)pt$. At $i=r-1$, the factor $q\le10^5/r$ gives $e_i+e_{i+1}\ge-pt/50$. [Restoring the order](Patterns/AxisFlowHighMeans.lean) costs at most another $10^{-7}pt$. This proves both mean inequalities in the draft.

<a name="uniform-cutoff"></a>
## The original interval bound at every starting width for large cutoffs

**Draft, pending verification.** [Patterns.Weighted.AxisFlow.all_widths_cutoff](Patterns/AxisFlowHighCutoff.lean) has just two hypotheses, $P\ge1$ and $K\ge10^{18}$. The conclusion is the [original closed-interval condition](Patterns/AxisShape.lean) for [all supported centers](Patterns/AxisWords.lean). It allows an isolated second point and an unbounded last interval.

1. [The large-width argument](#large-cutoff) and [the compact estimate](#cutoff-reduction) confine any counterexample to the high-weight branch.
2. [Short words at high weight](#high-share) are excluded by a signed integral.
3. For a long word, [the obstruction](Patterns/AxisFlowHighContact.lean) requires a failure of one of the two mean inequalities. [The two bounds](Patterns/AxisFlowHighMeans.lean) rule this out.

[Patterns.Weighted.AxisFlow.universal_below](Patterns/AxisFlowHighCutoff.lean) reduces the full conjecture to $P\ge1$ and $1\le K<10^{18}$. This bounds only the cutoff. The actual score $k\ge K$, width and length still have no upper bound.

<a name="actual-score"></a>
## Removing large actual scores at smaller cutoffs

**Draft, pending verification.** Fix any $P,K\ge1$. For weights $0\le z<1187800$ and actual scores $k\ge10^{18}$, [every supported center of width $p\le54$](Patterns/AxisFlowTailCompact.lean) has $G>D$. The [compact integral](Patterns/AxisFlowBroadExclude.lean) gives $G>1$ at shorter lengths when all three rows are positive and $z>1$. For longer words the [discrete estimate](Patterns/AxisFlowCompactLong.lean) uses the exact reference.

Choose a score ceiling $J$ at least as large as the first retained odd score, with $J+1\ge10^{18}$. The [window equivalence](Patterns/AxisFlowTailWindow.lean) leaves only widths $p\ge55$ and usable lengths $N$ with $4N<3rp$ above the window. Here $r$ counts the slots. A failure in this region supplies the [saddle estimates](Patterns/AxisFlowTailSaddle.lean) without assuming a local minimum.

For $K\le11990$ the [relative integral estimate](Patterns/AxisFlowTailRelative.lean) recovers a factor $1-1/12000$ of the minimum density, times the scale at the actual score. The [reference margin](Patterns/AxisFlowTailMargin.lean) absorbs both losses for $0<z\le1187190.2024$. Thus for $0\le z\le1187190.2024$ the [window alone](Patterns/AxisFlowTailUniversal.lean) is equivalent to validity at every starting width. One may take $J=10^{18}-1$. This bounds the actual score but leaves the width and word length unbounded in the definition of the window.

<a name="low-window"></a>
## One score window for all weights

**Draft, pending verification.** Write $j$ for the first odd integer at least $K$. Suppose $(j+1)P\le\max(11556,90(P+35))$. This includes all $1\le K\le89$. A supported center with $p\ge55$ and $k\ge10^{18}$ has [strict room](Patterns/AxisFlowTailRegion.lean) at every nonnegative weight. For $z/p^2\ge2000$ the [trial odd score](Patterns/AxisFlowTailNegative.lean) gives $D<-1/40$ while the [count estimate](Patterns/AxisFlowTailFloor.lean) gives $G>-1/40$ at a potential obstruction.

For $P\ge55$ the [original validity set](Patterns/AxisFlowTailExact.lean) therefore equals the window up to $10^{18}-1$. When $P<j$ a single finite list works globally. Independently, for every $P\ge1$ and $1\le K\le11990$ a [finite list](Patterns/AxisFlowTailBounded.lean) works uniformly on $[0,1187190.2024]$. The proof uses compactness. It supplies neither a practical list size nor a bound of two on the number of intervals.

The [semicircle comparison](Patterns/AxisFlowFarShort.lean) isolates the dependence on the total share of ordinary tiles. It now applies with no restriction on the cutoff. For $18\le p\le54$, $k\ge10^{18}$ and $1<z\le2\cdot10^7kp^2$, it gives [positivity on short words](Patterns/AxisFlowTailBand.lean). Above the compact ceiling, a [trial at score 123](Patterns/AxisFlowTailTrial.lean) makes the reference negative for $P\le54$ and $K\le123$.

For $18\le P\le54$ and $1\le K\le123$, [one finite test](Patterns/AxisFlowTailList.lean) therefore suffices on each bounded weight interval. If $P<j$, the first-order cap supplies a global finite test. In particular the set has finitely many algebraic breakpoints in this last case.

### Removing the remaining weight restriction

For $p\ge6$ and $k\ge10^9$ the [three-column ratio](Patterns/AxisFlowLooseRatio.lean) satisfies
$$
\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\le2784+\frac{152z}{5p^2k^2}.
$$
This holds at all lengths. In the [all-dimer case](Patterns/AxisFlowLooseFull.lean) a quadratic power bound controls the square of the difference of two binomial counts. Allowing a factor of sixteen in the [sum of the five shifts](Patterns/AxisFlowLooseProduct.lean) extends the other estimates down to width six.

At $32(j+2)\le k$ and $z/P^2\ge1000(k+1)(j+2)$ the [odd-column upper bound](Patterns/AxisFlowLooseExtreme.lean) then gives $G>D$. Combining this with the integral estimate gives the [same fixed score ceiling](Patterns/AxisFlowLooseCut.lean) at **all weights** for $18\le P\le54$, $1\le K\le123$, and for every $P\ge18$, $1\le K\le89$.

At widths $6\le p\le17$ a [larger score threshold](Patterns/AxisFlowTailEdge.lean) pays for the same near-support estimate. The resulting [global window](Patterns/AxisFlowTailFamilies.lean) $k<10^{40}$ covers both $P\ge6$, $1\le K\le89$ and $6\le P\le54$, $1\le K\le123$. On any bounded part of the first-order cap, [one finite list and the reference](Patterns/AxisFlowTailOptima.lean) also determine the infimum itself. Every minimizer not on the list is a flat equality at the reference. If $P<j$ one list works on the entire cap.

<a name="small-edge"></a>
## Short words at width four

**Draft, pending verification.** For $p=4$, $k\ge10^{160}$ and $n\le2k+10^{45}$, the [gap exceeds one](Patterns/AxisFlowEdgeFourGap.lean) for every $z\ge0$. This estimate is independent of the starting width and the score cutoff.

A pair uses two units of excess length. The comparison series is therefore

$$E_j(x,y)=\sum_{i=0}^{\lfloor j/2\rfloor}\frac{x^i y^{j-2i}}{i!(j-2i)!}.$$

The [even and odd subsequences](Patterns/AxisFlowEdgeParity.lean) each satisfy a strengthened log-concavity inequality. To see why the inequality survives convolution, compare a sequence with the coefficients of its derivative. The [product rule](Patterns/AxisFlowEdgeDerivative.lean) adds a multiple of the sequence itself, which cancels in the determinant. For $8\le d$ and $0\le j\le d$ the [resulting bound](Patterns/AxisFlowEdgeMixed.lean) is $(2d+2)E_{j+4}E_j\le(2d-1)E_{j+2}^2$. Taking $d=10^{45}$ leaves room for the [relative error](Patterns/AxisFlowEdgeFourRow.lean) of at most $10^{-60}$ in each row.

For $4\le p\le54$ and $k\ge10^{160}$, the [comparison with the reference](Patterns/AxisFlowTailLinear.lean) holds at every length when $1\le K\le123$ and $0\le z\le6\cdot10^{12}k$. At width four the [saddle speed](Patterns/AxisFlowTailFourEdge.lean) is at most $2+3x+4zx^2$ for $x\le1/4$. Thus a bounded total radius places the word in the preceding length range. At width five a [two-power estimate](Patterns/AxisFlowTailFiveEdge.lean) suffices. For larger radii, the [integral estimate](Patterns/AxisFlowTailNarrow.lean) absorbs the weaker upper bound on the variance.

For arbitrary $n$, $p\ge4$ and $k\ge10^9$ the [row ratio](Patterns/AxisFlowLooseAllRatios.lean) is bounded by $C_p(174+1.9z/(P^2k^2))$. The constant is $16$ except at width five, where it is $10^7$. [Returning a pair at width four](Patterns/AxisFlowLooseFlat.lean) preserves both excess lengths. [Deleting a pair at width five](Patterns/AxisFlowLooseFive.lean) gains one power of the score. For $P\le5$ and $1\le K\le123$, [testing score 123](Patterns/AxisFlowLooseFiveExtreme.lean) covers $z\ge6\cdot10^{12}k$. Thus for $4\le P\le54$ and $1\le K\le123$ a [single window](Patterns/AxisFlowLooseFourAll.lean) $k<10^{160}$ works on the whole nonnegative axis.

<a name="initial-range"></a>
## A common window for every starting width

**Draft, pending verification.** Write $j$ for the first odd score at least $K$. The [score window](Patterns/AxisFlowTailAllWidths.lean) $k<10^{160}$ gives exactly the original validity set in each of the following ranges.

| Starting width | Cutoff |
| --- | --- |
| $P\ge1$ | $1\le K\le89$ |
| $1\le P\le54$ | $1\le K\le123$ |
| $P\ge55$ | $K\ge1$ and $(j+1)P\le\max(11556,90(P+35))$ |

At actual widths two and three the [determinant estimate](Patterns/AxisFlowTailWeakGap.lean) gives $k^2G\ge-4(k+1)z$. At width one a violation of the first-order condition already has a witness at score $j$. On the allowed part of the axis, [the missing comparison](Patterns/AxisFlowTailInitial.lean) follows from the compact estimate or the cutoff-one bound.

The [cubic test](Patterns/AxisFlowTailCap.lean) gives a smaller window $k<10^{18}$ when $1\le K\le11990$, $P<j$ and $(j+2)^3P^2\le4748760(j-P)$. In particular it covers $1\le P\le16$, $1\le K\le123$ and $P<j$.

In the three ranges of the table, one [finite list of centers plus the reference](Patterns/AxisFlowTailAllMinima.lean) determines the infimum on each bounded part of the first-order cap. When $P<j$ one list suffices on the whole cap and the validity set has finitely many pieces with algebraic endpoints. The score window alone leaves the number of components open.

<a name="hit-pairs"></a>
## A paired coefficient test for the first cutoff

**Conditional result, pending verification.** Let $a_i,b_i,c_i$ count words with exactly $i$ extra hits in the three consecutive score rows. Include the boundary term in all four orientations. Set $r$ to the number of slots in the central row and $L=k+1$. The [gap estimate](Patterns/AxisFlowHitRows.lean) requires two hypotheses.

1. The central coefficients satisfy [finite-order ultra-log-concavity](Patterns/AxisFlowHitVariance.lean). In the Lean formulation the sequence $i b_i$ precedes $(r+1-i)b_{i-1}$ in likelihood-ratio order, with $b_{-1}=0$.
2. There are $A,B\ge0$ satisfying the [diagonal and paired inequalities](Patterns/AxisFlowHitMinor.lean). The diagonal requires $a_i c_i\le b_i^2$. For $i>j$ the condition is

$$L(a_i c_j+a_j c_i-2b_i b_j)\le A\frac{(i-j)^2}{i}b_{i-1}b_j+\frac{B}{L}(i-j)^2 b_i b_j.$$

Together they imply $G\ge-Az-B/4$ at every nonnegative activity with a positive central row. The [shifted sum](Patterns/AxisFlowHitOrder.lean) telescopes. The remaining sum uses the variance bound $r/4$ and $r\le L$. The [first-cutoff test](Patterns/AxisFlowHitFirst.lean) only needs $Az+B/4\le(4z-2)/3$ at the indicated centers. Proving the two hypotheses for every required center remains open here.

The following [length estimates](Patterns/AxisFlowUlcOrder.lean) require no assumption on the paired coefficients. Write $F_s$ for the convolution of a log-concave nonnegative row with the coefficients of $(1-x)^{-s-1}$. Its positive support must start at zero and have no gaps. Put $u_s(t)=F_s(t-1)/F_s(t)$ with the numerator zero at $t=0$. For $s\ge4$ and $d\ge0$ let $u=u_s(t)$. A [square identity](Patterns/AxisFlowUlcSquare.lean) yields

$$s(u_s(t+1)-u)\le(1-u)^2,\qquad (s-2)(u_{s-2}(t+d)-u)\le2u(1-u)+d(1-u)^2.$$

For $s\ge7$ the [remaining mass](Patterns/AxisFlowUlcFloor.lean) satisfies $F_{s-2}(t)\ge(6/7)(1-u)^2 F_s(t)$.

<a name="ulc-shift"></a>
## Two length shifts

**Draft, pending verification.** Use $F_s$ from [the ratio estimates](#hit-pairs), with negative indices set to zero. Put $d=p-2\ge0$, $S=1+x+\cdots+x^{p-1}$, $M=x^{-d}S^2$ and $T_a=\binom{p+1-|a|}{3}$ on $[-d,d]$, zero elsewhere. Lean stores $x^d T$ as [a nonnegative array](Patterns/AxisFlowUlcCubic.lean). [Expanding both bounded factors](Patterns/AxisFlowUlcSplit.lean) gives

$$M F_s=p^2xF_s+T F_{s-2}\quad(s\ge2).$$

For $i\le j$, write $A\preceq B$ when $A_i B_j\ge A_j B_i$ for every such pair. The decreasing half of the correction gives [the comparison](Patterns/AxisFlowUlcWedge.lean) $MF_s\preceq xF_s$. When $s\ge4$, put $Y=TF_{s-2}$. The [two pure terms](Patterns/AxisFlowUlcCross.lean) after a second shift are bounded by squares. [The remaining term](Patterns/AxisFlowUlcTwice.lean) satisfies

$$(M^2 F_s)_t F_s(t)-(M F_s)_t^2\le2p^2(Y_{t-1} F_s(t)-Y_t F_s(t-1)).$$


To bound this term, retain the [first moment](Patterns/AxisFlowUlcMoment.lean) on the rising half of $x^dT$:

$$\sum_{i=0}^d iT_{i-d}=4\binom{d+4}{5}\ge(28/75)p^2d^2.$$

[Summing the ratio estimates](Patterns/AxisFlowUlcSum.lean) and using the factor $6/7$ above saves at least $5p^2d^2(1-u)^4F_s(t)/16$, where $u=F_s(t-1)/F_s(t)$. [Completing the square](Patterns/AxisFlowUlcSave.lean) now gives the [two-shift bound](Patterns/AxisFlowUlcShift.lean) for every $s\ge7$ and $t\ge0$:

$$(M^2F_s)_t F_s(t)\le\left(1+\frac{5}{3(s-2)}\right)(MF_s)_t^2.$$

<a name="ulc-boundary"></a>
## Comparing the first boundary terms

**Draft, pending verification.** Write $D_q(t)=[x^t]\,(1-x)^{-s-1}S^q$. For $p\ge1$, define $g_q(t)=D_q(t+1)/D_{q+1}(t)$ at $t\ge0$. The [two estimates](Patterns/AxisFlowUlcOdds.lean) for the same ratio are

$$\max\left(\frac{s+1}{t+1},\frac1p\right)\le g_q(t)
\le\frac{s+q+1}{s+1}\left(\frac{s+1}{t+1}+\frac1p\right).$$

Consequently $g_q(n)\le4g_w(t)$ whenever $n\ge t$ and $q\le s+1$, with no restriction on $w$. The [cross-product version](Patterns/AxisFlowUlcShare.lean) bounds the drop in the marked share by $1/3$ even at the first length. For $p\ge2$ and $s\ge4$, first apply the [same marker](Patterns/AxisFlowUlcFixed.lean) to all three lengths. Increasing the left marker by a fraction $y\ge0$ and reducing the right by at least that fraction costs [at most](Patterns/AxisFlowUlcRestore.lean) a factor $1+y/3$, provided the left numerator uses at most $s+1$ gates.


For the central count $i\ge1$, put $q=r-2i\ge2$ and $m=q+i$. The [binomial identities](Patterns/AxisFlowUlcChoose.lean) give the following test. Suppose the three counts are $\binom{m+1}{i-1}A,\binom mi B,\binom{m-1}{i+1}C$. Then $AC\le xB^2$ suffices for the [local inequality](Patterns/AxisFlowUlcCombine.lean) provided

$$q(q-1)(m+1)^2x\le(q+2)(q+1)m^2.$$

When $s\ge3$ and $q+1\le s$, the [test holds](Patterns/AxisFlowUlcCost.lean) for the shift factor multiplied by $1+(2m-q)/(3q(m+1))$. For $q=2$ the right marker disappears. Here $g_3(n)\le(7/2)g_1(t)$ for $n\ge t$ gives an [alternative factor](Patterns/AxisFlowUlcLast.lean) of $9m/(4(m+1))$ multiplying the shift factor, also within the bound.

<a name="ulc-rows"></a>
## Ultra-log-concavity at a fixed score

**Draft, pending verification.** Fix $p\ge2$, $s\ge0$, $r\le s+1$ and either boundary $b\in\{0,1\}$. For any length, let $w_i$ denote the [literal count](Patterns/AxisFlowUlcCounts.lean) with $i$ extra hits. The [piece formula](Patterns/AxisFlowUlcRead.lean) includes the two contributions before applying [the adjacent comparison](Patterns/AxisFlowUlcNeighbor.lean):

$$i(r-i)w_i^2\ge(i+1)(r-i+1)w_{i-1}w_{i+1}\qquad(1\le i<r).$$

The positive support is empty or starts at zero. [Induction on the index distance](Patterns/AxisFlowUlcOrderAll.lean) yields the full cross-product order defining **HitULC**, including the zero row. The [application to all four directions](Patterns/AxisFlowUlcRows.lean) takes $r=k+\rho$ and $s=k+d$. Thus for every $k\ge1$, the [paired comparison](#hit-pairs) only needs **HitPairs** to conclude $G\ge-Az-B/4$. This does not establish the cross-score inequalities themselves.


**Why no score cutoff remains.** For $s\ge4$, keeping the [full first-moment saving](Patterns/AxisFlowUlcRetain.lean) $c=28(s-1)/(75s)$ replaces the shift multiplier by

$$1+\frac{8c}{(8c-1)(s-2)}=1+\frac{224(s-1)}{(149s-224)(s-2)}.$$

The [quadratic estimate](Patterns/AxisFlowUlcQuadratic.lean) uses the square $(A-(4c-1)B)^2$. When $s=3$, the only interior case has $r=4$. Here the input is $(1-x)^{-4}$. From length $t=2$ onward its successive ratio is at least $1/3$, and at $t=0,1$ the [first two comparisons](Patterns/AxisFlowUlcThreeFirst.lean) use binomial coefficients. The [shift factor is at most two](Patterns/AxisFlowUlcThree.lean). For $s<3$ there are at most two hit counts, so an interior comparison is impossible. The [first cutoff criterion](Patterns/AxisFlowUlcThrough.lean) now has only the paired comparison as an extra hypothesis.

**Width one.** The residual length now increases with the hit count. The [positive interval](Patterns/AxisFlowUlcOneSupport.lean) may begin after zero. For $n+i=s+r+t$ and $2i\le r$, [factor out](Patterns/AxisFlowUlcOneCount.lean) $\binom{r-i}{i}\binom{s+t}{t}$. The remaining factor is one without a marked boundary. With a marked boundary it is

$$\frac{t}{s+t}+\frac{r-2i}{r-i},$$

with a zero quotient when the denominator vanishes. [Both terms are concave](Patterns/AxisFlowUlcConcave.lean) along the index progression. The [uniform theorem](Patterns/AxisFlowUlcAll.lean) combines both widths and gives **HitULC** at every score and length, with neither a minimum score nor a sign assumption on the row sum.

<a name="transport"></a>
## Across three scores

**Draft, pending verification.** Let $a_i,b_i,c_i$ count words with $i$ extra hits at three consecutive scores. Adding a score adds a free component and a bounded component to the length series. The [order of the two length arrays](Patterns/AxisFlowTransportWalk.lean) is preserved even if the second array starts with more bounded components. The [binomial factors](Patterns/AxisFlowTransportCore.lean) have the same comparison. Combining both first boundaries gives the [equal-index inequality](Patterns/AxisFlowTransportDiagonal.lean)

$$a_i c_i\le b_i^2.$$

This covers every width, length and central score, including zeros. In the [paired criterion](#hit-pairs), only $i>j$ remains. [OffHits](Patterns/AxisFlowTransportOff.lean) states exactly this remaining condition. Together with $A,B\ge0$ it implies $G\ge-Az-B/4$ on the positive support for $z\ge0$.


For $p,k\ge4$, [separate the boundaries](Patterns/AxisFlowTransportMerge.lean) before comparing two indices. Write $r,w$ for the respective remaining slot counts, $s$ for the free index and $a$ for the common offset. The central counts first become available at lengths $L_i=a+s+r+(p-2)i$ and $L_j=a+s+w+(p-2)j$. The [difference](Patterns/AxisFlowTransportDistance.lean) satisfies $0<L_i-L_j\le(p-1)(i-j)$. For a strict excess, [two denominators](Patterns/AxisFlowTransportActive.lean) are positive: the central counts at $i-1$ on the first side and at $j$ on the second.

The [four cases](Patterns/AxisFlowTransportCases.lean) consist of two interior directions and two support edges. In the interior the [relative excess](Patterns/AxisFlowTransportRatio.lean) is at most $(U-V)^2/(UV)$, where $U,V$ are cross-products of the outer and central counts, ordered by $U>V>0$. At the forward edge $L_i=n+1$ or $L_i=n+2$. At the reverse edge $2i=r+1$.

**Forward edge.** Suppose $p\ge5$, $k\ge4$, $A\ge0$ and either $A\ge1$ or $A(p-1)^2\ge32$. At either missing length the paired comparison follows from [the forward edge theorem](Patterns/AxisFlowTransportForwardEdge.lean) with no use of $B$. Put $d=p-2$. For $d\ge5$, the [two estimates](Patterns/AxisFlowTransportSeventh.lean)

$$d^2(d-1)\le\binom{d+5}7,\qquad (d+1)^2d^2(d-1)\le32\binom{d+5}7$$

follow by expanding at $d=5$. For $d=3,4$ keep the [available-site ratio](Patterns/AxisFlowTransportShortEdge.lean) $q/(q+2)$ with $q=r-2i$. The [upper-score comparison](Patterns/AxisFlowTransportEarlyRight.lean) on the other side cancels the remaining factor.

**Reverse edge.** For $p,k\ge4$ the [reverse edge](Patterns/AxisFlowTransportReverseEdge.lean) requires only $Ap(p-1)\ge12$. Write $W(t)=D_{s+1,0}(t)$ and $T=t+p$. [Summing the growth bound twice](Patterns/AxisFlowTransportPrefix.lean) gives

$$2T^2D_{s,1}(T)\ge(p-1)(s+1)(p(s+1)+T)W(t).$$

The [estimate on the other side](Patterns/AxisFlowTransportReverseBoxes.lean) contains the same factor $p(s+1)+T$. It cancels before the multiplicities are compared. For $p\ge5$, $k\ge4$, the forward rate covers this edge too. The [two remaining cases](Patterns/AxisFlowTransportInterior.lean) have positive central counts on both sides.

<a name="transport-ratio"></a>
## Ratios inside the support

**Draft, pending verification.** Compare the same word length at two adjacent scores with the same hit count. After removing the multiplicities, the ratio is

$$g_{s,q}(t)=D_{s,q}(t+2)/D_{s+1,q+1}(t).$$

For $p\ge1$ it [decreases weakly in length](Patterns/AxisFlowTransportRate.lean). Replacing each extra bounded part by a free part gives, for $t\le v$,

$$g_{s,q+h}(v)\le\frac{(s+h+1)(s+h+2)}{(s+1)(s+2)}g_{s,q}(t).$$

In the other direction assume $s\ge1$, $q+2i\le s+1$ and $t\le v\le t+pi$. Put $\delta=(v-t)/(t+1)$. For $\delta\le1$ use the [fourth power](Patterns/AxisFlowTransportFourth.lean) $(1+\delta)^4$ to bound $g_{s,q}(t)/g_{s,q+h}(v)$. For $\delta\ge1$ the length satisfies $t\le pi$ and the [quadratic bound](Patterns/AxisFlowTransportLong.lean) $4(1+\delta)^2$ suffices. Hence for any $1\le U/V\le g_{s,q}(t)/g_{s,q+h}(v)$ with $V>0$,

$$(U-V)^2\le16\delta^2 UV.$$

**Two scalar tests.** Let $K=k+1$, $q=r-2i$, $m=r-i$, $Q=(q+1)(q+2)$, and set $H(t)=D_{s,q+2}(t+p-2)/D_{s,q}(t)$. The [exact preceding count](Patterns/AxisFlowTransportPrevious.lean) satisfies $Q b_{i-1}=i(m+1)H(t)b_i$. By [the two tests](Patterns/AxisFlowTransportCertificate.lean), for $p\ge5$, $k\ge4$, $A,B\ge0$ and either $A\ge1$ or $A(p-1)^2\ge32$, it suffices to show

$$QK^2 x\le AK(m+1)H(t)+BQ.$$

* [Forward](Patterns/AxisFlowTransportForwardRatio.lean) uses $x=16(p-1)^2/(t+1)^2$ for $1\le q<k$, $m\ge q+1$, $t\ge0$.
* [Reverse](Patterns/AxisFlowTransportReverseRatio.lean) uses $x=(9+75(q+2)/K)/Q$ for $0\le q<k$, $2(m+1)\ge K$, $t\ge2$.

With both tests, $G\ge-(Az+B/4)$ for all nonnegative weights with positive central count. These are sufficient conditions on the first column alone.

**The reverse test.** For $p\ge5$, $s\ge16$, [reflection of the cubic correction](Patterns/AxisFlowTransportPileReflect.lean) gives a lower bound that includes $t=0$. Its total mass is $p^2(p^2-1)/12$. Each reflected pair is bounded below by twice its central value, with negative indices extended by zero. Writing $u=D_{s,q}(t-1)/D_{s,q}(t)$, the [two-step estimate](Patterns/AxisFlowTransportRateFloor.lean) now yields

$$H(t)\ge p^2\left(u+\frac{15}{8}(1-u)^2\right)\ge\frac{13}{15}p^2.$$

Consequently the [reverse test](Patterns/AxisFlowTransportReverseAll.lean) holds whenever $Ap^2\ge200$ or both $A\ge1$ and $B\ge2000$. In the second case $B Q\ge1000(q+2)^2$ absorbs the linear term by completing a square. For $k\ge16$ this leaves just the forward test under the same edge condition.

<a name="transport-gaps"></a>
## Gap bounds from pairs of hits

**Draft, pending verification.** For $p\ge15$, $k\ge16$, all nonnegative weights and every length with positive central count, [the large-width estimate](Patterns/AxisFlowTransportLarge.lean) gives

$$G\ge-\frac{200z}{(p-1)^2}.$$

To check the forward direction, take $X=t+1$ and $Y=(s+1)(p-1)$. The [prefix recurrence](Patterns/AxisFlowTransportTail.lean) for the sequence starting at $t$ extracts successive terms with coefficients $\binom{p}{a+2}$. Keep just the first four. Lower bounds on their binomial factors and length growth give

$$\frac{H(t)}{(p-1)^2}\ge\frac12+\frac{31Y}{200X}+\frac{29Y^2}{1000X(X+1)}+\frac{19Y^3}{5000X(X+1)(X+2)}.$$

The [polynomial estimate](Patterns/AxisFlowTransportFourSquare.lean) for $X\ge1$, $Y\ge238$ shows that the right side times $X^2$ is at least $2Y^2/25$. After clearing denominators the proof uses the squares of $10X-Y$ and $2Y-15X-120$, with a nonnegative remainder. The [forward test](Patterns/AxisFlowTransportSufficient.lean) follows for $A=200/(p-1)^2$ and $B=0$. The other direction uses the preceding [reverse test](#transport-ratio).

**Intermediate widths.** For $p\ge7$, $k\ge75$ keep the term with $\binom p6$ alone. The [fourth-order bound](Patterns/AxisFlowTransportSixthRate.lean) is

$$\frac9{2000}Y^4\le X(X+1)(X+2)(X+3)H(t),\qquad Y\ge456.$$

For $1\le X\le4$ the product is at most $57X^2$. For $X\ge5$ it is at most $45X^4/16$, so the square of $200X^2-Y^2/25$ yields $16Y^2\le X^2(H(t)+40000)$. In both cases the [gap bound](Patterns/AxisFlowTransportMiddle.lean) is $G\ge-(z+10000)$.

**First cutoff.** With $P=K=1$, the [wide case](Patterns/AxisFlowTransportFirstLarge.lean) is strict at every nonnegative weight when $p\ge15$, $k\ge16$. A failure would require $8(p-3)z>p(p-1)$, whence $z>35/16$. At such weights $-200z/(p-1)^2$ already exceeds $(2-4z)/3$. For $p\ge7$, $k\ge75$ the intermediate estimate gives strictness at $z>30002$. The [remaining tests](Patterns/AxisFlowTransportFirstWindow.lean) retain the earlier support and long-word conditions.

<a name="separated"></a>
## Comparing lengths separated by at least two

**Draft, pending verification.** For every number of free parts and each pair $F,G$ of consecutive score rows in the tiling model, require

$$F(v)G(u)\le F(u)G(v)\quad(u+2\le v).$$

This is the [separated order](Patterns/AxisFlowSepOrder.lean). It already gives the [gap estimate](Patterns/AxisFlowSepGap.lean) $k^2(6p-14)G_{n,k}\ge-4(k+1)z$ for $p\ge3$ at positive central count. In particular a center with this order is [strict at the first cutoff](Patterns/AxisFlowSepFirst.lean).

An ordinary tile moves the length by at least two. In the crossed comparison add the same double-tile product on both sides. The sum of the ordinary and double kernels is [exactly two free parts](Patterns/AxisFlowSepCombine.lean), so the only length separation needed there is $p$. This implication still requires a proof of the separated order for the rows in question.

**Two length variables.** The [minor series](Patterns/AxisFlowBiMinor.lean) has coefficient $f_i g_j-f_j g_i$ at $x^iy^j$. Call an antisymmetric series good if these entries are nonnegative for $i<j$. A stable factor preserves this condition under multiplication. A [symmetric factor](Patterns/AxisFlowBiBalanced.lean) with nonnegative entries increasing towards the middle of each diagonal is stable. To see this, pair the terms with indices $(a,b)$ and $(b,a)$ in the product. The two differences have matching signs.

The weaker requirement asks for nonnegative entries at $i+2\le j$ after multiplication by any stable factor. It survives [common convolution](Patterns/AxisFlowBiFree.lean) with a log-concave row of interval support on positive lengths, or with the unit for convolution. Thus the separated order for all free legs reduces to this weaker requirement at zero free legs.

<a name="bivariate"></a>
## Width four in two variables

**Draft, pending verification.** Write $I=xy$, $P=x+y$, $H=x^2+y^2$, $h_d=\sum_{i=0}^d x^iy^{d-i}$ and $E_d=y^d-x^d$. Multiplication by $H$ can turn a good series into one with negative entries at separation one. At separation two the shifted entry lands at worst on the diagonal, where it is zero. This gives the [weak condition](Patterns/AxisFlowBiJump.lean) even after multiplication by any stable factor.

Put $S(X)=1+X+X^2+X^3$ and $D=(1-x)(1-y)$. The cross term in a pair of two-cell factors satisfies
$$
 F=\frac{x^2 S(y)^2+y^2 S(x)^2}{D^2}=H+2P h_2+R.
$$
The [remainder](Patterns/AxisFlowBiCross.lean) is a sum of stable products. One factor is the tail $\sum_{d\ge3}h_d=(h_3-I h_2)/D$. Substitution and cancellation of the denominators give a single [polynomial identity](Patterns/AxisFlowBiCrossPoly.lean) for all degrees.


**Which terms can be used together?** In $P H^m$ each binomial coefficient occurs twice. Consequently this factor is stable, and $E_{2d}H^m$ is good by [inward comparison](Patterns/AxisFlowBiEven.lean) at even indices. Write $C=2P h_2$. Every product containing $C$ and any number of quadratic factors is stable. For a seed satisfying either sign condition, the [two-term test](Patterns/AxisFlowBiPass.lean) asks for that same condition after multiplication by $H^{n+1}+(n+1)C H^n$ for every $n\ge0$. The [other terms](Patterns/AxisFlowBiCubic.lean) contain at least two cubic layers. Adding the stable remainder by induction gives the condition after every $F^m$, in particular for [even differences](Patterns/AxisFlowBiRun.lean).

**Two exceptions.** Write $J_5=2E_5+I E_3-I^2 E_1$ and $Q_7=E_7+I^3 E_1$. After multiplying either one by $H^m$, the entry nearest the diagonal can be negative. Its sum with the preceding entry is nonnegative. Subtract a nonnegative multiple of $I^a H E_1$ to [correct that pair](Patterns/AxisFlowBiCorrection.lean). For [degree five](Patterns/AxisFlowBiFive.lean) the adjacent sum pairs offsets $(0,6)$ and $(1,5)$. For [degree seven](Patterns/AxisFlowBiSeven.lean) it pairs $(0,8),(1,7),(3,5)$. In each pair the smaller offset gives the larger binomial coefficient.

The [second marked kernel](Patterns/AxisFlowBiSecond.lean) is $Q=E_4(x^3S(y)+y^3S(x))/D^4$. Its numerator is $Q_7+I E_6+I^3 E_2+P I^2 E_4+2 I^3 E_4$. Hence $QF^m$ satisfies the weak condition for all $m\ge0$.

**Paying for the odd layers.** Let $a_d\ge0$, $a_1=0$ and $a_{2l+1}\le2a_{2l}$. For the difference $A(y)-A(x)$ of the generating series, the [degree extraction](Patterns/AxisFlowBiDifference.lean) gives $a_d E_d$ in degree $d$. On the odd layer $d=2l+1\ge3$, the negative shift in $E_d H^{n+1}$ occurs only at $i=d+2b$. On the side $i<j$ this gives $2b+l\le n$. Put $C_b=\binom nb$ with $C_{-1}=0$. The [reserved cubic](Patterns/AxisFlowBiPayment.lean) contributes at least $2(n+1)(C_b-C_{b-1})\ge2\binom{n+1}b$ from the previous even layer, before scaling by its weight. The [odd bound](Patterns/AxisFlowBiOdd.lean) now gives the strong condition after any $F^m$.

Both [length rows](Patterns/AxisFlowBiStep.lean) with coefficients $\min(d-1,p)$ and $d-1$ for $d\ge1$ satisfy the hypothesis, with zero constant term. This includes $\alpha$ at width four. The even-position version of the same estimate handles [the short polynomial](Patterns/AxisFlowBiPlus.lean) $E_2+2I E_1$.

**The first marked kernel.** The [tile formulas](Patterns/AxisFlowBiTiles.lean) give $A(X)=X^2 S(X)/(1-X)$ for the ordinary step and $B(X)=X^6/(1-X)^2$ for the domino. Set $\alpha=A(y)-A(x)$ and $\beta=A(x)B(y)-A(y)B(x)=I^2 E_4/D^2$. With $W=(x^3 S(y)+y^3 S(x))/D^2$ the remaining kernel is
$$
 J=\alpha W+E_4(xS(x)+yS(y))/D^3 .
$$
The [numerator identity](Patterns/AxisFlowBiFirstPoly.lean) for $3J$ groups terms by powers of $D$. Every occurrence of $E_2-2I E_1$ includes at least two geometric factors, so it uses the unrestricted pair. The [other groups](Patterns/AxisFlowBiFirstSigns.lean) only use even differences, $J_5$ and $E_2+2I E_1$. This gives [all four signs](Patterns/AxisFlowBiFirst.lean) without a finite table of coefficients.

For the boundary $L(X)=X/(1-X)$ put $K_1=L(x)A(y)+L(y)A(x)$ and $K_3=L(x)A(x)B(y)+L(y)A(y)B(x)$. The [first multiplier](Patterns/AxisFlowBiMarkStep.lean) is stable by the sum of the two capped lengths. Grouping [both cross terms](Patterns/AxisFlowBiMarked.lean) gives $\alpha K_3+\beta K_1=I^3 J$ and $\beta K_3=I^5 Q$.

**Return to the score rows.** Write $V_i$ for an unmarked row, $P_i=V_i(x)V_i(y)$ and $Y_i=V_i+bL V_{i-1}$ for boundary weight $b\ge0$. The [path factorization](Patterns/AxisFlowBiPath.lean) splits $P_i$ into products of stable factors and powers of $F$. In $Y_i(x)Y_i(y)$ the constant and quadratic terms in $b$ therefore preserve the required comparisons. Write $X_i$ for the linear coefficient. The [joint recurrence](Patterns/AxisFlowBiExchange.lean) for $\alpha X_{i+1}+z\beta X_i$ uses exactly $K_1$, $I^3 J$ and $I^5 Q$ in the three contributions from unmarked rows.

The [two-step identity](Patterns/AxisFlowBiDescent.lean) reduces the minor of consecutive rows to this comparison plus the earlier minor times a stable factor. Both [initial minors](Patterns/AxisFlowBiInitial.lean) are good. Thus for every nonnegative weight, every number of free parts and every score, lengths separated by at least two satisfy the [required order](Patterns/AxisFlowBiSeparation.lean). The [width-four bound](Patterns/AxisFlowBiFour.lean) is $10k^2G\ge-4(k+1)z$ at a positive central count. For $P=K=1$ the remaining centers have $p\ge5$.

<a name="first-widths"></a>
## Bounding the actual width at the first cutoff

**Draft, pending verification.** The [reverse comparison](Patterns/AxisFlowTransportJoined.lean) uses both remaining slot counts, say $U,V$. The inequality $U+V\le2(k+1)$ replaces the earlier restriction on the larger count. The two scalar tests thus apply already for $k\ge4$.

For $p\ge24$ and $s\ge k\ge4$ put $X=t+1$, $Y=(s+1)(p-1)\ge115$. Stopping the [prefix sums](Patterns/AxisFlowTransportSmallTriangle.lean) after four terms gives
$$
 \frac{H(t)}{(p-1)^2}\ \ge\
 \frac12+\frac{13Y}{100X}+\frac{9Y^2}{500X(X+1)}+\frac{Y^3}{800X(X+1)(X+2)}
 \ \ge\ \frac{Y^2}{32X^2}.
$$
For the [last inequality](Patterns/AxisFlowTransportSmallSquare.lean), separate $1\le X\le4$ and $X\ge4$. On the latter range the discriminant has the required sign after translating by four. Taking $A=512/(p-1)^2$ and $B=0$ gives $G\ge-Az$. Since $A\le1$ and a failure at the first cutoff requires $z>35/16$, the comparison is strict.

Combined with the width-four comparison, this gives an [equivalent test](Patterns/AxisFlowTransportSmallWide.lean) for $P=K=1$ restricted to $5\le p\le23$. The remaining cases still involve the weight, score and word length.


### Reverse pairs for all remaining widths

Write $R$ for the score rate. For $s\ge2$, the [shift inequality](Patterns/AxisFlowTransportPairedShift.lean) gives $R_{s,q+2b}(t+(p-1)b)\le R_{s,q}(t)$. For $d=i-j>0$ extra hits, the opposite lower entry gains at least $(p-2)d+1$ length units. Thus $b=\lfloor(3d+1)/4\rfloor$ shifts fit when $p\ge5$. Compare the upper entry with the opposite lower entry directly, using the two diagonal inequalities to control the other product. The [resulting coefficient](Patterns/AxisFlowTransportShiftExcess.lean) of $d^2$ is at most
$$\frac{4+5(q+2)/(k+1)}{(q+1)(q+2)}.$$
For $s\ge4$ the [previous-entry ratio](Patterns/AxisFlowTransportShiftFloor.lean) is at least $5p^2/6$. This pays for every interior reverse pair when $Ap^2\ge15$. Under the edge condition $A\ge1$ or $A(p-1)^2\ge32$, [only the forward certificate](Patterns/AxisFlowTransportShiftAll.lean) remains for $p\ge5$, $k\ge4$ and $A,B\ge0$.

### Two bounds for the forward comparison

Using the lower entry and the opposite upper entry saves two length units. The displacement is at most $(p-2)d-1$. The [direct test](Patterns/AxisFlowTransportDirectCost.lean) can bound either the variation of the score rate or the whole mixed product. The second option retains the factor $(t+1)(t+2)$ even at $t=0$.

For $B=0$, write $H$ for the previous-entry ratio. A [sufficient condition](Patterns/AxisFlowTransportDirectLength.lean) for the forward comparison is
$$16(p-2)^2(k+1)(q+1)\le (t+1)^2 A H.$$
The earlier four terms now give the [stronger bound](Patterns/AxisFlowTransportDirectWide.lean) $G\ge-200(p-2)^2z/(p-1)^4$ for $p\ge15$, $k\ge16$.

<a name="bounded-parts"></a>
## Retaining bounded parts in the length estimate

**Draft, pending verification.** Let $B_{s,q}(t)$ count lengths with $s+1$ free parts and $q$ parts in the range $0,\ldots,p-1$, extending the count by zero at negative lengths. The [first moment](Patterns/AxisFlowTransportMoment.lean) for $p,s,q\ge1$ is
$$(t+1)B_{s-1,q}(t+1)=(s+q)B_{s,q}(t)-pq B_{s,q-1}(t+1-p).$$
Reflecting the window and using [a tangent bound](Patterns/AxisFlowTransportTangentLoss.lean) gives a lower multiplier $s+15q/16-at$ whenever $8a(p-1)s\ge9q$ and $p\ge2$.

For $p\ge11$, $s\ge4$ and $1\le q<s$, put $X=s+q$. Three applications with $a=1/8,1/8,3/16$ give a [cubic polynomial](Patterns/AxisFlowTransportMomentPoly.lean) $F(X,t)$. The [ratio estimate](Patterns/AxisFlowTransportMomentFloor.lean) is
$$(p-2)^2 F(X,t)\le(t+1)(t+2)(t+3)H.$$
The two square decompositions use [short lengths](Patterns/AxisFlowTransportMomentShort.lean) $0\le t\le13$ and [long lengths](Patterns/AxisFlowTransportMomentLong.lean) $t\ge14$. The estimates concern the forward comparison.

### Consequence for the first cutoff

For $p\ge11$, $k\ge4$, $z\ge0$ and a positive middle count, [both length comparisons](Patterns/AxisFlowTransportEleven.lean) give
$$G\ge-15z/16.$$
For $t\ge14$, use $4(k+1)(q+1)\le(X+1)(X+3)$. For $t\le13$, the numerator of the rate picks up at most $5/4$ and the two length factors contribute at most $25(p-2)^2/4$. The short polynomial estimate supplies exactly their product.

At $P=K=1$ any competing center of width at least eleven would require $z>55/32$. The linear bound then strictly exceeds the reference. The [remaining test](Patterns/AxisFlowTransportElevenFirst.lean) is equivalent to validity and ranges over $5\le p\le10$. Each width still includes varying scores, lengths and weights.

### Width ten

The four binomial weights are exactly $45,120,210,252$. With $d$ the hit difference, the [two length estimates](Patterns/AxisFlowTransportTenSquares.lean) have respective thresholds $t\ge9$ for $d=1$ and $t\ge16$ for any $d\ge1$. Otherwise $t\le15$ and $t\le8d$, so the [whole product](Patterns/AxisFlowTransportTenHead.lean) uses length factors at most $16d$ and $17d$.

This gives [$G\ge-11z/12$](Patterns/AxisFlowTransportTen.lean) for $p=10$, $k\ge4$. A tie at $P=K=1$ would require $z>45/28$, where this bound is strict against the reference. The [remaining test](Patterns/AxisFlowTransportTenFirst.lean) now uses $5\le p\le9$.

### Width nine

Use the [cubic $F$](Patterns/AxisFlowTransportNinePoly.lean) with weights $36,84,126,126$. For $k\ge4$, $k\le s$, $1\le q<k$, $d\ge1$, the [length argument](Patterns/AxisFlowTransportNineLength.lean) pays the forward cost with slope $8/9$ as soon as $t\ge40$ or $t\ge9d+3$. The thresholds for one, two and three extra hits are $12,21,30$ respectively.

For shorter words put $X=s+q$ and $U=(31X+15-3t)/32$. Splitting at $X-5$ and $X$ gives the [whole-product inequality](Patterns/AxisFlowTransportNineShort.lean)
$$
145(X+1)(X+3)X(X-1)(t+3)\le F(X,t)U(U+1)\qquad(0\le t\le39).
$$

Why retain $U$? Write $u$ for the bounded parts on the other side and $v$ for its delay after the two-slot shift. The inequalities $u+1\ge q+2d$ and $v+1\le t+7d$ give $U\le s+1+15u/16-9(v+1)/64$ when $t\le9d+2$. The [moment trade twice](Patterns/AxisFlowTransportRateTrade.lean) gives $(v+1)(v+2)R(s,u,v)\ge U(U+1)$. This is enough because $513<580\cdot8/9$.

The [resulting bound](Patterns/AxisFlowTransportNine.lean) is $G\ge-8z/9$ for $p=9$ and $k\ge4$. At $P=K=1$ a tie would force $z>3/2$, where this bound exceeds the reference. The [remaining test](Patterns/AxisFlowTransportNineFirst.lean) uses $5\le p\le8$.

<a name="window-change"></a>
## How the last term changes in a bounded window

**Draft, pending verification.** Write $B_{s,q}(t)$ for the coefficient of $x^t$ in $(1-x)^{-s-1}(1+x+\dots+x^{p-1})^q$. Set negative indices to zero. Put $r_t=B_{s,q}(t-1)/B_{s,q}(t)$. For $p\ge1$, $s\ge2$, the [two-endpoint estimate](Patterns/AxisFlowTransportRatioSpan.lean) is
$$
s(r_{t+d}-r_t)\le d(1-r_t)(1-r_{t+d}).
$$
It follows by adding the adjacent inequalities after dividing by both unused fractions.

For $p\ge2$ and $s\ge1$, write $D=B_{s+1,q+1}$ and $a_t=1-pB_{s+1,q}(t-p+1)/D(t)$. Removing the same amount from each term gives the [triangular sum](Patterns/AxisFlowTransportWindowMass.lean)
$$
a_t D(t)=\sum_{i=0}^{p-2}(i+1)B_{s,q}(t-i).
$$
This share decreases with length and increases with the number of bounded parts, both weakly. The [one-step loss](Patterns/AxisFlowTransportWindowPeel.lean) satisfies
$$
s(a_t-a_{t+1})D(t)\le p(p-1)(1-r_t)B_{s,q}(t-p+2)
$$
whenever $t+2\ge p$. At earlier steps the share stays at one.

### A block at widths five through eight

For $p=5,6,7,8$ respectively take $c_p=13/10,7/5,3/2,3/2$. The [geometric bound](Patterns/AxisFlowTransportWindowBound.lean) uses the last ratio in the window, which dominates all the earlier ones. The only scalar estimate needed is
$$
p(p-1)(p-2)(1-x)x^{p-2}\le c_p\sum_{i=0}^{p-2}(i+1)x^i\qquad(x\ge0).
$$
The split points are $61/100,2/3,5/7,3/4$. Above each point translate the origin there. Below it substitute the split point divided by $1+u$ with $u\ge0$, handling zero separately. Both expansions have nonnegative coefficients.

This pays for a [block of steps](Patterns/AxisFlowTransportWindowDelay.lean) at any length,
$$
s(a_t-a_{t+p-2})\le c_p a_t .
$$
The later window may also have more bounded parts.

### The free part in the denominator

Fix $p\ge2$ and $s\ge1$. Replacing a bounded part by a free one costs the factor $W_q(t)=B_{s+1,q}(t)/B_{s,q+1}(t)$. After adding two bounded parts the comparison at displacement $p-1$ follows from the order of the convolution square. The [missing step](Patterns/AxisFlowTransportWindowPriceDelay.lean) at displacement $p-2$ costs at most
$$
(s+1)(W_q(t)-W_{q+2}(t+p-2))\le W_q(t) E,\qquad
E=\frac{p B_{s,l}(t-p+1)}{B_{s+1,l+1}(t)},\quad l=\max(q-1,0).
$$
Both [triangular estimates](Patterns/AxisFlowTransportWindowLastScale.lean) will be used, $(p-1)E\le2a_t$ and $(p+1)E\le2$, with the share taken at index $l$.

### Two more bounded parts

For $5\le p\le8$, $s\ge4$ and $q+2\le s$, write
$$
Q_q(t)=(t+1)(t+2)\frac{B_{s-1,q}(t+2)}{B_{s,q}(t)}.
$$
The [normalized comparison](Patterns/AxisFlowTransportWindowMove.lean) is
$$
Q_q(t)\le Q_{q+2}(t+p-2).
$$
The [factorization](Patterns/AxisFlowTransportWindowFactor.lean) has two consecutive moment factors and $W_q(t)$. Write the moment factors as $s+qa_1$ and $s+1+qa_2$. The shares use $l=\max(q-1,0)$ at lengths $t+1,t$ and free orders $s,s+1$. The [adjacent comparison](Patterns/AxisFlowTransportWindowAdjacent.lean) gives $a_2\le2a_1$. Since the first moment is at most twice the second, one quarter of the first gain can be used in the second factor.

The [combined gain](Patterns/AxisFlowTransportWindowMarginLower.lean) pays for both terms of the price estimate,
$$
2-c_p+\frac14\left(2-\frac{c_p s}{s-1}\right)
\ge \frac2{p-1}+\frac{2(s-1)}{(s+1)(p+1)}.
$$

### Cost of a forward pair

For $d=i-j\ge1$, use the comparison $d$ times at the full displacement $d(p-2)$. The actual delay on the other side is smaller, so the monotonicity of the unnormalized ratio applies at the end. With $h=p-2$, the [forward excess](Patterns/AxisFlowTransportMoveSquare.lean) divided by the product of middle entries is at most
$$
d^2\frac{h^2(2t+h+3)^2}{(t+1)(t+2)(t+h+1)(t+h+2)}.
$$
The [resulting test](Patterns/AxisFlowTransportMoveTest.lean) has no dependence on $d$. It applies to interior forward pairs and leaves the boundary and reverse comparisons separate.

### Widths six through eight

Divide the four binomial weights by $(p-2)^2$ and retain $7/9,5/4,15/16,3/8$. The [same cubic](Patterns/AxisFlowTransportSixPoly.lean) works throughout $6\le p\le8$. After the split at $s+q=t+5$, both [polynomial expansions](Patterns/AxisFlowTransportSixSquare.lean) have nonnegative coefficients. Since the cost per squared step decreases with displacement, it suffices to use the four-step cost. For the two earliest lengths the [direct binomial bounds](Patterns/AxisFlowTransportMoveEarly.lean) cover all four widths, including five.

For $6\le p\le8$ and $k\ge4$ this gives [$G\ge-4z/5$](Patterns/AxisFlowTransportSixFirst.lean). At $P=K=1$ smaller scores are already strict. For $z\le5/4$ use the initial window, and for $z>5/4$ the new bound lies above the reference. The [remaining test](Patterns/AxisFlowTransportSixFirst.lean) is restricted to $p=5$.

At width five use $X=s+q$, $D_j=B_{5,s-j,q}(t+j)$ and $H=B_{5,s,q+2}(t+3)/D_0$. The five terms in the bounded sum give a [quadratic bound](Patterns/AxisFlowTransportFiveEndpoint.lean) on the contribution from its endpoint. For $s\ge4$ and $1\le q<s$, write $w_j=9(t+j)^2/25+L_j(t+j)$ with $(L_0,L_1,L_2)=(0,1/2,13/4)$. The [three steps](Patterns/AxisFlowTransportFiveSteps.lean) satisfy $[X(X-j)-w_j]D_j\le X(t+j+1)D_{j+1}$. Combining them with weights $10,10,5,1$ gives the [polynomial bound](Patterns/AxisFlowTransportFiveFloor.lean) $F(X,t)\le X(t+1)(t+2)(t+3)H$.

<a name="first-ray"></a>
## The whole ray at the first cutoff

**Draft, pending verification.** For $P=K=1$ the [validity set](Patterns/AxisFlowTransportFirstRay.lean) is $[0,\infty)$. For each $z\ge0$ every finite positive center satisfies $D_1(z)<G$. The infimum equals $D_1(z)$ by sharpness and is never attained. There is no restriction on word length or score.

The last width is $p=5$. With the notation [above](#window-change), the required estimate is

$$
45(k+1)(q+1)(t+3)^2\le H(t+1)(t+2)(t+4)(t+5).
$$

* At $t=0$ the [exact ratio](Patterns/AxisFlowTransportFiveStart.lean) is $\binom{X+5}{3}$. At $X=5$ use $k=s=4$ and $q=1$ directly.
* For $1\le t\le X-3$ the [three polynomial expansions](Patterns/AxisFlowTransportFiveMiddle.lean) use $(X,t)=(5+u+4v,1+v),(5+4u+v,1+u+v),(5+u,2+u)$ with $u,v\ge0$. The first two cover $X\ge t+4$ and the third covers $X=t+3$.
* For $t\ge X-2$ the [constant bound](Patterns/AxisFlowTransportFiveLong.lean) $H\ge125/6$ suffices.

This gives [$G\ge-4z/5$](Patterns/AxisFlowTransportFiveBudget.lean) for $p=5$ and $k\ge4$. Combining the strict comparisons at every width with the [large cutoff theorem](Patterns/AxisFlowHighCutoff.lean) gives the intermediate range $1\le K<10^{18}$, $P\ge1$, $P+K\ge3$ before applying the [second ray theorem](#second-ray).

<a name="diagonal-gain"></a>
## Comparing scores at a fixed hit count

**Draft, pending verification.** For any positive width and score, let $s=k+\delta$ be the free order and $b_{k,i}$ the coefficient of $z^i$ in the score row. For every length, all four directions and every $i\ge0$,

$$
(s+1)b_{k-1,i}b_{k+1,i}\le s b_{k,i}^2 .
$$

To see the gain, write $R_{s,q}(t)=B_{p,s,q}(t+2)/B_{p,s+1,q+1}(t)$ and let $L$ be the [window level](Patterns/AxisFlowTransportWindowLevel.lean). Put $A=L_{s,q}(t+1)$ and $B=L_{s+1,q+1}(\max(t-1,0))$. When $q\le s$ and $s\ge1$, increasing the free order [reduces the endpoint share](Patterns/AxisFlowPivotShare.lean). This gives $A\le2s$ and $(s+1)A\le sB$. Hence

$$
\frac{(s+1)A}{A+t+2}\le\frac{sB}{B+t},\qquad
(s+1)R_{s-1,q}(t)\le sR_{s,q}(t).
$$

The [second inequality](Patterns/AxisFlowPivotRate.lean) follows by clearing denominators in the first. It remains valid when the right side uses more bounded parts and a shorter residual length. The [four products](Patterns/AxisFlowPivotDiagonal.lean) from the first edge obey the same bound. Different hit counts require a separate comparison.

### From the diagonal to the full row

Multiply the lower row and the preceding hit coefficient by $\lambda=(s+1)/s$. The scaled diagonal has the required sign. If the [off-diagonal comparisons](Patterns/AxisFlowPivotCut.lean) hold with costs $A,B\ge0$, the same variance estimate now gives

$$
G\ge \frac{k+1}{s+1}-Az-\frac{B}{4}.
$$

For $k\ge2$ the intercept exceeds $2/3$. With $B=0$ and $A\le4/(3P^2)$ this implies [strict comparison at cutoff one](Patterns/AxisFlowPivotLine.lean). These conclusions are conditional on the scaled comparisons for unequal hit counts.

### Fewer widths at minimum score one

The [original three tests](Patterns/AxisFlowPivotCertificates.lean) imply the scaled pair inequalities. At the two support boundaries the middle count vanishes. In the interior, scaling preserves the ratio of lower counts and increases the previous count. For $K=1$, the comparison is strict at every finite supported center with $p\ge24$ and $(p-1)^2\ge384P^2$. If $k\ge16$, it suffices that $p\ge15$ and $(p-1)^2\ge150P^2$.

For $P=2$, [the first reduction](Patterns/AxisFlowPivotSecond.lean) has $2\le p\le40$ and $k\ge4$, with $k\le15$ when $p\ge26$. These tests still range over all supported lengths.

<a name="width-two-newton"></a>
## A Newton inequality at actual width two

**Draft, pending verification.** A [fixed-degree comparison](Patterns/AxisFlowFibreMinor.lean) applies whenever the two-slot length kernels are log-concave for the whole range of pair weights. This holds at $p=2,3$ for every $z\ge0$. The proof takes out the optional first edge, compares the unmarked rows one and two slots apart, and then restores that edge.

At $p=2$, write $B_{r,s}$ for the weighted row of $r$ slots at binomial degree $s$, with length $n$ measured after the boundary offset. Let $e=0,1$ indicate the first edge. The [root calculation](Patterns/FourRecurrence.lean) and its [Newton bound](Patterns/AxisFlowFibreNewton.lean) use only nonnegativity of the weight. Put $t=n-2r+\lfloor3(r+e)/2\rfloor-s$. If $1\le r\le s+1$, $2r\le n$, $s,t\ge1$ and $B_{r,s}>0$, the [two comparisons](Patterns/AxisFlowFibreRectangle.lean) give

$$
(s+1)(t+1)B_{r-1,s-1}B_{r+1,s+1}\le stB_{r-1,s}B_{r+1,s}.
$$

The remaining comparison concerns three rows at **the same degree**.

For that comparison let $F_j=\binom{n-2i-j}{s}$, interpreted as zero outside support. For $r\le s+1$, the [Cassini recurrence](Patterns/AxisFlowFibreDefect.lean) bounds the excess $B_{r-1,s}B_{r+1,s}-B_{r,s}^2$ by the following [endpoint terms](Patterns/AxisFlowFibreEnds.lean).

* At $r=2i+1$ the bound is $z^{2i+1}F_0F_2$.
* At $r=2i+2$ the bound is zero for $e=0$, and $z^{2i+1}F_2(F_0+F_1)$ for $e=1$ and $z\ge1$.

For a lower bound on the middle row, retain [one ordinary tile](Patterns/AxisFlowFibreTerms.lean) in the odd case, and [zero or two](Patterns/AxisFlowFibreTwoTerms.lean) in the even case. At $r=4$, $e=1$, [three shortest ordinary tiles](Patterns/AxisFlowFibreFourth.lean) give a further $F_1$.

Write $h=n-(2i+1)-s$ and $D=s+h$. The two [binomial ratios](Patterns/AxisFlowFibreAdjacent.lean) are $(h+1)F_0=(D+1)F_1$ and $DF_2=hF_1$. For odd rows with $i\ge2$, [clear the denominators](Patterns/AxisFlowFibreOddTest.lean) to get $6F_0F_2\le(i+1)(F_1+F_2)^2$. For marked even rows use $2F_1\le(2i+5)F_2$ and [complete the square](Patterns/AxisFlowFibreEvenSquare.lean). With $z\ge1$, $4\le k\le r\le s+1$, $s\le r+1$ and $n\ge r+s+1$, both cases give the [same relative bound](Patterns/AxisFlowFibreError.lean)

$$
3(k+1)(B_{r-1,s}B_{r+1,s}-B_{r,s}^2)\le zB_{r,s}^2.
$$

Return to the actual score and write $G$ for the normalized gap. When $k\ge4$ and $z\ge1$, a positive upper neighbor guarantees $n\ge r+s+1$. With $s\le k+1$, the Newton factor and the relative error imply

$$
G\ge\frac{k+1}{s+1}-\frac{s}{s+1}\frac z3>\frac{2-z}{3}.
$$

A zero upper neighbor gives $G=k+1$. The [four orientations](Patterns/AxisFlowFibreWords.lean) therefore satisfy this comparison. Together with the unit interval and the first three scores, this [excludes actual width two](Patterns/AxisFlowFibreSecond.lean) for every $z\ge0$ at $(P,K)=(2,1)$. This step leaves $3\le p\le40$ with $k\ge4$, restricted to $k\le15$ for $p\ge26$.

<a name="row-newton"></a>
## A factorial inequality for prefix sums

**Draft, pending verification.** Take a nonnegative row $F$ vanishing at zero, with nonnegative Toeplitz minors of order two. Let $Y_n=\sum_{i<n}F_i$, $Z_n=\sum_{i<n}Y_i$ and $F_{-1}=0$. For $i<j$ consider the [two-index condition](Patterns/AxisFlowRowDelta.lean)

$$
2s(F_iY_j-F_jY_i)\ge (j-i-1)F_iF_{j-1}+(j-i+1)F_{i-1}F_j.
$$

This condition is [closed under convolution](Patterns/AxisFlowRowProduct.lean). If two rows satisfy it with parameters $s,t$, their convolution satisfies it with $s+t$. The proof shifts one factor of each first moment, then uses the product rule and the [Cauchy–Binet formula](Patterns/AxisFlowRowConvolution.lean). For $j=n$, replace $F_i F_{n-1}$ by the smaller $F_{i-1}F_n$. [Summing over $i<n$](Patterns/AxisFlowRowSums.lean) yields

$$
(s+1)F_n Z_n\le sY_n^2.
$$

At $p=3$ the [free and ordinary factors](Patterns/AxisFlowRowFree.lean) satisfy the condition with parameter one. For the [two-slot factor](Patterns/AxisFlowRowPairTest.lean) the parameter is two, for every $z\ge0$. Its values at lengths $4,5,6$ are $1,4+z,10+2z$, and from length $7$ they are $9(n-5)+z(n-4)$. This leaves only finitely many short cases before the affine formula applies.

[Factorization along the path](Patterns/AxisFlowRowBatch.lean) covers every unmarked row. Restoring the boundary adds four products with slot differences from zero to two. The [resulting comparison](Patterns/AxisFlowRowDiagonal.lean), for $2\le r\le s+1$, $n\ge r-1+s$ and $B_{r,s}>0$, is

$$
(s+1)B_{r-1,s-1}B_{r+1,s+1}\le sB_{r-1,s}B_{r+1,s}.
$$

For the [width-three error](Patterns/AxisFlowRowThreeError.lean) write $r=2i+1$ or $r=2i+2$ and put $x,y,u$ equal to the three binomial tests with delays $3i+1,3i+2,3i+3$. Log-concavity in the upper argument bounds the odd loss by $z^{2i+1}xy$. The marked even loss for $z\ge1$ is at most $z^{2i+1}(xy+xu+yu)$. Even the first even case has an [exact square decomposition](Patterns/AxisFlowRowThreeSquare.lean)

$$
(2x+2y+3u)^2-15(xy+xu+yu)=\tfrac{15}4(x-y)^2+\tfrac14(x+y-6u)^2.
$$

For $k\ge4$ this proves the same relative bound as at width two. [All four word orientations](Patterns/AxisFlowRowThreeWords.lean) then give $G>(2-z)/3$ at $p=3$ and $z\ge1$. Including smaller scores and weights, the [remaining comparison](Patterns/AxisFlowRowThreeSecond.lean) for $(P,K)=(2,1)$ has $4\le p\le40$, $k\ge4$ and $k\le15$ when $p\ge26$.

<a name="row-blocks"></a>
## Grouping factors before the length test

**Draft, pending verification.** The fixed-degree comparison needs [log-concavity of entire unmarked rows](Patterns/AxisFlowFibreBase.lean). It suffices to verify this after grouping factors. For a group or row of $i$ slots, use the [prefix sum condition](#row-newton) with parameter $0$ for $i=0$, $2$ for $i=1$ and $2i-1$ for $i\ge2$. Each extra free factor adds one. In a row one score below a center with $2\le k$, $1\le s\le k+1$, $2\le r\le\min(k+1,s+1)$, the [total parameter](Patterns/AxisFlowRowParameters.lean) can be raised to $2k$. For $p\ge1$, $n\ge r-1+s$ and $B_{r,s}>0$, this gives the [conditional product bound](Patterns/AxisFlowRowScaled.lean)

$$
(2k+1)B_{r-1,s-1}B_{r+1,s+1}\le 2k B_{r-1,s} B_{r+1,s}.
$$

At $p=4$, the [integer test](Patterns/AxisFlowRowGridCheck.lean) checks the kernel inequality and the mixed terms of the prefix sum inequality at every pair of lengths. For a block of $h$ slots, take $c=4h+1$. Inspect the triangle $i\le j<c$, use forward differences in $j$ for $i<c\le j$, and use the variables $i-c,j-i$ for $c\le i\le j$. The [degree bound](Patterns/AxisFlowRowGridDegree.lean) of $4h+1$ in each variable makes the last two checks finite. The [two- and three-slot lists](Patterns/AxisFlowRowGridSmall.lean) have endpoints $0,4$ and $0,13$. The [four-slot list](Patterns/AxisFlowRowGridFour.lean) uses two parameters in $\{0,13\}$ and identifies swapped pairs. The three prefix sum parameters are $3,5,7$.

The resulting [bilinear inequalities](Patterns/AxisFlowRowGridPolar.lean) pass to nonnegative sums of the corner rows. By [linear interpolation in each variable](Patterns/AxisFlowRowGridInterpolate.lean), a pair with weight in $[0,4]$, a single tile times a pair with weight in $[0,13]$, and two pairs with weights in $[0,13]$ satisfy both [block conditions](Patterns/AxisFlowRowGridBlocks.lean).

For $0\le z\le16/5$ all spectral weights after scaling are at most $64/5<13$. Group the factors in pairs. One leftover factor on an odd path goes with its single tile. On a positive even path, the leading coefficient is $1$ because the perfect matching is unique. Hence one can put a [factor of weight at most one](Patterns/AxisFlowRowSmallFactor.lean) first, so its scaled weight is at most $16/5<4$. These choices prove the [unmarked path conditions at every length](Patterns/AxisFlowRowFourAssembly.lean) for $p=4$.

A second estimate needs only smooth unmarked paths. Write $B=B_{r,s}$ and $H=B_{r-1,s}B_{r+1,s}$. For $p\ge4$, $z\ge1$, $4\le k\le r\le s+1$ and either boundary, the [fixed-degree estimate](Patterns/AxisFlowRowWideError.lean) is

$$
6(k+1)(H-B^2)\le zB^2.
$$

For the endpoint row let $f_j$ be the shifted binomial coefficient at offset $pi+j$ and put $T=\sum_{j=1}^{p-1}f_j$. Pairing reflected offsets gives [the square bound](Patterns/AxisFlowRowWideSquare.lean) $T^2\ge(p-1)^2 f_0f_p$. When $r=2i+2$ and the boundary is one, [keeping the first ordinary tile](Patterns/AxisFlowRowWideExtra.lean) improves the lower bound to $B\ge z^i(i+1)(T+pf_p)$. The mixed term pays for the rest of the even error.

In fact a [product comparison](Patterns/AxisFlowRowWideGain.lean) with any nonnegative parameter $t\le2k+1$ suffices. Indeed, $6(k+1)-4(t+1)+(t+2)z\ge1$ for $z\ge1$. Thus at $p=4$ the preceding estimates imply $G>(2-z)/3$ up to $z=16/5$ for $k\ge4$ and $z\ge1$. Above that weight the [separated bound](Patterns/AxisFlowSepFirst.lean) $G\ge-z/8$ is sufficient. The unit interval and scores up to three are already strict. At $(P,K)=(2,1)$ the [remaining comparisons](Patterns/AxisFlowRowFourSecond.lean) therefore have $5\le p\le40$ and $k\ge4$, with $k\le15$ when $p\ge26$.

<a name="adjacent-lengths"></a>
## Adjacent lengths from width five onwards

**Draft, pending verification.** Let $F$ count a block of $h$ slots by word length and let $U_i=\sum_{j<i} F_j$. For $i\ge2$, check

$$
2s(F_iU_{i+1}-F_{i+1}U_i)\ge F_{i+1}(F_{i-1}+F_i)
$$

alongside log-concavity. Polarize both inequalities in the rows obtained at the endpoints of the spectral intervals. The [shifted charts](Patterns/AxisFlowLagCover.lean) cover every integer $p\ge5$. On a strip with $p=3+x+y$, check the quadrant $x\ge2$ and two lines starting at $(0,2)$ and $(1,1)$. On the final strip shift only the width. The [mixed polynomial](Patterns/AxisFlowLagCheck.lean) for the displayed test has degree at most $4h-1$ in each variable. Nonnegative forward differences certify the entire strip.

| Slots | Spectral interval | Parameter |
|---|---|---|
| [Two](Patterns/AxisFlowLagSmall.lean) | $[0,2]$ | $4$ |
| [Three](Patterns/AxisFlowLagThree.lean) | $[0,4]$ | $6$ |
| [Four](Patterns/AxisFlowLagFour.lean) | $[0,8]^2$ | $8$ |
| [Two](Patterns/AxisFlowLagTwoHigh.lean) | $[0,4]$ | $8$ |
| [Three](Patterns/AxisFlowLagThreeHigh.lean) | $[0,8]$ | $12$ |
| [Four](Patterns/AxisFlowLagFourHigh.lean) | $[0,16]^2$ | $16$ |

For a nondecreasing kernel with $F_1=0$, [chain the adjacent inequalities](Patterns/AxisFlowRowAdjacent.lean) starting at a positive entry. The lag ratio $F_{i-1}/F_i$ is nondecreasing and at most one. Thus the sum of the adjacent bounds implies the two-length condition for all $i\le j$. Initial zeros are checked separately. A [single ordinary tile](Patterns/AxisFlowRowSingle.lean) needs parameter $2$ at any width. For an odd path with $2m+1$ slots the highest coefficient is $m+1\le2^m$. When $m>0$ a [spectral factor of weight at most two](Patterns/AxisFlowRowOddFactors.lean) is available to join the single tile. This explains why the triple uses only half the upper endpoint of each four-slot weight.

For $b\in\{2,4\}$ and $0\le z\le b$, pair the spectral factors except for a possible leftover. A leftover on an even path has scaled weight at most $b$, and one on an odd path has scaled weight at most $2b$. The other weights are at most $4b$. The [two tables](Patterns/AxisFlowRowRateActual.lean) therefore give, at every $p\ge5$, the kernel and prefix sum conditions for all [unmarked paths](Patterns/AxisFlowRowRatePath.lean) of positive length $i$ with parameter $bi$. The empty path uses the convolution identity.

To pass from a path to the diagonal product, add $s-i$ free factors. For $1\le b$, $i\le k$ and $s\le k+1$ the total cost satisfies $s-i+bi\le bk+1$. A [common estimate](Patterns/AxisFlowRowScaled.lean) for any admissible cost $t$ gives $(t+1)A\le tH$, where $A$ is the diagonal product and $H$ uses the same two outer rows at the central degree. The [linear choice](Patterns/AxisFlowRowLinear.lean) gives $t=bk+1$.

In the fixed-degree estimate the factor $8$ in the bound for the interior sum can be replaced by $2p$ since $2p\le(p-1)^2$ for $p\ge4$. This also bounds the cross term in the even square. As $4(2i+3)\le5(i+1)^2$ for $i\ge1$, the resulting [error estimate](Patterns/AxisFlowRowWideError.lean) is $d(k+1)(H-B^2)\le zB^2$ for $0\le d\le8p/5$, under the same smoothness, degree and boundary assumptions as above. At $p\ge5$ take $d=8$. Then $24(k+1)-16(t+1)+(5t+8)z>0$ for $0\le t\le4k+1$ and $z\ge2$, giving the [strict comparison](Patterns/AxisFlowRowWideLinear.lean) with $(2-z)/3$.

[Combining the bounds](Patterns/AxisFlowRowSecondInitial.lean) gives $[0,4]\subseteq V_{2,1}$. The sharp value is $(2-z)/3$ throughout this interval and no finite positive center attains it. For $1\le z\le2$ use $t=2k+1$ and $d=6$. For $2\le z\le4$ use $t=4k+1$ and $d=8$. The earlier small-width, low-score and unit-interval estimates cover all other cases in the stated range. The question above weight four remains separate.

<a name="wide-moments"></a>
## Keeping both slot counts in the moment estimate

**Draft, pending verification.** Write $B_{s,q}(t)$ for the coefficient of degree $t$ in $(1-x)^{-s-1}(1+x+\cdots+x^{p-1})^q$ and $L=B_{s,q+2}(t+p-2)/B_{s,q}(t)$. For $p\ge18$, $s\ge4$, $1\le q<s$ and $t\ge0$ the [bound for the preceding coefficient](Patterns/AxisFlowPivotMomentRate.lean) is

$$
(t+1)^2 L\ge48(p-2)^2s(q+1).
$$

Keep the [first four contributions](Patterns/AxisFlowPivotMomentWeights.lean) to the shifted convolution. After division by $(p-2)^2$ their weights are at least $1/2,51/16,191/16,267/8$. Three moment inequalities then give a polynomial in $X=s+q$ and $t$. For $X\ge6$ use $4s(q+1)\le(X+1)^2$. For $X=5$ use $s(q+1)=8$. In both cases [subtracting explicit squares](Patterns/AxisFlowPivotMomentScalar.lean) leaves nonnegative coefficients.

For the [forward comparison](Patterns/AxisFlowPivotExactForward.lean), compare the lower and upper entries directly. This saves two positions and bounds the delay by $(p-2)(i-j)-1$ for hit counts $i>j$. Raising the free order covers the factor $(s+1)/s$ in the lower entry. Keep the same factor on the [preceding coefficient](Patterns/AxisFlowPivotExact.lean). The displayed bound now pays for the forward comparison with slope $1/3$ whenever the middle entry is positive.

In the [reverse direction](Patterns/AxisFlowPivotExactReverse.lean), keep $2(m+1)\ge k+1+q$ for $m=r-i$ and $q=r-2i$. As $p\ge18$ implies $L\ge5p^2/6\ge270$, the same slope works. The [combined inequality](Patterns/AxisFlowPivotWider.lean) is $G\ge(k+1)/(s+1)-z/3$ for $k\ge4$ and $z\ge0$. Including the low scores gives $G>(2-z)/3$ at every positive finite center with $p\ge18$.

Consequently the [whole-ray question](Patterns/AxisFlowPivotRemaining.lean) for $(P,K)=(2,1)$ is equivalent to testing $G\ge(2-z)/3$ just for $z>4$, $5\le p\le17$ and $k\ge4$. The [geometric estimate](#window-slope) below narrows these thirteen widths to two.

One part of this reduction also holds at smaller widths. In the reverse comparison, set $d=i-j$, $u=w-2j$ and $a=\max(0,u-1-q-2\lfloor(3d+1)/4\rfloor)$. When $a>0$ the [binomial denominator](Patterns/AxisFlowPivotDelay.lean) has at least $a$ spare positions. Use one factor $1+a/(k+1)$ there and bound the other by a square. This [reverse comparison](Patterns/AxisFlowPivotDelayBudget.lean) at slope $1/3$ only needs $L\ge30$, hence works whenever $p\ge6$ and $2i\le r$. The forward and zero-entry comparisons are separate.

When $2i=r+1$, there is no positive middle term. Iterating the prefix inequality five times reduces this boundary to [$18x(px+1)\le p((1+x)^5-1)$](Patterns/AxisFlowPivotFifth.lean) for $x\ge0$. It holds for $p\ge5$. Together the two arguments [cover all reverse comparisons](Patterns/AxisFlowPivotFifthEdge.lean) for $p\ge6$.

Only the two lengths immediately before the middle term becomes positive can yield a forward boundary term. For $p\ge6$ the [binomial factors](Patterns/AxisFlowPivotIncrement.lean) grow at least as fast as $(p-2)^2$. Expanding at $p=6$ therefore gives [both boundary comparisons](Patterns/AxisFlowPivotEarly.lean) throughout this range at slope $1/3$. This leaves the forward comparison with positive middle term for the next step.

<a name="window-slope"></a>
## A uniform bound for the geometric sum

**Draft, pending verification.** For $p\ge7$, $m=p-2$ and $x\ge0$ the [uniform inequality](Patterns/AxisFlowPivotGeometric.lean) is

$$
 p(p-1)(p-2)(1-x)x^m\le (2-4/p)\sum_{i=0}^m(i+1)x^i.
$$

Divide the sum by $x^m$ for $x>0$ and take its [tangent](Patterns/AxisFlowPivotTangent.lean) at $a=m/(m+2)$. The [slope](Patterns/AxisFlowPivotSlope.lean) follows by telescoping. The [value at contact](Patterns/AxisFlowPivotContact.lean) follows by keeping six terms of $(1+2/m)^m$. The homogeneous proof also covers $x=0$. We next convert this estimate to a bound on the coefficient ratios.

At free capacity $s\ge4$ put $R(q,t)=B_{s,q}(t+2)/B_{s+1,q+1}(t)$. If $p\ge5$ and $q+2d\le s$, the [normalized ratio](Patterns/AxisFlowPivotIterate.lean) $(t+1)(t+2)R(q,t)$ does not decrease when $(q,t)$ is replaced by $(q+2d,t+(p-2)d)$. For $p\ge7$ each of the two [level factors](Patterns/AxisFlowPivotGain.lean) gains at least $4/p$ times its window share. Together these pay for the [change in price](Patterns/AxisFlowPivotPrice.lean). The [forward estimate](Patterns/AxisFlowPivotDistortion.lean) now uses the full two length factors.

A second geometric estimate controls the final term of a bounded window. For $p\ge7$ and $y\ge0$ the [sum of the first powers](Patterns/AxisFlowPivotMean.lean) satisfies $\sum_{i=0}^{p-1}(1+y)^i\ge8py$. The case $p=7$ follows by subtracting $35(y+5/3)(y-1/3)^2$. Apply this with $y=s/t$ to the window read in reverse order. For $q\ge1$ and $s\ge1$ the resulting [coefficient comparison](Patterns/AxisFlowPivotEndpoint.lean) gives

$$
 (s+q-qt/(8s))B_{s,q}(t)\le(t+1)B_{s-1,q}(t+1).
$$

This also holds at $t=0$ by the vanishing of the last term.

Apply the reversed-window estimate three times. At $p\ge7$, $s\ge4$ and $1\le q<s$ it gives the [coefficient bound](Patterns/AxisFlowPivotSevenLength.lean)

$$
3s(q+1)(p-2)^2(2t+p+1)^2\le L(t+1)(t+2)(t+p-1)(t+p).
$$

Here $L$ is the ratio defined in the [moment estimate](#wide-moments). The [four binomial weights](Patterns/AxisFlowPivotSevenWeights.lean) divided by $(p-2)^2$ are bounded below by $1/2,7/5,7/5,21/25$. The final [polynomial comparison](Patterns/AxisFlowPivotSevenSquare.lean) subtracts five nonnegative multiples of squares after shifting $s+q$ by five.

Combining the estimates proves a [strict comparison](Patterns/AxisFlowPivotTwoWidths.lean) for every positive finite center with $p\ge7$ and $z\ge0$. In fact, for $k\ge4$ the [gap bound](Patterns/AxisFlowPivotSevenPay.lean) is $G\ge(k+1)/(s+1)-z/3$ with $s\le k+1$. Smaller scores follow from the low-score argument. For $(P,K)=(2,1)$ validity on the full half-line is therefore equivalent to

$$
G\ge(2-z)/3\qquad(z>4,\ p\in\{5,6\},\ k\ge4)
$$

at every positive center. The next [placement estimate](#six-slots) eliminates the second of these widths.

<a name="six-slots"></a>
## Keeping the binomial factors at width six

**Draft, pending verification.** For $p=6$, $s\ge4$ and $1\le q<s$ the bound for the preceding coefficient retains five binomial terms. The [six-term inequality](Patterns/AxisFlowPivotSixMean.lean) $\sum_{i=0}^5(1+x)^i\ge40x$ holds for all $x\ge0$. It gives a loss of $3qt/(20s)$ in a single moment estimate. Apply the estimate four times with the free capacity reduced by one at each step.

The [last convolution coefficient](Patterns/AxisFlowPivotSixWeights.lean) at length zero has an exact value even when $s=4$. Thus all five weights $15,20,15,6,1$ can be used in the [quartic lower bound](Patterns/AxisFlowPivotSixFloor.lean) for $(t+1)(t+2)(t+3)(t+4)L$.

The [polynomial proof](Patterns/AxisFlowPivotSixScalar.lean) splits at $9t=4(s+q-5)$. In either region the nonnegative difference is a new variable. All coefficients are then nonnegative. This gives the [length comparison](Patterns/AxisFlowPivotSixRate.lean) with multiplier $(19q+7t+12)/(20q)$ on the right. To reach slope $1/3$, the same factor must still be accounted for in the comparison of paired terms.

Write $d=i-j$ with $j<i$. The [placement comparison](Patterns/AxisFlowPivotPlacement.lean) keeps the factor $q/(q+d)$ in the upper bound for the ratio. The inequality $(1-x)^2(19+56x)\le20$ for $x\le1$ then [cancels the multiplier](Patterns/AxisFlowPivotSixRatio.lean). Together with the earlier cases this proves [strictness](Patterns/AxisFlowPivotSixLift.lean) for all positive finite centers with $p\ge6$ and $z\ge0$.

For $(P,K)=(2,1)$ the [remaining comparison](Patterns/AxisFlowPivotFiveOnly.lean) for validity on the whole half-line is now exactly

$$
G\ge(2-z)/3\qquad(z>4,\ p=5,\ k\ge4).
$$

It is required at every positive center with these parameters. Neither the score nor the word length has an upper bound.

<a name="five-slots"></a>
## Reverse comparison at width five

**Draft, pending verification.** A single bounded part of width five can be exchanged for two units of delay. The convolution of its indicator with $n+1$ is $6$ at $n=2$ and $5(n-1)$ for $n\ge3$. [The resulting order](Patterns/AxisFlowPivotSingle.lean) persists after adding the other parts. In particular, for $s\ge2$ the [rate](Patterns/AxisFlowPivotSingleRate.lean) at $(q+b,t+2b)$ is at most the rate at $(q,t)$ for every $b\ge0$.

For $p=5$, $k\ge4$, take a pair of admissible rows with hit counts $i>j$, $2i\le r$. Write $q=r-2i$ and $d=i-j$. The [reverse product](Patterns/AxisFlowPivotSingleShift.lean) divided by the central product is at most $(q+1+2d)/(q+1)$ whenever the reverse term is active. The resulting [allowance](Patterns/AxisFlowPivotSingleBudget.lean) has slope $(k+2)/(3(k+2-j))$. This is one direction of the comparison for a pair of coefficients.

For a nonnegative hit sequence $f$ that is ultra log-concave of order $r\le k+1$ and vanishes above $r$, write $f_{-1}=0$. The [finite slot comparison](Patterns/AxisFlowPivotSlotPrice.lean) for $i>j$ with $j\le r$ is

$$
\frac{k+2}{3(k+2-j)}\frac{(i-j)^2}i f_{i-1}f_j
\le \frac{i-j}3(f_{i-1}f_j-f_{j-1}f_i).
$$

Only indices $j\le r$ contribute. For $p=5$ both [endpoint cases](Patterns/AxisFlowPivotShortEdge.lean) use the constant slope $1/3$. The early forward case starts at residual length one and uses the [exact initial rate](Patterns/AxisFlowPivotShortGate.lean) before iterating the displacement. The interior forward comparison is still open.

There is also an [exact bound for each hit total](Patterns/AxisFlowPivotBalanceFixed.lean). Suppose $f$ is ultra log-concave of order $r$ and $f_N=0$. On the grid $0\le i,j\le N$ put $h=i+j$ and $d=i-j$. For every fixed $h$,

$$
(2r-1)\sum_{i+j=h}d^2 f_i f_j\le h(2r-h)\sum_{i+j=h} f_i f_j .
$$

The proof [shifts one index](Patterns/AxisFlowPivotSkew.lean) in a sum of signed minors. It includes groups of total weight zero. For nonnegative $f$ supported through $r<N$, summing the simpler correction $b_h(d^2-h)f_if_j$ gives a nonpositive result for any $b_h\ge0$, also after weighting by $z^h$ for $z\ge0$. The [resulting test](Patterns/AxisFlowPivotBalanceTest.lean) is sufficient for $G>(2-z)/3$ when $k\ge4$. It still requires the coefficient inequalities for a suitable choice of $b_h$.

A [length-dependent diagonal estimate](Patterns/AxisFlowPivotPaceDiagonal.lean) applies to the rescaled rows at $p=5$. With $1\le r\le s+1$, $s\ge1$ and residual length $t\ge0$, the product of the two neighboring coefficients is bounded by the squared central coefficient times

$$
\left(\frac{3s+6}{3s+5}\right)^2 \frac{t}{t+4}.
$$

If the mean of two residual lengths is at most $L$, $k\le s$ and both directional products are bounded by $Y>0$ times the positive central product, their sum divided by the central product, less two, is [at most](Patterns/AxisFlowPivotPacePaid.lean)

$$
\left(1+\frac{49}{4(L+72)}\right)\frac{(Y-1)^2}{Y}
-\max\left(0,\frac7{L+16}-\frac2{k+1}\right).
$$

Put $b_h=(k+1)\max(0,7/(L+16)-2/(k+1))/h$ for $h>0$ and $b_0=0$, with one common $L$ for each hit total. For $p=5$, $k\ge4$ and positive central products, [the reverse estimate](Patterns/AxisFlowPivotTurnApply.lean) still holds after including this signed term whenever the forward product does not exceed the larger of the reverse and central products. For [equal hit counts](Patterns/AxisFlowPivotSamePay.lean) the two mixed products are averaged before subtracting the correction, including when the slot counts differ by one.

### A sufficient inequality with no weight variable

Let $d=i-j$, $q$ be the number of unused slots, and $t$ the residual length at the larger hit index. For $k\ge4$, $k\le s\le k+1$, $q\ge1$, $k-1\le q+2i\le k+1$, $i>j$, $t\ge0$, take $t+3d/2\le L\le t+3d/2+1$. With $R$ the [previous-hit box ratio](Patterns/AxisFlowTransportPrevious.lean) at $(5,s,q,t)$, put

$$
Y=\frac q{q+d}\frac{3s+6}{3s+5}
\frac{(t+3d)(t+3d+1)}{(t+1)(t+2)},\qquad
A=\frac{(s+1)(k+2)(q+i+1)R}{3s(k+2-j)(k+1)(q+1)(q+2)}.
$$

Put $Y'=Y\cdot5s/(5s+7(d-1))$ if $2(t+3(d-1))\le s$, and $Y'=Y$ otherwise. The [forward test](Patterns/AxisFlowPivotForwardTest.lean) asks for the following inequality when $Y'\ge1$,

$$
\left(1+\frac{49}{4(L+72)}\right)\frac{(Y'-1)^2}{Y'}\le
d^2\left(A+\frac{\max(0,7/(L+16)-2/(k+1))}{i+j}\right).
$$

This test [implies](Patterns/AxisFlowPivotMeanRay.lean) $E(2,1)=[0,\infty)$. The initial bound $Y$ for the forward product uses the [last length step](Patterns/AxisFlowPivotPaceAhead.lean). The [mean length](Patterns/AxisFlowPivotMeanPosition.lean) is shared by all four boundary choices.

For $s\ge4$ and $1\le q<s$, three moment inequalities replace $R$ by a [cubic lower bound](Patterns/AxisFlowPivotFivePoly.lean). With $X=s+q$, $a=X-t/5$, $b=X-1-(t+1)/5$ and $c=X-2-3(t+2)/10$,

$$
R\ge 10+\frac{10a}{t+1}+\frac{5ab}{(t+1)(t+2)}+\frac{abc}{(t+1)(t+2)(t+3)}.
$$

The [five-power estimate](Patterns/AxisFlowPivotFiveMean.lean) bounds the loss from a part reaching the upper limit. The cubic holds for every residual length.

When $5q\le2t+1$, the [forward factor](Patterns/AxisFlowPivotFiveLong.lean) satisfies $Y\le(q+1+2d)/(q+1)$. As $(Y-1)^2/Y$ increases for $Y\ge1$, the reverse estimate gives [the required inequality](Patterns/AxisFlowPivotFiveLongPay.lean) on this range. The same comparison applies to $Y'\le Y$ whenever $Y'\ge1$.

There is a stronger estimate for a short residual length. Put $C_s(q,t)=(t+1)(t+2)\operatorname{scoreRate}(5,s,q,t)$. For $s\ge4$, $q+2\le s$ and $2(t+3)\le s$, the [quantitative step](Patterns/AxisFlowPivotFiveStep.lean) gives

$$
C_s(q+2,t+3)\ge\left(1+\frac7{5s}\right)C_s(q,t).
$$

Each of the [two adjacent levels](Patterns/AxisFlowPivotFiveBoost.lean) gains at least $3/2$. This compensates for the possible [loss in the last factor](Patterns/AxisFlowPivotFiveProduct.lean) when the upper limit on each part is imposed.

The [iterated step](Patterns/AxisFlowPivotFiveRepeat.lean) gains a factor of at least $1+7l/(5s)$ over any initial $l\le d$ steps with $2(t+3l)\le s$. Using $l=d-1$ when available gives the [bound $Y'$](Patterns/AxisFlowPivotScaledAhead.lean). Thus it suffices to prove the [shorter test](Patterns/AxisFlowPivotScaledTest.lean) for $2t+1<5q$. Its implication for the full ray at $(2,1)$ is proved. The [polynomial argument](#second-ray) below proves the test.

### Checking a polynomial sign

The [integer comparison](Patterns/AxisFlowPackSign.lean) now allows signed coefficients. To evaluate a polynomial in four variables, [encode each exponent tuple](Patterns/AxisFlowPackIndex.lean) in mixed radix. For a strict bound $2^k$ on the total absolute coefficient mass, use base $2^{k+1}$ and add $2^k$ to each coefficient. Its high bit is one exactly when the original coefficient is nonnegative. [The soundness theorem](Patterns/AxisFlowPackTerm.lean) proves that a successful mask check gives nonnegativity on the nonnegative orthant. The kernel checks the mass bound and the mask.

Write $x=q-1$, $y=j$, $u=d-1$ and $e=s+1-q-2i$. The [polynomial test](Patterns/AxisFlowPackFiveForm.lean) has two versions, according to the use of the growth estimate. For $0\le e\le3$ and $2t\le5x+3$, [the coverage theorem](Patterns/AxisFlowPackFiveCover.lean) proves that the original polynomial is nonnegative, or that $2t+4u\le x+2y$ and the improved polynomial is nonnegative. The proof treats $2t\le5x$ by [eleven cones](Patterns/AxisFlowPackFiveJoinRight.lean) and the three possible remaining differences by [parity](Patterns/AxisFlowPackFiveEdges.lean). No search bound is imposed on the four variables.

<a name="second-ray"></a>

## The full ray for $(P,K)=(2,1)$

For every $z\ge0$, [the second ray theorem](Patterns/AxisFlowPivotSecondRay.lean) gives

$$
E(2,1)=[0,\infty),\qquad \Gamma_{2,1}(z)=\frac{2-z}{3}.
$$

No finite word with positive central weight attains this infimum. The statement includes all four orientations, every actual width $p\ge2$ and every score $k\ge1$.

The final step is [the short comparison](Patterns/AxisFlowPackFiveShort.lean). All denominators in the [polynomial reduction](Patterns/AxisFlowPackFiveClear.lean) are positive. The [previous-hit contribution](Patterns/AxisFlowPackFiveCost.lean) uses the cubic bound, and the two endpoints of the interval for $L$ give the [fee and credit estimates](Patterns/AxisFlowPackFiveCredit.lean). The [comparison for one pair](Patterns/AxisFlowPackFivePay.lean) then yields the required inequality with $Y'$.

The remaining universal statement is equivalent to the interval bound for $1\le K<10^{18}$, $P\ge1$, and $P\ge3\ \lor\ K\ge2$. See [the Lean theorem and the reduction](Patterns/AxisFlowPivotSecondRay.lean).

<a name="third-cutoff"></a>

## Two cutoffs with the same first odd score

Take $P=1$ and $K\in\{2,3\}$. Both references are bounded above for $z\ge1$ by

$$
T(z)=\frac45\left(1-\frac{4z^3}{(1+2z)^2}\right).
$$

[Two elementary comparisons](Patterns/AxisFlowTipTarget.lean) give $T(z)\le7/9-z/3$ for $z\ge1$ and $T(z)\le(2-z)/3$ for $z\ge3/2$. The latter lets us use the entire second ray at any width $p\ge2$. The former suffices for $k\ge4$ at [widths two and three](Patterns/AxisFlowTipWords.lean) and for $p\ge6$ by the [six-slot estimate](Patterns/AxisFlowPivotSixLift.lean).

For $p=4,5$, a nonzero boundary forces the degree to equal $k$. The [Newton comparison](Patterns/AxisFlowTipBudget.lean) can then use one less unit in the diagonal parameter. This gives the [even-row bound](Patterns/AxisFlowTipEvens.lean), including equality in the scalar estimate at $p=5$, $k=4$. For $z>1$ the [strict comparison with the line](Patterns/AxisFlowTipPrice.lean) supplies the remaining strictness. Combining all widths shows that any center meeting or beating the reference inside the necessary cap must have $p=1$, $k\ge4$ and $z>1$. See [the reduction](Patterns/AxisFlowTipOuter.lean).

### Width one at arbitrary nonnegative weight

Write $r$ for the number of slots, $s$ for the binomial degree, $n$ for the length after the boundary shift and $e\in\{0,1\}$ for the boundary indicator. Define

$$
F_0=1,\quad F_1=1+e(1+X),\quad F_{r+2}=F_{r+1}+z(1+X)F_r.
$$

For $z\ge0$, [the imaginary part argument](Patterns/AxisFlowStemSide.lean) shows that [every root is real](Patterns/AxisFlowStemFactor.lean), and positivity on the nonnegative axis makes each root negative. [Splitting off linear factors](Patterns/AxisFlowStemSplit.lean) gives a Newton inequality of order $\lfloor(r+e)/2\rfloor$. For $r\le n$, the [degree series](Patterns/AxisFlowStemSeries.lean) has coefficients $B_{r,s}=[X^s]\,(1+X)^{n-r}F_r$. Set $t=n-r+\lfloor(r+e)/2\rfloor-s$. For $1\le r\le s+1$, $s,t\ge1$ and $B_{r,s}>0$, the [diagonal estimate](Patterns/AxisFlowStemRectangle.lean) is

$$
(s+1)(t+1)B_{r-1,s-1}B_{r+1,s+1}\le stB_{r-1,s}B_{r+1,s}.
$$

A positive upper neighbor [guarantees the needed room](Patterns/AxisFlowStemSupport.lean).

The [horizontal error](Patterns/AxisFlowStemLoss.lean) depends on parity. If $e=0$ and $r$ is even, there is no loss. If $e=1$ and $r=2i+1$, the leading terms give the [comparison with a line of slope $-1/2$](Patterns/AxisFlowStemMarked.lean) when $s=k$. In the other two cases write $X=\binom{n-i}{s}$ and $Y=\binom{n-i-1}{s}$. The absolute loss is at most $z^{2i+1}XY$ for $z\ge1$. For $e=0$, $r=2i+1$ and $i\ge2$, the [two-term bound](Patterns/AxisFlowStemTwoTerms.lean) keeps the coefficient $4$ from the four placements of a single pair in five slots.

For $e=0$ and $r=2i+1$ with $i\ge2$, the [two adjacent binomial identities](Patterns/AxisFlowFibreAdjacent.lean) give

$$
z(s+t)B_{r,s}\ge z^iY\big((i+1)z(s+t)+4t\big).
$$

For $e=1$ and $r=2i+2$, the corresponding bound is $B_{r,s}\ge z^iY(z+i+1)$. The [cleared polynomial](Patterns/AxisFlowStemTest.lean) has [five coefficient checks](Patterns/AxisFlowStemSigns.lean). The odd row at the higher degree uses separate checks for $t=1$ and $t\ge2$. The change of variables on $1\le z\le9/2$ includes both endpoints. The results give the [odd comparison](Patterns/AxisFlowStemOdd.lean) and the [even comparison](Patterns/AxisFlowStemEven.lean).

<a name="third-interval"></a>

### Exact interval at cutoffs two and three

[The width-one estimate](Patterns/AxisFlowStemWords.lean) completes the earlier reduction. For $K\in\{2,3\}$ the [strict bound](Patterns/AxisFlowTipStrict.lean) holds throughout the cap. Every admissible finite center lies strictly above the infimum, including at the right endpoint. The [common endpoint theorem](Patterns/AxisFlowTipQuartic.lean) gives

$$
E(1,2)=E(1,3)=[0,w],\qquad 4.413436023<w<4.413436024,
$$

where $w$ is the unique positive root of $3+16z+30z^2+10z^3-4z^4=0$. The two sets coincide even though the constant terms in the references differ.

The [remaining universal statement](Patterns/AxisFlowTipRemaining.lean) asks for the interval count for positive integers $P,K$ with $K<10^{18}$ and

$$
P\ge3\quad\lor\quad(P=2\ \land\ K\ge2)\quad\lor\quad K\ge4.
$$

<a name="trio-ray"></a>

### The width-three estimate at minimum score one

For $P=3,K=1$, the [exact infimum](Patterns/AxisFlowPathLineInitial.lean) is $2/3-4z/27$ on $[0,5]$, and no finite center attains it there. The [two-width criterion](Patterns/AxisFlowSixSpreadGap.lean) first reduces the full ray $E(3,1)=[0,\infty)$ to the inequality

$$
G\ge 2/3-4z/27\qquad(4\le p\le5,\ k\ge4,\ z>1).
$$

The [path comparison](Patterns/AxisFlowPathLineRemainder.lean) restricts this test to $p=4,\ 4\le k\le14,\ 28/5<z<29$ and $p=5,\ k\ge4,\ z>5$. The [stronger determinant bound](Patterns/AxisFlowSpareLine.lean) below removes the first range. Only the width-five condition remains, at every supported length.

At actual width $p=3$, the [two extra positions](Patterns/AxisFlowTrioFirst.lean) in an even row give multiplicities $1,2,3$ for three consecutive terms. Their [square estimate](Patterns/AxisFlowTrioSquares.lean) leads to

$$
G\ge\frac{k+1}{k+2}-\frac{z}{\max(7,k+2)}
\quad(k\ge4,\ z\ge1).
$$

Together with the unit interval and low scores, this proves [strict comparison](Patterns/AxisFlowTrioWords.lean) at this width for every nonnegative weight. The [first reduction](Patterns/AxisFlowTrioRange.lean) also removes all widths from sixty onward.

The [four-term estimate](Patterns/AxisFlowTrioWeights.lean) and its [square certificate](Patterns/AxisFlowTrioSquare.lean) improve the upper width cutoff. The [bound from width ten](Patterns/AxisFlowTrioTen.lean) is $G\ge(k+1)/(s+1)-4z/27$ for $k\ge4$, where $s\in\{k,k+1\}$. This gives the [six-width criterion](Patterns/AxisFlowTrioNarrow.lean).

For $p\in\{8,9\}$ a [fifth term](Patterns/AxisFlowOctWeights.lean) in the previous-hit count and the exact placement factor suffice for the [interior forward product](Patterns/AxisFlowOctForward.lean). The [three polynomial inequalities](Patterns/AxisFlowOctSigns.lean) split the length at $3(s+q-5)/4$ and $s+q-5$ from the first feasible index.

For $p\ge5$, [one bounded slot](Patterns/AxisFlowDelayOrder.lean) requires a length shift of only $p-3$. Combining it with the pair shift $p-1$ gives [three slots per two hits](Patterns/AxisFlowDelayThird.lean). Keeping the difference of the hit counts in the estimate settles the [interior reverse product](Patterns/AxisFlowDelayPay.lean) for $p\ge7$. The [reverse boundary](Patterns/AxisFlowDelayBoundary.lean) uses seven consecutive steps. Combining both directions gives the [four-width criterion](Patterns/AxisFlowDelayFour.lean).

For $p=7$, the [six retained coefficients](Patterns/AxisFlowSevenRate.lean) have weights $6,5,4,3,2,1$. At separation one the [saved position](Patterns/AxisFlowSevenUnit.lean) reduces the delay from five to four. For larger separations, [growth over successive delays](Patterns/AxisFlowSevenRepeat.lean) strengthens the comparison when $t+5d\le s+q$. The [seven polynomial checks](Patterns/AxisFlowSevenChecks.lean) and their [coverage](Patterns/AxisFlowSevenSigns.lean) prove the [forward inequality](Patterns/AxisFlowSevenPay.lean) in all ranges.

At $p=6$, the two [support boundaries](Patterns/AxisFlowSixEdgeEnds.lean) are settled. On the reverse boundary the [six-step estimate](Patterns/AxisFlowSixEdgeGain.lean) uses the penultimate position for its first five steps. This retains a term needed at $k=4$.

In the interior reverse comparison the [placement inequality](Patterns/AxisFlowReverseBoundPlaces.lean) absorbs both rate factors for $p\ge5$. At $p\ge6$ the resulting [reverse bound](Patterns/AxisFlowReverseBoundPay.lean) leaves a factor of $25/24$ in the budget.

The [forward comparison](Patterns/AxisFlowSixSpreadForward.lean) for $p=6$ retains [five coefficients](Patterns/AxisFlowSixWindowChain.lean) with weights $5,4,3,2,1$. For $t<3q$ the [integer cover](Patterns/AxisFlowPackSixCover.lean) selects one of two bounds. For $t\ge3q$ the [long-range inequality](Patterns/AxisFlowPackSixLong.lean) permits the reverse ratio.

For a pair of hit counts $i,j$, the remaining correction is a multiple of $(i-j)^2-(i+j)$. The [mean position](Patterns/AxisFlowSixSpreadMean.lean) fixes this multiplier for each total $i+j$. Ultra log-concavity makes the weighted sum nonpositive. This proves the [strict bound from width six onward](Patterns/AxisFlowSixSpreadGap.lean) and removes $p=6$ from the [previous criterion](Patterns/AxisFlowSevenThree.lean).

At widths four and five, [pair the roots](Patterns/AxisFlowPathPairsArrange.lean) of the path polynomial starting from the two ends. The parameters $x,y$ of each pair satisfy $x+y\le5$. An unpaired parameter is at most one for an even path and at most two for an odd path.

For $x,y\ge0$ and $x+y\le2u$, the bound $xy\le u(x+y)/2$ puts $(x+y,xy)$ inside the [triangle](Patterns/AxisFlowPathLineTriangle.lean) with vertices $(0,0),(2u,0),(2u,u^2)$. This turns the comparison for a pair into [three finite checks](Patterns/AxisFlowPathGridFour.lean) with their mixed products. The [block estimates](Patterns/AxisFlowPathLineIntervals.lean) then give a [strict bound](Patterns/AxisFlowPathLineMedium.lean) through $28/5$ at width four and through $5$ at width five. The separated minor also covers $k\ge15$ or $z\ge29$ at width four above $28/5$.

At width four one can [retain more of the center row](Patterns/AxisFlowSpareRetain.lean) as the number of doubles decreases. Every double has at least ten replacements by ordinary steps of the same total length. A [reserved capped slot](Patterns/AxisFlowSpareCap.lean) gives four more copies in the [boundary estimate](Patterns/AxisFlowSpareBoundary.lean). Together with the separated comparison this yields

$$
56(z+5)^2G\ge -5z^3\qquad(p=4,\ k\ge4,\ z\ge0).
$$

The resulting lower bound exceeds $2/3-4z/27$ for $z\ge28/5$. This [settles width four](Patterns/AxisFlowSpareLine.lean) at every length.

<a name="pieces"></a>

## Comparing terms at fixed dimer counts

For shorter words we group tilings by their number of dimers. With $p\ge1$, write
$$
 B(s,q,i,t)=\binom{q+i}{i}D_{s,q}(t),\quad
 D_{s,q}(t)=[x^t]\,(1-x)^{-s-1}(1+x+\cdots+x^{p-1})^q .
$$
Here $s+1$ coordinates are unrestricted, $q$ coordinates are bounded by $p-1$, and $t$ is the slack. The [literal count formula](Patterns/AxisFlowTwoPieces.lean) keeps the factor for placing $i$ dimers separate from their weight. The [growth bounds](Patterns/AxisFlowBoxes.lean) are
$$
 1+\frac{s}{t+1}\le \frac{D_{s,q}(t+1)}{D_{s,q}(t)}
 \le 1+\frac{s+q}{t+1}.
$$

For nonnegative indices with $q\le s+2$, [`Patterns.Weighted.AxisFlow.unchanged`](Patterns/AxisFlowTwoPieces.lean) gives
$$
 B(s,q,i,t+2) B(s+2,w+1,j,v)
 \le 64 B(s+1,q+1,i,t) B(s+1,w,j,v+2).
$$
Either of the following sets of hypotheses suffices.

* $q+1<3(w+2)$, $w+j+1\le q+i+3$, $6\le q+i+1$, $v+2\le t+1$.
* $j\le i$, $q\le w$, $2(v+2)\le7(t+1)$.

The [component comparison](Patterns/AxisFlowUnmoved.lean) costs at most $4h(h+1)$ when $v+2\le h(t+1)$. The remaining [binomial factor](Patterns/AxisFlowPlacements.lean) is at most eight in the first case and one in the second. This estimate concerns individual products. A bound on the entire comparison must also include pairs for which the dimer counts change.

<a name="to-left"></a>

## Moving one dimer from the upper neighbor

Use the [fixed-dimer count](#pieces) $B$. Take $p\ge55$, $i\le j$, $v\le t$, $q\le s+3$, $d(p-2)\le t$. If either $w=0,\ q\le2d$ or $2(w+1)\le q+1,\ q\le3d$, then [`Patterns.Weighted.AxisFlow.transfer`](Patterns/AxisFlowTransfer.lean) gives
$$
 B(s,q+1,i,t+p) B(s+2,w,j+1,v)
 \le 25 B(s+1,q,i+1,t) B(s+1,w+1,j,v+p).
$$
The total dimer count stays fixed. [Exchanging coordinates](Patterns/AxisFlowTransferBoxes.lean) costs at most $2(1+q/(t+1))^p$. The [power](Patterns/AxisFlowStepCost.lean) is at most $10$ in the first case and $25$ in the second. In the second case [the binomial factors](Patterns/AxisFlowTransferCounts.lean) save at least a factor of two.

When neither neighbor has an ordinary tile, remove one dimer from the upper neighbor. For $p\ge32$, $15(t+p)\le4p(s+2)$ and $k\le2(i+1)$, [`Patterns.Weighted.AxisFlow.full_piece`](Patterns/AxisFlowFullCost.lean) proves
$$
 5(kp)^2 B(s,0,i,t+p+2) B(s+2,0,i+1,t)
 \le 9 B(s+1,1,i,t+p)^2 .
$$
This comparison leaves one factor of $z$ when the weights are restored. Both statements concern individual products.

<a name="to-right"></a>

## Moving one dimer from the lower neighbor

Take $p\ge55$, $k\ge278$, $H=p-4$ and use the [same counts](#pieces). Removing a lower dimer adds one unrestricted and three bounded coordinates. Their [prefix through a delay](Patterns/AxisFlowFour.lean) $h<p$ contains $\binom{h+4}4$ choices.

* **Transfer.** Suppose $j\le i$, $q+2\le w$, $k\le2(q+i+2)$, $w+j+3\le k+2$, $25(s+1+w)\le51s$, $51t+26H\le25v$ and $25(v+s+2)\le18p(s+2)$. Then [`Patterns.Weighted.AxisFlow.return_dimer`](Patterns/AxisFlowReturnDimer.lean) gives
$$
 B(s,q,i+1,t) B(s+2,w+3,j,v+H)
 \le 85 B(s+1,q+3,i,t+H) B(s+1,w,j+1,v).
$$
The [placements](Patterns/AxisFlowLeftCounts.lean) cost at most $41/10$. For the [coordinate counts](Patterns/AxisFlowFourCost.lean), the common part through delay $H-1$ costs one. The tail adds at most $(18/25)/(37/1000)$.

* **Removal.** Suppose $k\le s+1$, $5(t+H)\le11p$, $v+2\le5p$, $q\le w$ and $w+j+1\le2k$. Then [`Patterns.Weighted.AxisFlow.drop_dimer`](Patterns/AxisFlowDropDimer.lean) gives
$$
 10(kp)^2 B(s,q,i+1,t) B(s+2,w+1,j,v)
 \le B(s+1,q+3,i,t+H) B(s+1,w,j,v+2).
$$
Here the [shorter prefix](Patterns/AxisFlowRapid.lean) through $\lfloor p/5\rfloor$ leaves at least $24$ steps of growth. Restoring weights leaves a factor of $z$.

<a name="short-words"></a>

## Short words at large weights

Write $N=n-\epsilon$ for the available length after the orientation offset. Take $p\ge55$, $k\ge278$, $4N\le3(k+1)p$, $z\ge0$. For the original counts $b_i$ in **every orientation**, [`Patterns.Weighted.AxisFlow.short_product`](Patterns/AxisFlowShortProduct.lean) gives
$$
 10(kp)^2 b_{k-1} b_{k+1}
 \le \left(1740(kp)^2+19z\right)b_k^2 .
$$
This is a pointwise inequality in the weight, including zero. No positivity of $b_k$ is required.

**How the constants arise.** After choosing the two boundary terms, [`Patterns.Weighted.AxisFlow.Strip.related`](Patterns/AxisFlowLowerCases.lean) covers every ordered pair of dimer counts. The [unchanged](#pieces), [leftward](#to-left) and [rightward](#to-right) moves contribute $64+25+85=174$. The two removals contribute $9/5+1/10=19/10$ times $z/(kp)^2$. Each move shifts the two indices by fixed amounts. [Summing the shifted rows](Patterns/AxisFlowPriceSum.lean) counts each image at most once per move. Finally [both boundary choices](Patterns/AxisFlowSlabRow.lean) give a square at the center.

For $P\le p$, $K\le k$ with $P,K\ge1$, let $j$ be the first odd integer at least $K$. If the gap is at most the reference, [`Patterns.Weighted.AxisFlow.short_contact`](Patterns/AxisFlowShortGap.lean) implies
$$
 \frac{z}{P^2}<85(k+1)(j+2).
$$
The bound uses the **starting width** $P$. It follows by comparing with the [affine odd estimate](Patterns/AxisFlowShortOdd.lean). Shorter lengths at smaller weights and the intervening length range still need separate arguments.

<a name="tight"></a>

## A departure close to the last success

Assume there are at least three components. For every $P,K\ge1$, [`Patterns.Weighted.AxisFlow.near_exit`](Patterns/AxisFlowNearExit.lean) gives two unrestricted successes $0<b<d$. For every $t>b$, all sufficiently high finite score ceilings have a recovery at $u\le b$ and a departure at $b\le v<\min(t,d)$. To see this, take the last success before a second failure, then choose a failed weight between $b$ and $t$ in that gap.

For $P\ge55$, $K\ge278$, [`Patterns.Weighted.AxisFlow.tight_wide`](Patterns/AxisFlowTight.lean) therefore gives a contact with **strictly positive first correction**. The same center satisfies the [short](#short-words) and [long](#long-band) restrictions whenever the respective length condition holds. A front contact cannot be long. A back contact must satisfy
$$
 z>756P^2,\qquad z/P^2\ge10^{28}\ \Longrightarrow\ G<1/5.
$$
For this last bound take $t=2b$. At the valid weight $b$ use a [density trial](Patterns/AxisFlowLargeTrial.lean) of width $\max(P,270)$ and radius parameter $54$, then use monotonicity of the reference up to $v$. The finite contact at $v$ need not be an unrestricted success. [`Patterns.Weighted.AxisFlow.tight`](Patterns/AxisFlowTight.lean) also covers $P<55$ with $PK\ge45000$ and $K\ge278$, allowing an additional contact at $p<55$ and replacing $P$ in the lower bound on $z$ by $\max(P,55)$.

<a name="three"></a>

## The first cutoff and all three-bit patterns

Let $p=1$, $r=k+\rho$ be the tiling length and $b=\lfloor r/2\rfloor$. For all scores $k\ge K$, all lengths and every $z>0$, [`Patterns.Weighted.AxisBand.three_gain`](Patterns/AxisBandGain.lean) strengthens the [three-bit rate bound](ThreeBit.md#cap) to
$$
 \frac{-G}{z}\left(1+\frac{b}{12z}\right)^2 < \operatorname{cap}(K).
$$
An even row or an empty upper neighbor gives a negative left side. For $r=2b+1$ only the highest determinant coefficient can be negative. With $m_i$ the middle row coefficients, [the previous-term estimate](Patterns/AxisBandPrevious.lean) gives $12m_{b-1}\ge b m_b$ for $b\ge1$, including the boundary correction. Retaining [both terms](Patterns/AxisBandTwoTerms.lean) in the denominator gives the squared factor.

Take $P=K=1$. For $z\ge1$ and $k\ge4$, use $b\ge2$ and $\operatorname{cap}(4)=6/7$. Since $(4z-2)(1+1/(3z))/(3z)\ge8/9$, this implies $G>(2-4z)/3$. Smaller scores and the unit interval are strict as well. [`Patterns.Weighted.AxisBand.first_iff`](Patterns/AxisBandThree.lean) leaves only supported triples with $p\ge2$, $k\ge4$ and $2k+p\le n+4$ to test against the **original** reference. The [bound above](#first-short) then raises $p\ge2$ to $p\ge4$.

<a name="reduction"></a>

## The conditional interval reduction

For the remaining $2\le P\le24$, the set $E_+$ restricts the actual parameter to $p\ge55$ while computing $D$ with the original $P$. An [unconditional split](Patterns/AxisFamilies.lean) removes rows with a zero neighbor. At the positive triples with $p\le24$ temporarily require only $t\ge6$ or $G\ge D$. Here $t$ is a tilt parameter, taken to be zero for the low scores or $p=2$.

| Input in Lean | Local statement | External proof |
|---|---|---|
| [Contacts](Patterns/AxisPrefix.lean) | The tilt is continuous. At $t=6$ the comparison is strict. At $t<6$ equality implies $(G-D)'_-<0$. | [Low scores](../two-run/critical-function/17-rows.md) · [Small tilt](../two-run/critical-function/19-tilt.md) · [Actual parameter two](../two-run/critical-function/20-double.md) · [Boundary](../two-run/critical-function/23-belt.md) |
| [Restoration](Patterns/AxisRecovery.lean) | Inside $E_+$ and the cap, the comparison is strict for $25\le p\le54$ and in the high-tilt region $t>6$. | [Middle extras](../two-run/critical-function/22-axis.md) · [Short words](../two-run/critical-function/23-belt.md) · [Remaining estimates](../two-run/critical-function/25-axis.md) |
| [LongAlternative](Patterns/AxisRecovery.lean) | Up to the cap, $E_+$ covers the whole range or omits only one open interval, possibly clipped by the cap. | [Long extras](../two-run/critical-function/16-offset.md) |

[`Patterns.Weighted.Axis.relaxed_down`](Patterns/AxisContact.lean) uses a left derivative to exclude recovery, allowing a corner in the reference. [`Patterns.Weighted.Axis.Contacts.segment_initial`](Patterns/AxisPrefix.lean) intersects arbitrarily many tests to obtain a closed initial interval $[0,B]$, allowing $B=\infty$. [`Patterns.Weighted.Axis.Contacts.factor`](Patterns/AxisRecovery.lean) gives $E=[0,B]\cap E_+$. If $E_+=[0,U]\cup[V,\infty)$ and $B$ is finite, [`Patterns.Weighted.Axis.Contacts.clip`](Patterns/AxisRecovery.lean) gives

$$
E=[0,\min(B,U)]\cup[V,B].
$$

The second interval is empty when $B<V$ and a singleton when $B=V$. [`Patterns.Weighted.Axis.Contacts.two_intervals`](Patterns/AxisRecovery.lean) also covers the unbounded case.

<a name="check"></a>

## Run the checks

Prepare Lean 4.28.0 and Mathlib using the [dependency instructions](README.md). Run these commands in this directory.

~~~sh
lake build Patterns.AxisRecovery Patterns.AxisTable Patterns.FifthOptimal
lake build Patterns.FifthLengths Patterns.FifthLocal Patterns.FifthWindow
lake build Patterns.FifthAsymptotic Patterns.FifthConstant
lake build Patterns.AxisBandAll
lake env lean AxisTest.lean
lake env lean AxisBandTest.lean
lake env lean FifthTest.lean
python -B -E -S -X utf8 ../two-run/check_index.py
~~~

[AxisTest](AxisTest.lean) checks a corner, a singleton, a ray, an incorrect candidate and $P=500$. [FifthTest](FifthTest.lean) checks the root, minimizing lengths, spacing and the conditional comparison across patterns. After a full build, `lake env lean Audit.lean` prints the axiom dependencies. [CI](../../../.github/workflows/verify.yml) compares every line against an explicit list.
