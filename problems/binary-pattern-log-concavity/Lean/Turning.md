# From the first failure to the optimal length

[中文](Turning.zh-CN.md) · [Lean index](README.md#switches) · [When the first failure stabilizes](Joint.md) · [Exact score-five example](Fifth.md)

**How long is the first word below the reference? Which length gives the smallest gap?** For the tail of the column described below, the second length divided by the first tends to **2** as the weight approaches the critical root from the right. Every sufficiently large integer length wins alone on an open interval. At the boundary between neighbors the minimum is continuous and its derivative jumps.

[Scope](#scope) · [Two thresholds](#cuts) · [Lengths and errors](#rates) · [Global hypotheses](#global) · [Reproduce](#check)

If the entire column passes at the root, the [length and corner laws at any order](CriticalOrder.md#rates) allow a zero second correction and include competition from fixed contacts.

<a name="scope"></a>

## One fixed column

Use the [literal weighted counts](Axis.md) with positive integers $P,K$. Take direction IV, base pattern $10$ and extra pattern $1^{a+1}0^{b+1}$ with $a+b=P$. The score $j$ is the least odd integer at least $K$. Every split gives [the same rows and gaps](Patterns/TurningSeparation.lean) at any positive length. Write $G_n(z)$ for this column's normalized gap at length $n$ and $D(z)$ for the reference for the full family.

Suppose $j>P$ and let $t$ be the [unique positive root of the first correction](Axis.md). Just to its right the column limit equals the reference. With $u=1/n$, the [rational extension](Patterns/JointGap.lean) gives

$$
G_n(z)-D(z)=uL(z)+u^2B(z,u),\qquad L(t)=0,\quad A=-L'(t)>0,\quad C=B(t,0).
$$

The column results below require $C>0$. At a valid root it suffices to know $C\ne0$. The [slope and sign lemmas](Patterns/TurningTarget.lean) connect the coefficients to the [moment calculation](Second.md). Here $C$ is the coefficient for the gap itself and includes the positive factor $j+1-D(t)$.

### Which cases have a certified positive sign?

[`Patterns.Weighted.Turning.certified_count`](Patterns/TurningCertified.lean) checks 486 distinct pairs $(P,K)$ in the kernel, from 243 pairs $(P,j)$. Each odd score corresponds to two cutoffs. [`Patterns.Weighted.Turning.certified_switches`](Patterns/TurningCertified.lean) proves existence and uniqueness of the root for every pair and constructs the two threshold sequences below for every split.

| $P$ | Certified cutoffs $K$ |
|---|---|
| $1$ | $2\le K\le9$ |
| $2$ | $2\le K\le57$ |
| $3$ | $4\le K\le31$ or $K\in\{688,689\}$ |
| $4\le P\le30$ | $K\le31$ and $j>P$ |

The positive sign alone controls the tail of this one column. In [26 other cases with negative sign](Second.md#scope), finite words already fail strictly at the root.

<a name="cuts"></a>

## Two thresholds control the entire tail

[`Patterns.Weighted.Turning.Target.ladder`](Patterns/TurningLadder.lean) gives a common cutoff $N$ and width $d>0$. The center is supported for $n\ge N$ and $t\le z\le t+d$. Both thresholds lie in $(t,t+d)$ and decrease strictly to the root. Every comparison in the table is pointwise, including the threshold itself.

| Threshold | To its left | At the threshold | To its right |
|---|---|---|---|
| $v_n$ | $G_n>D$ | $G_n=D$ | $G_n<D$ |
| $w_n$ | $G_n>G_{n+1}$ | $G_n=G_{n+1}$ | $G_n<G_{n+1}$ |

* The shortest strict failure $m(z)$ is the least integer with $v_n<z$. Every later length fails. At $v_n$ itself the first failure has length $n+1$.
* The shortest minimizing length $\ell(z)$ is the least integer with $w_n\le z$. On $(w_{n+1},w_n)$ only $n+1$ wins. At $w_n$ exactly $n,n+1$ tie and $v_n<w_n$. See [`Patterns.Weighted.Turning.Ladder.shared`](Patterns/TurningMinima.lean) and [`Patterns.Weighted.Turning.Ladder.unique`](Patterns/TurningMinima.lean).
* Each threshold is algebraic of [degree at most $2j$](Patterns/TurningAlgebraic.lean), independently of length. The adjacent cross-product polynomial is nonzero at the root, ruling out an identity.

**Where does the factor of two come from?** Removing the positive factor in the comparison with the limit gives $L(z)+uB(z,u)$. Removing $u-u/(1+u)$ in the adjacent comparison gives $L(z)+uB_2(z,u)$ with $B_2(t,0)=2C$. The [exact quotients](Patterns/TurningAdjacent.lean) retain the remainders, and [two-point differences](Patterns/TurningPatch.lean) control arbitrarily close arguments.

<a name="rates"></a>

## Lengths, spacing and rounding errors

Use the two integer lengths only on $t<z\le t+d$. Put $c_1=C/A,\ c_2=2C/A$. The limits in [`Patterns.Weighted.Turning.Ladder.ratio`](Patterns/TurningValue.lean) and [`Patterns.Weighted.Turning.Ladder.value`](Patterns/TurningValue.lean) are

$$
(z-t)m(z)\to c_1,\qquad (z-t)\ell(z)\to c_2,\qquad
\frac{\ell(z)}{m(z)}\to2,\qquad
\frac{G_{\ell(z)}(z)-D(z)}{(z-t)^2}\to-\frac{A^2}{4C}.
$$

For each choice $r=v,\ c=c_1$ or $r=w,\ c=c_2$ there is a corresponding constant $q$ with

$$
r_n=t+\frac c n+\frac{cq}{n^2}+o(n^{-2}),\qquad
n^2(r_n-r_{n+1})\to c,\qquad n-\frac{c}{r_n-t}\to q .
$$

[`Patterns.Weighted.Turning.Track.spacing`](Patterns/TurningSpacing.lean) compares successive roots directly. [`Patterns.Weighted.Turning.Ladder.first_phase`](Patterns/TurningSharp.lean) and [`Patterns.Weighted.Turning.Ladder.next_phase`](Patterns/TurningSharp.lean) also show that for the corresponding integer length $f$ and any $\epsilon>0$, sufficiently close to the root

$$
q-\epsilon<f(z)-\frac c{z-t}<q+1+\epsilon .
$$

The limiting width is sharp. Each $x\in(q,q+1)$ occurs exactly as a residual arbitrarily close to the root. The proof holds the integer length fixed on each open interval and applies the intermediate value theorem to the residual.

**Corners.** The [slope limits](Patterns/TurningTransverse.lean) are

$$
n(G_n-D)'(v_n)\to-A,\qquad
n(n+1)(G_n-G_{n+1})'(w_n)\to-A.
$$

[`Patterns.Weighted.Turning.Ladder.description`](Patterns/TurningCorners.lean) proves continuity on an open right interval and nondifferentiability exactly at adjacent ties. [`Patterns.Weighted.Turning.Ladder.count`](Patterns/TurningCount.lean) gives the exact count. Fix any sufficiently large $M$. For $t<z\le w_M$, the interval $(z,w_M]$ contains exactly $\ell(z)-M$ corners. The open left endpoint matches the choice of the shorter length at a tie.

<a name="global"></a>

## Which results extend to the full family?

Keep the first-order root and $C>0$ as above. All rows also assume `escapes` as defined in the file of [`Patterns.Weighted.Joint.escape_iff`](Patterns/JointEscape.lean). Every strict failure must grow unboundedly in length on approaching the root from the right. [Strictness of every finite center at the root](Patterns/JointEscape.lean) suffices.

| Additional input | Global conclusion on an open right interval |
|---|---|
| [Finite column cover](Patterns/JointCover.lean) | Every failure is matched or improved in a fixed finite list of columns. Then [`Patterns.Weighted.Turning.Ladder.global_least`](Patterns/TurningGlobal.lean) proves $\Gamma=G_{\ell(z)}$ with attainment. The quadratic limit, [corner criterion](Patterns/TurningCorners.lean) and [corner count](Patterns/TurningCount.lean) apply to $\Gamma$. |
| Finite column cover and a common bound on $p,k$ of all optimizers | [`Patterns.Weighted.Turning.Ladder.cells`](Patterns/TurningAll.lean) and [`Patterns.Weighted.Turning.Ladder.ties`](Patterns/TurningAll.lean) identify every optimizer on each interval and at each switch, including equivalent splits. |
| A common bound on $p,k$ of all failures | This implies the preceding inputs. [`Patterns.Weighted.Turning.Ladder.all_failures`](Patterns/TurningAll.lean) and [`Patterns.Weighted.Turning.Ladder.shortest`](Patterns/TurningAll.lean) identify all failures and all shortest witnesses. The shortest length is $m(z)$. |

The [finite-column reduction](Bulk.md#columns) connects these three bounds. Suppose each center outside a rectangle at or below the reference is strictly beaten by a bounded-length word inside it. When the shortest failing length diverges, all failures must then lie inside the rectangle.

Column bounds leave word length unrestricted. Coverage alone allows ties outside the list. The general [effective cutoff](../two-run/envelope-effective.md), [nonzero second correction](../two-run/critical-function/04-rigidity.md) and [validity classification](../two-run/critical-function/25-axis.md) still use separate analysis and certificates. This page gives no explicit starting length or interval width in general. See [score five](Fifth.md) for exact numerical instances.

<a name="check"></a>

## Reproduce

Run in this directory after [installing the dependencies](README.md). The [tests](TurningTest.lean) include degree bound 1378 for $P=3,\ K=688$, the change of sign and the two levels of global conclusions.

~~~sh
lake build
lake env lean TurningTest.lean
lake env lean InventoryTest.lean
python3 check_second.py
python3 -B -E -S -X utf8 ../two-run/check_index.py
~~~
