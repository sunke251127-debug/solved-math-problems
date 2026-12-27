# Can one list cover arbitrarily large weights?

[中文](Ray.zh-CN.md) · [Model](Axis.md#model) · [Finite list](ScoreBands.md#compact) · [Moving lengths](CriticalOrder.md#switch) · [Tests](RayTest.lean)

**Yes for deciding validity in any fixed score band.** For computing the value there is one possible exception, just to the right of a first-order root. There is no exception at infinity.

Take positive integers $P,K$ and let $j$ be the first odd integer at least $K$. Keep center scores $K\le k\le J$ with $j\le J$. The infimum $\Gamma_J$ still includes all four orientations, every pattern parameter $p\ge P$, all splits and every supported word length $n\ge1$. Let $D$ be the two-term reference. A finite table takes the minimum of $D$ and the supported gaps of a fixed list of centers, including their lengths.

| Question | Range and conclusion | Lean |
|---|---|---|
| Is $\Gamma_J=D$? | One finite list and the first-order sign decide this for all $z\ge0$. There are finitely many algebraic cuts. | [`Patterns.Weighted.Ray.test`](Patterns/RayCap.lean) · [`Patterns.Weighted.Ray.pieces`](Patterns/RayCap.lean) |
| What is $\Gamma_J$ and who attains it? | One list covers the first-order cap, including all ties. For $j\le P$ this is the whole axis. | [`Patterns.Weighted.Ray.cap_table`](Patterns/RayCap.lean) · [`Patterns.Weighted.Ray.whole_axis`](Patterns/RayCap.lean) |
| Can the minimum keep switching as $z\to\infty$? | Eventually one rational formula works and the set of attaining centers stops changing. | [`Patterns.Weighted.Ray.eventual_law`](Patterns/RayChoice.lean) · [`Patterns.Weighted.Ray.eventual_winners`](Patterns/RayWinners.lean) |

For example, $P=5,K=4,J=7$ gives $j=P=5$. One list covers all nonnegative weights. At $P=2,K=4,J=7$, the same conclusion holds on $[0,W]$, including the root $W$. Above it the band fails, but the minimizing word can still change. These are existence theorems. Use [integer selection](IntegerSearch.md#search) to compute at a specified weight.

<a name="corner"></a>

## 1. The two limits must be taken together

The [weight-independent cutoff](Uniform.md) leaves finitely many columns. Inside each one, sending $n$ to infinity at a fixed $z$ would still allow the required length to grow with the weight. Instead use

$$
 t=1/z,\qquad u=1/n,\qquad F(t,u)=t\,G(1/t,n).
$$

For rows with tiling index $r$, multiply the polynomial evaluated at $1/t$ by $t^{\lfloor r/2\rfloor}$. [`Patterns.Weighted.Ray.rev_eval`](Patterns/RayReverse.lean) gives an exact polynomial in both variables. Its value at the origin is $1$ for even $r$, and $((r+1)/2)p+b$ for odd $r$, where $b\in\{0,1\}$ is the boundary term. This is positive. Hence the reversed quotient is regular at the origin. [`Patterns.Weighted.Ray.rescaled`](Patterns/RayScale.lean) and [`Patterns.Weighted.Ray.trial_at`](Patterns/RayLiteral.lean) identify it with the literal gap after scaling, for long enough words and positive $t$ near zero.

Only orientation IV at $p=P,k=j$ can match the leading slope of the odd reference. All splits of this column have the same values. For every other column [`Patterns.Weighted.Ray.separate`](Patterns/RaySeparate.lean) gives

$$
 F(0,0)>-R,\qquad R=\frac4{(j+2)P^2}.
$$

For the exceptional column, the first two coefficients in $u$ are decisive. [`Patterns.Weighted.Ray.first_origin`](Patterns/RayDerivatives.lean) and [`Patterns.Weighted.Ray.second_origin`](Patterns/RayDerivatives.lean) use exact iterated difference quotients. In particular

$$
 F(0,0)=-R,\qquad [u]F(0,u)=R(P-j),\qquad
 [u^2]F(0,u)\big|_{P=j}=R\frac{(j+1)^2((j+1)^2+2)}{12}>0 .
$$

The last identity comes from averaging the $p$ possible shifts of one ordinary step in the middle row. Both neighboring rows use only pairs. The common shift cancels in [`Patterns.Weighted.Ray.quad_diagonal`](Patterns/RayExpansion.lean). For $P=K=1$ the two coefficients are $0$ and $8/3$.

* If $j<P$, the first coefficient is positive. At $j=P$, the first quotient at $u=0$ stays nonnegative for positive $t$, and the second quotient is strictly positive near the origin. Thus [every sufficiently long word is strictly above the reference](Patterns/RayPass.lean) in both cases.
* If $j>P$, the negative first coefficient gives one fixed positive length with a smaller value than at $u=0$. Continuity makes [that shorter word](Patterns/RayImprove.lean) strictly better than the entire long tail for all sufficiently large weights.

Take the maximum length bound over the remaining columns. [`Patterns.Weighted.Ray.eventually_complete`](Patterns/RayBound.lean) gives a common table on a final ray. Together with [compact selection](ScoreBands.md#compact) this proves the assertion on the entire cap.

<a name="formula"></a>

## 2. The value and the set of winners

At positive weights use the rows supported at one, the flat reference and its odd competitor. Their denominators are positive. By [`Patterns.Weighted.Ray.laws_degree`](Patterns/RayLaws.lean), each numerator and denominator has rational coefficients and degree at most $J+1$. Pairwise comparisons have finitely many algebraic cuts. Past the last cut, [`Patterns.Weighted.Ray.stable`](Patterns/RayChoice.lean) preserves every tie for the minimum. The set of finite winners can be empty when only a limit gives the reference. At zero, always check support at zero itself.

Can the value be described on the whole axis by finitely many rational functions, even allowing arbitrary real coefficients and a free choice at each weight? [`Patterns.Weighted.Ray.finite_iff`](Patterns/RayGlobal.lean) proves this is equivalent to **one fixed table giving the value**. [`Patterns.Weighted.Ray.obstruction`](Patterns/RayGlobal.lean) gives the precise obstruction. At a root valid for the band, arbitrarily close on its right, the moving optimum must strictly beat every member of the [finite early list](CriticalOrder.md#list). Equality alone does not obstruct a finite description of the value. This criterion need not decide which ties a list captures.

<a name="scores"></a>

## 3. What about unrestricted scores?

There are two different results here.

* **Unconditional.** Among weights valid for all scores, the pairs consisting of a weight and a finite center tying $D$ with $k\le J$ form a finite set by [`Patterns.Weighted.Ray.finite_pairs`](Patterns/RayContacts.lean). Along any sequence of distinct such weights with no score restriction, the contact scores tend to infinity by [`Patterns.Weighted.Ray.escape`](Patterns/RayContacts.lean). No convergence of the weights is required.
* **An equivalence.** On any set of weights [`Patterns.Weighted.Ray.stabilizes_iff`](Patterns/RayDetect.lean) equates stabilization of the band validity tests with existence of a finite length test plus the cap. On the whole axis [`Patterns.Weighted.Ray.global_test`](Patterns/RayDetect.lean) requires exactly [detection on compact sets](LocalAxis.md#table) and one of the following two alternatives at infinity. Either all sufficiently large weights are valid, or a single fixed finite center fails for every sufficiently large weight. A proof of these hypotheses for all parameters is a separate task.

[One fixed center](Slope.md#six) supplies the second alternative for $j>P$ and for the six exceptions with $j\le P$. In these cases [`Patterns.Weighted.Slope.detection`](Patterns/SlopeExceptions.lean) leaves only the compact-set condition.

What if contacts at invalid weights count too? For $j\le J$ the set of all such weight and center pairs is finite [exactly when $j\le P$](Ratio.md#axis). In the same range there is also an [explicit length bound](Ratio.md#length) for every large-weight violation.

For the full two-interval statement see the [analysis and interval certificates](../two-run/critical-function/25-axis.md). A finite subdivision by itself gives no bound of two on the number of intervals.
