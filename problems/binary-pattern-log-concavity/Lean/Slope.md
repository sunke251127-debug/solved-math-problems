# When does one short word rule out every larger weight?

[中文](Slope.zh-CN.md) · [Model](Axis.md#model) · [Large weights](Ray.md#scores) · [Examples](SlopeTest.lean)

Take $P,K\ge1$ and let $j$ be the least odd integer at least $K$. Write $D$ for the reference and $E$ for the weights where it equals the infimum over **all** allowed scores. If $E$ is unbounded, then

$$
 j\le P,\qquad (P,K)\notin\{(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)\}.
$$

[`Patterns.Weighted.Slope.necessary`](Patterns/SlopeExceptions.lean) proves this necessity. If the condition fails, **one fixed center** of score at most $j$ violates the inequality at every sufficiently large weight by [`Patterns.Weighted.Slope.fixed_failure`](Patterns/SlopeExceptions.lean). The [converse in the research draft](../two-run/critical-function/03-last.md) also needs control of all higher scores. For every $J\ge j$ the [bounded score converse](Recovery.md#rule) is unconditional.

<a name="six"></a>
## 1. Six explicit crossings

For $j>P$ the [first-order bound](Axis.md) and the [final alternatives in the band](Patterns/RayDetect.lean) already suffice. In the six cases below the first-order sign allows **all** weights. Use orientation III with $p=P$, split $(p,0)$ and word length $n=2k+p-3$. The three counts are at scores $k-1,k,k+1$. The root $t$ lies strictly between $q/10^{12}$ and $(q+1)/10^{12}$.

| $(P,K)$ | $(k,n)$ | Counts | Gap $G$ | $q$ | Lean |
|---|---|---|---|---:|---|
| $(5,4)$ | $(5,12)$ | $(495+21z,66,1)$ | $(23166-126z)/4356$ | $504318170538311$ | [`Patterns.Weighted.Slope.root5_4`](Patterns/SlopeFive.lean) |
| $(5,5)$ | $(5,12)$ | $(495+21z,66,1)$ | $(23166-126z)/4356$ | $504318170538311$ | [`Patterns.Weighted.Slope.root5_5`](Patterns/SlopeFive.lean) |
| $(6,4)$ | $(4,11)$ | $(462+10z,165,11)$ | $(110715-550z)/27225$ | $434844533678239$ | [`Patterns.Weighted.Slope.root6_4`](Patterns/SlopeSix.lean) |
| $(6,5)$ | $(5,13)$ | $(1287+21z,286,13)$ | $(390390-1638z)/81796$ | $610824596014112$ | [`Patterns.Weighted.Slope.root6_5`](Patterns/SlopeSix.lean) |
| $(7,4)$ | $(4,12)$ | $(924+10z,495,66)$ | $(920205-3300z)/245025$ | $840330481009685$ | [`Patterns.Weighted.Slope.root7_4`](Patterns/SlopeSeven.lean) |
| $(7,6)$ | $(6,16)$ | $(8008+36z,1820,120)$ | $(16460080-30240z)/3312400$ | $31656392277482638$ | [`Patterns.Weighted.Slope.root7_6`](Patterns/SlopeSeven.lean) |

For example, when $(P,K)=(6,4)$ the violating center has length $11$. Every weight above $434.844533678240$ is invalid. The lower bracket only tests this center. Another center could fail earlier, so identifying $\max E$ requires a separate lower bound.

[`Patterns.Weighted.Slope.from_counts`](Patterns/SlopeRows.lean) evaluates the integer coefficient lists as word counts. [`Patterns.Weighted.Slope.Descends.crossing`](Patterns/SlopeCrossing.lean) gives an algebraic contact $t>1$ with strict comparison on both sides. The center fails exactly for $z>t$, hence $E\subseteq[0,t]$ by [`Patterns.Weighted.Slope.Crossing.bound`](Patterns/SlopeCrossing.lean). The proof uses rational arithmetic throughout the bracket checks.

<a name="rate"></a>
## 2. The exact bound on the fall of the reference

Set $Q_i=(i+1)/(i+2)$ and define

$$
 R=\frac{4}{(j+2)P^2},\qquad T=P^2\frac{(j-1)(j+3)}{12},\qquad I=Q_j+RT.
$$

[`Patterns.Weighted.Slope.fall`](Patterns/SlopeOptimal.lean) and [`Patterns.Weighted.Slope.corrected_limit`](Patterns/SlopeAsymptote.lean) give

$$
 0\le D(x)-D(y)\le R(y-x)\quad(0\le x\le y),\qquad
 Q_K\le D(z)+Rz \ \nearrow\ I\quad (z\to\infty).
$$

Both constants are best possible by [`Patterns.Weighted.Slope.optimal`](Patterns/SlopeOptimal.lean) and [`Patterns.Weighted.Slope.least_intercept`](Patterns/SlopeAsymptote.lean). For $j>1$ the corrected function is strictly increasing even across a switch of the reference. For $j=1$ it is constant.

For an allowed center supported at every $z\ge0$ with gap $a-bz$, [`Patterns.Weighted.Slope.classify`](Patterns/SlopeParallel.lean) settles every case with $b\ge R$.

* If $b>R$, or if $b=R$ and $a<I$, there is exactly one crossing. The strict inequality reverses there.
* If $b=R$ and $a\ge I$, the gap stays strictly above the reference, even when the two asymptotes coincide.
* For $0\le b<R$, the sufficient condition $Q_j+bT<a$ follows from [`Patterns.Weighted.Slope.separation`](Patterns/SlopeOptimal.lean). The full list of constant middle rows uses [additional integer inequalities](../two-run/critical-function/02-flat.md).

<a name="pair"></a>
## 3. Why the constants are sharp

Let $j=2l+1$, $t=z/P^2$ and $x=1/t$ for $z>0$. For the recurrence $C_0=C_1=1,\ C_{i+2}=C_{i+1}+tC_i$, [`Patterns.Weighted.Slope.reverse_pair`](Patterns/SlopePair.lean) writes

$$
 U_l=x^lC_{2l}(1/x)=1+xF_l,\qquad
 V_l=x^lC_{2l+1}(1/x)=l+1+xA_l.
$$

Start at $F_0=A_0=0$ and use $F_{l+1}=F_l+V_l,\ A_{l+1}=A_l+F_{l+1}$. Cross multiplication shows $U_l/V_l$ is nondecreasing in $x$. Thus $V_l/V_{l+1}$ is nonincreasing, and dividing the last two recursions by $V_{l+1}$ gives the same direction for $F_l/V_l$ and $A_l/V_l$ by [`Patterns.Weighted.Slope.rest_anti`](Patterns/SlopeOrder.lean).

By [`Patterns.Weighted.Slope.error_eq`](Patterns/SlopeLoss.lean),

$$
 t-(l+1)^2\frac{t^j}{C_j(t)^2}
 =\frac{A_l}{V_l}\left(1+\frac{l+1}{V_l}\right).
$$

The right side is nonnegative and nonincreasing in $x$. At $x=0$ its value is $l(l+2)/3=T/P^2$. Multiply by $4/(j+2)$ and add $Q_j$ to get the corrected odd branch. Its minimum with $Q_K+Rz$ gives $D(z)+Rz$. The value at zero follows directly from the recurrence, without taking a reciprocal.
