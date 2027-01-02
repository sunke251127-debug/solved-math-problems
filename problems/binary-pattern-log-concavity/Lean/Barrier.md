# When does the density reach 1? Which scores can be excluded?

[中文](Barrier.zh-CN.md) · [Model and reference](Axis.md#model) · [Compact minimum](Bulk.md) · [Integer search](IntegerSearch.md) · [Lean index](README.md#critical)

**Two useful weights.** Up to weight $1187190.2024$, the continuous density is strictly above $1$ at every radius and for every pattern. At weight $1187190.20276$, an extra pattern of length $57$ already gives a value strictly below $1$. Both results use the continuous density formula. The last step for finite words needs a [high-score estimate](#tail).

[Thresholds](#contact) · [Lower bound](#cost) · [Upper certificates](#witness) · [Score range](#region) · [Finite words and hypotheses](#tail)

<a name="contact"></a>

## 1　First contact and strict decrease

Fix positive integers $P,K$. For extra pattern length $p+2$, let $p\ge P$, let $z>0$ be the original weight and let $0<x<1$ be the generating function radius. The two logarithmic derivatives of the [limiting ratio of word series](Patterns/DensitySharp.lean) give $H_p=\mu^2/V$. Write

$$
h_P(z)=\min\bigl(\{1\}\cup\{H_p(x,z):p\ge P,\ 0<x<1\}\bigr).
$$

**One length.** The [length bound](Patterns/DensityLength.lean) excludes $p\le13$. Each $p\ge14$ has a unique critical weight $Z_p$. The equivalences in the table are [`Patterns.Density.Barrier.fixed`](Patterns/BulkCritical.lean).

| Weight | Equivalent condition |
|---|---|
| $z<Z_p$ | $H_p(x,z)>1$ at every radius |
| $z=Z_p$ | $1$ is the attained minimum |
| $z>Z_p$ | $H_p(x,z)<1$ at some radius |

**All allowed lengths.** [`Patterns.Density.Barrier.firstWeight_min`](Patterns/BulkGlobal.lean) and [`Patterns.Density.Barrier.bulk_eq`](Patterns/BulkGlobal.lean) give

$$
Z_{\ge P}=\min_{p\ge\max(P,14)}Z_p,\qquad
h_P(z)=1\ \Longleftrightarrow\ z\le Z_{\ge P}.
$$

At the threshold [`Patterns.Density.Barrier.touch`](Patterns/BulkFirst.lean) supplies a pattern and radius attaining $1$. Beyond it $h_P$ [decreases strictly](Patterns/BulkDescent.lean). Uniqueness of the threshold requires no uniqueness assumption on the minimizing radius or pattern length.

**Why can we pass the threshold?** Put $U=x(1-x^p)/(1-x)$ and fix $e=U/\sqrt{U^2+4zx^p}$. If $H_p\le1$, at any larger weight one can [keep the same fraction at a smaller radius](Patterns/BulkTransport.lean). By [`Patterns.Density.Barrier.gap_order`](Patterns/BulkOrder.lean), $\mu^2-V$ decreases strictly and $\mu$ does not increase. Hence the density [decreases strictly](Patterns/BulkDescent.lean). Conversely [`Patterns.Density.Barrier.compact_hit`](Patterns/BulkPatch.lean) expresses the bounded set of weights attaining a level $h\le1$ or lower as a finite union of compact sets. Every attainable level thus has a [least weight](Patterns/BulkFirst.lean). The argument works for any prescribed set of pattern parameters.

<a name="cost"></a>

## 2　Deeper dips require larger weights

[`Patterns.Density.Barrier.depth_bound`](Patterns/BulkBarrier.lean) proves the following for $d\ge0$.

$$
B(p)=72p^2\exp(70/p+800/p^2),\qquad
(1+d)H_p(x,z)\le1\ \Longrightarrow\ z>B(p)\exp(5.89d).
$$

Over the allowed integers [`Patterns.Density.Barrier.window_le`](Patterns/BulkWindow.lean) minimizes $B$ at $p=\max(51,P)$. Write this value as $L_P$. The bounds available from [`Patterns.Density.Barrier.million`](Patterns/BulkMillion.lean), [`Patterns.Density.Barrier.rational`](Patterns/BulkMillion.lean) and [`Patterns.Density.Barrier.words_strict`](Patterns/BulkMillion.lean) are

$$
L_P>10^6,\qquad L_P\ge72(P+35)^2+145800,\qquad
0<z\le L_P\ \Longrightarrow\ H_p(x,z)>1.
$$

<details>
<summary>Where do the constants come from?</summary>

**Retain the truncation term.** Put $R=x^p/(1-x^p)$ and $M=1/(1-x)-pR$. By [`Patterns.Density.Barrier.balance`](Patterns/BulkBalance.lean),

$$
\begin{aligned}
\mu^2-V={}&(1+e)e^2M^2+(1+e)(1+p(1-e^2))M\\
&-(1-e)(e^2+2e-1)p^2/4+(p+1+e)pR.
\end{aligned}
$$

**Include the depth.** Take $y=p/M$, $a=y(1-e)/(1+e)$ and $s=1/p$. By [`Patterns.Density.Barrier.mean_square`](Patterns/BulkReserve.lean), $\mu^2\ge(1+e)^2(1-e)pM$. Add $d\mu^2$ to the gap. The result is nonpositive, and the last term on the right is positive. Rearrangement gives [`Patterns.Density.Barrier.reserve`](Patterns/BulkReserve.lean).

$$
8+\frac2a+2a+\frac{a^2}y+\frac{2a}{y^2}
  +\left(4+\frac{2y}a+\frac{2a}y\right)s+8d<y+\frac4y.
$$

**Control the radius.** [`Patterns.Density.Barrier.Budget.lower`](Patterns/BulkScale.lean) gives $y>11.656+26s$. For $Y=p(1-x)$ the identity $(y-Y)(x^{-p}-1-Y)=Y^2$ and lower bounds on the exponential give [`Patterns.Density.Barrier.close`](Patterns/BulkOmission.lean), namely $y-Y\le1/450$. Using five terms of the log series and $U\ge xM$, [`Patterns.Density.Barrier.penalty_le`](Patterns/BulkMass.lean) and [`Patterns.Density.Barrier.mass`](Patterns/BulkMass.lean) yield

$$
z\ge p^2\frac{a}{y(y-a)^2}
  \exp\bigl(y-1/450+44.5s+640s^2+6700s^3\bigr).
$$

**Combine.** Use a [lower support](Patterns/BulkAnchor.lean) for the prefactor at $(y,a)=(12,0.68)$. Completing squares in the earlier inequality gives [`Patterns.Density.Barrier.Reserve.cost`](Patterns/BulkSquare.lean).

$$
8.0035+28.3s-82s^2+5.89d\le0.73998y+0.17667a-0.68/a.
$$

Use $2.8-242s+6700s^2>0$ to absorb the cubic term, then apply [`Patterns.Density.Barrier.Reserve.estimate`](Patterns/BulkEstimate.lean). All decimal constants are exact rationals.

</details>

<a name="witness"></a>

## 3　Rational upper certificates

Suppose $\mu^2-V\le0$ at a trial radius $x$ and the inequality below holds. Then [`Patterns.Density.Barrier.upper_test`](Patterns/BulkWitness.lean) gives $Z_p<z$. The left side is positive at zero, so a smaller radius realizes the chosen $e$ and gives a density strictly below $1$.

$$
(1-e^2)(1-x^p)^2-4e^2zx^{p-2}(1-x)^2<0.
$$

- [`Patterns.Density.Barrier.fifty_five`](Patterns/BulkWitness.lean) uses $p=55$, $x=0.77431075$, $e=0.87256908170515$ and $z=1187190.20276$. Hence [`Patterns.Density.Barrier.small_bracket`](Patterns/BulkWitness.lean) gives $L_P<Z_{\ge P}<1187190.20276$ for $P\le55$.
- For $p\ge300000$, take $x=1-12.013/p$ and $e=0.8925$. [`Patterns.Density.Barrier.test_powers`](Patterns/BulkBracket.lean) gives $1/164980\le x^p\le1/160000$. [`Patterns.Density.Barrier.bracket`](Patterns/BulkCritical.lean) yields $B(p)<Z_p<73p^2$ and [`Patterns.Density.Barrier.tail_bracket`](Patterns/BulkGlobal.lean) also bounds the first contact over all longer patterns.

Two integers play different roles. The smooth lower bound is minimized at $51$. A [rational certificate covering all radii](Peak.md) puts the first actual contact at $55$, followed by $56$. The proof retains the exponential factor in $d$.

For the next two sections put $L_P^*=\max(L_P,T_P)$. The [improved bound](Patterns/PeakWindow.lean) for $p\ge P$, $d\ge0$ and $(1+d)H_p(x,z)\le1$ gives $z>L_P^*\exp(5.89d)$, with

$$
T_P=\begin{cases}
1187190.2024 & P\le55,\\
1187224.0945 & P=56,\\
1187300 & P\ge57.
\end{cases}
$$

<a name="region"></a>

## 4　How far is the reference below the continuous density?

Let $j$ be the least odd integer at least $K$ and put $t=z/P^2$. Use the [reference](Patterns/AxisWords.lean) with $C_0=C_1=1$ and $C_{i+2}=C_{i+1}+tC_i$.

$$
Q_i=\frac{i+1}{i+2},\qquad
O_i(t)=Q_i\left(1-\frac{(i+1)t^i}{C_i(t)^2}\right),\qquad
D=\min(Q_K,O_j(t)).
$$

**Parameter test.** The condition [Region](Patterns/BulkRegion.lean) asks for an odd $i\ge\max(K,89)$ with $((i+1)P)^2\le112.5L_P^*$. A sufficient test using only integers is [`Patterns.Density.Barrier.Region.test`](Patterns/BulkRegion.lean).

$$
(j+1)P\le\max(11556,90(P+35)).
$$

| Parameters | A choice that works |
|---|---|
| Any $P$, $K\le89$ | $i=89$ |
| $P\le55$, $K\le209$ | $i=209$ |
| $P=1$, $K\le11555$ | $i=11555$ |

**Result.** Under this condition [`Patterns.Density.Barrier.margin`](Patterns/BulkMargin.lean) gives one relative margin for every positive weight. It also holds for arbitrary $P,K$ throughout $0<z\le L_P^*$.

$$
\delta_K=\frac{1}{\max(10000,K+3)},\qquad D<(1-\delta_K)h_P(z).
$$

**Proof idea.** If $h_P=1$, use $D\le Q_K$. Otherwise take a minimizing profile and put $d=1/h_P-1$, $m=i+1$ and $r=m/\sqrt t$. The lower bound gives $m^2\exp(5.89d)\le112.5t$. By [`Patterns.Density.Barrier.odd_loss`](Patterns/BulkRate.lean), $t^i/C_i(t)^2\ge4\exp(-r)$. For $m\ge90$, [`Patterns.Density.Barrier.wide`](Patterns/BulkWide.lean) gives

$$
d+0.0002-1/m<(1+d)m\cdot4\exp(-r).
$$

Thus $(1+d)O_i(t)<0.9999$. The [bound from any allowed odd score](Patterns/FiniteAxisOrder.lean) gives $D\le O_i(t)$, proving [`Patterns.Density.Barrier.Region.dip`](Patterns/BulkSeparation.lean). This comparison concerns only the continuous density and the reference.

<a name="tail"></a>

## 5　What remains for finite words?

Use $U$ now for the weight ceiling. Assume Region holds or $U\le L_P^*$. For each $z\in[1,U]$ and every admissible center $c$ with positive middle count and score $k>J$, the single estimate [Tail](Patterns/BulkTail.lean) suffices.

$$
G_c(z)\ge(1-\delta_K)h_P(z).
$$

This is an **external hypothesis**. Only one accuracy is needed. The [analytic proof](../two-run/envelope-effective.md) controls high scores. Its derivation of this estimate remains outside Lean. Weights up to $1$ have an [unconditional proof](Patterns/AxisWords.lean). Given these inputs, the conclusions below cover all of $[0,U]$.

- [`Patterns.Density.Barrier.locate`](Patterns/BulkCases.lean) puts every $G_c(z)\le D$ inside $k\le J$ and $p<\max(5,\lceil32(J+3)^2U\rceil)$. This includes invalid weights.
- [`Patterns.Density.Barrier.finite_test`](Patterns/BulkCases.lean) decides validity using the [per-column search](IntegerSearch.md#search). [`Patterns.Density.Barrier.solve`](Patterns/BulkTail.lean) uses the same $J$ to compute the global infimum and retain every tie. If one has tail bounds of arbitrary accuracy, [`Patterns.Density.Barrier.uniform_search`](Patterns/BulkTail.lean) gives existence of a uniform cutoff.
- [`Patterns.Density.Barrier.switches`](Patterns/BulkAxis.lean) gives an [exact test for infinite switching](CriticalOrder.md#full) at $0\le t<U$. Here $t$ is the original weight under test.
- [`Patterns.Density.Barrier.two`](Patterns/BulkAxis.lean) supplies the high-score step of the [return argument](LocalAxis.md) for $P\le55$. It only asks for estimates up to each valid weight above $1$. The interval structure for the long-pattern family and the contact signs for short patterns remain separate hypotheses.

See the [regression examples](BarrierTest.lean) and the [GitHub Actions build and axiom audit](../../../.github/workflows/verify.yml).
