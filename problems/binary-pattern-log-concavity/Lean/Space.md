# Which score bands recover at large weights?

[中文](Space.zh-CN.md) · [First-order cutoff](Axis.md) · [Full degree](Ratio.md#length) · [Six witnesses](Slope.md#six) · [Lean examples](SpaceTest.lean)

Take $P,K\ge1$. Let $j$ be the first odd score at least $K$ and fix $J\ge j$. Keep every positive middle count with $p\ge P$ and $K\le k\le J$. Write $E_J$ for the weights where they all satisfy $G\ge D$. Neither the weight nor the word length has an upper bound.

<a name="test"></a>
## 1. An integer test for the last interval

**To obtain the answer directly**, use the [two cutoffs and six exceptions](Recovery.md#rule). For any $J\ge j$, [`Patterns.Weighted.Recovery.closed_form`](Patterns/RecoveryDecision.lean) proves the answer agrees with the scan below. The scan also identifies individual witnesses.

[`Space.obstruction`](Patterns/SpaceDecision.lean) takes just three natural numbers. Its answer has two equivalent interpretations.

| Bit | Centers | Weights |
|---|---|---|
| `true` | One fixed finite center has $G<D$ for every sufficiently large weight | $E_J$ is bounded above |
| `false` | Every center in the band passes beyond a common weight | $E_J$ contains a final ray |

[`Patterns.Weighted.Space.decides`](Patterns/SpaceDecision.lean) · [`Patterns.Weighted.Space.window_bounded`](Patterns/SpaceDecision.lean) · [`Patterns.Weighted.Space.final_window`](Patterns/SpaceDecision.lean)

If $j>P$, the [first-order obstruction](Patterns/SlopeExceptions.lean) gives `true` immediately. For $j\le P$, [`Patterns.Weighted.Space.stable`](Patterns/SpaceStable.lean) gives more. The **entire set of failing centers** becomes a single finite set, including their original splits. Every other supported center in the band eventually has $G>D$ [uniformly](Patterns/SpaceStable.lean).

A positive bit bounds the [unrestricted validity set](Patterns/SpaceDecision.lean) too. A negative bit treats only scores through $J$. Even a proof for each $J$ separately would still need an argument uniform in the higher scores. See [`Patterns.Weighted.Space.final_criterion`](Patterns/SpaceDecision.lean) and the [analytic classification](../two-run/critical-function/03-last.md).

<a name="strips"></a>
## 2. Only two residual lengths

Assume $j\le P$. Use the [orientation shifts](Patterns/JointWords.lean) $r=k+\rho$, $s=k+d$ and $\epsilon\in\{0,1\}$. Let $m$ be the degree of the middle count. For $p\ge2$ the coefficient at degree $i$ is positive exactly when

$$
 2i\le r,\qquad n\ge r+s+(p-2)i+\epsilon\mathbf1_{\{2i=r\}} .
$$

The boundary step needs an ordinary slot. This accounts for the extra unit at full occupancy. [`Patterns.Weighted.Space.literal`](Patterns/SpaceSum.lean) · [`Patterns.Weighted.Space.coeff_iff`](Patterns/SpaceLimit.lean)

The [full-degree case](Ratio.md#length) eventually passes. Among the rest, a permanent failure requires the neighboring degrees to sum to more than $2m$. The slot and length bounds force them to be $m+1,m$, in that order. [`Patterns.Weighted.Space.excess`](Patterns/SpaceSlope.lean) · [`Patterns.Weighted.Space.restrict`](Patterns/SpaceStrip.lean)

$$
 p\ge5,\quad r-2m\ge3,\quad S=n-r-s-(p-2)m=p-4+v\ge2,\quad v\in\{0,1\}.
$$

Thus $p\le4$ eventually passes in the band. For each orientation, $p$ and $k$, the code $2m+v<k$ recovers the length. The [scan](Patterns/SpaceScan.lean) uses one representative split and at most $k$ lengths per column, with $\max(P,5)\le p<B$ from the [uniform pattern cutoff](Uniform.md). It terminates, but the conservative upper bound can make a full scan expensive.

[`Patterns.Weighted.Space.narrow`](Patterns/SpaceStable.lean) · [`Patterns.Weighted.Space.Strip.code`](Patterns/SpaceProbe.lean) · [`Patterns.Weighted.Space.sample_same`](Patterns/SpaceEntry.lean) · [`Patterns.Weighted.Space.scan_iff`](Patterns/SpaceScan.lean)

The [exclusion of positive degrees](Recovery.md#positive) leaves only $m=0$ for permanent failures. Thus [`Patterns.Weighted.Recovery.two_lengths`](Patterns/RecoveryWitnesses.lean) leaves at most **two** lengths per column.

<a name="ties"></a>
## 3. Three counts, with an exact test for ties

For a degree $i$ and residual length $w$, put $T=s+r-2i$. The [coefficient](Patterns/SpaceValue.lean) at the tested position is

$$
 N(r,s,i,w)=\binom{r-i}i\binom{T+w-\epsilon}T+
 \epsilon\binom{r-1-i}i\binom{T+w-\epsilon}{T-1}.
$$

$$
 L=N(r-1,s-1,m+1,v),\quad M=N(r,s,m,S),\quad R=N(r+1,s+1,m,S-2).
$$

Compare $(k+1)LR(j+2)P^2$ with $4M^2$. A larger first integer forces permanent failure. A smaller one rules it out. These implications come from the [limit of the slope](Patterns/SpaceCompare.lean).

In a tie, use the squared middle count and the [two cleared comparison polynomials](Patterns/FiniteAxisOdd.lean). Skip leading zeros. All three leading coefficients must be positive, with the zero polynomial returning zero. For each fixed center this sign test is exact once the weight reaches one plus the largest absolute coefficient in the three lists. The **common** onset in the band is existential.

[`Patterns.Weighted.Space.sign_iff`](Patterns/SpaceSign.lean) · [`Patterns.Weighted.Space.late_iff`](Patterns/SpaceCheck.lean) · [`Patterns.Weighted.Space.Strip.compare_iff`](Patterns/SpaceProbe.lean)

**Example.** At $(P,K)=(5,4)$ take orientation III, $p=k=5$, $m=0$, $v=1$. Then $n=12$ and $(L,M,R)=(21,66,1)$. The comparison is $22050>17424$. This proves permanent failure without computing the [crossing weight](Slope.md#six).
