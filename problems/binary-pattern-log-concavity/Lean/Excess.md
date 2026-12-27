# How large can the loss be for actual three-bit words?

[中文](Excess.zh-CN.md) · [Hermite constants](HermiteRate.md) · [High scores](../two-run/global-tail.md#hermite-rate) · [Examples](ExcessTest.lean)

Let $p=1$. For a word length $n$, score $k$ and positive weight $z$, write $b_i$ for the [weighted count](Patterns/AxisCenter.lean) at score $i$. The signed loss is

$$
L=-G/z=\frac{k+1}{z}\left(\frac{b_{k-1}b_{k+1}}{b_k^2}-1\right).
$$

The excess measures how far the length is above the short end of this row. Use $r=k+\rho$, $s=k+d$ and $m=\max(0,2n-2s-r-\epsilon)$. In [the high-score argument](../two-run/global-tail.md#hermite-rate) the symbol $r$ includes the extra $\epsilon$.

<a name="result"></a>
## 1　One score cutoff for all positive weights

| Orientation | $(\epsilon,\rho,d)$ | Sharp asymptotic bound $C$ | Excesses that can approach it |
|---|---|---|---|
| I | $(1,1,0)$ | $40/147$ | $10$ |
| II | $(1,0,0)$ | $40/147$ | $10$ |
| III | $(0,0,0)$ | $2/3$ | $3,5$ |
| IV | $(0,0,1)$ | $2/3$ | $3,5$ |

Fix a boundary flag $\epsilon$ and allow arbitrary excess. For every $b>C$ we have $L<b$ whenever $(k+1)(b-C)\ge4$ and $z>0$. This [explicit threshold](../two-run/dimer-sign.md#score) works for either split. The constant is asymptotic. A [finite center](ThreeBit.md#cap) can exceed it.

Along any sequence of positive weights with the same flag and $k\to\infty$, we have $L\to C$ **if and only if** $k/z\to0$ and eventually only the listed excesses occur. The two orientations with the same flag may alternate. If $m<3$ the right row vanishes. If $m\ge3$ the central count is positive. Lean uses total division in the empty case.

* [`Patterns.Weighted.Excess.cutoff`](Patterns/ExcessCut.lean) · [`Patterns.Weighted.Excess.band_iff`](Patterns/ExcessBounded.lean)
* [`Patterns.Weighted.DimerSign.uniform`](Patterns/DimerSignHigh.lean) · [`Patterns.Weighted.DimerSign.optimal_iff`](Patterns/DimerSignOptimal.lean)
* [`Patterns.Weighted.Excess.small`](Patterns/ExcessParameter.lean) · [`Patterns.Weighted.Excess.support`](Patterns/ExcessSupport.lean)

**Examples.** For each listed excess choose orientation III or II according to the flag, with base $01$ and added pattern $001$ or $110$, respectively. Set $k=2(i+K)+1$, $n=(3k+\epsilon+m)/2$ and $z=k^2$. These [witnesses](Patterns/ExcessSharp.lean) have positive support from the first term for every score cutoff $K$.

* [`Patterns.Weighted.Excess.sharp`](Patterns/ExcessSharp.lean)

<a name="proof"></a>
## 2　From finite counts to the limit

Put $u=\sqrt z$, $v=\sqrt k$, $q=1/k$, $x=v/(2u)$. Change the summation variable from dimers to single steps $j$, with $w=(m-j)/2$. Define

$$
F(r,s,m)=\sum_{\substack{0\le j\le m\\ j\equiv m\pmod2}}
\binom{(r+j)/2}{j}(2q)^j\binom{s+w}{w}q^w x^j .
$$

When $2n=2s+r+\epsilon+m$ and $m<r$, the count divided by $u^rv^{m-\epsilon}$ equals $F(r,s,m)$ for $\epsilon=0$. For $\epsilon=1$ it equals $F(r,s,m-1)+2xF(r-1,s,m)$, with the first term zero at $m=0$. At the adjacent scores the indices change by $(\pm1,\pm1,\mp3)$, while $q,x$ remain fixed. The three scale factors cancel in the ratio.

* [`Patterns.Weighted.Excess.normalize`](Patterns/ExcessScale.lean) · [`Patterns.Weighted.Excess.words`](Patterns/ExcessWords.lean) · [`Patterns.Weighted.Excess.identity`](Patterns/ExcessGap.lean)

With $m$ fixed, the coefficient of $x^j$ tends to $1/(j!w!)$. A positive finite limit of $x$ gives the [Hermite formula](HermiteRate.md#peaks) directly. At zero the parity determines whether to cancel one power of $x$ from the middle polynomial. At infinity division by the highest powers gives a limiting ratio strictly below one. Taking subsequences handles arbitrary weights and then all bounded excesses.

* [`Patterns.Weighted.Excess.profile_limit`](Patterns/ExcessProfile.lean) · [`Patterns.Weighted.Excess.zero_limit`](Patterns/ExcessSingular.lean) · [`Patterns.Weighted.Excess.high_negative`](Patterns/ExcessHigh.lean)
* [`Patterns.Weighted.Excess.fixed_iff`](Patterns/ExcessFixed.lean) · [`Patterns.Weighted.Excess.by_index`](Patterns/ExcessSubsequence.lean)

<a name="scope"></a>
## 3　What remains for unrestricted scores?

The [finite coefficient proof](../two-run/dimer-sign.md#limit) supplies the last step. If $k,m\to\infty$, the upper limit of the loss is at most zero uniformly over $z>0$. More directly, the [runner-up bound](Patterns/DimerSignPeak.lean) forces every maximizing sequence eventually into the table. Thus the bounded-excess criterion holds at arbitrary excess. Combining with the previous reduction, the [high-score estimate](Recovery.md#tail) for $p\ge2$ implies the estimate for $p\ge1$. The [estimate for longer patterns](../two-run/global-tail.md) remains an input.

* [`Patterns.Weighted.Excess.diverges`](Patterns/ExcessCut.lean) · [`Patterns.Weighted.Excess.estimate_iff`](Patterns/ExcessTransfer.lean)
* [`Patterns.Weighted.DimerSign.growing`](Patterns/DimerSignHigh.lean) · [`Patterns.Weighted.Excess.growing`](Patterns/ExcessUnbounded.lean) · [`Patterns.Weighted.Excess.transfer`](Patterns/ExcessUnbounded.lean)
