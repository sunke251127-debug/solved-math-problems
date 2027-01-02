# How long can a competing pattern be at any weight?

[简体中文](Uniform.zh-CN.md) · [Model and reference](Axis.md#model) · [Fixed weight bound](LongPattern.md) · [Choosing integer lengths](IntegerSearch.md#search) · [Tests](UniformTest.lean)

**One finite set of patterns works for every nonnegative weight when the score is bounded.** Fix $P,K\ge1$ and $K\le k\le J$. Write $p+2$ for the actual length of the extra pattern, $n$ for the word length and $G$ for the scaled gap at a positive middle count. Put

$$
L=\lfloor K/2\rfloor,\qquad M=J+3,\qquad
B=\max\{104M^3P,\ 32M^2L(L+1)P^2\}.
$$

For all four orientations, every split and every finite $n\ge1$,

$$
p\ge B\quad\Longrightarrow\quad
G(z)\ge D_K(z/P^2)+\frac{1}{3n}\qquad(z\ge0).
$$

[`Patterns.Weighted.Uniform.third`](Patterns/UniformCutoff.lean) includes the threshold itself. A strict failure or a tie needs $P\le p<B$. At $K=1$ the second term of the maximum vanishes. [`Patterns.Weighted.Uniform.combined`](Patterns/UniformCutoff.lean) also lets us keep the smaller of $B$ and the earlier $\max\{5,\lceil32M^2z\rceil\}$. The two bounds serve different weight ranges.

| $P,K,J$ | $104M^3P$ | $32M^2L(L+1)P^2$ | First excluded $p$ |
|---|---:|---:|---:|
| $2,4,7$ | 208,000 | 76,800 | 208,000 |
| $16,4,7$ | 1,664,000 | 4,915,200 | 4,915,200 |

The constants give sufficient cutoffs. The [separate transport argument](../two-run/critical-function/07-search-transport.md) handles unbounded scores using other estimates and external checks. The Lean proof here uses only the finite row recursion, the fixed-weight estimate and the reference polynomials.

<a name="finite"></a>

## 1. What stays finite as the weight changes?

Let $j$ be the least odd integer at least $K$. Suppose $J\ge j$, so the band contains both scores used to approach the reference. [`Patterns.Weighted.Uniform.search`](Patterns/UniformSearch.lean) takes the minimum of the reference and the positive-center values at the [selected integer lengths](IntegerSearch.md#search). It gives the exact infimum in the band and retains every attaining center. [`Patterns.Weighted.Uniform.smaller`](Patterns/UniformSearch.lean) gives the same guarantees with the smaller bound at the current weight.

The column set is fixed. The selected lengths can move with $z$. Counting every split, [`Patterns.Weighted.Uniform.search_count`](Patterns/UniformCount.lean) and [`Patterns.Weighted.Uniform.band_count`](Patterns/UniformCount.lean) bound the numbers of candidates and winners, respectively, at **each** weight by

$$
\begin{aligned}
&4B^2J\big(\max\{1+(J+2)B,2J+2\}+2(4(J+1)-2)\big),\\
&4B^2J\big((J+2)B+2(J+1)\big).
\end{aligned}
$$

Even for the unrestricted infimum, the second bound counts all winners with $k\le J$ by [`Patterns.Weighted.Uniform.global_count`](Patterns/UniformCount.lean). For any sequence with $G\le D$ and $p\to\infty$, [`Patterns.Weighted.Uniform.score_diverges`](Patterns/UniformCount.lean) forces $k\to\infty$ even if the weights also diverge.

[One fixed list of lengths](Ray.md) suffices throughout the first-order cap. For sufficiently large weights even the set of winning tuples stops changing.

<a name="product"></a>

## 2. Why the error is linear in the weight

Write $A,B_1,C$ for the counts at the three consecutive scores and use a subscript zero for the activity-zero counts $A_0,C_0$. For this part put $m=k+3$. The key bound holds whenever $p\ge16m$,

$$
p^2(AC-A_0 C_0)\le 8704m^4 z B_1^2.
$$

Here is the finite argument behind [`Patterns.Weighted.Uniform.product`](Patterns/UniformWords.lean). For $F_{r,s}(a)$ use the [guarded binomial row](Patterns/WeightedLimit.lean) with shift $a$, independent of the exponents. Start at $\binom{n-a}{s}$, interpreted as zero for $a>n$. A single step sums over shifts from $1$ to $p$, with an extra boundary term at the first step. A dimer consumes two steps and shifts by $p$ at cost $z$. The three entries start at $r,s\le k$ and each increment raises both indices by one.

1. **Mark one dimer.** Every term absent at zero activity has such a mark. [`Patterns.Weighted.Uniform.delete`](Patterns/UniformDelete.lean) bounds the difference in row $r+2$ by $(r+1)z F_{r,s}(a+p)$. All other dimers keep their weights.
2. **Reserve room for all possible dimers.** Write $N=n-a-\lfloor r/2\rfloor p$. For $N\ge p$, [`Patterns.Weighted.Uniform.row_change`](Patterns/UniformReserve.lean) and [`Patterns.Weighted.Uniform.half`](Patterns/UniformShifts.lean) keep at least half the row after a shift of at most $N/(4m)$. Retain $\lfloor p/(8m)\rfloor$ single steps and $\lfloor N/(8m)\rfloor$ terms of the Pascal sum. Their [rectangle](Patterns/UniformRectangle.lean) gives $npA\le512m^3B_1$. At zero activity we need only $n-a\ge p$ for $npA_0\le512m^3B_1$.
3. **Choose where to put the mixed term.** Write $X=A-A_0$ and $Y=C-C_0$. The [two expansions](Patterns/UniformProduct.lean) use different short-shift bounds. In both cases $pY\le mznB_1$. When $n-a<p$ there is no dimer contribution.

| Available length | $AC-A_0C_0$ | Other bounds used |
|---|---|---|
| $N\ge p$ | $XC_0+AY$ | $p^2X\le16mzA,\quad C_0\le npB_1$ |
| $N<p\le n-a$ | $XC+A_0Y$ | $p^4X\le4096mzB_1,\quad C\le mnpB_1,\quad n\le mp$ |

[Two or four shifts](Patterns/UniformReplace.lean) give the estimates on $X$. The bound on $C$ in the second row follows by [induction after a dimer](Patterns/UniformShort.lean). The product argument never divides by a count. The middle count is nondecreasing in the weight, with unchanged positive support for $p\ge2$. Dividing now gives [`Patterns.Weighted.Uniform.fall`](Patterns/UniformGap.lean),

$$
G(z)\ge G(0)-8704m^5 z/p^2.
$$

<a name="odd"></a>

## 3. Comparing with the reference

Put $t=z/P^2$. If $t\le L(L+1)$, the second term of the maximum ensures $32m^2z\le p$. Apply the [fixed-weight bound](LongPattern.md). Otherwise the [paired recurrence](Patterns/UniformOdd.lean) gives, for $0\le l\le L$,

$$
tC_{2l}(t)\le(t+l(l+1))t^l,\qquad C_{2l+1}(t)\le2(l+1)t^l.
$$

Thus $t^j/C_j(t)^2\ge t/(j+1)^2$. If $j>k$, then $j=k+1\ge3$ and $t>2$. The change from $Q_j$ to $Q_k$ costs at most a sixth of this drop in the odd gap. [`Patterns.Weighted.Uniform.drop`](Patterns/UniformReference.lean) and [`Patterns.Weighted.Uniform.slope`](Patterns/UniformSlope.lean) give

$$
D_K(t)\le Q_k-\frac{5t}{6(j+2)}
\le Q_k-8704m^5 z/p^2.
$$

The last step uses $j+2\le m$, $p\ge104m^3P$ and $5\cdot104^2\ge6\cdot8704$. At zero weight the fixed-weight theorem gives $G(0)\ge Q_k+1/(3n)$. Combining the inequalities proves the claimed margin.
