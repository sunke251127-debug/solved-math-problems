# The last interval depends only on the two cutoffs

[中文](Recovery.zh-CN.md) · [First-order root](Axis.md) · [Six crossings](Slope.md#six) · [Finite scan](Space.md) · [Lean examples](RecoveryTest.lean)

<a name="rule"></a>
## 1. The exact rule for every bounded score band

Let $P,K\ge1$, let $j$ be the smallest odd score at least $K$, and choose **any** $J\ge j$. Test $G\ge D$ for all orientations, splits, $p\ge P$, word lengths and supported centers with $K\le k\le J$. The test passes for every sufficiently large real weight exactly when

$$
 j\le P,\qquad (P,K)\notin\{(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)\}.
$$

When this holds, all the inequalities are eventually **strict** at once. The reference can still be approached along longer and longer words. Otherwise one fixed center with $k\le j$ fails permanently. The onset may depend on $J$.

| Question | Lean |
|---|---|
| Which bands recover, with every finite comparison strict? | [`Patterns.Weighted.Recovery.recovery_iff`](Patterns/RecoveryClassification.lean) · [`Patterns.Weighted.Recovery.strict`](Patterns/RecoveryClassification.lean) |
| When is a single permanent witness possible, even with no score bound? | [`Patterns.Weighted.Recovery.fixed_iff`](Patterns/RecoveryClassification.lean) · [`Patterns.Weighted.Recovery.witness`](Patterns/RecoveryClassification.lean) |
| Can one skip the finite scan? | [`Patterns.Weighted.Recovery.closed_form`](Patterns/RecoveryDecision.lean) · [`Patterns.Weighted.Recovery.band_independent`](Patterns/RecoveryDecision.lean) |

For example, at $P=7$ the answers for $K=4,5,6,7$ are **no, yes, no, yes**. The function `Recovery.returns` gives `true` for recovery. The [scan](Space.md#test) gives `true` for an obstruction. Their bits are complementary. At $(381289,116)$ the short test works for every $J\ge117$ without enumerating a single word.

<a name="positive"></a>
## 2. A direct bound for positive middle degree

Suppose $j\le P$. By the [full-degree bound](Ratio.md#length) and [two remaining lengths](Space.md#strips), a permanent failure must have

$$
 q=r-2m\ge3,\quad N=q+m,\quad T=s+q\ge2N-1,\quad b=p-4+v\ge2,\quad v\in\{0,1\}.
$$

Here $m$ is the middle degree and $r=k+\rho,\ s=k+d$ are the shifted row indices. Put $E(T,b)=\binom{T+b}T$, $F(T,b)=(T+1)(T+2)E(T,b)$. Write $L,M,R$ for the three leading counts. Pascal's identity gives the [bounds](Patterns/RecoveryBracket.lean)

$$
 L\le\binom{N-2}{m+1}(T-3)^v,\quad
 M\ge\binom{N-1}m E(T,b),\quad R\le\binom{N+1}m E(T+2,b-2).
$$

If $m\ge1$, then $N\ge4$. The two inequalities $2(k+1)\le(N+2)(m+1)$ and $(q-1)(q-2)N(N-1)\le(N-2)(N-3)q(q+1)$ give a bound depending only on $N$ by [`Patterns.Weighted.Recovery.slots`](Patterns/RecoverySlots.lean). It suffices to show

$$
 \frac{(N+2)(N-2)(N-3)(N+1)}{2(N-1)^2}\,
 (T-3)(b+3)^2(b+5)b(b-1)<4F(T,b).
$$

At $T\ge7$ the ratio $(T-3)/F(T,b)$ is nonincreasing. From $b=5$ the ratio of the two sides is also nonincreasing in $b$. This leaves only $T=2N-1$ and $b=2,3,4,5$. Write $N=4+x$, clear the denominator and multiply by $b!$. The four differences have strictly positive coefficients, starting at $205248,1244160,10575360,124047360$. The [polynomial identities](Patterns/RecoveryInitial.lean) use the variable $x$ throughout.

Therefore $(k+1)LR(j+2)P^2<4M^2$ in every positive degree, including at the six exceptional pairs. [`Patterns.Weighted.Recovery.positive`](Patterns/RecoveryPositive.lean) · [`Patterns.Weighted.Recovery.positive_strip`](Patterns/RecoveryBracket.lean)

<a name="flat"></a>
## 3. The only possible fixed witnesses have degree zero

[`Patterns.Weighted.Recovery.two_lengths`](Patterns/RecoveryWitnesses.lean) gives at most two remaining lengths per column when $j\le P$, even at exceptional pairs. At either length the middle count is constant at **every** nonnegative weight. The [complete list](Permanent.md#list) reduces this further to one length with $p=P$, $k\le14$ and $n\le30$.

Continue with $j\le P$ and exclude the six pairs. For $m=0$ the denominator comparison is $F(T,b)$ with $T=2k$ or $2k+1$. For $k\ge3$ put $a=(k-2)(2k-3)$. In the odd case the left coefficient may increase from $a$ to $a+k-1$. The exact change in $F$ absorbs it except at $k=3,b=2$, checked directly. Score two has a [separate bound](Patterns/RecoveryFlat.lean).

$$
 (k+1)a C(k,b)b(b-1)<4F(2k,b),\qquad
 C(k,b)=\begin{cases}
 125& b=2,\\
 180& b=3,\\
 49(k+2)& b=4,\\
 (k+3)(b+3)^2& b\ge5.
 \end{cases}
$$

For $v=1$ the ceiling uses $j\le3$ at $P\le6$ and $j\le k$ at $P=7$. For $v=0$ the left count loses a factor of $2k-3$, enough to cover the larger pattern parameter. These bounds are [strict](Patterns/RecoveryZero.lean), so a slope tie cannot add an exceptional pair.

[`Patterns.Weighted.Recovery.flat_bound`](Patterns/RecoveryFlat.lean) · [`Patterns.Weighted.Recovery.odd_bound`](Patterns/RecoveryFlatOdd.lean) · [`Patterns.Weighted.Recovery.zero_strip`](Patterns/RecoveryZero.lean)

<a name="tail"></a>
## 4. Which step still needs a high-score estimate?

For strict recovery at **all** scores, [`Patterns.Weighted.Recovery.strict_tail_iff`](Patterns/RecoveryEscape.lean) identifies the extra obstruction. In addition to the parameter rule, one must rule out a sequence with $z\to\infty$, $k\to\infty$ and $G\le D$. Every fixed band has already been treated.

[`Patterns.Weighted.Recovery.valid_of_estimate`](Patterns/RecoveryTransfer.lean) is conditional on `Recovery.Estimate`, which uses the [separate high-score proof](../two-run/global-tail.md). It bounds the limit superior of $-G/z$ by zero at $P\ge2$ and by $2/3$ at $P=1$. These are strictly below $4/((j+2)P^2)$ in the recovery cases. The [two-interval theorem](../two-run/critical-function/25-axis.md) also needs control at intermediate weights.
