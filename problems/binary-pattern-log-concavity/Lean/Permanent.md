# Every fixed center that fails permanently

[中文](Permanent.zh-CN.md) · [Recovery rule](Recovery.md) · [Six crossings](Slope.md#six) · [Lean examples](PermanentTest.lean)

<a name="list"></a>
## 1. The complete list

Let $P,K\ge1$ and let $j$ be the first odd score at least $K$. Assume **$j\le P$**. Fix the two patterns, their orientation, the word length and the score. The middle count must be positive for a failure. Then the following three properties are equivalent.

1. At arbitrarily large weights the center fails, meaning $G<D$.
2. It fails at every sufficiently large weight.
3. It occurs in the table, with **$p=P$**, $k\ge K$ and **$n=T+P-3$**. All splits of the excess are allowed. Use $T=2k+1$ in I and IV and $T=2k$ in II and III.

| $(P,K)$ | I | II | III | IV | Centers |
|---|---|---|---|---|---:|
| $(5,4)$ | $5\le k\le12$ | $6\le k\le12$ | $4\le k\le14$ | $5\le k\le12$ | $204$ |
| $(5,5)$ | $5\le k\le12$ | $6\le k\le12$ | $5\le k\le14$ | $5\le k\le12$ | $198$ |
| $(6,4)$ | $4$ | — | $4\le k\le7$ | — | $35$ |
| $(6,5)$ | — | — | $5\le k\le7$ | — | $21$ |
| $(7,4)$ | — | — | $4$ | — | $8$ |
| $(7,6)$ | — | — | $6$ | — | $8$ |

The last column includes every split. An [independent check](../two-run/check_index.py) counts the original words by matching suffixes. At $p=P$ and the stated length it checks each split from $k=K$ through $15$, including the first score after the table. The proof that no larger score works is in [Section 2](#proof).

The two bits `(base,start)` in the [definition](Patterns/PermanentData.lean) are `(true,false)`, `(false,true)`, `(false,false)` and `(true,true)` in order. Take $(P,K)=(5,4)$. At $k=14$ only III remains and its word length is $30$. The score and length bounds are both sharp.

| What does Lean prove? | Declaration |
|---|---|
| Exact equivalence for one fixed center | [`Patterns.Weighted.Permanent.frequent_iff`](Patterns/PermanentClassification.lean) · [`Patterns.Weighted.Permanent.permanent_iff`](Patterns/PermanentClassification.lean) |
| The two sharp bounds | [`Patterns.Weighted.Permanent.Listed.scores`](Patterns/PermanentList.lean) · [`Patterns.Weighted.Permanent.Listed.short`](Patterns/PermanentSharp.lean) · [`Patterns.Weighted.Permanent.sharp`](Patterns/PermanentSharp.lean) |
| A single algebraic crossing on the entire nonnegative axis | [`Patterns.Weighted.Permanent.Listed.line`](Patterns/PermanentLine.lean) · [`Patterns.Weighted.Permanent.crossing_iff`](Patterns/PermanentClassification.lean) |

For every listed center there is a unique algebraic $t>1$. At nonnegative weights it lies strictly above the reference before $t$, equals it at $t$, and fails strictly after $t$. This identifies a contact for that center. A different center may already have failed earlier. See the [comparison of all contacts on this list](Champion.md#first) and the [eventual minimum](Champion.md#last).

<a name="proof"></a>
## 2. Why the list stops at fourteen

The [degree argument](Recovery.md#positive) leaves only a constant middle count and two possible lengths. [The shorter length never works](Patterns/PermanentReduce.lean). At the longer one put $b=p-3$ and let $L$ be the coefficient of $z$ in the left count. The right count is constant. With $T$ as above, the gap is an affine function of $z$ with negative slope of magnitude

$$
 \frac{(k+1)L\,b(b-1)}{(T+1)(T+2)\binom{T+b}{T}}.
$$

The four possibilities for $L$ in order are $(k-2)(2k-3)+k-1$, $(k-2)(2k-5)$, $(k-2)(2k-3)$ and $(k-2)(2k-2)$. The [boundary contribution](Patterns/PermanentCounts.lean) is needed in both I and II. A rate of at least $4/((j+2)P^2)$ requires $p=P$ by the [comparison for wider patterns](Patterns/PermanentCut.lean).

For $P=5,6,7$ bound $(j+2)P^2$ by $175,252,441$, respectively. Use the [comparison with the even total](Patterns/PermanentCut.lean) and multiply by $b!$. Starting at $k=15,8,7$ respectively, [three polynomial identities](Patterns/PermanentHigh.lean) give positive coefficients in the excess score. Their constant terms are $5056,747792,14618880$. The [remaining integer tests](Patterns/PermanentSigns.lean) are strict in both directions. There are no slope ties in this comparison.

<a name="tail"></a>
## 3. How the quantifiers change

For each fixed $J\ge14$, [`Patterns.Weighted.Permanent.stable`](Patterns/PermanentClassification.lean) identifies **all** eventual failures with the same table. For a smaller score bound retain just its rows with $k\le J$. The starting weight may depend on $J$.

Write `High P K J` when every supported center of score $k>J$ passes strictly beyond a single weight threshold. By [`Patterns.Weighted.Permanent.fourteen`](Patterns/PermanentTransfer.lean), existence of any such $J$ implies that $14$ works. [`Patterns.Weighted.Permanent.thirteen`](Patterns/PermanentSharp.lean) gives an example that rules out a universal bound of $13$.

[`Patterns.Weighted.Permanent.all_of_estimate`](Patterns/PermanentTransfer.lean) gives simultaneous stabilization with **no score limit** under `Recovery.Estimate`. The [high-score estimate](../two-run/global-tail.md) is a separate mathematical input. The fixed-center classification and the sharp bounds above do not use it.
