# When can a minimizing word be arbitrarily long?

[中文](Cover.zh-CN.md) · [Analysis](../two-run/global-activity.md) · [Tests](CoverTest.lean) · [Finite tables](Ray.md)

Let $P,K\ge1$ and let $j$ be the first odd integer at least $K$. Fix $J\ge j$. Write $\Gamma_J(z)$ for the infimum of the [literal gaps](Axis.md) over all supported centers with $p\ge P$ and $K\le k\le J$. A winner is a finite center attaining the infimum. A tie counts as a win.

<a name="column"></a>
## 1　One list and one column

Pick any starting length $a\ge1$. There is **one finite list** $S$ for all $z\ge0$. Add the reference $D$ and just one column of longer words. In that column the base pattern is $10$, the extra pattern begins with $1$, and $p=P,k=j$. Call its gap at length $n$ the value $V_n$. Omitting unsupported entries, we have

$$
\Gamma_J(z)=\min\bigl(\{D(z)\}\cup\{G_c(z):c\in S\}\cup\{V_n(z):n\ge a\}\bigr).
$$

Every finite winner is in the list or that column. All splits in the column give the same support and gap at a common length. The reference may supply the minimum with no finite winner. The proof does not give a numerical size for the list.

* [`Patterns.Weighted.Cover.band_entries`](Patterns/CoverColumn.lean) · [`Patterns.Weighted.Cover.same_column`](Patterns/CoverColumn.lean)
* [`Patterns.Weighted.Cover.one_column`](Patterns/CoverCompact.lean) · [`Patterns.Weighted.Cover.tables_iff`](Patterns/CoverTables.lean)

<a name="root"></a>
## 2　Where to keep the long words

Let $E_J$ be the set where $\Gamma_J=D$. When $P<j$, let $W$ be the unique positive zero of the [first correction](../two-run/global-activity.md). The following tables preserve both the value and **every** tie.

| Condition | A fixed finite table suffices on |
|---|---|
| $j\le P$ | $[0,\infty)$ |
| $P<j,\ W\notin E_J$ | $[0,\infty)$ |
| $P<j,\ W\in E_J,\ u>W$ | $[0,W]\cup[u,\infty)$ |

In particular, if the lengths of a sequence of winners tend to infinity, then $P<j$, $W\in E_J$, and the weights tend to $W$ **from the right**. The weights need not be monotone. The orientation and indices eventually agree with the column in section 1. This necessary condition alone does not predict infinitely many switches. See the [separate test for the value](Ray.md#formula).

* [`Patterns.Weighted.Ray.whole_axis`](Patterns/RayCap.lean) · [`Patterns.Weighted.Cover.finite_of_miss`](Patterns/CoverTables.lean)
* [`Patterns.Weighted.Cover.off_right`](Patterns/CoverTables.lean) · [`Patterns.Weighted.Cover.long_winners`](Patterns/CoverSequences.lean)

<a name="continuity"></a>
## 3　Why continuity holds even at the root

At a positive weight a single supported center arbitrarily close to the infimum gives the local upper bound. For the lower bound, choose a number strictly below the infimum. Beyond the [uniform pattern cutoff](Uniform.md), every gap exceeds the reference. For the remaining finitely many columns, use the joint limit as weight varies and length tends to infinity. This gives a common neighborhood on which every long word stays above the chosen number. The short lengths follow by continuity and invariance of support. On $[0,1]$ the value equals the continuous reference.

The same argument distinguishes the only possible unbounded column. A limiting column has value at least $D$, while $\Gamma_J\le D$. A sequence of long winners can close this gap only at equality, forcing precisely the flags and indices in section 1.

* [`Patterns.Weighted.Cover.band_continuous`](Patterns/CoverContinuous.lean) · [`Patterns.Weighted.Cover.weak_target`](Patterns/CoverSeparation.lean)

<a name="all"></a>
## 4　What changes without the upper score bound?

At one weight, `Reduces` means each supported center with $k>J$ is strictly beaten by a supported center in the band. This is equivalent to preserving all lower bounds and every winner. The improving center need not have a bounded word length. Here are the assumptions used for unrestricted scores.

| Hypothesis | Consequence |
|---|---|
| `OnBounded` gives a common $J$ on each $[0,U]$, possibly depending on $U$. | The unrestricted infimum is continuous on $[0,\infty)$. [Bounded rectangles](LocalAxis.md) suffice. |
| `Recovery.Estimate` gives the [high-score bound](../two-run/global-tail.md) as $k,z\to\infty$. | One rational function and one fixed finite set of winners suffice at all sufficiently large weights. The set can be empty. |
| Both assumptions | One common $J$ on the whole axis (`Global`). |
| `Global` | Sections 1 and 2 transfer to all scores. The [finite validity test](Ray.md) also transfers. |

Only the last section needs these extra hypotheses. The analytic estimates are separate from the Lean implications. A finite subdivision by itself gives no bound of two on the number of intervals.

* [`Patterns.Weighted.Cover.reduces_iff`](Patterns/CoverScores.lean) · [`Patterns.Weighted.Cover.full_continuous`](Patterns/CoverFull.lean) · [`Patterns.Weighted.Cover.global_iff`](Patterns/CoverFull.lean)
* [`Patterns.Weighted.Cover.final_law`](Patterns/CoverLaws.lean) · [`Patterns.Weighted.Cover.final_winners`](Patterns/CoverLaws.lean) · [`Patterns.Weighted.Cover.envelope`](Patterns/CoverAll.lean)
* [`Patterns.Weighted.Cover.Global.long_winners`](Patterns/CoverAll.lean) · [`Patterns.Weighted.Cover.Global.test`](Patterns/CoverSearch.lean) · [`Patterns.Weighted.Cover.Global.obstruction`](Patterns/CoverLaws.lean)
