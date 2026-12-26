# Testing the two-interval property at returns

[中文](LocalAxis.zh-CN.md) · [Lean index](README.md#critical) · [Literal model](Axis.md) · [Bounding the columns](Bulk.md) · [Full argument in Chinese](../two-run/critical-function/25-axis.md)

**When is a second interval needed?** Follow the weights from zero. After an open gap of invalid weights, the first weight that passes every comparison starts a new component. Lean proves for all positive integers $P,K$ that at most two intervals is equivalent to at most one return. An isolated valid point counts as a return.

[When a finite table exists](#table) · [Testing each point](#probe) · [Ruling out a third interval](#transfer) · [Reproduction](#check)

Let $E$ be the closed set of valid weights on the nonnegative axis. It contains $[0,1]$. At a weight in $E$, every supported finite center satisfies $G\ge D$. Write

$$
R(S)=\{t\in S:\exists\,0\le a<t,\ (a,t)\cap S=\varnothing\}.
$$

[`Patterns.Weighted.LocalAxis.returns_iff`](Patterns/LocalShape.lean) works for every closed set on this axis containing the unit interval. If a gap is followed by a valid weight, take the first point of the closed set to the right of a point in that gap. [`Patterns.Weighted.LocalAxis.initial_iff`](Patterns/LocalShape.lean) gives the one-interval test $R(E)=\varnothing$.

<a name="table"></a>

## When does a finite table exist?

Let $j$ be the first retained odd score. Write $C$ for the range permitted by the first correction. When $j>P$, this is $C=[0,W]$, with $W$ the [unique positive first-order root](Axis.md). Otherwise $C=[0,\infty)$. Let $F_N(z)$ mean that some center with word length $n\le N$ has positive support and $G<D$. A correct table on $S$ satisfies

$$
\forall z\in S,\qquad z\in E\quad\Longleftrightarrow\quad z\in C\ \land\ \neg F_N(z).
$$

**Detection condition.** Consider either side of any valid point. If invalid weights in $C$ come arbitrarily close on this side, some such failures recur with both pattern parameter $p$ and score $k$ bounded. The bound may depend on the point and the side. The word lengths are unrestricted. Lean proves the following equivalences and implications.

| Setting | Lean conclusion |
|---|---|
| Any positive integers $P,K$ | [`Patterns.Weighted.LocalAxis.compact_iff`](Patterns/LocalCompact.lean) makes detection equivalent to having a correct table on every compact set. |
| Also $j>P$ | [`Patterns.Weighted.LocalAxis.global_iff`](Patterns/LocalCompact.lean) makes detection equivalent to a single table on the whole axis. |
| A whole-axis table is given | [`Patterns.Weighted.LocalAxis.Table.pieces`](Patterns/LocalPieces.lean) gives finitely many algebraic cuts. Truth is constant on each open cell and tested separately at each cut. |
| A finite reduction of the optimum is given | [`Patterns.Weighted.LocalAxis.Rectangles.detects`](Patterns/LocalApplications.lean) derives detection from the [strict improvement of violations outside a finite rectangle](Bulk.md#columns). |

**The left side of the root is crucial.** Near any valid $t$, [`Patterns.Weighted.LocalAxis.strict_near`](Patterns/LocalUniform.lean) gives strict passage for all sufficiently long words with bounded $p,k$ when $z\ne t$ and $z\in C$. It applies even at $t=W$ with zero second correction. Multiply the difference between the target column and its limit by $n$. This quantity is nonnegative at the valid root and has strictly negative slope in the weight near it, as shown in [`Patterns.Weighted.LocalAxis.strict_root`](Patterns/LocalRoot.lean). As a result, [`Patterns.Weighted.LocalAxis.witness`](Patterns/LocalWitness.lean) extracts a single finite center from recurring bounded columns. It ties at the point and fails throughout a short interval on that side.

[`Patterns.Weighted.LocalAxis.unbounded_iff`](Patterns/LocalTrace.lean) describes the remaining possibility. At a return with no such fixed witness, both $n$ and $\max(p,k)$ tend uniformly to infinity over all failing centers as the point is approached from the left.

<a name="probe"></a>

## How to check a given table

1. **List the candidates.** Keep supported centers with $n\le N$, $p+2\le n$, and $k\le 2n$. One split per orientation suffices by [`Patterns.Weighted.LocalAxis.cuts_iff`](Patterns/LocalSplit.lean) and [`Patterns.Weighted.LocalAxis.bounded_iff`](Patterns/LocalSplit.lean). Let $A_N$ be the union of all nonnegative weights with $G(t)=D(t)$ in these tests. Keep ties even where another test fails.
2. **Choose one rational number on the left.** For each $t\in A_N$, take $0<q_t<t$ with $[q_t,t)$ disjoint from $A_N$. This is always possible by [`Patterns.Weighted.LocalAxis.probes`](Patterns/LocalProbe.lean). By [`Patterns.Weighted.LocalAxis.Probe.failure`](Patterns/LocalProbe.lean), $F_N$ is constant on this interval. Any change of sign would force an actual equality.
3. **Mark the returns.** Retain only the points $t$ satisfying the following condition. On a window $[0,U]$, require $t\le U$ as well.

$$
t\in C,\qquad \neg F_N(t),\qquad F_N(q_t).
$$

[`Patterns.Weighted.LocalAxis.Table.probe_iff`](Patterns/LocalFinite.lean) identifies these marks with the returns. [`Patterns.Weighted.LocalAxis.Table.test`](Patterns/LocalFinite.lean) applies when $U\ge1$ and [`Patterns.Weighted.LocalAxis.Table.full_test`](Patterns/LocalFinite.lean) to the whole axis. **At most one mark is equivalent to at most two closed intervals.** No passage to the right is required, so isolated points and right endpoints count. For instance, $E=[0,1]\cup\{2\}$ has $R(E)=\{2\}$, while the window ending at $1$ has no marks.

| Bound | Reason |
|---|---|
| At most $8N^3$ comparisons | [`Patterns.Weighted.LocalAxis.test_count`](Patterns/LocalCount.lean) records two orientation bits, the pattern parameter, the word length and the score. |
| $\#A_N\le24N^3(2N+1)$ | [`Patterns.Weighted.LocalAxis.cuts_count`](Patterns/LocalCount.lean) uses the bound of [at most $3(k+1)$ ties per center](Contacts.md#bounds). |
| $t>1$ and $t$ algebraic | [`Patterns.Weighted.LocalAxis.cuts_algebraic`](Patterns/LocalCuts.lean) holds for all candidates. For $P\ge2$ the degree is less than $N$ by [`Patterns.Weighted.LocalAxis.cuts_degree`](Patterns/LocalCuts.lean). |

These bounds count comparisons and weights. A proof that the table is correct on the chosen domain is a prerequisite. The theorem supplies neither a practical length cutoff in general nor an implementation of algebraic root isolation.

<a name="transfer"></a>

## Ruling out new returns

For $1\le P\le55$, keep the original $D$ and form $S=C\cap E_+$ using only actual centers with $p\ge55$ in $E_+$. Then $E\subseteq S$. [`Patterns.Weighted.LocalAxis.two_intervals`](Patterns/LocalTwo.lean) proves at most two intervals from the following three inputs.

| Input | Required comparison |
|---|---|
| [Long subfamily](Patterns/AxisRecovery.lean) | Within $C$, either every weight belongs to $E_+$ or membership is given by $z\le u$ or $v\le z$ with $0<u<v$. |
| [Short contacts](Patterns/LocalRestore.lean) | Only check $t\in E$. Each fixed tying center with $p<55$ passes sufficiently close to the left. The neighborhood may depend on the center. |
| [High scores](Patterns/LocalRestore.lean) | For each $t\in E$ and each fixed $P\le p<55$, all sufficiently high scores pass on $S$ close enough to the left. |

[`Patterns.Weighted.LocalAxis.no_new_return`](Patterns/LocalRestore.lean) proves that the last two inputs imply $R(E)\subseteq R(S)$. In the gap case, [`Patterns.Weighted.LocalAxis.return_iff`](Patterns/LocalTwo.lean) gives a second component exactly when $v\in E$, and it must start at $v$. This route determines the number of components and the return. The [original factorization](Axis.md#reduction) also describes the initial segment that clips the long subfamily.

**With only the first two inputs**, [`Patterns.Weighted.LocalAxis.counterexample`](Patterns/LocalObstruction.lean) shows that a third interval would force failures for a fixed $p<55$ arbitrarily close to a new return from the left. Scores and word lengths of all nearby failures must tend to infinity. The [density bound](Bulk.md#side) gives a further necessary condition under a high-score estimate. The analytic inputs remain separate proof obligations.

<a name="check"></a>

## Reproduction

The [focused tests](LocalAxisTest.lean) cover isolated points, empty candidate lists, the whole-axis criterion and diverging shortest failures. The [axiom audit](README.md#what-the-audit-checks) covers the public theorems.

~~~sh
lake build
lake env lean LocalAxisTest.lean
lake env lean BulkTest.lean
lake env lean InventoryTest.lean
python3 -B -E -S -X utf8 ../two-run/check_index.py
~~~
