# Two finite tables for the two-interval question

[中文](FiniteAxis.zh-CN.md) · [Model](Axis.md#model) · [Short words](ShortWords.md) · [Testing a known cutoff](LocalAxis.md#probe) · [Proof index](README.md#critical)

**Equivalence proved in Lean.** Fix positive integers $P,K$. A weight $z$ is valid if all supported centers with pattern parameter $p\ge P$, center score $k\ge K$ and any word length $n$ satisfy $G\ge D$. Call the valid set $E$. Take integers $0\le M\le N$. Look for the following alternation on $[0,U]$.

| $0\le a<b<c<d\le U$ | Which table? | Condition |
|---|---|---|
| $a,c$ | Lengths through $M$ | Each has a strictly failing center. The witnesses may differ |
| $b,d$ | Lengths through $N$ | Neither has a strictly failing center |

Write $A(P,K,M,N,U)$ for the existence of such a quadruple. [`Patterns.Weighted.FiniteAxis.criterion`](Patterns/FiniteAxisCriterion.lean) gives the following test, with $\#\pi_0$ denoting the number of connected components.

$$
 \#\pi_0(E)\le2
 \quad\Longleftrightarrow\quad
 \forall M\ \exists N\ge M,\quad \neg A(P,K,M,N,M).
$$

**The quantifiers matter.** Both tables use only finite words. No uniform length bound is assumed. If $E$ has a third component, [`Patterns.Weighted.FiniteAxis.persists`](Patterns/FiniteAxisCriterion.lean) gives an alternation for every sufficiently large $M$ and every $N$. The converse uses compactness and finite sampling. [`Patterns.Weighted.FiniteAxis.clears`](Patterns/FiniteAxisCriterion.lean) even lets $U$ vary independently of $M$. A successful test at fixed $M,N$ certifies that test alone. The [full argument](../two-run/critical-function/25-axis.md) still uses external analysis and interval certificates.

<a name="box"></a>

## 1　The finite parameter range

At a supported center with $G\le D$, the extra pattern must fit inside the word and the count at score $k+1$ must be positive. [`Patterns.Weighted.FiniteAxis.upper_row`](Patterns/FiniteAxisSupport.lean), [`Patterns.Weighted.FiniteAxis.short_support`](Patterns/FiniteAxisSupport.lean) and [`Patterns.Weighted.FiniteAxis.triangle`](Patterns/FiniteAxisTriangle.lean) give the stronger constraints

$$
 p+2\le n,\qquad
 \begin{cases}
 3(k+1)\le2n & p=1,\\
 2(k+1)\le n,\quad 2k+p\le n+4 & p\ge2.
 \end{cases}
$$

The last constraint follows from [`Patterns.Weighted.FiniteAxis.row_const`](Patterns/FiniteAxisTriangle.lean). One extra hit replaces two ordinary steps by a displacement of size $p$. If even the lowest neighbor $k-1$ cannot accommodate this replacement, all three counts agree with their zero-weight values and the comparison is strict. By [`Patterns.Weighted.FiniteAxis.Mixed.small`](Patterns/FiniteAxisUniversal.lean) it suffices to enumerate

$$
 1\le P\le M-2,\qquad
 1\le K\le
 \begin{cases}
 \lfloor 2M/3\rfloor-1 & P=1,\\
 \min\{\lfloor M/2\rfloor-1,\lfloor (M+4-P)/2\rfloor\} & P\ge2.
 \end{cases}
$$

Write $B_M$ for this set of pairs. A pair of tables clears the test if there is no alternation for any parameter pair. By [`Patterns.Weighted.FiniteAxis.universal_iff`](Patterns/FiniteAxisUniversal.lean) and [`Patterns.Weighted.FiniteAxis.universal_counts`](Patterns/FiniteAxisUniversal.lean), the conjecture for all parameters is equivalent to finding, for each $M$, **one common** $N\ge M$ that clears all of $B_M$. By [`Patterns.Weighted.FiniteAxis.Cleared.mono`](Patterns/FiniteAxisUniversal.lean) the test stays clear on decreasing $M$ or increasing $N$. By [`Patterns.Weighted.FiniteAxis.cofinal`](Patterns/FiniteAxisUniversal.lean), an unbounded sequence of successful sizes suffices.

<a name="sample"></a>

## 2　Why sampling preserves singletons

Fix $P,K$. Let $F_L$ be the set of weights with a strict failure through length $L$. On the positive axis the support is constant. Clearing positive denominators gives integer polynomial sign tests. Each center has an open failure set. Contact candidates are the equality points for individual centers. See the [contact count](LocalAxis.md#probe).

1. Immediately left of each contact in the $M$ table, take one positive rational separated from the contact by no other candidate. Retain only failures.
2. Test the contacts of the $N$ table at the contacts themselves. Retain passing points at most $U$.
3. For each retained rational, select the first retained passing point to its right, if one exists. The distinct selected points form the marked set $R_{M,N}(U)$.

By [`Patterns.Weighted.FiniteAxis.sample_iff`](Patterns/FiniteAxisPairs.lean) and [`Patterns.Weighted.FiniteAxis.marks_eq`](Patterns/FiniteAxisSlots.lean), the same set is obtained by taking open components of $F_N$ that meet $F_M$ and have right endpoint at most $U$, then marking their right endpoints. Two open intervals that only touch leave a passing singleton. For $(1,\sqrt2)\cup(\sqrt2,3)$ both right endpoints matter. [`Patterns.Weighted.FiniteAxis.marks_iff`](Patterns/FiniteAxisMarks.lean) and [`Patterns.Weighted.FiniteAxis.marks_bound`](Patterns/FiniteAxisSlots.lean) give

$$
 \neg A(P,K,M,N,U)\ \Longleftrightarrow\ |R_{M,N}(U)|\le1,\qquad
 |R_{M,N}(U)|\le24M^3(2M+1).
$$

<a name="limit"></a>

## 3　Why the comparison length grows first

With $M,U$ fixed, increasing $N$ can merge gaps or move a mark past the horizon. The count cannot increase. With $N$ fixed, increasing $M$ or $U$ cannot reduce it. See [`Patterns.Weighted.FiniteAxis.fewer`](Patterns/FiniteAxisMonotone.lean) and [`Patterns.Weighted.FiniteAxis.more`](Patterns/FiniteAxisMonotone.lean).

A return is a point $t\in E$ with a nonempty interval of failure immediately to its left. Retain the genuine returns up to $U$ whose preceding gaps already contain a failure in the $M$ table. By [`Patterns.Weighted.FiniteAxis.exact_count`](Patterns/FiniteAxisExact.lean) every sufficiently large $N$ gives their exact count. For each $\varepsilon>0$, [`Patterns.Weighted.FiniteAxis.positions`](Patterns/FiniteAxisPositions.lean) eventually gives an order-preserving bijection, with the mark for $t$ in $(t-\varepsilon,t]$.

The key is [`Patterns.Weighted.FiniteAxis.probe_intervals`](Patterns/FiniteAxisExact.lean). If the closed interval between two fixed rational failures contains no valid weight, finitely many neighborhoods of failure cover it. Applying this to every pair of probes and to the final endpoint prevents a temporary success from indefinitely splitting a single genuine gap.

| Desired property | For every $M$ can one find $N\ge M$ with | Theorem |
|---|---|---|
| A single interval | $R_{M,N}(M)=\varnothing$ | [`Patterns.Weighted.FiniteAxis.initial_criterion`](Patterns/FiniteAxisCount.lean) |
| At most two intervals | $\lvert R_{M,N}(M)\rvert\le1$ | [`Patterns.Weighted.FiniteAxis.count_criterion`](Patterns/FiniteAxisMarks.lean) |
| At most $r$ returns | $\lvert R_{M,N}(M)\rvert\le r$ | [`Patterns.Weighted.FiniteAxis.count_all`](Patterns/FiniteAxisCount.lean) |

For finitely many genuine returns, [`Patterns.Weighted.FiniteAxis.eventually_exact`](Patterns/FiniteAxisCount.lean) gives their eventual count by taking $N$ sufficiently large first, then increasing $M$. For infinitely many, [`Patterns.Weighted.FiniteAxis.unbounded`](Patterns/FiniteAxisCount.lean) shows that every fixed bound is eventually exceeded.

<a name="check"></a>

## 4　Reproduce a finite range

Run the [Lean test](FiniteAxisTest.lean) from this directory, then run the independent standard-library Python checks in [critical-function](../two-run/critical-function/README.md).

~~~sh
lake build
lake env lean FiniteAxisTest.lean
cd ../two-run/critical-function
python3 -B -E -S -X utf8 check_alternation.py
python3 -B -E -S -X utf8 alternation.py 1 2 8 8 --upper 14 --details
python3 -B -E -S -X utf8 universal_tables.py 24
~~~

The four integers in the [single-pair check](../two-run/critical-function/alternation.py) are $P,K,M,N$. The default horizon is $M$. The [shared calculation](../two-run/critical-function/universal_tables.py) starts at $M=N$. Use `--through` to allow a larger comparison length. [`Patterns.Weighted.FiniteAxis.monotone`](Patterns/FiniteAxisOrder.lean) permits reuse of comparisons. Passing a stronger reference allows weaker tests to be skipped.

| $M=N=U$ | Candidate pairs | Pairs with failures | Pairs with marks |
|---:|---:|---:|---:|
| 24 | 174 | 14 | 0 |
| 50 | 698 | 34 | 0 |
| 100 | 2,656 | 80 | 0 |
| 150 | 5,865 | 120 | 0 |

These rows are independent computations. The [root routines](../two-run/critical-function/interval_roots.py) use integer polynomials and rational isolating intervals, with exact tests for repeated roots and common endpoints. The [regression tests](../two-run/critical-function/check_alternation.py) also enumerate literal binary words. The Lean kernel separately proves the [all-weight result through length 15](ShortWords.md). The table gives no single-interval conclusion for unbounded word lengths.
