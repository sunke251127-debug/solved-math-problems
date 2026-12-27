# One finite table for a band of scores

[中文](ScoreBands.zh-CN.md) · [Counts and reference](Axis.md#model) · [Explicit pattern bound](LongPattern.md) · [Two-interval tests](LocalAxis.md) · [Proof index](README.md#critical)

The [all-weight pattern bound](Uniform.md) fixes a finite set of columns on the entire axis. Here we ask when the word lengths can also be fixed.

**Result.** Fix $P,K\ge1$ and let $j$ be the first odd score at least $K$. For scores $K\le k\le J$ with $j\le J$, one finite table suffices to find the infimum and test the reference as the weight varies in the ranges below. Only the center score is restricted. Both neighbors still use the original row. Neither pattern length nor word length has an initial bound.

| Parameters | Range for computing the infimum | Range for testing the reference |
|---|---|---|
| $j>P$ | All of $[0,W]$, including the first-order root | All of $[0,\infty)$, with failure above $W$ |
| $j\le P$ | Any prescribed $[0,U]$ | Any prescribed $[0,U]$ |

Here $W$ is the [first-order root](Axis.md#model) of the shortest descending pattern at score $j$. Write $C$ for the weights with nonnegative first correction, the closed interval in the first row or the whole nonnegative axis in the second row. Lean gives an [explicit bound](LongPattern.md) for the pattern parameter $p$ and proves existence of a common word-length bound $N$. This proof does not supply a numerical routine for finding $N$. A separate [selection rule at a given weight](IntegerSearch.md) finds all minimizers even to the right of the first-order root.

[Finite list](#compact) · [Ties](#ties) · [Extending to all scores](#all) · [Reproduction](#check)

<a name="compact"></a>

## 1　What the list computes

Let $\Gamma_J$ be the infimum of the original $G$ in the stated band, with four orientations, every $p\ge P$ and every split and word length. Write $D$ for the two-term reference. By [`Patterns.Weighted.LongPattern.sharp`](Patterns/LongPatternScores.lean), $\Gamma_J\le D$. The constant term comes from column limits at score $K$ with pattern length tending to infinity. The odd term comes from the shortest descending pattern at score $j$. When the first correction is negative, long words in that odd column already fail by [`Patterns.Weighted.LongPattern.window_cap`](Patterns/LongPatternScores.lean).

On any compact subset of $C$, [`Patterns.Weighted.LongPattern.compact_minimum`](Patterns/LongPatternMinimum.lean) gives a single $N$. When $j>P$, [`Patterns.Weighted.LongPattern.global_minimum`](Patterns/LongPatternMinimum.lean) applies to all of $C$. At each weight,

$$
\begin{aligned}
 \mathcal L_{J,N}
  &=\{c:\ P\le p,\ p+2\le n\le N,\ K\le k\le \min(J,2n)\},\\
 \Gamma_J(z)&=\min\big(\{D(z)\}\cup
  \{G_c(z):c\in\mathcal L_{J,N},\ b_{n,k}(z)>0\}\big).
\end{aligned}
$$

The list keeps all orientations and splits. The reference can be the sole term attaining this minimum, in which case the infimum need not be attained by a finite word. A word at or below the reference has room for the extra pattern and its score is at most twice its length. These facts account for the other two constraints in the list.

### Why the same length bound works

The explicit pattern bound leaves finitely many columns. Fix one of them and a weight $t\in C$. Within the column only word length can change. The orientation, split and score stay fixed.

1. If this column fails strictly at $t$, one finite word beats the column limit. By joint continuity in the weight and reciprocal length, the same word beats every sufficiently long word nearby by [`Patterns.Weighted.LongPattern.near_failure`](Patterns/LongPatternSelection.lean).
2. If the column passes at $t$, [local strictness in a single column](Patterns/LocalUniform.lean) rules out all long competitors near it at $z\in C,\ z\ne t$. At a first-order root the [strictly negative weight slope](Patterns/LocalRoot.lean) compares a long word with itself at the root. Only this column must pass. Other columns can fail.
3. It remains to consider $z=t$. At large lengths the difference is a rational function of $1/n$. After clearing denominators the numerator vanishes identically or has only finitely many zeros. Even an entire tail of ties needs only one representative for the minimum. This proves [`Patterns.Weighted.LongPattern.near_pass`](Patterns/LongPatternSelection.lean).

Take a finite subcover on the compact set and then a maximum over the remaining columns to obtain [`Patterns.Weighted.LongPattern.compact`](Patterns/LongPatternCompact.lean). For $t<1$ the proof uses [unit-interval strictness](Patterns/AxisWords.lean) directly. Weights to the right of a critical root lie outside $C$ and can have [infinitely many length switches](Turning.md).

<a name="ties"></a>

## 2　Contact weights and tied optimizers

By [`Patterns.Weighted.LongPattern.Retains.shorter`](Patterns/LongPatternList.lean), a competitor outside the list is either strictly beaten by a shorter word in the list or ties $D$ with a representative inside the list and has an entire tail of equalities with $D$ in its own column.

* **All tied minimizers are in the list.** In the second case [`Patterns.Weighted.LastShift.flat_failure`](Patterns/LastShiftWitness.lean) gives a shorter strict failure in that column, so this competitor cannot minimize. [`Patterns.Weighted.LastShift.compact_complete`](Patterns/LastShiftList.lean) and [`Patterns.Weighted.LastShift.cap_complete`](Patterns/LastShiftList.lean) apply to all positive integer parameters. [One step back in the large-length formula](IntegerSearch.md#constant) suffices without using the [certified second-order signs](Second.md#signs). [General nonvanishing of the second correction](../two-run/critical-function/04-rigidity.md) remains a separate proof outside Lean.
* Return to the validity set $E$ with **all scores allowed**. If a finite center at $k\le J$ ties the reference at $z\in E$, the center itself belongs to the list by [`Patterns.Weighted.LastShift.contacts_in_list`](Patterns/LastShiftList.lean). By [`Patterns.Weighted.LongPattern.ties_compact`](Patterns/LongPatternContacts.lean) and [`Patterns.Weighted.LongPattern.ties_count`](Patterns/LongPatternContacts.lean) there are only finitely many such weights in any compact set, at most $24N^3(2N+1)$. The count is of distinct weights. [`Patterns.Weighted.LongPattern.ties_global`](Patterns/LongPatternContacts.lean) covers the entire nonnegative axis when $j>P$.
* Hence if pairwise distinct valid contact weights converge to a finite value, any choice of corresponding equality centers must have scores tending to infinity by [`Patterns.Weighted.LongPattern.score_diverges`](Patterns/LongPatternContacts.lean).

<a name="all"></a>

## 3　Removing the score ceiling

Write $E_J=\{z\ge0:\Gamma_J(z)=D(z)\}$. By [`Patterns.Weighted.LongPattern.test_compact`](Patterns/LongPatternWindow.lean), membership on a bounded interval requires only $z\in C$ and the comparisons in the list. For $j>P$, [`Patterns.Weighted.LongPattern.test_global`](Patterns/LongPatternWindow.lean) and [`Patterns.Weighted.LongPattern.window_pieces`](Patterns/LongPatternWindow.lean) subdivide all of $E_J$ at finitely many real algebraic cuts, testing the cuts separately. For $j\le P$, [`Patterns.Weighted.LongPattern.window_local`](Patterns/LongPatternWindow.lean) gives the same result up to any real algebraic upper endpoint.

[`Patterns.Weighted.LongPattern.window_anti`](Patterns/LongPatternStable.lean) and [`Patterns.Weighted.LongPattern.valid_iff_windows`](Patterns/LongPatternScores.lean) give

$$
 E_{J+1}\subseteq E_J,\qquad E=\bigcap_{J\ge j} E_J .
$$

Using one $J$ to decide all scores needs an additional proof that this nested sequence stabilizes. On any compact set [`Patterns.Weighted.LongPattern.compact_iff_table`](Patterns/LongPatternStable.lean) proves this equivalent to existence of [one correct length table](LocalAxis.md#table). [`Patterns.Weighted.LongPattern.global_iff_table`](Patterns/LongPatternStable.lean) gives the equivalence on the whole axis when $j>P$. For an interval count alone, the nested intersection also provides information.

**Conditional result for the global minimum.** Given the [high-score estimate and strict improvement at low density](Bulk.md#columns), [`Patterns.Weighted.LongPattern.full`](Patterns/LongPatternFull.lean) extends the finite minimum formula to all scores throughout $C\cap[0,U]$, with simultaneous bounds $J,N$. [`Patterns.Weighted.LongPattern.full_cap`](Patterns/LongPatternFull.lean) uses all of $C$ when $j>P$. If $16U\le\max(16,P+2)^2$, [`Patterns.Weighted.LongPattern.full_small`](Patterns/LongPatternFull.lean) needs only the high-score estimate. [`Patterns.Weighted.LastShift.full_list`](Patterns/LastShiftList.lean) also retains every tied optimizer under these hypotheses.

<a name="check"></a>

## Reproduction

The [focused tests](ScoreBandsTest.lean) cover the full cap at $P=2,\ K=4,\ J=5$, arbitrary compact intervals at $P=7,\ K=4$, and both second-order signs at $P=2$ with $K=57,58$.

~~~sh
lake build
lake env lean ScoreBandsTest.lean
lake env lean LongPatternTest.lean
lake env lean InventoryTest.lean
python3 -B -E -S -X utf8 ../two-run/check_index.py
~~~
