# When must the optimal length change infinitely often?

[中文](CriticalOrder.zh-CN.md) · [Model and reference](Axis.md#model) · [Integer search](IntegerSearch.md) · [Lean index](README.md#switches)

In the [example through score 7](IntegerSearch.md#example) with $P=2,K=4,z=35$, the first failure occurs at length $461$. The minimum gap occurs at length $913$. What happens to these lengths as the weight falls to a critical value? How many switches occur? What if a short word also touches the reference?

[Finite exceptions](#list) · [Switching criterion](#switch) · [Lengths and corners](#rates) · [All scores](#full) · [Checks](#check)

**Result.** In any fixed score band, infinitely many rational formulas can be necessary only on the right of a valid first-order root. There are two sources of values there, a fixed finite list and the minimum over a tail in direction IV. Compare their first failures and their minimum gaps separately. The Lean proofs allow tangencies at finite contacts and a vanishing second correction.

Fix positive integers $P,K$ and let $j$ be the first odd integer at least $K$. Keep all four directions, all $p\ge P$, all splits and every supported integer word length. Restrict the center score to $K\le k\le J$ with $j\le J$. Write $\Gamma_J$ for the infimum and $D$ for the reference. A center $d$ specifies a length, while a column allows that length to vary. A failure means $G_d<D$. A weight is valid when there are no failures.

[From the root to the entire axis](Ray.md#formula) gives the global criterion for one finite table and explains why the set of winners eventually stabilizes.

<a name="list"></a>

## 1　Separate the first failure from the minimum

Let $t>0$ be a root of the first correction in direction IV at $p=P,k=j$. This root exists exactly when $j>P$ and is unique. Initially suppose $\Gamma_J(t)=D(t)$. Let $F_J$ consist of centers that tie at $t$ and fail throughout some interval immediately to its right.

* [`Patterns.Weighted.CriticalOrder.early_table`](Patterns/CriticalOrderEarly.lean) places every such center in the integer search at weight $t$. [`Patterns.Weighted.CriticalOrder.search_iff`](Patterns/CriticalOrderContacts.lean) tests only that table and right-hand signs at its ties. Each individual comparison reduces to polynomial signs over the rationals. The right interval can depend on the center.
* Let $L(z)$ denote the first failing length in the target tail, $M(z)$ the smaller minimizing length there and $V(z)$ the minimum there. The tail consists of $n\ge N$ for a single cutoff $N$ chosen for the entire right interval.

On one sufficiently small right interval [`Patterns.Weighted.CriticalOrder.Switches.split`](Patterns/CriticalOrderEarly.lean) gives every failure, [`Patterns.Weighted.CriticalOrder.Split.least_iff`](Patterns/CriticalOrderEnvelope.lean) gives the minimum and [`Patterns.Weighted.CriticalOrder.Split.winners`](Patterns/CriticalOrderEnvelope.lean) retains ties between the groups.

$$
\begin{aligned}
\{d:G_d(z)<D(z)\}
 &=F_J\ \sqcup\ \{d:\mathrm{IV},\ p=P,\ k=j,\ n\ge L(z)\},\\
\Gamma_J(z)&=\min\big(\{V(z)\}\cup\{G_d(z):d\in F_J\}\big).
\end{aligned}
$$

If $F_J$ is nonempty, [`Patterns.Weighted.CriticalOrder.Split.first`](Patterns/CriticalOrderEnvelope.lean) locates the shortest failure there. Every member has length less than $L(z)$. If $F_J$ is empty, [`Patterns.Weighted.CriticalOrder.AtWeight.earliest`](Patterns/CriticalOrderFamily.lean) and [`Patterns.Weighted.CriticalOrder.AtWeight.winners`](Patterns/CriticalOrderFamily.lean) give the shortest failure and all optimizers. All splits of the target column have identical counts. Uniqueness of a length keeps every such split.

<a name="switch"></a>

## 2　How can we recognize infinite switching?

Infinite switching means that on no one-sided neighborhood can the infimum be selected pointwise from finitely many rational functions with real coefficients. Each selected denominator must be nonzero. The formula chosen may vary with the weight.

[`Patterns.Weighted.CriticalOrder.band_left`](Patterns/CriticalOrderLocation.lean) gives finite formulas to the left of every positive weight. [`Patterns.Weighted.CriticalOrder.right_location`](Patterns/CriticalOrderLocation.lean) restricts the right-hand possibility to a valid root as above. There [`Patterns.Weighted.CriticalOrder.Switches.infinite_iff`](Patterns/CriticalOrderCriterion.lean) gives the necessary and sufficient condition

$$
 \forall\delta>0\quad\exists z\in(t,t+\delta)\quad
                  \forall d\in F_J,\qquad V(z)<G_d(z).
$$

Strictness matters. If at every nearby weight some exception ties or beats the tail, one fixed center gives the minimum throughout a right interval. For infinite switching a single strict win in every neighborhood suffices. For every large integer length to win alone on an interval, [`Patterns.Weighted.CriticalOrder.Switches.beats_winners`](Patterns/CriticalOrderCriterion.lean) gives the sufficient condition of strict wins throughout a right interval. This is automatic when $F_J$ is empty.

**Why does one center suffice?** If the minimum is attained throughout a right interval, [`Patterns.Weighted.CriticalOrder.Literal.formulas_iff`](Patterns/CriticalOrderFormula.lean) holds for any fixed family of centers. For a proposed formula, every coincidence with a center that is not an identity is a root of a nonzero polynomial. Each polynomial has finitely many roots and the centers are countable, so every interval contains points avoiding all such exceptions. Choose [one representative](Patterns/JointRational.lean) per identity. Continuity recovers the exceptional weights. Polynomial comparisons then fix the order of the finite list. See [`Patterns.Weighted.CriticalOrder.global_formulas`](Patterns/CriticalOrderFormula.lean) for all scores.

<a name="rates"></a>

## 3　Integer switches and limits in the tail

This section only requires that the target column pass at every supported length at the root. From the [exclusion of constant tails](IntegerSearch.md#constant), [`Patterns.Weighted.CriticalOrder.positive_order`](Patterns/CriticalOrderSign.lean) proves that a first nonzero correction exists and is positive. Write it as $b/n^r$ and let $-a$ be the weight slope of the first correction coefficient. Lean indexes the order by $e=r-1$. Set

$$
 2\le r\le2(j+1),\qquad a,b>0,\qquad
 s=(z-t)^{1/e},\qquad H=(rb/a)^{1/e}.
$$

[`Patterns.Weighted.CriticalOrder.Leading.expansion`](Patterns/CriticalOrderExpansion.lean) compares length $n$ with the limit and then $n$ with $n+1$. Put $u=1/n$ and $v=u/(1+u)$. Divide the differences by $u$ and $u-v$, respectively. Each test has the exact form

$$
 u^e B(z,u)-(z-t)A(z,u),\qquad A(t,0)=a,\qquad B(t,0)\in\{b,rb\}.
$$

The two values of $B(t,0)$ are $b$ and $rb$, respectively. In the positive range take the positive $e$-th roots and compare $u B^{1/e}$ with $s A^{1/e}$. This gives a simple crossing. [`Patterns.Weighted.CriticalOrder.switches`](Patterns/CriticalOrderSwitches.lean) constructs both the first-failure thresholds $v_n$ and the switches $w_n$ between adjacent lengths. In the original weight, sufficiently near the root on its right,

$$
 \begin{aligned}
 L(z)&=\min\{n\ge N:v_n<z\},&
 M(z)&=\min\{n\ge N:w_n\le z\},\\
 sL(z)&\longrightarrow (b/a)^{1/e},&
 sM(z)&\longrightarrow H,\\
 \frac{M(z)}{L(z)}&\longrightarrow r^{1/e},&
 \frac{V(z)-D(z)}{s^r}&\longrightarrow-\frac{ea}{rH}.
 \end{aligned}
$$

On $(w_{n+1},w_n)$ only $n+1$ minimizes. At $w_n$ exactly the lengths $n,n+1$ minimize. By [`Patterns.Weighted.CriticalOrder.Switches.chosen_ratio`](Patterns/CriticalOrderCounts.lean) either selection at ties gives the same limiting ratio. The value limit is [`Patterns.Weighted.CriticalOrder.Switches.value_rate`](Patterns/CriticalOrderValue.lean). For $r=2$ the ratio is 2. See also the [rounding bounds](Turning.md#rates). The proof allows $r>2$ and gives no integer example of this case. It does not assume the [external argument excluding a zero second term](../two-run/critical-function/04-rigidity.md).

**Corners and spacing.** Both sequences decrease strictly to the root. By [`Patterns.Weighted.CriticalOrder.Switches.fail_spacing`](Patterns/CriticalOrderRates.lean) and [`Patterns.Weighted.CriticalOrder.Switches.swap_spacing`](Patterns/CriticalOrderRates.lean),

$$
 n^r(v_n-v_{n+1})\longrightarrow eb/a,\qquad
 n^r(w_n-w_{n+1})\longrightarrow erb/a.
$$

By [`Patterns.Weighted.CriticalOrder.Switches.next_slope`](Patterns/CriticalOrderSlopes.lean), the difference of adjacent derivatives at a switch, multiplied by $n(n+1)$, tends to $-a$. By [`Patterns.Weighted.CriticalOrder.Switches.description`](Patterns/CriticalOrderCorners.lean), $V$ is continuous and fails to be differentiable exactly at the switches. Fix a sufficiently large $q$. For $t<z\le w_q$, [`Patterns.Weighted.CriticalOrder.Switches.count`](Patterns/CriticalOrderCounts.lean) gives exactly $M(z)-q$ corners in $(z,w_q]$.

<a name="full"></a>

## 4　What extends to all scores?

A **finite cover** uses a fixed finite collection of columns to match or improve every strict failure on the specified side. Each column still allows every length. A left cover gives finite formulas by [`Patterns.Weighted.CriticalOrder.global_left`](Patterns/CriticalOrderTransfer.lean). With a right cover, [`Patterns.Weighted.CriticalOrder.global_switching_iff`](Patterns/CriticalOrderSwitching.lean) says that infinitely many formulas are necessary on the right exactly when $t$ is a globally valid first-order root and

$$
 \forall d,\quad G_d(t)=D(t)\ \Longrightarrow\quad
 \forall\delta>0\quad\exists z\in(t,t+\delta),\qquad V(z)<G_d(z).
$$

Take only admissible, supported centers. The weight may depend on the center. [`Patterns.Weighted.CriticalOrder.Switches.global_envelope`](Patterns/CriticalOrderCover.lean) also gives the finite-list version at a score bound supplied by the cover. [`Patterns.Weighted.CriticalOrder.two_sides`](Patterns/CriticalOrderLocal.lean) derives both covers from a high-score estimate on a containing interval and [density improvement](Bulk.md) at the point itself. These two estimates require separate proofs.

When the shortest failure diverges, the following conditions distinguish three questions. Each concerns an entire right interval.

| Conclusion | Exact condition | Lean |
|---|---|---|
| $V$ gives the global minimum | A finite cover exists | [`Patterns.Weighted.CriticalOrder.Switches.cover_iff`](Patterns/CriticalOrderGlobal.lean) |
| The target optimizers include every tie | Given a cover, all optimizers have bounded pattern parameters and scores | [`Patterns.Weighted.CriticalOrder.Switches.winners_iff`](Patterns/CriticalOrderGlobal.lean) |
| The target tail starting at $L(z)$ gives exactly the failures | All failing scores are bounded | [`Patterns.Weighted.CriticalOrder.Switches.failures_iff`](Patterns/CriticalOrderGlobal.lean) · [`Patterns.Weighted.CriticalOrder.limited_iff`](Patterns/CriticalOrderBounds.lean) |

<a name="check"></a>

## 5　Checks

Run from this directory. The [examples](CriticalOrderTest.lean) check the quantifiers and tie conventions. The [full axiom audit](README.md#what-the-audit-checks) can also be run declaration by declaration. The number of formula changes here and the number of validity intervals in the [two-interval theorem](../two-run/critical-function/25-axis.md) are separate questions.

~~~sh
lake build
lake env lean CriticalOrderTest.lean
python3 check_axioms.py --batch
~~~
