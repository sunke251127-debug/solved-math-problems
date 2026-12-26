# What happens to the first failure and the optimum just above a root?

[简体中文](Joint.zh-CN.md) · [Word model](Axis.md#model) · [Second order](Second.md) · [Full argument, §§3–4 (中文)](../two-run/critical-function/25-axis.md) · [Check](#check)

A **shortest counterexample** needs only to have $G<D$. An **optimizer** must attain the infimum $\Gamma$ over all candidates. Even in one column the lengths can be far apart. At $z=35$ in the [score-five column](Fifth.md), the first length is $461$ and the optimum occurs at $913$. The criteria on this page allow all columns to compete.

Fix positive integers $P,K$ and let $j$ be the first odd score at least $K$. A center fixes an orientation, a split of the runs, a score and a word length. A column allows the length to vary. Retain $p\ge P,\ k\ge K$ with positive center count. Write $E=\{z\ge0:\Gamma(z)=D(z)\}$. When $j>P$, let $W$ be the unique positive zero of the first correction for orientation IV with $p=P,\ k=j$. [`Patterns.Weighted.Joint.algebraic`](Patterns/JointRoot.lean) proves that $W$ is algebraic.

For tangent contacts, see the [switching criterion without a derivative assumption](CriticalOrder.md#switch). Under right-hand attainment it also proves that a finite list of rational formulas is equivalent to one persistent optimizer.

<a name="first"></a>
## An unconditional dichotomy for the first failure

Every $z>W$ admits a counterexample. As $z\downarrow W$, [`Patterns.Weighted.Joint.root_dichotomy`](Patterns/JointFirst.lean) proves that exactly one of the following occurs.

1. One fixed center is always among the shortest counterexamples throughout a right neighborhood.
2. For every $N$, **all** counterexamples have length greater than $N$ sufficiently close to the root on the right. Every center attaining the infimum also satisfies this length bound.

If $W\notin E$, the first alternative holds. [`Patterns.Weighted.Joint.negative_stable`](Patterns/JointExamples.lean) applies it to [all 26 negative cases](Second.md#scope), including $P=2,\ K=58,59$. This leaves the orientation and score of the first failure unspecified.

If $W\in E$, the first alternative holds exactly when some finite center ties at the root and fails arbitrarily close on the right. A fixed contact then fails throughout a right neighborhood. See [`Patterns.Weighted.Joint.escape_iff`](Patterns/JointEscape.lean) and [`Patterns.Weighted.Joint.fixed_first_iff`](Patterns/JointFirst.lean).

**Why is no a priori list of columns needed?** A center with $G\le D$ must have $p+2\le n,\ k\le2n$. Thus a bound $n\le N$ reduces the comparison to [a finite table](Patterns/JointBound.lean). The literal counts are polynomials in the weight. [`Patterns.Weighted.Joint.bounded_failure_pieces`](Patterns/JointCells.lean) and [`Patterns.Weighted.Joint.bounded_contact_pieces`](Patterns/JointCells.lean) give finite subdivisions at algebraic points for failures and ties. The values at the cuts are retained separately, including isolated points.

<a name="switch"></a>
## Can finitely many rational functions give the optimum?

`FiniteFormulas` allows an arbitrary choice from a finite list at each weight, provided the chosen denominator is nonzero. It permits real coefficients, unrestricted switching and ties. Two additional hypotheses appear in the [Lean statements](Patterns/JointSwitch.lean).

| Hypothesis | Required input |
|---|---|
| [`RightCover`](Patterns/JointCover.lean) | Throughout a right neighborhood, a fixed finite list of columns supplies a candidate at least as good as each strict violation. Lengths in the list remain unrestricted. |
| [`Transverse`](Patterns/JointSwitch.lean) | If the root is valid, the difference $G-D$ at each finite tie has nonzero right derivative there. |

With both hypotheses, [`Patterns.Weighted.Joint.infinite_iff`](Patterns/JointSwitch.lean) gives
$$
\neg\mathrm{FiniteFormulas}\quad\Longleftrightarrow\quad
 W\in E\ \land\ \nexists c:\ G_c(W)=D(W),\ (G_c-D)'_+(W)<0.
$$
By [`Patterns.Weighted.Joint.finite_iff_fixed`](Patterns/JointSwitch.lean) and [`Patterns.Weighted.Joint.fixed_iff_stable`](Patterns/JointSwitch.lean), three conditions are equivalent. Finitely many formulas suffice, one fixed center remains optimal, and the first failure stabilizes. The two fixed centers can differ.

**Ruling out accidental coincidences.** In the second alternative, [`Patterns.Weighted.Joint.escapes.no_finite`](Patterns/JointRational.lean) only needs attainment throughout a right neighborhood to rule out a finite list. Cross-multiply each center and each proposed formula. Unless they agree identically, each pair gives finitely many coincidences. There are countably many centers and uncountably many points in any open interval. Away from the exceptional points, a formula selected arbitrarily close to the root must agree identically with one fixed center. That contradicts the divergence of all optimal lengths.

<a name="boundary"></a>
## How finite lists control unbounded lengths

* **Which column can tie?** For $z\ge1$, [`Patterns.Weighted.Joint.active_iff`](Patterns/JointActive.lean) proves that a fixed column has limit equal to the reference precisely for orientation IV with $p=P,\ k=j$ and $O_j(z/P^2)\le Q_K$. Different splits of the same length are allowed. When the constant branch is strictly lower, no fixed column ties.
* **Why does one length bound suffice?** Express the three counts using rational functions of $z,1/n$. [`Patterns.Weighted.Joint.joint_limit`](Patterns/JointUniform.lean), [`Patterns.Weighted.Joint.first_joint`](Patterns/JointRate.lean) and [`Patterns.Weighted.Joint.second_joint`](Patterns/JointRate.lean) allow the weight to approach any $t>0$ while $n\to\infty$. With $g$ the column limit, [`Patterns.Weighted.Joint.residual_variation`](Patterns/JointMixed.lean) gives
$$
(G_n-g)(z)-(G_n-g)(t)=(z-t)o(1).
$$
  Consequently a finite contact crossing down at a valid point beats all sufficiently long candidates in any given finite list just to the right. See [`Patterns.Weighted.Joint.downward.dominates`](Patterns/JointDrop.lean).
* **Where is the boundary?** [`LocalDetection`](Patterns/JointBoundary.lean) only requires a finite list of columns detecting each invalid weight in a neighborhood. Under this hypothesis [`Patterns.Weighted.Joint.boundary_witness`](Patterns/JointBoundary.lean) proves algebraicity at any positive valid boundary point. Away from the first-order root, a finite center ties there and fails arbitrarily close by.

**Scope.** The [full-axis argument](../two-run/critical-function/03-all-axis.md) and [contact classification](../two-run/critical-function/25-axis.md) supply the finite-column and derivative inputs separately. For a positive second correction, [the integer switching law](Turning.md) gives the successive minimizers on the column tail and [the additional hypotheses for global conclusions](Turning.md#global). The [separate score-five formalization](Fifth.md) includes uniqueness of each switch and asymptotics of the spacing.

<a name="check"></a>
## Check

Run in this directory. See the [Lean setup](README.md) for dependencies and the full axiom check. The [tests](JointTest.lean) exercise both unconditional statements and applications with extra inputs.

```sh
lake build
lake env lean JointTest.lean
python3 check_axioms.py
```
