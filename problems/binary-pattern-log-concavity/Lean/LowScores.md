# Why can we omit scores one and two?

[中文](LowScores.zh-CN.md) · [Model](Axis.md#model) · [Finite tables](FiniteAxis.md) · [Shortest failure](ShortWords.md) · [Proof index](README.md#critical)

**Strict comparison.** Fix positive integers $P,K$ and a weight $z\ge0$. Take any admissible finite observation in the four orientations with pattern parameter $p\ge P$, center score $k\ge K$ and positive center count. By [`Patterns.Weighted.SingleScore.strict`](Patterns/SingleScoreStrict.lean) and [`Patterns.Weighted.ScoreTwo.strict`](Patterns/ScoreTwoStrict.lean),

$$
 k\in\{1,2\} \quad\Longrightarrow\quad G>D(P,z,K).
$$

Search for failures and contacts starting at $k=\max(3,K)$. Keep the original $K$ in the reference and the full row for the neighbors. For example, the comparison at $k=3$ still uses the count at score two. [`Patterns.Weighted.ScoreTwo.score_ge_three`](Patterns/ScoreTwoStrict.lean) needs no upper bound on length or weight.

<a name="infimum"></a>

## 1　Infimum and optimal lengths

Let $V_K$ be the set of all admissible finite values, $L=\max(3,K)$ and $D_K=D(P,z,K)$. At fixed $P,z$, [`Patterns.Weighted.ScoreTwo.lower_iff`](Patterns/ScoreTwoBounds.lean) gives the following equivalence without assuming boundedness.

$$
 u\le V_K\quad\Longleftrightarrow\quad u\le D_K\ \land\ u\le V_L.
$$

Here $u\le V$ means that $u$ bounds every element from below. For necessity, column limits are sharp. For every proposed bound above the reference, some finite observation falls below it. For sufficiency, the strict comparison puts back the omitted scores. The two sets are bounded below together. For real infima, [`Patterns.Weighted.ScoreTwo.bounded_iff`](Patterns/ScoreTwoBounds.lean), [`Patterns.Weighted.ScoreTwo.infimum`](Patterns/ScoreTwoBounds.lean) and [`Patterns.Weighted.ScoreTwo.glb_two`](Patterns/ScoreTwoOptimal.lean) give

$$
 \Gamma_{P,K}(z)=\min\{D_K,\Gamma_{P,L}(z)\},\qquad
 \Gamma_{P,2}(z)=\min\{3/4,\Gamma_{P,3}(z)\}.
$$

[`Patterns.Weighted.ScoreTwo.valid_test`](Patterns/ScoreTwoBounds.lean) checks just $D_K\le V_L$. By [`Patterns.Weighted.ScoreTwo.optimizer_iff`](Patterns/ScoreTwoOptimal.lean), the finite optimizers are exactly the optimizers at cutoff $L$ with $G\le D_K$. When $\Gamma_{P,L}(z)>D_K$, the reference gives the original infimum and no finite length attains it. At equality, attainment depends on the problem after truncation.

<a name="same"></a>

## 2　When do two cutoffs agree?

[`Patterns.Weighted.ScoreTwo.antitone`](Patterns/ScoreTwoCutoffs.lean) gives $E(P,3)\subseteq E(P,2)\subseteq E(P,1)$. Cutoffs two and three have the same first odd score. When $z/P^2\ge3/8$, the odd term is already below $3/4$, so the references agree by [`Patterns.Weighted.ScoreTwo.shared_from`](Patterns/ScoreTwoCutoffs.lean) and [`Patterns.Weighted.ScoreTwo.same_test`](Patterns/ScoreTwoCutoffs.lean). This sufficient condition avoids solving for the exact crossing.

For $P=1$ the remaining weights lie in the strict safety interval $[0,1]$. Thus [`Patterns.Weighted.ScoreTwo.shortest_equal`](Patterns/ScoreTwoCutoffs.lean) proves

$$
 E(1,2)=E(1,3).
$$

[`Patterns.Weighted.ScoreTwo.shortest_failure`](Patterns/ScoreTwoOptimal.lean), [`Patterns.Weighted.ScoreTwo.shortest_first`](Patterns/ScoreTwoOptimal.lean), [`Patterns.Weighted.ScoreTwo.shortest_contact`](Patterns/ScoreTwoOptimal.lean) and [`Patterns.Weighted.ScoreTwo.shortest_optimizer`](Patterns/ScoreTwoOptimal.lean) work observation by observation. For each nonnegative weight the two cutoffs have the same failures, shortest witnesses, contacts and optimizers, including all ties. The infima can differ. At zero they are $3/4$ and $4/5$, and neither has a finite optimizer.

<a name="proof"></a>

## 3　Why use two comparisons?

Write $a,b,c$ for the three counts with $b>0$. Any observation with $G\le D_K$ has $p+2\le n$ and $c>0$. Score one uses the first odd term at the actual pattern parameter. At score two in direction I, the left neighbor depends on the weight, so use the third odd term. The other directions use the constant bound. After clearing positive denominators, prove strict positivity of the following expressions on the relevant length ranges.

| Score | [Orientation](../two-run/critical-function/03-window-full.md) | Expression | Lean |
|---|---|---|---|
| 1 | I–IV | $2(p^2+z)b^2-3p^2ac$ | [`Patterns.Weighted.SingleScore.determinant_pos`](Patterns/SingleScoreStrict.lean) |
| 2 | I | $(11b^2-15ac)(p^3+2pz)^2+16z^3b^2$ | [`Patterns.Weighted.ScoreTwo.odd`](Patterns/ScoreTwoCompare.lean) |
| 2 | II–IV | $3b^2-4ac$ | [`Patterns.Weighted.ScoreTwo.flat`](Patterns/ScoreTwoCompare.lean) |

[`Patterns.Weighted.SingleScore.words`](Patterns/SingleScoreRows.lean), [`Patterns.Weighted.ScoreTwo.four`](Patterns/ScoreTwoRows.lean) and [`Patterns.Weighted.ScoreTwo.formula_I`](Patterns/ScoreTwoRows.lean) derive binomial expressions from the word counts. After the orientation offset, split the length at multiples of the pattern parameter. For score two, [`Patterns.Weighted.ScoreTwo.coverI`](Patterns/ScoreTwoCoverI.lean), [`Patterns.Weighted.ScoreTwo.coverII`](Patterns/ScoreTwoCover.lean), [`Patterns.Weighted.ScoreTwo.coverIII`](Patterns/ScoreTwoCover.lean) and [`Patterns.Weighted.ScoreTwo.coverIV`](Patterns/ScoreTwoCover.lean) prove coverage by 25 regions. Two regions in direction II, [`Patterns.Weighted.ScoreTwo.II_three`](Patterns/ScoreTwoDirTwo.lean) and [`Patterns.Weighted.ScoreTwo.II_tail`](Patterns/ScoreTwoDirTwo.lean), first separate a nonnegative square. The remaining expansions have nonnegative coefficients and positive constant terms. [`Patterns.Weighted.ScoreTwo.comparison_pos`](Patterns/ScoreTwoStrict.lean) combines the regions.

## 4　Check the result

Run the [regression examples](LowScoresTest.lean) from this directory. The [all-parameter two-interval proof](../two-run/critical-function/25-axis.md) also uses external analytic estimates and interval certificates.

~~~sh
lake build Patterns.ScoreTwoOptimal Patterns.FiniteAxisFifteen
lake env lean LowScoresTest.lean
~~~
