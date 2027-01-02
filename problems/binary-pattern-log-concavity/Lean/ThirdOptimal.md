# From first failure to optimal word length

[简体中文](ThirdOptimal.zh-CN.md) · [Scores through three](Third.md) · [General length limits](Turning.md) · [Lean guide](README.md#critical)

**Once the first failing length is known, at most three lengths remain to compare.** Restrict only the center score to $K\le k\le3$. All four directions, all actual parameters $p\ge P$, every split and every supported length remain in the problem. Take $P\in\{1,2\}$, $K\in\{2,3\}$ and a weight $z$ above the [long-word endpoint](Third.md#window) $W_P$. Write $n$ for the first length with $G<D$ and $m$ for any length minimizing $G$.

$$
\boxed{P+3\le 2n-m\le P+5.}
$$

| $P$ | First failing length | Possible optimal lengths, subject to the floor | Floor |
|---|---|---|---|
| 1 | $n\ge8$ | $2n-6,\ 2n-5,\ 2n-4$ | $m\ge10$ |
| 2 | $n\ge18$ | $2n-7,\ 2n-6,\ 2n-5$ | $m\ge30$ |

[`Patterns.Weighted.ScoreThree.Track.twice_first`](Patterns/ThirdOffset.lean) gives the bounds. [`Patterns.Weighted.ScoreThree.Track.attainable`](Patterns/ThirdSharp.lean) proves the converse. Every pair of integers $n,m$ allowed by the table occurs on a nonempty open interval on which $n$ is the first failing length and $m$ is the unique optimal length. The floor removes only the candidate 29 at $P=2,\ n=18$. At any one weight the optimal set consists of a single length or two consecutive lengths.

[`Patterns.Weighted.ScoreThree.no_winner`](Patterns/ThirdSelection.lean) handles the region of nonnegative first correction. The restricted infimum equals the reference there, with no finite minimizer. Scores above three could change the first failure or the optimum. The results on this page concern the restricted infimum.

[Examples](#examples) · [All optimizers](#minima) · [Proof of the bounds](#bounds) · [Direct and inverse calculation](#check)

<a name="examples"></a>

## 1　Vary the optimum while keeping the first failure fixed

Each weight below gives a unique optimal length. The last two rows use the exact rational upper ends of the open endpoint enclosures. Both cutoffs give the same lengths.

| $P$ | $z$ | $n$ | $m$ | Lean |
|---|---|---:|---:|---|
| 1 | $5$ | 27 | 48 | [`Patterns.Weighted.ScoreThree.Track.Examples.five`](Patterns/ThirdExamples.lean) |
| 1 | $319/64$ | 27 | 49 | [`Patterns.Weighted.ScoreThree.Track.Examples.next_one`](Patterns/ThirdExamples.lean) |
| 1 | $637/128$ | 27 | 50 | [`Patterns.Weighted.ScoreThree.Track.Examples.last_one`](Patterns/ThirdExamples.lean) |
| 2 | $3201/64$ | 157 | 307 | [`Patterns.Weighted.ScoreThree.Track.Examples.first_two`](Patterns/ThirdExamples.lean) |
| 2 | $50$ | 157 | 308 | [`Patterns.Weighted.ScoreThree.Track.Examples.fifty`](Patterns/ThirdExamples.lean) |
| 2 | $12797/256$ | 157 | 309 | [`Patterns.Weighted.ScoreThree.Track.Examples.last_two`](Patterns/ThirdExamples.lean) |
| 1 | $4.413436023838113249$ | 19,766,416,387,819,171,188 | 39,532,832,775,638,342,371 | [`Patterns.Weighted.ScoreThree.Track.Examples.near_one`](Patterns/ThirdExamples.lean) |
| 2 | $45.695533723655195862$ | 9,788,372,796,582,397,401,210 | 19,576,745,593,164,794,802,414 | [`Patterns.Weighted.ScoreThree.Track.Examples.near_two`](Patterns/ThirdExamples.lean) |

For example, at $P=1,\ z=5$ the exact minimum is $-375039536/148997365$ by [`Patterns.Weighted.ScoreThree.Track.Examples.low_one`](Patterns/ThirdExamples.lean). At $P=2,\ z=50$ it is $-7107005582482470464/841361655041362499$ by [`Patterns.Weighted.ScoreThree.Track.Examples.low_two`](Patterns/ThirdExamples.lean).

<a name="minima"></a>

## 2　Optimizers and switch weights

The [finite classification](Third.md#columns) leaves three columns. For $p=1,\ z\ge1$ and every length at least 10, [`Patterns.Weighted.ScoreThree.Adjacent.dominates`](Patterns/ThirdCross.lean) gives a strictly smaller gap in IV than in III at the same length. By [`Patterns.Weighted.ScoreThree.Track.compare_center`](Patterns/ThirdSelection.lean) and [`Patterns.Weighted.ScoreThree.Track.wins_iff`](Patterns/ThirdSelection.lean), above the endpoint every optimum is in IV with $p=P,\ k=3$. Every permitted split gives the same value.

Write $A_r,B_r,C_r$ for the counts at scores 2, 3 and 4 at length $r$ in this column. By [`Patterns.Weighted.ScoreThree.Track.delta_sign`](Patterns/ThirdDelta.lean) one polynomial determines the ordering of adjacent gaps,

$$
\Delta_r=A_{r+1}C_{r+1}B_r^2-A_r C_r B_{r+1}^2,
\qquad
\Delta_r>0\iff G_{r+1}<G_r .
$$

Let $b$ be the floor in the table. [`Patterns.Weighted.ScoreThree.Track.earlier`](Patterns/ThirdSwitch.lean) excludes shorter candidates. Starting at $r=b$, [`Patterns.Weighted.ScoreThree.Track.leading_neg`](Patterns/ThirdDelta.lean) gives a negative leading coefficient and [`Patterns.Weighted.ScoreThree.Track.delta_scaled`](Patterns/ThirdChecks.lean) gives strict decrease of $\Delta_r/z^5$ for positive weights. [`Patterns.Weighted.ScoreThree.Track.switch_root`](Patterns/ThirdSwitch.lean) gives a unique positive root. Let $s_j$ be the switch between lengths $b+j$ and $b+j+1$. By [`Patterns.Weighted.ScoreThree.Track.switch_decreases`](Patterns/ThirdSwitch.lean) and [`Patterns.Weighted.ScoreThree.Track.switch_limit`](Patterns/ThirdLimit.lean),

$$
s_0>s_1>\cdots>W_P,\qquad s_j\longrightarrow W_P .
$$

Take the first index, starting at zero, such that $s_j\le z$. By [`Patterns.Weighted.ScoreThree.Track.all_lengths`](Patterns/ThirdMinima.lean) and [`Patterns.Weighted.ScoreThree.Track.FirstSwitch.winners`](Patterns/ThirdMinima.lean), length $b+j$ attains the minimum, strictly below the reference. Exactly when $z=s_j$, [`Patterns.Weighted.ScoreThree.Track.at_switch`](Patterns/ThirdMinima.lean) gives the additional optimal length $b+j+1$. Every length from the floor on has an [open interval of sole optimality](Patterns/ThirdMinima.lean).

<a name="bounds"></a>

## 3　Interlacing the two threshold sequences

Put $a=8,18$ for $P=1,2$ respectively. Write $t_i$ for the weight of equality at length $a+i$ in the failure test. The first index satisfying $t_i<z$ gives $n=a+i$ by [`Patterns.Weighted.ScoreThree.Track.FirstFailure.lengths`](Patterns/ThirdFirstIndex.lean). This strict inequality keeps that length on the passing side at $t_i$.

[`Patterns.Weighted.ScoreThree.Track.interlace`](Patterns/ThirdOffset.lean) gives the key ordering. With $q=2i+2-P$,

$$
s_{q+1}<t_i<s_q .
$$

**Sign proof.** Take the [failure polynomial](Third.md#columns) $F$ for length $a+i$, with fifth coefficient $L<0$. Put $r=b+q$ and write $H_r$ for the fifth coefficient of $\Delta_r$. Without solving for any roots, [`Patterns.Weighted.ScoreThree.Interlace.certificates`](Patterns/ThirdBracket.lean) checks two strict polynomial inequalities for $i\ge0,\ z\ge4$.

$$
F H_r-\Delta_r L>0,\qquad
\Delta_{r+1}L-F\big(H_{r+1}+(i+1)^{12}\big)>0.
$$

Substitute $z=4+u$ and check nonnegative coefficients in $i,u$ and a positive constant. The added term in the second inequality vanishes when $F=0$. By [`Patterns.Weighted.ScoreThree.Track.cut_gt_four`](Patterns/ThirdFirstIndex.lean), $t_i>4$. Substitution of $z=t_i$ gives $\Delta_r>0$ and $\Delta_{r+1}<0$ by [`Patterns.Weighted.ScoreThree.Interlace.bracket`](Patterns/ThirdBracket.lean), proving the interlacing.

**From order to integers.** If the first failure occurs at $n=a+i$, then $s_{q+1}<t_i<z$. For $i>0$ we also have $z\le t_{i-1}<s_{q-2}$. The minimizing indices are therefore among $q-1,q,q+1$, with negative indices discarded. [`Patterns.Weighted.ScoreThree.Track.FirstFailure.indices`](Patterns/ThirdOffset.lean) covers ties. Conversion to lengths gives the stated bounds.

**Inverse construction.** For any allowed $m=b+j$, [`Patterns.Weighted.ScoreThree.Track.room`](Patterns/ThirdSharp.lean) and [`Patterns.Weighted.ScoreThree.Track.realize_indices`](Patterns/ThirdSharp.lean) guarantee a nonempty interval. Treat a missing negative-index term as positive infinity. Each weight in this interval has the specified first failure and the given unique minimizing length.

$$
\max(t_i,s_j)<z<\min(t_{i-1},s_{j-1}) .
$$

<a name="check"></a>

## 4　Direct and inverse calculations

Run from the Lean directory. Given a weight, the [calculator](../two-run/critical-function/third_score.py) uses bisection to find the first failure and then compares at most three gaps. Given two lengths, it finds a rational weight strictly inside the interval above. A [separate program](../two-run/critical-function/check_third_score.py) checks counts, brackets, signs and the inverse construction. The calculator uses the Python standard library. Lean independently verifies the symbolic theorems and the examples in the table.

~~~sh
lake build
lake env lean ThirdOptimalTest.lean
lake env lean InventoryTest.lean
cd ../two-run/critical-function
python3 -B -E -S third_score.py 1 2 5 --length 48
python3 -B -E -S third_score.py 1 2 --pair 27 50
python3 -B -E -S third_score.py 2 3 --pair 157 308
python3 -B -E -S check_third_score.py
~~~
