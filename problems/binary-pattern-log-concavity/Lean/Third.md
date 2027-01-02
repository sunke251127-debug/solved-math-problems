# Which words can fail through score three?

[简体中文](Third.zh-CN.md) · [Model](Axis.md#model) · [Scores one and two](LowScores.md) · [Finite tables](FiniteAxis.md) · [Lean guide](README.md#critical)

**An example.** Take $P=1$, $K=2$ and weight $z=5$. Restrict the center score to 2 or 3. Every word length below 27 passes. At every length from 27 on, some center fails strictly. This covers all four directions, all permitted pattern lengths and every split. Two integer polynomial evaluations at adjacent lengths suffice to certify the first failure.

[Valid interval](#window) · [Finite centers](#columns) · [First failure](#length) · [Full problem](#full) · [Reproduce](#check)

<a name="window"></a>

## 1　The long-word endpoint determines the interval

Fix $P\ge1$ and $1\le K\le3$. Retain every supported finite center with $p\ge P$ and $K\le k\le3$. Write $\Gamma_3$ for the infimum of their gaps. Only the center score is restricted. The calculation of $G$ still uses the original neighbors, including the score-four count. The reference $D$ keeps its original cutoff. By [`Patterns.Weighted.ScoreThree.exact_window`](Patterns/ScoreThreeWindow.lean), [`Patterns.Weighted.ScoreThree.unbounded`](Patterns/ScoreThreeEnclosures.lean) and [`Patterns.Weighted.ScoreThree.bounded`](Patterns/ScoreThreeEnclosures.lean),

$$
\{z\ge0:\Gamma_3(z)=D(z)\}=
\begin{cases}
[0,\infty),&K=1\text{ or } P\ge3,\\
[0,W_P],&K\in\{2,3\},\ P\in\{1,2\}.
\end{cases}
$$

$W_P$ is the unique positive root of the indicated polynomial in the original weight. The enclosures are strict and checked in Lean.

| $P$ | Polynomial | Open interval for the root |
|---|---|---|
| 1 | $3+16z+30z^2+10z^3-4z^4$ | $(4.413436023838113248,4.413436023838113249)$ |
| 2 | $512+704z+336z^2+38z^3-z^4$ | $(45.695533723655195861,45.695533723655195862)$ |

[`Patterns.Weighted.ScoreThree.first_one`](Patterns/ScoreThreeProfile.lean) and [`Patterns.Weighted.ScoreThree.first_two`](Patterns/ScoreThreeProfile.lean) give the positive denominators of the first correction. [`Patterns.Weighted.ScoreThree.small_enclosure`](Patterns/ScoreThreeEnclosures.lean) and [`Patterns.Weighted.ScoreThree.double_enclosure`](Patterns/ScoreThreeEnclosures.lean) verify both endpoint signs. By [`Patterns.Weighted.ScoreThree.through_three`](Patterns/ScoreThreeWindow.lean) and [`Patterns.Weighted.ScoreThree.no_minimum`](Patterns/ScoreThreeWindow.lean), every eligible finite center satisfies $G>D$ throughout the valid interval, endpoints included. [Column limits](ScoreBands.md) approach the infimum.

<a name="columns"></a>

## 2　Which centers can meet the reference?

As $z$ increases from zero, the centers that can meet or fall below the reference are exactly those in this table with $K\in\{2,3\},\ k=3,\ p=P$. Direction III pairs $01$ with $0^a1^b$. Direction IV pairs $10$ with $1^a0^b$. In both cases $a+b=p+2$.

| Direction | $P$ | Word length $n$ | Length variable |
|---|---|---|---|
| III | 1 | $10,11,12$ | $u=n-6$ |
| IV | 1 | $n\ge8$ | $u=n-7$ |
| IV | 2 | $n\ge18$ | $u=n-9$ |

[`Patterns.Weighted.ScoreThree.eligible_iff`](Patterns/ScoreThreeClassify.lean), [`Patterns.Weighted.ScoreThree.possible`](Patterns/ScoreThreeClassify.lean) and [`Patterns.Weighted.ScoreThree.possible_contact`](Patterns/ScoreThreeClassify.lean) prove necessity and sufficiency. [`Patterns.Weighted.ScoreThree.Eligible.threshold`](Patterns/ScoreThreeClassify.lean) gives each listed center a unique threshold $t>0$. Equality holds at $t$ and strict failure at $z>t$. Every supported center outside the table is strictly above the reference.

### Excluding the infinitely many other rows

Write $A,B,C$ for the counts at scores 2, 3 and 4. At parameter $p$ clearing the positive denominator of the odd reference gives

$$
F=(4B^2-5AC)(p^3+2pz)^2+4z^3B^2 .
$$

[`Patterns.Weighted.ScoreThree.formula_I`](Patterns/ScoreThreeRows.lean), [`Patterns.Weighted.ScoreThree.formula_II`](Patterns/ScoreThreeRows.lean), [`Patterns.Weighted.ScoreThree.formula_III`](Patterns/ScoreThreeRows.lean) and [`Patterns.Weighted.ScoreThree.formula_IV`](Patterns/ScoreThreeRows.lean) give the four binomial formulas from binary word counts. For general parameters split the length after subtracting the direction offset at multiples of $p$. Use the distances from the two boundaries as nonnegative variables, together with $z$. On the final unbounded piece use the excess length and the excess parameter.

[`Patterns.Weighted.CoefficientBox.B.sound`](Patterns/BoxCore.lean) verifies evaluation and strict positivity for nested integer coefficient lists. Multiplying each count by $9!$ scales the comparison by $(9!)^2$. Lean's kernel checks nonnegative coefficients and a positive constant term on the relevant pieces. Separate estimates handle small parameters. By [`Patterns.Weighted.ScoreThree.away`](Patterns/ScoreThreeStrict.lean) and [`Patterns.Weighted.ScoreThree.forced`](Patterns/ScoreThreeStrict.lean), only the three columns in the table can matter beyond the first-order endpoint.

For these three columns [`Patterns.Weighted.ScoreThree.Placed.signs`](Patterns/ScoreThreeSigns.lean) identifies zeros and negative signs of $F$ with equality and strict failure in the original comparison, including $z=0$. [`Patterns.Weighted.ScoreThree.Track.scaled`](Patterns/ScoreThreeSign.lean) proves strict decrease of $F/z^5$ on the positive axis. [`Patterns.Weighted.ScoreThree.Track.lead_iff`](Patterns/ScoreThreeTrack.lean) and [`Patterns.Weighted.ScoreThree.Track.root`](Patterns/ScoreThreeRoot.lean) show that a positive root exists exactly when the leading coefficient is negative. This also covers lengths where the fifth power drops out.

<a name="length"></a>

## 3　From the first failure to all longer lengths

A contact or failure in III implies $z>14$ by [`Patterns.Weighted.ScoreThree.Track.asc_bound`](Patterns/ScoreThreePrefix.lean). At that point [`Patterns.Weighted.ScoreThree.Track.desc_first`](Patterns/ScoreThreePrefix.lean) already gives strict failure at length eight in IV. In both IV columns [`Patterns.Weighted.ScoreThree.Track.next_neg`](Patterns/ScoreThreeShift.lean) compares consecutive polynomials. A contact or failure forces strict failure at the next length. By [`Patterns.Weighted.ScoreThree.length_iff`](Patterns/ScoreThreeLengths.lean) and [`Patterns.Weighted.ScoreThree.polynomial_test`](Patterns/ScoreThreeLengths.lean), at an eligible length one evaluation of $F$ in IV decides whether any direction fails there.

Let $s=8$ or $18$ for $P=1$ or $2$ respectively. Write $t_i$ for the weight of equality in IV at length $s+i$. For either cutoff,

$$
t_0>t_1>\cdots>W_P,\qquad \lim_{i\to\infty}t_i=W_P .
$$

See [`Patterns.Weighted.ScoreThree.Track.cut_decreases`](Patterns/ScoreThreeLimit.lean) and [`Patterns.Weighted.ScoreThree.Track.cut_limit`](Patterns/ScoreThreeLimit.lean). The limit uses inevitable failure in long words at $z>W_P$. At $z=t_i$ the first failure is exactly at $s+i+1$ by [`Patterns.Weighted.ScoreThree.Track.first_at_cut`](Patterns/ScoreThreeLimit.lean). For arbitrary $z>W_P$, [`Patterns.Weighted.ScoreThree.first_length`](Patterns/ScoreThreeLengths.lean) and [`Patterns.Weighted.ScoreThree.located`](Patterns/ScoreThreeSamples.lean) reduce the search to finding the last passing length and the next failing one. If the first candidate already fails, it is the answer.

| $P$ | $z$ | First failing length | Lean |
|---|---|---:|---|
| 1 | $5$ | 27 | [`Patterns.Weighted.ScoreThree.at_five`](Patterns/ScoreThreeSamples.lean) |
| 2 | $50$ | 157 | [`Patterns.Weighted.ScoreThree.at_fifty`](Patterns/ScoreThreeSamples.lean) |
| 1 | $4.413436023838113249$ | 19,766,416,387,819,171,188 | [`Patterns.Weighted.ScoreThree.just_above_one`](Patterns/ScoreThreeSamples.lean) |
| 2 | $45.695533723655195862$ | 9,788,372,796,582,397,401,210 | [`Patterns.Weighted.ScoreThree.just_above_two`](Patterns/ScoreThreeSamples.lean) |

All decimal inputs here are exact rationals. The first failing length identifies the earliest $G<D$. Finding the minimum of $G$ also requires comparing gaps at different lengths. [The sharp bounds](ThirdOptimal.md) reduce the comparison to at most three lengths. In the example $P=1,\ K=2,\ z=5$, the first failure is at 27 and the minimum is at 48.

<a name="full"></a>

## 4　Back to the full two-interval problem

**All scores.** For arbitrary positive integers $P,K$, [`Patterns.Weighted.ScoreThree.valid_test`](Patterns/ScoreThreeWindow.lean) first requires the first correction to be nonnegative, then checks all centers with $k\ge\max(4,K)$ against the original $D$. Together the conditions are equivalent to full validity. [`Patterns.Weighted.ScoreThree.contact_score`](Patterns/ScoreThreeWindow.lean) bounds the score of a contact at a valid weight. [`Patterns.Weighted.ScoreThree.optimizer_score`](Patterns/ScoreThreeWindow.lean) bounds the score of an optimizer under nonnegative first correction. Higher scores could cause earlier failure. The lengths in the table are for the restricted band.

**Two finite tables.** At weights $a<b<c<d$ in the [interlacing test](FiniteAxis.md), failures use lengths through $M$ and passes use lengths through $N\ge M$. By [`Patterns.Weighted.ScoreThree.mixed_iff`](Patterns/ScoreThreeReduced.lean), all four tests can be restricted to $n\ge16,\ k\ge4$ if two additional checks are made at the last weight $d$.

* Check all scores at $n\le\min(15,N)$. By the [short-word theorem](ShortWords.md), these failures persist.
* For $k\le3$ check only $n=N$. By [`Patterns.Weighted.ScoreThree.irreversible`](Patterns/ScoreThreeClassify.lean) and [`Patterns.Weighted.ScoreThree.length_tail`](Patterns/ScoreThreeReduced.lean), any earlier failure in this range would force this test to fail.

[`Patterns.Weighted.ScoreThree.reduced_criterion`](Patterns/ScoreThreeReduced.lean) and [`Patterns.Weighted.ScoreThree.reduced_universal`](Patterns/ScoreThreeReduced.lean) give the equivalent tests for one parameter pair and for all pairs. Quantification over all length bounds remains. The [proof by parameter ranges](../two-run/critical-function/25-axis.md) separately uses analytic estimates and interval computations.

<a name="check"></a>

## Reproduce

Run from the Lean directory. The last three commands use the Python standard library. The [calculator](../two-run/critical-function/third_score.py) uses doubling and bisection for the first length. It also brackets the weight of equality for a specified length. The [independent checks](../two-run/critical-function/check_third_score.py) enumerate short words and use the general counting formula for large lengths.

~~~sh
lake build
lake env lean ThirdTest.lean
lake env lean InventoryTest.lean
cd ../two-run/critical-function
python3 -B -E -S third_score.py 1 2 5 --length 8
python3 -B -E -S third_score.py 2 3 45.695533723655195862
python3 -B -E -S check_third_score.py
~~~
