# Shortest failures and returns

[中文](ShortWords.zh-CN.md) · [Model and reference](Axis.md#model) · [Two finite tables](FiniteAxis.md) · [Proof index](README.md#critical)

**Short-word theorem.** Take any positive integers $P,K$ and any weight $z\ge0$. A supported observation fails when $G<D$. The Lean kernel checks the following statements for all four orientations, all permitted pattern splits and all center scores.

| Length | All-weight statement | Lean |
|---|---|---|
| $n\le7$ | No failure | [`Patterns.Weighted.FiniteAxis.IntPoly.seven`](Patterns/FiniteAxisEight.lean) |
| $n=8$ | The shortest failing length is eight exactly for $P=1,\ K\in\{2,3\},\ z>t$ | [`Patterns.Weighted.FiniteAxis.shortest_eight`](Patterns/FiniteAxisFirst.lean) |
| $n\le15$ | If a center fails it keeps failing at every larger weight | [`Patterns.Weighted.FiniteAxis.irreversible`](Patterns/FiniteAxisFifteen.lean) |
| $n\ge16$ | Only such lengths can fail before a later valid weight | [`Patterns.Weighted.FiniteAxis.before_valid`](Patterns/FiniteAxisFifteen.lean) |

<a name="onset"></a>

## 1　The onset at length eight

[`Patterns.Weighted.FiniteAxis.IntPoly.first_possible`](Patterns/FiniteAxisEight.lean) reduces every possible failure at length eight to direction IV. The base is $10$, the extra pattern is $100$ or $110$, the actual parameter is $p=1$ and the center score is $k=3$. The three weighted counts are

$$
 b_2=20+35z,\qquad b_3=5+30z,\qquad b_4=3z+6z^2.
$$

The coefficient of $z^h$ counts words with exactly $h$ extra hits. Clearing positive denominators in the comparison of $G$ with the odd branch gives [`Patterns.Weighted.FiniteAxis.eight_odd`](Patterns/FiniteAxisFirst.lean). Removing the positive factor 100 leaves

$$
 F(z)=24z^5-276z^4-502z^3-259z^2-52z-4.
$$

[`Patterns.Weighted.FiniteAxis.quintic_root`](Patterns/FiniteAxisQuintic.lean), [`Patterns.Weighted.FiniteAxis.quintic_pos_iff`](Patterns/FiniteAxisQuintic.lean) and [`Patterns.Weighted.FiniteAxis.quintic_enclosure`](Patterns/FiniteAxisQuintic.lean) give the unique positive root $t$ and prove that $F(z)>0$ exactly when $z>t$.

$$
 \frac{13153526317580972003}{10^{18}} < t <
 \frac{13153526317580972004}{10^{18}}.
$$

For $z>t$ the odd branch already lies below the constant branch at either cutoff, so [`Patterns.Weighted.FiniteAxis.eight_fails`](Patterns/FiniteAxisFirst.lean) gives strict failure. At $z=t$ the observation ties the reference and every comparison through length eight still passes. Longer words can fail earlier. The threshold $t$ here concerns length eight only.

<a name="kernel"></a>

## 2　How the kernel checks the entire axis

[`Patterns.Weighted.FiniteAxis.shift_sum`](Patterns/FiniteAxisDifference.lean) telescopes a sum of $p$ shifts into a difference using Pascal's identity. Integer lists store coefficients in ascending order. [`Patterns.Weighted.FiniteAxis.IntPoly.value_counts`](Patterns/FiniteAxisRows.lean) proves that evaluation gives the literal overlapping counts. [`Patterns.Weighted.FiniteAxis.IntPoly.value_fib`](Patterns/FiniteAxisFib.lean) writes the denominator of the odd term as an integer polynomial in the original weight. Let $j$ be the first odd number at least $K$ and set

$$
\begin{aligned}
 S &= b_k^2,\qquad H=(k+1)(S-b_{k-1}b_{k+1}),\\
 T_i&=(i+1)S-(i+2)H,\qquad L_j=P^j C_j(z/P^2),\\
 A &= T_K,\qquad B=T_j L_j^2-(j+1)^2 z^j S .
\end{aligned}
$$

By [`Patterns.Weighted.FiniteAxis.IntPoly.compare_iff`](Patterns/FiniteAxisOdd.lean) failure means $A>0$ and $B>0$. If either polynomial has only nonpositive coefficients, failure is impossible. Otherwise, suppose both lists have a nonpositive prefix followed by a nonnegative suffix. Once positive, each polynomial stays positive and cannot decrease. [`Patterns.Weighted.FiniteAxis.IntPoly.check_sound`](Patterns/FiniteAxisSign.lean) proves this by induction using Horner's rule. The check is sufficient. Its rejection alone would give no evidence of a return.

[`Patterns.Weighted.FiniteAxis.IntPoly.verify_sound`](Patterns/FiniteAxisCheck.lean) applies the individual checks to the [finite parameter range](FiniteAxis.md#box). [`Patterns.Weighted.FiniteAxis.IntPoly.through_eight`](Patterns/FiniteAxisEight.lean) also checks the direction and score restrictions. [`Patterns.Weighted.FiniteAxis.through_fifteen`](Patterns/FiniteAxisFifteen.lean) finishes the integer checks for the remaining lengths by Lean kernel reduction. By [`Patterns.Weighted.FiniteAxis.permanent`](Patterns/FiniteAxisFifteen.lean), for any length bound up to 15 the passing set is an initial interval. By [`Patterns.Weighted.FiniteAxis.no_marks`](Patterns/FiniteAxisFifteen.lean), these short words cannot mark a return in any longer comparison table.

<a name="check"></a>

## 3　Reproduction

The [Lean test](ShortWordsTest.lean) covers each side of the bracket, equality, both cutoffs and an actual failure at $z=109/8$. The [independent program](../two-run/critical-function/check_alternation.py) checks the rational bounds by counting individual words. Run from this directory.

~~~sh
lake build
lake env lean ShortWordsTest.lean
lake env lean FiniteAxisTest.lean
python3 -B -E -S -X utf8 ../two-run/critical-function/check_alternation.py
~~~
