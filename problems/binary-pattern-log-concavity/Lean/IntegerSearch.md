# Finding every optimal length in a score band

[简体中文](IntegerSearch.zh-CN.md) · [Model and reference](Axis.md#model) · [One list for many weights](ScoreBands.md) · [Lean guide](README.md#critical)

For [one set of columns at all weights](Uniform.md#finite), the same search works with the explicit bound independent of the weight. The candidate count is then uniform as well. The roots selecting the lengths still depend on the weight. See [the global criterion](Ray.md#formula) for replacing these moving choices by a single list.

**At any given weight $z\ge0$, a finite set of lengths determines the infimum and contains every center attaining it.** Fix positive integers $P,K$ and take a score ceiling $J$ at least as large as the first odd score $j=K+\mathbf1_{2\mid K}$. Keep all four orientations, every actual parameter $p\ge P$, all splits and all lengths. Only the center score satisfies $K\le k\le J$. The neighboring rows are unchanged. Write $\Gamma_J$ for the resulting infimum and $D$ for the two-term reference.

[Examples](#example) · [Ties on a whole tail](#constant) · [Selection rule in Lean](#search) · [Code and checks](#checks)

<a name="example"></a>

## 1　First failure and optimum can have different orientations

Run from this directory. The four inputs are $P,K,J,z$ in that order. Use an integer, terminating decimal or fraction for the weight.

~~~sh
python3 -B -E -S ../two-run/score_band.py 1 4 8 120
python3 -B -E -S ../two-run/score_band.py 2 4 7 35 --json
~~~

| Inputs | Shortest with $G<D$ | Attaining $\Gamma_J$ |
|---|---|---|
| `1 4 8 120` | III, $p=1,k=5,n=9$ | IV, $p=1,k=5,n=12$ |
| `2 4 7 35` | IV, $p=2,k=5,n=461$ | IV, $p=2,k=5,n=913$ |
| `1 2 3 637/128` | IV, $p=1,k=3,n=27$ | IV, $p=1,k=3,n=50$ |
| `16 5 7 55` | none | limit only |

Each entry represents all $p+1$ positive splits of $a+b=p+2$. A strict failure also witnesses failure of the reference in the full problem, with $\Gamma\le\Gamma_J<D$. A pass leaves higher scores to check. [`--json`](../two-run/score_band.py) also reports the first excluded $p$ for each orientation and score.

<a name="constant"></a>

## 2　Extending the large-length formula one step back

Fix the orientation, split and score, leaving only $n$ variable. Call this a column. Orientations I through IV have $(\epsilon,\rho,d)$ equal to $(1,1,0),(1,0,0),(0,0,0),(0,0,1)$ respectively. Write $B_i$ for row $i$. For $n\ge\epsilon+(i+\rho)p$ the count agrees with a polynomial in $n$ of degree at most $i+d$. If the preceding length is positive, at that length the polynomial minus the literal count is $(-1)^{i+d}$. Only the term taking the largest shift at every step goes out of range. Its binomial top becomes $-1$. See [`Patterns.Weighted.LastShift.table_step`](Patterns/LastShiftRow.lean).

If all sufficiently long words have $G=D$, [necessary conditions](Patterns/LongPatternRigidity.lean) give orientation IV, $k=j>P$ and $p=P$. Clearing denominators gives the identity [`Patterns.Weighted.LastShift.identity`](Patterns/LastShiftForm.lean) for the three continued polynomials

$$
(k+1-D)\widetilde B_k^2=(k+1)\widetilde B_{k-1}\widetilde B_{k+1}.
$$

* For $p=1$ take $n=k-1$. The continued left row is zero and the continued middle row is 1, contradicting the identity.
* For $p\ge2$ take $n=(k+1)p-1$. The left and middle rows agree with the positive literal counts. The continued right row is $B_{k+1}-1$, so substitution gives

$$
D-G(n)=(k+1)B_{k-1}/B_k^2>0.
$$

For $p=2$ the actual right row vanishes, again a contradiction. Thus any column eventually equal to the reference must have $p\ge3$ and a strict failure at the indicated length, by [`Patterns.Weighted.LastShift.flat_failure`](Patterns/LastShiftWitness.lean). Such a tail cannot attain the column minimum. This argument works for all positive integer parameters without testing the second correction.

Put $s=k+d,\ h=\epsilon+(k+1+\rho)p$. At most $h-1+2s$ supported lengths attain any given column lower bound $y\le D$. For $n\ge h$ we only need to count roots of a nonzero polynomial after clearing denominators. If $y<D$, the column limit is at least $D$, which already excludes an identity. The strict unit-interval bound handles $z=0$ directly. See [`Patterns.Weighted.LastShift.count_all`](Patterns/LastShiftNumber.lean).

<a name="search"></a>

## 3　Which integers to test

Take any $U\ge z$, for instance $U=z$. The [strict long-pattern bound](LongPattern.md) leaves only $P\le p<B$. From $H$ on, the middle row is positive and $G(n)=A(n)/C(n)$, where $A,C$ have degree at most $2s$ and $C(n)=B_k(n)^2$. See [`Patterns.Weighted.IntegerSearch.active`](Patterns/IntegerSearchSupport.lean) and [`Patterns.Weighted.IntegerSearch.bot_eval`](Patterns/IntegerSearchReflect.lean).

$$
\begin{aligned}
 B&=\max(5,\lceil32(J+3)^2U\rceil),&
 H&=\max(h,\epsilon+k+\rho+s),\\
 \Delta(X)&=A(X+1)C(X)-A(X)C(X+1).
\end{aligned}
$$

Keep $1,\ldots,H$. For each real root $x\ge H$ of $\Delta$ add $\lfloor x\rfloor,\lfloor x\rfloor+1$. Add nothing for the zero polynomial.

1. If $n>H$ attains a column lower bound $y\le D$, then $\Delta(n-1)\le0\le\Delta(n)$. Section 2 rules out an identically zero $\Delta$, which would make every length from $n$ on a tie. A root in $[n-1,n]$ therefore selects $n$. See [`Patterns.Weighted.IntegerSearch.nonzero_at_minimum`](Patterns/IntegerSearchStep.lean) and [`Patterns.Weighted.IntegerSearch.picked`](Patterns/IntegerSearchPicks.lean).
2. Expand in monomial pairs. Equal degrees give zero and unequal degrees cancel at the top, so $\deg\Delta\le4s-2$. This leaves at most $H+2(4s-2)$ lengths per column. See [`Patterns.Weighted.IntegerSearch.cross_degree`](Patterns/IntegerSearchDegree.lean) and [`Patterns.Weighted.IntegerSearch.picks_count`](Patterns/IntegerSearchPicks.lean).
3. For any value strictly below $D$, only finitely many lengths do as well or better, since the column limit is at least $D$. Their minimum must occur among the selected lengths. See [`Patterns.Weighted.IntegerSearch.pick_lower`](Patterns/IntegerSearchColumn.lean).

By [`Patterns.Weighted.IntegerSearch.all_weights`](Patterns/IntegerSearchMinimum.lean), the minimum of $D$ and the supported candidate values equals $\Gamma_J$, with every finite minimizer among the candidates. The [two limits](ScoreBands.md#compact) ensure $\Gamma_J\le D$. Counting splits individually, [`Patterns.Weighted.IntegerSearch.search_count`](Patterns/IntegerSearchTable.lean) and [`Patterns.Weighted.LastShift.band_count`](Patterns/LastShiftTotal.lean) give the following bounds on candidates and minimizers respectively.

$$
\begin{aligned}
 \#\mathrm{candidates}&\le4B^2J\big(\max(1+(J+2)B,2J+2)+2(4(J+1)-2)\big),\\
 \#\mathrm{minimizers}&\le4B^2J\big((J+2)B+2(J+1)\big).
\end{aligned}
$$

* [`Patterns.Weighted.IntegerSearch.band_field`](Patterns/IntegerSearchField.lean) presents $\Gamma_J$ at the given weight as a ratio of rational polynomials of degrees at most $J+1$ with positive denominator there. The choice of polynomials may depend on the weight. [`Patterns.Weighted.IntegerSearch.band_rational`](Patterns/IntegerSearchField.lean) and [`Patterns.Weighted.IntegerSearch.band_algebraic`](Patterns/IntegerSearchField.lean) handle rational and real algebraic weights respectively.
* By [`Patterns.Weighted.IntegerSearch.full_iff`](Patterns/IntegerSearchAll.lean), this calculation gives the full infimum and retains all optimizers exactly when every legal center with $k>J$ is strictly above the computed minimum. [`Patterns.Weighted.IntegerSearch.of_estimates`](Patterns/IntegerSearchAll.lean) gives a common score ceiling on $[0,U]$ under [two analytic hypotheses](Bulk.md#columns). Even without these hypotheses, infinitely many global optimizers would require unbounded scores by [`Patterns.Weighted.LastShift.unbounded_scores`](Patterns/LastShiftTotal.lean).

<a name="checks"></a>

## 4　How the rational solver avoids enumeration

The [Python solver](../two-run/score_band.py) is an independent standard-library implementation outside Lean. For rational weights it uses integer differences in place of real roots. The [single-column solver](../two-run/verify_envelope_minimum.py) finds the sign intervals of adjacent differences on each piece, giving the minimum and ties. A separate search finds the first negative interval of $(G-D)B_k^2$ for the earliest failure. Both searches include the unbounded tail. Proved strict bounds cover $z\le1$ and $k\le2$.

**Excluding many patterns at once.** Use [count formula (3)](../two-run/envelope-effective.md) with $n=\epsilon+up+v$. For $u=0$ the extra pattern cannot fit. Take $0\le v<p$ for $1\le u<k+1+\rho$. The last piece $u=k+1+\rho$ allows all $v\ge0$. In row $i$ keep shifts $\epsilon+bp$ with $b\le u$, which includes all shifts on the final piece. Each remaining binomial has nonnegative integer top $(u-b)p+v$ and bottom at most $2i+\rho+d$. Thus the cleared comparison has total degree at most $4k+2(\rho+d)$ in $p,v$.

For $p\ge2R-2$ take $p=R+x+y$ with $v=x$ or $v=R-1+x$ on the earlier pieces, covering all remainders. Use $p=R+x,v=y$ on the final piece. For these nonnegative integer variables a positive constant and nonnegative remaining coefficients in the bivariate Newton expansion prove strict passage on the whole piece. The coefficients are mixed forward differences at the origin. If the test fails, the program doubles $R$ and falls back to the proved long-pattern bound if needed.

[Lean tests](IntegerSearchTest.lean) check the statements. The [program tests](../two-run/check_score_band.py) include 480 suffix-automaton comparisons, nine checks against the [independent algorithm through score three](ThirdOptimal.md) and the examples above.

~~~sh
lake build
lake env lean IntegerSearchTest.lean
python3 -B -E -S -X utf8 ../two-run/check_score_band.py
~~~
