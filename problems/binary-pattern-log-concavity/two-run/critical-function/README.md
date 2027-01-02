# Critical weights for all minimum pattern lengths

[中文详读](README.zh-CN.md) · [Parent guide](../README.md) · [Piecewise theorem and proof](03-window-full.md) · [Calculator](zeta_value.py) · [Verification](#verification)

The [minimum-length-three result](../envelope-endpoint.md) has a cutoff at $4.413436\ldots$. Increasing the minimum length to four moves it to $34.40365248857920037\ldots$. Does increasing the minimum length always raise that cutoff? **No.** At lengths six and seven the cutoffs are about $353.34$ and $280.43$, respectively. The first comes from arbitrarily long words. The second comes from a word length of just 14.

These are AI-assisted research notes. The arguments combine analysis, integer computations and outward-rounded interval certificates. Most detailed proofs are in Chinese. They have not been independently peer reviewed. Lean proves [closedness, the long-word obstruction, all 25 odd-root brackets and the score-five endpoint](../../Lean/Axis.md). The [interval reduction](../../Lean/Axis.md#reduction) is conditional on analytic inputs supplied separately. The earlier 77-entry literature review does not cover this extension. We make no priority claim. Ronova is a project name.

| What to check | Proofs |
|---|---|
| When are there at most two intervals? | [Returns and finite tests](../../Lean/LocalAxis.md) · [Density and score cutoffs](../../Lean/Bulk.md) |
| When can density reach 1? | [Thresholds and witnesses](../../Lean/Barrier.md) · [Why length 57?](../../Lean/Peak.md) · [One tail estimate for finite words](../../Lean/Barrier.md#tail) |
| Can we test the shape without a prior length bound? | [Two tables and an exact limit](../../Lean/FiniteAxis.md) · [Independent computation](universal_tables.py) |
| Can scores one and two be omitted? | [Strict comparison, infimum and optimizers](../../Lean/LowScores.md) |
| How far can the first failure be at score three? | [Exact interval and first length](../../Lean/Third.md) · [Calculator](third_score.py) |
| How does the first failure constrain the optimum? | [Three possible lengths and the inverse calculation](../../Lean/ThirdOptimal.md) |
| When is eight the shortest failing length? | [Quintic threshold and persistence through length fifteen](../../Lean/ShortWords.md) |
| What if only the score is bounded? | [Weight-dependent cutoff](../../Lean/LongPattern.md) · [Same columns at every weight](../../Lean/Uniform.md) · [Common length list and eventual winners](../../Lean/Ray.md) |
| What forces bounded validity even without a first-order cutoff? | [Six short words and exact crossing brackets](../../Lean/Slope.md#six) · [Sharp rate of decrease](../../Lean/Slope.md#rate) · [Full classification in the draft](03-last.md) |
| Which centers ever violate the reference? | [Exact finiteness criterion at bounded scores](../../Lean/Ratio.md#axis) · [Pairing the binomial factors](../../Lean/Ratio.md#product) |
| Does a fixed score band eventually recover? | [Exact condition on the two cutoffs](../../Lean/Recovery.md#rule) · [Positive degrees](../../Lean/Recovery.md#positive) · [Finite scan](../../Lean/Space.md#test) |
| Which fixed centers fail forever after one crossing? | [All six cases and both sharp bounds](../../Lean/Permanent.md#list) · [The remaining uniformity question](../../Lean/Permanent.md#tail) |
| Which center crosses first on that list? | [Exact constraint](../../Lean/Champion.md#first) · [Switches](../../Lean/Champion.md#switches) · [Eventual minimizing positions](../../Lean/Champion.md#last) |
| For $P=1$, how does the final length depend on the cutoff? | [Length formula](../../Lean/ThreeBit.md#formula) · [Two exact tie comparisons](../../Lean/ThreeBit.md#ties) · [High-score condition](../../Lean/ThreeBit.md#all) |
| Why does the boundary term matter at high scores? | [Sharp constants for three-step losses](../../Lean/HermiteRate.md#peaks) · [From words to the limiting profiles](../global-tail.md#hermite-rate) |
| When do actual words approach these sharp constants? | [All weights with bounded excess](../../Lean/Excess.md#result) · [Remaining high-score estimates](../../Lean/Excess.md#scope) |
| Can a three-bit center lose ordinary log-concavity twice? | [Coefficient signs and the unique possible crossing](../dimer-sign.md#result) · [All growing excesses](../dimer-sign.md#limit) |
| Which winning lengths can diverge? | [The only column](../../Lean/Cover.md#column) · [Approach from the right](../../Lean/Cover.md#root) · [Continuity](../../Lean/Cover.md#continuity) |
| How do I find every minimizer at a fixed weight? | [Selection and proof for bounded scores](../../Lean/IntegerSearch.md) · [Rational solver](../score_band.py) |
| Can a short word prevent infinite switching? | [A finite list at the root](../../Lean/CriticalOrder.md#list) · [Exact criterion, including tangencies](../../Lean/CriticalOrder.md#switch) |
| Where can equality occur? | [Discrete proof of the neighboring-score test](04-discrete.md) · [Second-order signs and strict bounds](../../Lean/Second.md) · [Finite ties and degree bounds](../../Lean/Contacts.md) |
| When do optimal lengths change? | [Shortest failures and rational formulas](../../Lean/Joint.md) · [Exact example at score five](../../Lean/Fifth.md) · [First failure and the optimal length](../../Lean/Turning.md) |
| How can I verify the formal scope? | [Run the Lean checks](../../Lean/Axis.md#check) · [All tests](../../Lean/README.md#independent-tests) · [中文形式化导读](../../Lean/Axis.zh-CN.md) |

## The simultaneous cutoff

Use binary words of length $n$ ending in 1. Pair a base pattern with a second pattern of length $p+2=a+b$, with $a,b\ge1$. Count hits of both patterns, including overlaps. A word with $h$ hits of the second pattern contributes $z^h$ to its score class, with $z\ge0$ and $0^0=1$.

| Orientation | Base | Second pattern |
|---|---|---|
| I | $10$ | $0^a1^b$ |
| II | $01$ | $1^a0^b$ |
| III | $01$ | $0^a1^b$ |
| IV | $10$ | $1^a0^b$ |

Write $b_{n,k}$ for the total weight of words scoring $k$ for that pair. For positive integers $P,K$ take the infimum over all four orientations,

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),\qquad
\Gamma_{P,K}(z)=\inf_{\substack{p\ge P,\ k\ge K,\ n\ge1\\ b_{n,k}>0}}G_{n,k}.
$$

Let $j$ be the least odd integer at least $K$. Set $C_0=1,\ C_1=P,\ C_{i+2}=PC_{i+1}+zC_i$ and $Q_i=(i+1)/(i+2)$. The [fixed-column limits](01-zeta2.md) give the benchmark

$$
D(P,z,K)=\min\left\{Q_K,\ Q_j\left(1-\frac{(j+1)z^j}{C_j^2}\right)\right\}.
$$

The [piecewise theorem](03-window-full.md) identifies a real algebraic number $Z(P)=\zeta_{\rm env}(P)$ for each positive integer $P$ such that

$$
\big[\ \forall K\ge1,\quad\Gamma_{P,K}(z)=D(P,z,K)\ \big]\quad
\Longleftrightarrow\quad 0\le z\le Z(P).
$$

The quantifier matters. Above the endpoint at least one cutoff fails. An individual cutoff can stay valid or become valid again.

| $P$ | What determines $Z(P)$ | Proof or data |
|---|---|---|
| $1$–$4$ and $8$–$34$ | IV, $p=P$, an odd score, $n\to\infty$ | [First correction](04-critical.md) · [Scores](verification/window_upper.txt) |
| $5$ | III, $p=5,k=6,n=14$ | [Seventh-degree equation](02-fourth.md) |
| $6,7$ | III, $p=P,k=4,n=P+5$ | [Quintics](02-sixth.md) |
| $35$–$2622$ | I, $p=\max(P,55)$, an even score and one integer length | [Contact table](window_contacts.txt) · [Coverage](verification/check_window_records.txt) |
| $2623$ | I, $p=P,k=118,n=65960$ | [Transition](03-next.md) |
| $2624$–$381288$ | I, $p=P,k=116$ | [Rounding](03-rounding.md) |
| $381289$ onwards | I, $p=P,k=114$ | [Exact onset](03-threshold.md) · [Expansion](03-sharp.md) |

On the last branch, $Z(P)=70.136152373570288\ldots P^2+5502.595167109608\ldots P+O(1)$. In a long-word case there is no finite equality at the endpoint. In a finite case the contact is attained there.

Two related questions give different functions.

* If the same weight must work for **every** starting parameter $P'\ge P$ and every $K$, use $\zeta_{\rm all}(P)$. This equals $Z(5)$ at $P=4$, $Z(56)$ on $34\le P\le55$ and $Z(P)$ elsewhere. The endpoint is included.
* If each finite center must strictly exceed its **own** column limit, use the [columnwise threshold](03-column.md) $\zeta_{\rm col}(P)$. For $P=1,2$ this equals $Z(P)$ and is included. For $P\ge3$ it is strictly smaller and excluded. For every $P\ge9$ orientation I at $p=P,k=3$ gives first equality.

## One cutoff at a time

**[Two-interval theorem for every pair of positive integers](25-axis.md).** Fix $P$ and $K$. The set of nonnegative weights with $\Gamma_{P,K}(z)=D_K(z/P^2)$ consists of at most two closed intervals. The first starts at zero. The proof allows isolated points and rays. Both intervals have positive length for $P=25,\ K=558$. For the last short words with $p=4$, use a [sum over domino counts](25-edge.md) on one side of the radius bound and a [half-circle integral](25-four.md) on the other. Run `python -B -E -S -X utf8 verify.py --flint-dir PATH --processes 4 two-cone two-four` to reproduce the seven checks. The theorem also gives a criterion for infinitely many switches of the optimal length.

* [An explicit reduction to finitely many pairs](13-axis.md). For every $P$ and $K\ge10^{18}$ there are at most two closed intervals of validity. For $P\le17$ there is just one. For $21\le P\le54,\ K=10^{18}$ there are two bounded intervals of positive length. [Sufficient conditions for no recovery](13-uniform.md) and a [two-root coefficient estimate](13-high-small.md) give explicit tests. For $P\ge55$ the [twelve density bands](10-axis.md) give the two-interval conclusion from $K=278$ onwards and identify 804 additional pairs ending at the long-word root. The remaining finite range is too large to enumerate directly. Run `python -B -E -S verify.py --processes 4 two-scale two-ceiling`.
* [Two directions of continuation](09-axis.md). For $P\ge250,\ K\ge124$ there are at most two closed intervals of validity. The first ends strictly between $50P^2$ and $118P^2$. Every weight in $[118P^2,185P^2]$ fails. Beyond this interval, validity extends to the right up to the long-word threshold. The proof compares each finite contact with its two adjacent lengths. Reproduce the [density](axis_bridge.py) and [interval](09-integral.md) certificates with `python -B -E -S verify.py --processes 4 two-bridge`.

* [All cutoffs for $P\ge55$](16-axis.md). In the remaining range $88\le K\le277$, the [threshold table](two_curve_cuts.txt) gives one interval for $P<B(K)$ and two for $P\ge B(K)$. Finite equality occurs only at the two boundaries of the bounded failure interval when it exists. For $2\le P\le54$ the [comparison for actual $p\ge55$](16-offset.md) has an even and an odd threshold for each starting value. The proof uses a [uniform approximation](16-model.md) and [curvature bounds](16-curve.md). Run the two-curve suite with a C++17 compiler.
* [Short strings except mode four](24-axis.md). For every $P\ge5$ and every $K$ the validity set has at most two closed intervals. The [last comparison](25-axis.md) involves actual mode $p=4$. Run two-cone for the [integer checks](verification/two_support.txt) and [42 interval covers](verification/two_cone.txt).
* [Reduction to short strings](23-belt.md) isolates the remaining inequalities with $3\le p\le24,\ k\ge192,\ H>2$. The other constraints give at most two intervals. See the [two-root integral](23-wide.md) and [quadrature record](verification/two_belt.txt).
* [All cutoffs from 25 to 54](22-axis.md). For $25\le P\le54$, the validity set is $[0,W]\cap E_+$. For $K<10^{18}$ the [even and odd thresholds](verification/two_saddle.txt) decide between one interval and two of positive length. Run two-inner and two-outer for the [polynomial comparison](21-compare.md), [quadrature](22-integral.md) and [tail estimates](22-tail.md).
* [Comparison at fixed weight and score](21-compare.md). If $34\le p\le54,\ k\ge192,\ 1\,150\,000\le z\le20\,000\,000$ and $.81\le e\le.965$, a length at $p'=55$ gives a smaller gap in the same direction. Run two-inner for the [polynomial and grid checks](verification/two_inner.txt).
* [All strings at actual parameter two](20-double.md). For $P=2,\ 22\le K<10^{18}$, the $p=2$ subfamily alone gives one interval, with a finite contact at its endpoint exactly when $j\ge59$. Run two-double to reproduce the [support and integral checks](verification/two_double.txt).
* [All small tilts](19-tilt.md). The contact theorem now covers $t\le6,\ H\le2$ for $2\le p\le24,\ k\ge192,\ K<10^{18}$. Run two-tilt to reproduce the [shifted integral checks](verification/two_tilt.txt).
* [High scores at small tilt](18-contact.md). For $2\le p\le24$ and $k\ge192$ in range (2), every contact up to $W$ has negative left derivative. The proof compares the slopes of two different odd scores. Run two-shallow for the [integral enclosures](verification/two_shallow.txt).
* [Actual scores through 191](17-rows.md). In the cases outside the small-parameter table, a center of score at most 191 can only reach the reference up to $W$ at $p=P=2$. Every such center crosses downwards. Run the two-rows suite to reproduce the [coefficient checks](verification/two_rows.txt).
* [Low cutoffs for all weights](14-low.md). Take $P\ge55$. For every $K\le87$ and the listed 2,538 additional pairs with $88\le K\le123$, the validity set is $[0,W]$. No finite word attains the infimum there. There are infinitely many switches of the optimal length exactly when the long-word threshold $W$ is finite. The proof uses [integer differences](11-orthant.md), [polynomial inequalities](11-integral-low.md) and [contact slopes](11-integral.md). Run the two-middle and two-orthant suites with a C++17 compiler and python-flint.

* [All cutoffs at $P=1$](15-axis.md). The validity set is always one closed interval. Only $K=1$ gives the full axis. For $2\le K\le9$ the endpoint comes from a long-word root and there are infinitely many optimizer switches. For $K\ge10$ a finite word gives the endpoint and there are only finitely many switches. The [bulk](15-body.md) and [edge](15-edge.md) proofs use analysis and interval checks. Run the two-tip suite with python-flint and a C++17 compiler.
* [Full-axis classification of 711 small pairs](07-small.md). For the listed pairs with $1\le P\le19$, 19 are always safe, 369 first fail beyond a finite-word contact and 323 beyond a long-word root. All 112 pairs with $K\le15,\ j>P$ are covered. [Endpoint lookup](two_inventory.py) · [Log-concavity of the extra-hit count](07-search-ulc.md) · [A smaller parameter range at high weights](07-search-score.md)

* [Two-interval theorem for every cutoff](08-axis.md). For $P\ge381289$ and every $K\ge1$, at most two closed weight intervals are safe, and two are attained. If $K\ge88$ and the first odd score $j\ge K$ satisfies $j\le P$, recovery is permanent. If $j>P$, a second interval exists exactly when the [long-word threshold](08-tail.md) $W$ is safe. In this case it ends at $W$ and the optimal lengths switch infinitely often to its right. This includes the possibility of a singleton.
* [The earlier finite reduction](07-finite.md). For each fixed $K$, once $P$ is sufficiently large, validity is permanent for $K\le87$ and holds on exactly two intervals for $K\ge88$. Together with the uniform theorem for large $K$ this gives an absolute finite bound on the number of components. The [full argument](25-axis.md) covers all the parameters left by this reduction. The [fixed-cutoff recovery expansion](07-fixed-limit.md) allows multiple competing columns. [Lean](../../Lean/Patterns/TwoIntervals.lean) verifies the conditional crossing and quantifier arguments. The model estimates and certificates are separate inputs.
* For all $P,K$, [effective reduction](03-all-axis.md) and [large weights](03-last.md) give a finite decision procedure for the validity set and for infinite switching. Its worst-case size can be very large.
* For $P\ge381289$, the [simultaneous endpoint for all cutoffs from a given score onward](03-effective.md) is explicit. At one cutoff, [the original range](03-recovery.md) and the [eight-column extension](07-window.md) give permanent validity for $K\le87$ and exactly one bounded open interval of failure for $88\le K\le123$. For $K\ge124$ any recovery must be above $231P^2$. Throughout the window $[0,231P^2]$ the failing integer cutoffs at a fixed weight have [at most seven components](03-single-order.md). The [endpoint calculator](single_value.py) reports the weight in the original units.
* At $P=381289,\ K=116$ the recovery weight satisfies $200.77189711054362<V/P^2<200.77189711054363$. The unique finite length there is $8822756$ in orientation I with $p=P,\ k=116$. A [three-length check](07-audit.md), [uniform comparisons](07-band.md) and an [unbounded tail bound](07-tail.md) establish global recovery. The [asymptotic expansion](07-limits.md) includes a lattice correction and its distribution. See the [full two-interval theorem](25-axis.md). [Overview in Chinese](07-overview.md) · [Literature notes](07-literature.md)
* Uniformly for $P\ge1$ and sufficiently large $K$, equality holds on [at most two closed intervals](03-return-fixed.md). The first ends with orientation I at $p=\max(P,55),k=K$.
* For $P$ and $K$ both sufficiently large, the [all-weight formula](03-phase.md) identifies all possible finite minimizers. They have orientation I at $k=K$ or IV at $p=P,k=j$. The [return criterion](03-return.md) distinguishes a second interval from a direct transition between the finite minimizers. The largest cutoff with infinitely many switches satisfies $K_{\rm sw}(P)\sim\exp(2P+6)/4$ as $P\to\infty$. See [asymptotics](03-return-count.md), [integer effects](03-return-integer.md) and [independent checks](03-phase-checks.md). The last two large-cutoff statements have no explicit uniform starting index.

## Verification

Run from this directory with Python 3.11 or newer. The calculator uses the standard library. It reports rational enclosures, first contacts and inclusion of endpoints. The options are --which env, --which all and --which col. Omit the option to compare all three.

~~~sh
python -B -E -S zeta_value.py --digits 12 1 2 4 5 34 35 56 2623 2624 381288 381289
python -B -E -S check_quick.py
~~~

[Routine CI](check_quick.py) checks the manifest and endpoint flags at $P=1,\ldots,5$, reproduces seven rational reports line by line, reconstructs the task coverage against ten published logs, checks 222 brackets at 112 starting parameters and runs the six return and switching checks. The latter include 100 simple adjacent-length crossings restricted to IV, $p=8,k=31$, $2650\le n\le2750$ and $8150\le z\le8400$. This is a local test of the mechanism. The large-parameter arguments use the estimates in the proofs.

### How the certificates fit together

The individual programs specify the ranges used in the proofs. The shared routines implement the [Newton coefficients](newton_checks.py), [low-column Bernstein bounds](bernstein_low.py), [short and long strips](strip_bounds.py), [four tail losses](tail_bounds.py) and [interval grid checks](grid_checks.py). The [two finite contact passes](check_window_peak.py) use the same output checks for different column ranges. The [Gauss node program](window_gauss.py) checks the submitted header by default. Its optional --write-header command regenerates only that header.

### Full replay

For a **full replay** use a separate checkout. The [runner](verify.py) writes reports under verification. The seven direct passes alone cover 502,224,706,110 comparison intervals. The final [record check](check_window_records.py) reconciles the outputs and does not regenerate them. Allow many hours. Individual suites can also be selected by name.

~~~sh
python -B -E -S verify.py --jobs 2 --processes 4 --flint
python -B -E -S check_window_records.py
~~~

The full run uses python-flint (tested with 0.9.0), g++ with C++17 and IEEE binary64. Some certificates also require extended precision with at least 64 significand bits and maximum exponent 16384. The [large finite-field jobs](03-slope-degree.md) require OpenMP and AVX2. Keep assertions enabled. See the [detailed guide](README.zh-CN.md) for individual commands.
