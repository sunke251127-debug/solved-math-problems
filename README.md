<a name="solved-math-problems"></a>

# Sharp log-concavity bounds for binary patterns and convolutions

**English** · [简体中文](README.zh-CN.md) · [Proof guide](problems/binary-pattern-log-concavity/two-run/README.md) · [Results index (中文)](problems/binary-pattern-log-concavity/RESULTS.md) · [Lean theorems and tests](problems/binary-pattern-log-concavity/Lean/README.md) · [Contributions and sources](CONTRIBUTIONS.md)

**Two-interval theorem**　[Guide](problems/binary-pattern-log-concavity/two-run/critical-function/README.md) · [Full argument (中文)](problems/binary-pattern-log-concavity/two-run/critical-function/25-axis.md) · [What Lean verifies](problems/binary-pattern-log-concavity/Lean/Axis.md) · [Reproduce the checks](#reproduce)

**Start with one word.** In `1011`, the first two symbols give `10` and the last three give `011`. The two occurrences share a position and score two points. [Count with a path and a subset](problems/binary-pattern-log-concavity/matchings.md) · [Fibonacci bound](#ronova) · [Worked examples](#examples)

In binary words ending in 1, pair $10$ or $01$ with a pattern $0^a1^b$ or $1^a0^b$ of length at least 3, with $a,b\ge1$. Count all hits, including overlaps. Each occurrence of the longer pattern multiplies the weight by $z\ge0$. Let $b_{n,k}$ be the total weight at length $n$ and score $k$. For scores $k\ge K$, we seek the **best uniform lower bound** on the scaled gap

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)
\qquad (k\ge K\ge1,\ b_{n,k}>0).
$$

<a name="highlights"></a>

## Main results

Let $P+2$ be the minimum extra length. Write $\Gamma_{P,K}(z)$ for the infimum of $G_{n,k}$ over the four orientations and all admissible lengths and scores. The first retained score and the first retained odd score give the [two-term reference](problems/binary-pattern-log-concavity/Lean/Axis.md#model) $D_K(z/P^2)$ from long-word limits.

| Scope | Sharp result | Proof |
|---|---|---|
| [Two intervals at a fixed cutoff](problems/binary-pattern-log-concavity/two-run/critical-function/25-axis.md) | For all positive integers $P,K$, the weights satisfying $\Gamma_{P,K}(z)=D_K(z/P^2)$ form at most two closed intervals. Two are possible. The count allows singletons and unbounded intervals. | [Analysis and certificates](problems/binary-pattern-log-concavity/two-run/critical-function/25-axis.md) · [Conditional reduction in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/AxisRecovery.lean) |
| [Variable minimum length](problems/binary-pattern-log-concavity/two-run/critical-function/README.md) | For every $P\ge1$, take minimum extra length $P+2$. The two-term formula holds for every cutoff exactly on $[0,\zeta_{\rm env}(P)]$. At $P=2$ the endpoint is $34.4036524885\ldots$. For $P\ge381289$ column 114 determines it. | [Piecewise proof](problems/binary-pattern-log-concavity/two-run/critical-function/03-window-full.md) · [Calculator](problems/binary-pattern-log-concavity/two-run/critical-function/zeta_value.py) · Analysis and certificates |
| [Which weights give finite ties?](problems/binary-pattern-log-concavity/Lean/Contacts.md) | For $P,K\ge1$, a fixed center of score $k$ ties the reference at most $3(k+1)$ times on the nonnegative axis. All such weights are algebraic and exceed 1. For $p\ge2$ their degrees are strictly below word length $n$. | [Lean degree bound](problems/binary-pattern-log-concavity/Lean/Patterns/ContactMinimal.lean) · [Root count](problems/binary-pattern-log-concavity/Lean/Patterns/ContactCount.lean) |
| [Original pair $10,011$](problems/binary-pattern-log-concavity/proof.en.md#all-cutoffs) | **$1-j/F_{j+3}^2$** for the first odd $j\ge K$. Every finite gap is strictly larger. The first values are $8/9,\ 61/64,\ 436/441$. | [Lean](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [extremizers](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffExtremizers.lean) |
| [Convolution](problems/binary-pattern-log-concavity/two-run/power-convolution.md) | The exact range of the two factorial exponents is **$[0,1]^2$**. A common scaled lower bound in $[0,1]$ survives addition of independent scores. | [Lean equivalence](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerSharp.lean) · [coefficient bounds](problems/binary-pattern-log-concavity/Lean/Patterns/ConvSum.lean) |

**Proof status**　The critical-weight series is an AI-assisted research draft outside the earlier priority review. It has not been independently peer reviewed. Lean proves the finite-tie results and the long-word obstruction from literal counts. The [conditional reduction](problems/binary-pattern-log-concavity/Lean/Axis.md#reduction) for the full two-interval theorem also requires [analysis and interval certificates](problems/binary-pattern-log-concavity/two-run/critical-function/README.md#verification).

**Find a Lean proof**　[Proof map](problems/binary-pattern-log-concavity/Lean/README.md#proof-map) · [Validity](problems/binary-pattern-log-concavity/Lean/Axis.md) · [Two tables](problems/binary-pattern-log-concavity/Lean/FiniteAxis.md) · [Return tests](problems/binary-pattern-log-concavity/Lean/LocalAxis.md) · [Density and cutoffs](problems/binary-pattern-log-concavity/Lean/Barrier.md) · [Ties and degrees](problems/binary-pattern-log-concavity/Lean/Contacts.md) · [Second order](problems/binary-pattern-log-concavity/Lean/Second.md) · [First failures](problems/binary-pattern-log-concavity/Lean/Joint.md) · [Score five](problems/binary-pattern-log-concavity/Lean/Fifth.md) · [Length switches](problems/binary-pattern-log-concavity/Lean/Turning.md)

<details>
<summary>Finite tests, low scores and bounds on pattern length</summary>

| Scope | Sharp result | Proof |
|---|---|---|
| [What would a third interval force?](problems/binary-pattern-log-concavity/Lean/Axis.md#band) | For every $P,K\ge1$, two fixed valid weights $b,d$ would pin down three contacts $u\le b\le v<w\le d$ for every sufficiently large score ceiling $J$. Each has a single finite minimizer throughout the failing side near it. The converse needs only one such $J$. | [Centers](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandEdge.lean) · [Equivalence](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandTriple.lean) |
| [Which way can the slopes point?](problems/binary-pattern-log-concavity/Lean/Axis.md#slope) | For $P,K\ge1$, a return at $u$ and a departure at $v\ge u$ require both $-uG_i'(u)\le-vG_m'(v)$ and $G_m'(v)\le G_i'(u)$. Both branches are tested at a corner. [Means and variances of the hit count](problems/binary-pattern-log-concavity/Lean/Axis.md#moments) give both logarithmic derivatives from the literal words. | [Log weight](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandOrder.lean) · [Ordinary weight](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandOrdinary.lean) |
| [Which shorter words determine the slope?](problems/binary-pattern-log-concavity/Lean/Axis.md#shorter) | For $k\ge2$ and $z>0$ with three positive counts, each mean uses nonnegative contributions at lengths $n-p,n-2p,\ldots$ down to the last positive length. | [Derivative difference](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowDifference.lean) · [Finite sum](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowShares.lean) |
| [Must an extra hit fit at the central score?](problems/binary-pattern-log-concavity/Lean/Axis.md#first-hit) | For $p\ge8$, any finite comparison with $G\le D$ requires a positive coefficient of $z$ at score $k$. In particular $n\ge2k+p-2$, with an orientation correction. | [First coefficient and length](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowFirst.lean) · [Positive derivative](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPositive.lean) |
| [How does an adjacent score ratio change with length?](problems/binary-pattern-log-concavity/Lean/Axis.md#length-minor) | For $p=2,3$ and all $z\ge0$, the ratio increases weakly wherever defined. The cross product also covers missing scores and every boundary. | [Literal counts](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowLengthMinor.lean) · [Determinant recursion](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowDescent.lean) |
| [Which lengths still need testing at $P=K=1$?](problems/binary-pattern-log-concavity/Lean/Axis.md#first-short) | For $p=2,3$, $k\ge4$ and $z\ge1$, the gap satisfies $G\ge-2z/3$. Only $p\ge4,\ k\ge4$ remain, with three positive counts. | [Linear bound](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowShort.lean) · [First cutoff](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandSix.lean) |
| [How far does the pair argument go?](problems/binary-pattern-log-concavity/Lean/Axis.md#first-window) | $[0,5/4]\subseteq E(1,1)$ with strict comparison at every finite center in the support. A violation requires $p(p-1)<8(p-3)z$ and hence $p+2<8z$. | [Exact pair threshold](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowThreshold.lean) · [First interval](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandFirstWindow.lean) |
| [Can both ends use the same column?](problems/binary-pattern-log-concavity/Lean/Axis.md#hole) | For $P,K\ge1$, a third component would give two disjoint open intervals of failure. Each has one fixed pattern, orientation and score $k\ge4$. Only the word length may change. Both endpoint witnesses minimize over all lengths. | [Equivalence](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandHole.lean) · [Local tests](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandObstruction.lean) |
| [How can a density dip refute validity?](problems/binary-pattern-log-concavity/Lean/Bulk.md#pressure) | For all $P,K\ge1$ and $z>0$, success implies $D\le h_P(z)$. When $h_P(z)<D$, direction III has finite failures above every score ceiling. The proof uses the maximizing score in finite word counts. | [Density bound](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureWitness.lean) · [Score limit](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureConvergence.lean) |
| [What happens at large weights?](problems/binary-pattern-log-concavity/Lean/Bulk.md#share) | For $P,K\ge1$ and $z\ge2000\max(P,55)^2$, validity requires $D<23/25$ and odd logarithmic drop $S>1/4$. A smaller drop or equality yields violations at arbitrarily high scores. | [Trial radius](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureChoose.lean) · [Slope test](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureLarge.lean) |
| [Where must validity fail?](problems/binary-pattern-log-concavity/Lean/Axis.md#high) | Take $M=\max(P,55)$. For $K\ge278$ with $P\ge55$ or $PK\ge45000$, every $506M^2\le z\le756M^2$ fails at arbitrarily high scores with $p=M$. | [Finite witnesses](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureOffsetStrip.lean) · [Remaining tests](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureHigh.lean) |
| [How far does the conditional mean move?](problems/binary-pattern-log-concavity/Lean/Axis.md#reserve) | At $p\ge4$, $1\le R$, $i,s\le R$ and $n\ge a+(i+2R)p$, the variance of the free length is at most $ip^2/4$ for every nonnegative weight. A unit shift changes its mean by $11/12$ to $1$ within this range. | [Finite recurrence](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowInterlace.lean) · [Three-row factor $1-p/(8n)$](problems/binary-pattern-log-concavity/Lean/Axis.md#diagonal) |
| [How large is the odd residual?](problems/binary-pattern-log-concavity/Lean/Axis.md#odd-margin) | At $p\ge55$, odd $r\ge279$, $s\le r+1$, $n\ge(3r+4)p$ after the offset and $z/p^2\le506$, the increase in the odd loss is at most $6/n$. | [Finite bound](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCapacity.lean) |
| [Which long words remain?](problems/binary-pattern-log-concavity/Lean/Axis.md#long-words) | If $N\ge(3r+4)p$, $p\ge55$ and $k\ge278$, a count at or below the reference requires $p=P$, odd $r$ and $z>506p^2$. | [All four orientations](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowRemaining.lean) |
| [Can the width be bounded for every weight?](problems/binary-pattern-log-concavity/Lean/Axis.md#long-cap) | For $N\ge(3r+4)p$ any count at or below the reference requires $p<32(j+1)$, where $j$ is the first odd score at least $K$. For $p\ge49$ the [length bound](problems/binary-pattern-log-concavity/Lean/Axis.md#long-band) also forces $(s-1)(p-1)(p-3)<12N$. | [Width and score bounds](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowLongCap.lean) · [Three rows at equal order](problems/binary-pattern-log-concavity/Lean/Axis.md#effective) |
| [Which first correction can be used?](problems/binary-pattern-log-concavity/Lean/Axis.md#actual-cap) | For $p\ge55$, $k\ge278$, $N\ge(3r+4)p$, $z\ge0$, a contact needs $3(r-j)p^2<13(r+2)$. A nonnegative first correction at $j$ carries over to $r$. | [Index bound](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowSeparateIndex.lean) · [First correction](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowActualCap.lean) · [Remaining mean comparison](problems/binary-pattern-log-concavity/Lean/Axis.md#mean-test) |
| [Which long rows can be removed?](problems/binary-pattern-log-concavity/Lean/Axis.md#long-exclusion) | For all $P,K\ge1$, discard rows with $p\ge55$, $k\ge278$, $N\ge(3r+4)p$ after screening the weight. The valid set stays the same. | [Strict inequality](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowScreen.lean) · [Equivalence](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowScreenRows.lean) · [A geometric test for shorter rows](problems/binary-pattern-log-concavity/Lean/Axis.md#tilt-length) |
| [Where is a length row strictly log-concave?](problems/binary-pattern-log-concavity/Lean/Axis.md#middle-length) | With zero boundary, take $p\ge55$, $s\ge258$, $i\le s+2$ and $200n\ge100ip+47(s-2)p$. This holds for all activities. | [Length comparison](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowGeoRange.lean) |
| [What if the slot count changes?](problems/binary-pattern-log-concavity/Lean/Axis.md#middle-minor) | Take $p\ge55$, $s\ge278$, $\lvert r-s\rvert\le1$ and $3rp/4\le n\le(3r+4)p$. At odd $r$ the fixed-order product has the reference bound for every boundary weight. | [Odd comparison](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCentral.lean) |
| [Does changing the order preserve the bound?](problems/binary-pattern-log-concavity/Lean/Axis.md#middle-order) | For $p\ge55$, $k\ge278$, $3rp/4\le n\le(3r+4)p$, the order change gives a strict gain. All odd-slot rows exceed the reference for $z\ge0$. | [Score comparison](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCentralGap.lean) |
| [How short must a remaining row be?](problems/binary-pattern-log-concavity/Lean/Axis.md#only-short) | At $p\ge55$, $k\ge278$ retain only $4n<3rp$ and $z/P^2<85(k+1)(j+2)$ after the weight test. The other ranges remain in the equivalence. | [Equivalent test](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowOnlyShortRows.lean) |
| [How do terms at neighboring scores compare?](problems/binary-pattern-log-concavity/Lean/Axis.md#pieces) | For $p\ge1$ the two fixed-dimer cases in the guide cost at most $64$ times the corresponding central product. For $p\ge55$ the [two transfer cases](problems/binary-pattern-log-concavity/Lean/Axis.md#to-left) cost at most $25$. The [reverse transfer](problems/binary-pattern-log-concavity/Lean/Axis.md#to-right) under its stated conditions with $k\ge278$ costs at most $85$. | [Termwise comparison](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTwoPieces.lean) |
| [How heavy can a short contact be?](problems/binary-pattern-log-concavity/Lean/Axis.md#short-words) | For $p\ge55$, $k\ge278$, $4N\le3(k+1)p$ and $z\ge0$, a gap at most the reference requires $z/P^2<85(k+1)(j+2)$ with $j$ the first retained odd score. | [Row product](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowShortProduct.lean) · [Weight bound](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowShortGap.lean) |
| [How close is the departure?](problems/binary-pattern-log-concavity/Lean/Axis.md#tight) | At $P\ge55$, $K\ge278$, three components imply a contact with positive first correction. On the back, $z/P^2\ge10^{28}$ forces $G<1/5$. | [Near a success](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowNearExit.lean) · [Combined bounds](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTight.lean) |
| [How can all cutoffs be tested together?](problems/binary-pattern-log-concavity/Lean/FiniteAxis.md) | The two-interval statement for all parameters is equivalent to excluding failure, pass, failure, pass on $[0,M]$ for every $M$ using a common $N\ge M$. Failures use lengths through $M$, passes through $N$. | [Equivalence](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisUniversal.lean) · [Exact count](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisExact.lean) · [Positions](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisPositions.lean) |
| [Why start the finite search at score three?](problems/binary-pattern-log-concavity/Lean/LowScores.md) | At all $P,K\ge1$ and $z\ge0$, scores one and two strictly exceed the reference. For $P=1$, cutoffs two and three have identical failures, contacts and optimizers. | [Strict bound](problems/binary-pattern-log-concavity/Lean/Patterns/ScoreTwoStrict.lean) · [Infimum](problems/binary-pattern-log-concavity/Lean/Patterns/ScoreTwoBounds.lean) · [Optimizers](problems/binary-pattern-log-concavity/Lean/Patterns/ScoreTwoOptimal.lean) |
| [Which lengths matter through score three?](problems/binary-pattern-log-concavity/Lean/Third.md) | For $1\le K\le3$ the band $K\le k\le3$ is valid exactly on $[0,W]$. Beyond a finite endpoint, first failure $n$ and optimal length $m$ satisfy $P+3\le2n-m\le P+5$. | [Lean classification](problems/binary-pattern-log-concavity/Lean/Third.md#columns) · [Sharp bounds and ties](problems/binary-pattern-log-concavity/Lean/ThirdOptimal.md) · [Calculator](problems/binary-pattern-log-concavity/two-run/critical-function/third_score.py) |
| [When is eight the shortest failing length?](problems/binary-pattern-log-concavity/Lean/ShortWords.md) | Exactly for $P=1$, $K\in\{2,3\}$ and $z>13.15352631758\ldots$ with the exact threshold given by a quintic. Through length 15 every strict failure persists at larger weights. | [Shortest length](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisFirst.lean) · [Root bracket](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisQuintic.lean) · [Persistence](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisFifteen.lean) |
| [How can a finite table test for two intervals?](problems/binary-pattern-log-concavity/Lean/LocalAxis.md#probe) | Given a valid length cutoff $N$, test each contact and one rational point to its left. At most $24N^3(2N+1)$ candidates for every $P,K\ge1$. | [Lean criterion](problems/binary-pattern-log-concavity/Lean/Patterns/LocalFinite.lean) · [Count](problems/binary-pattern-log-concavity/Lean/Patterns/LocalCount.lean) · [When a table exists](problems/binary-pattern-log-concavity/Lean/LocalAxis.md#table) |
| [When is the extra pattern too long?](problems/binary-pattern-log-concavity/Lean/LongPattern.md) | $p\ge5$ and $32(k+3)^2z\le p$ imply $G\ge D+1/(3n)$ at every supported length in all four orientations. | [Lean proof](problems/binary-pattern-log-concavity/Lean/Patterns/LongPatternReference.lean) · [Explicit cutoff](problems/binary-pattern-log-concavity/Lean/Patterns/LongPatternBound.lean) |
| [Can the cutoff be independent of the weight?](problems/binary-pattern-log-concavity/Lean/Uniform.md) | For $K\le k\le J$, put $M=J+3$ and $L=\lfloor K/2\rfloor$. If $p\ge\max\{104M^3P,32M^2L(L+1)P^2\}$, then $G\ge D+1/(3n)$ for all $z\ge0$. The same columns suffice at every weight. | [Lean bound](problems/binary-pattern-log-concavity/Lean/Patterns/UniformCutoff.lean) · [All minimizers in a band](problems/binary-pattern-log-concavity/Lean/Uniform.md#finite) |

</details>

<details>
<summary>Score bands on the whole axis, recovery and the six exceptions</summary>

| Scope | Sharp result | Proof |
|---|---|---|
| [Can a score band use one table?](problems/binary-pattern-log-concavity/Lean/ScoreBands.md) | For $K\le k\le J$ including the first odd $j\ge K$, one table plus $D$ gives the value and all ties throughout the first-order cap. If $j\le P$, it works on the whole nonnegative axis. Validity in the band always has a finite test. | [Common list](problems/binary-pattern-log-concavity/Lean/Patterns/RayCap.lean) · [All contacts at bounded scores](problems/binary-pattern-log-concavity/Lean/Patterns/RayContacts.lean) · [Removing the ceiling](problems/binary-pattern-log-concavity/Lean/Ray.md#scores) |
| [Can the optimum keep changing at large weights?](problems/binary-pattern-log-concavity/Lean/Ray.md) | For $j\le J$, eventually one rational formula of degree at most $J+1$ gives $\Gamma_J$, and the full set of minimizing centers is fixed. A finite table for the value on the whole axis exists exactly when finitely many real rational formulas suffice. | [Two simultaneous limits](problems/binary-pattern-log-concavity/Lean/Ray.md#corner) · [Winners](problems/binary-pattern-log-concavity/Lean/Patterns/RayWinners.lean) · [Criterion for the value](problems/binary-pattern-log-concavity/Lean/Patterns/RayGlobal.lean) |
| [When can the winning length diverge?](problems/binary-pattern-log-concavity/Lean/Cover.md) | For $K\le k\le J$ with $J\ge j$, the infimum is continuous on $[0,\infty)$. If winning lengths tend to infinity, eventually only orientation IV at $p=P,k=j$ occurs. The weights approach the valid first-order root from the right. | [One finite list and one column](problems/binary-pattern-log-concavity/Lean/Cover.md#column) · [All ties](problems/binary-pattern-log-concavity/Lean/Cover.md#root) · [Assumptions for all scores](problems/binary-pattern-log-concavity/Lean/Cover.md#all) |
| [When does one word rule out all larger weights?](problems/binary-pattern-log-concavity/Lean/Slope.md) | If $j>P$ or $(P,K)\in\{(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)\}$, a fixed center with $k\le j$ fails at every sufficiently large weight. For the six exceptions a word of length at most $16$ gives an algebraic upper bound in a bracket of width $10^{-12}$. | [Sharp rate of decrease](problems/binary-pattern-log-concavity/Lean/Slope.md#rate) · [Six crossings](problems/binary-pattern-log-concavity/Lean/Slope.md#six) · [Necessity for unbounded validity](problems/binary-pattern-log-concavity/Lean/Patterns/SlopeExceptions.lean) |
| [How many centers can ever fail?](problems/binary-pattern-log-concavity/Lean/Ratio.md) | For $K\le k\le J$ and $j\le J$, the set of centers with $G<D$ at any nonnegative weight is finite exactly when $j\le P$. The same criterion holds for all pairs $(z,c)$ with $G_c(z)=D(z)$, including at invalid weights. | [Proof in both directions](problems/binary-pattern-log-concavity/Lean/Patterns/RatioDichotomy.lean) · [Explicit length bound at large weights](problems/binary-pattern-log-concavity/Lean/Ratio.md#length) |
| [Exact recovery rule for bounded scores](problems/binary-pattern-log-concavity/Lean/Recovery.md) | For any $J\ge j$, every sufficiently large weight passes all scores $K\le k\le J$ exactly when $j\le P$ and $(P,K)\notin\{(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)\}$. All finite comparisons then become strict together. | [Proof](problems/binary-pattern-log-concavity/Lean/Patterns/RecoveryClassification.lean) · [Additional input for unrestricted scores](problems/binary-pattern-log-concavity/Lean/Recovery.md#tail) |
| [Every permanent failure](problems/binary-pattern-log-concavity/Lean/Permanent.md) | For $j\le P$, a fixed center fails at arbitrarily large weights precisely on the [list](problems/binary-pattern-log-concavity/Lean/Permanent.md#list). It has $p=P$, one possible length, $k\le14$ and $n\le30$. Both bounds are sharp. Each listed center fails exactly above one algebraic weight. | [Classification](problems/binary-pattern-log-concavity/Lean/Patterns/PermanentClassification.lean) · [Sharp example](problems/binary-pattern-log-concavity/Lean/Patterns/PermanentSharp.lean) · [Uniformity in the score](problems/binary-pattern-log-concavity/Lean/Permanent.md#tail) |
| [First contact and eventual minimum in the six cases](problems/binary-pattern-log-concavity/Lean/Champion.md) | Among permanent failures, orientation III crosses first at score $5$ for $P=5$ and $K$ for $P=6,7$. Among all supported centers in each fixed band $K\le k\le J$, $J\ge j$, the eventual winner has $p=P$ and score $\min(J,7)$ or $K$, respectively. | [The two exact switches on the list](problems/binary-pattern-log-concavity/Lean/Champion.md#switches) · [Every eventual minimizer](problems/binary-pattern-log-concavity/Lean/Patterns/ChampionBand.lean) |
| [Which length wins at $P=1$?](problems/binary-pattern-log-concavity/Lean/ThreeBit.md) | Let $K\ge2$ and $J\ge j$. In the band $K\le k\le J$, eventually only orientation IV with $p=1,k=j$ wins. The length is $10$ for $j=3$, $12$ for $j=5$ and $(3j+7)/2$ for $j\ge7$. The two slope ties favor the longer word at every $z>0$. | [Winning positions](problems/binary-pattern-log-concavity/Lean/ThreeBit.md#formula) · [Tie comparison](problems/binary-pattern-log-concavity/Lean/ThreeBit.md#ties) · [Condition for unbounded scores](problems/binary-pattern-log-concavity/Lean/ThreeBit.md#all) |

</details>

<details>
<summary>Signs at finite weights, fixed-center limits and sharp constants</summary>

Here $p+2$ is the actual pattern length. The fixed-center limit and the simultaneous growth of score and weight need different estimates. See the Lean indexes for [coefficient signs](problems/binary-pattern-log-concavity/Lean/README.md#signs), [limiting slopes](problems/binary-pattern-log-concavity/Lean/README.md#fixed-rate) and [unbounded scores](problems/binary-pattern-log-concavity/Lean/README.md#unbounded-scores).

| Scope | Sharp result | Proof |
|---|---|---|
| [Sharp loss for exactly three bits](problems/binary-pattern-log-concavity/Lean/ThreeBit.md#cap) | For $p=1$, all $k\ge K$ and $z>0$, the unattained supremum of $-G/z$ is $4/3$ at $K=1$, $24/25$ at $j=3$, and $2(j+4)/(3(j+2))$ at $j\ge5$. With $K\ge2$, both splits at the listed position eventually win without a score ceiling. For $P=K=1$, [all three-bit centers are strictly above the reference](problems/binary-pattern-log-concavity/Lean/Axis.md#three). | [Least upper bound](problems/binary-pattern-log-concavity/Lean/Patterns/ThreeBitCap.lean) · [All winners](problems/binary-pattern-log-concavity/Lean/Patterns/ThreeBitRestricted.lean) |
| [How much does the boundary change the loss?](problems/binary-pattern-log-concavity/Lean/HermiteRate.md) | In the three-step Hermite limit, the sharp supremum is $2/3$ without the boundary correction and $40/147$ with it. Only excess $m=3,5$ or $m=10$, respectively, can approach these values. | [Sharp bounds](problems/binary-pattern-log-concavity/Lean/HermiteRate.md#peaks) · [Approaching the supremum](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteRateSequences.lean) · [Scope of the limit](problems/binary-pattern-log-concavity/Lean/HermiteRate.md#scope) |
| [Do the sharp limits occur for words?](problems/binary-pattern-log-concavity/Lean/Excess.md) | For $p=1$ and arbitrary excess, both bounds hold as $k\to\infty$, uniformly over $z>0$. The loss $-G/z$ tends to its bound exactly when $k/z\to0$ and eventually only the indicated excesses occur. | [Literal examples](problems/binary-pattern-log-concavity/Lean/Excess.md#result) · [Exact normalization](problems/binary-pattern-log-concavity/Lean/Excess.md#proof) · [Unrestricted excess](problems/binary-pattern-log-concavity/Lean/Excess.md#scope) |
| [Can a three-bit center change sign twice?](problems/binary-pattern-log-concavity/two-run/dimer-sign.md) | For $p=1$ the determinant has at most one negative coefficient. Exactly when $r$ is odd and $m\ge3$, it changes sign once. For $m\ge3$ the loss satisfies $-G/z<4/(k+1)+8/(m+4)$ at every $z>0$. | [Finite proof](problems/binary-pattern-log-concavity/two-run/dimer-sign.md#cassini) · [Sharp bound](problems/binary-pattern-log-concavity/two-run/dimer-sign.md#limit) · [Root estimate](problems/binary-pattern-log-concavity/two-run/dimer-sign.md#root) · [Coefficients in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSignSigns.lean) · [Literal bound in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSignBound.lean) · [Crossing in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSignCross.lean) |
| [Which scores guarantee a target loss?](problems/binary-pattern-log-concavity/two-run/dimer-sign.md#score) | For $p=1$ and $z>0$, the loss is below $C_\epsilon+4/(k+1)$ for every length. The constants $C_0=2/3$ and $C_1=40/147$ drop to $3/5$ and $15/56$ off the maximizing excesses. | [Lean cutoff](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSignPeak.lean) · [Integer maxima](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteRateMaximum.lean) |
| [Where does the coefficient test stop?](problems/binary-pattern-log-concavity/two-run/small-pattern-sign.md) | For $2\le p\le4$ the ordinary determinant can have a negative coefficient only at degree $r=k+\rho$, and $-G/z<4/(k+1)$ for every $z>0$ on the support. For $p\ge5$, any positive odd degree can be the leading negative term in every orientation. | [Finite proof](problems/binary-pattern-log-concavity/two-run/small-pattern-sign.md#kernel) · [Lean on the counterexamples](problems/binary-pattern-log-concavity/Lean/Patterns/SmallSignFailure.lean) · [Parity estimate](problems/binary-pattern-log-concavity/Lean/Patterns/SmallSignParity.lean) |
| [How many positive roots can one center have?](problems/binary-pattern-log-concavity/two-run/many-roots.md) | Every degree $d_*\ge1$ occurs with $d_*$ simple positive roots, for the same parameters across all orientations and splits. Already $p=16,k=18,n=64$ gives four roots in orientation III. | [Construction](problems/binary-pattern-log-concavity/two-run/many-roots.md#construction) · [Quartic](problems/binary-pattern-log-concavity/two-run/many-roots.md#four) · [Integer checks](problems/binary-pattern-log-concavity/two-run/verify_many_roots.py) · [Lean for the quartic](problems/binary-pattern-log-concavity/Lean/Patterns/ManyRootsQuartic.lean) |
| [When are two roots guaranteed for patterns of eight bits or more?](problems/binary-pattern-log-concavity/two-run/many-roots.md#eight) | For $p\ge6$ choose $n=2k+\rho+d+p-2$. Every $k\ge11$ gives two simple positive roots for each orientation and split. Score $10$ has a counterexample. | [Uniform bound](problems/binary-pattern-log-concavity/Lean/Patterns/ManyRootsMargin.lean) · [Lean draft for two roots](problems/binary-pattern-log-concavity/Lean/Patterns/ManyRootsTwo.lean) · [Sharp cutoff](problems/binary-pattern-log-concavity/Lean/Patterns/ManyRootsTen.lean) |
| [What is the sharp large-weight slope?](problems/binary-pattern-log-concavity/two-run/fixed-rate.md) | Fix the center before taking $z\to\infty$. For $P\ge2$, the supremum of $(k+2)\lim(-G/z)$ is attained exactly for $P=6,\ 1\le K\le11$. For $P=4,5$ the supremum is $1/2$. | [All cutoffs](problems/binary-pattern-log-concavity/two-run/fixed-rate.md#result) · [Sharp bound and equality in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/FixedRateMaximum.lean) · [Proof guide](problems/binary-pattern-log-concavity/two-run/fixed-rate.md#lean) · [Rational checks](problems/binary-pattern-log-concavity/two-run/verify_fixed_rate.py) |

</details>

<details>
<summary>Optimal lengths, density bounds, critical roots and switches</summary>

| Scope | Sharp result | Proof |
|---|---|---|
| [Which lengths minimize at a given weight?](problems/binary-pattern-log-concavity/Lean/IntegerSearch.md) | For $K\le k\le J$ with $j\le J$, at any $z\ge0$ a finite set covers all minimizers. The infimum is rational for rational weights and algebraic for algebraic weights. | [Lean selection rule](problems/binary-pattern-log-concavity/Lean/Patterns/IntegerSearchMinimum.lean) · [Value](problems/binary-pattern-log-concavity/Lean/Patterns/IntegerSearchField.lean) · [Independent rational solver](problems/binary-pattern-log-concavity/two-run/score_band.py) |
| [Which length reaches density 1 first?](problems/binary-pattern-log-concavity/Lean/Peak.md) | Lengths $57$ and $58$ are uniquely first and second. The first threshold is in $(1187190.2024,1187190.20276)$. For $P\le55,K\le209$ the reference is at least 0.01% below the capped minimum for every positive weight. | [Rational certificate](problems/binary-pattern-log-concavity/Lean/Peak.md#row) · [Score range](problems/binary-pattern-log-concavity/Lean/Barrier.md#region) · [Remaining hypothesis for words](problems/binary-pattern-log-concavity/Lean/Barrier.md#tail) |
| [First odd-column sign change](problems/binary-pattern-log-concavity/two-run/critical-function/04-discrete.md) | For each $P\ge1$ in direction IV with $p=P$, two neighboring odd scores suffice to certify the least first-correction root. In 25 rational brackets the minimizing score is unique. | [Lean comparison](problems/binary-pattern-log-concavity/Lean/Patterns/AxisSecant.lean) · [Integer certificates](problems/binary-pattern-log-concavity/Lean/Patterns/AxisTable.lean) |
| [When the first correction vanishes](problems/binary-pattern-log-concavity/Lean/Second.md) | The second correction settles the long-word comparison at 256 roots. For $P=1,\ 10\le K\le31$ or $(P,K)=(2,58),(2,59),(3,690),(3,691)$, the largest valid weight is strictly below the first-order root. | [Lean expansion](problems/binary-pattern-log-concavity/Lean/Patterns/SecondGap.lean) · [Strict bounds](problems/binary-pattern-log-concavity/Lean/Patterns/SecondEndpoints.lean) · [Integer check](problems/binary-pattern-log-concavity/Lean/check_second.py) |
| [Which lengths win near a critical root?](problems/binary-pattern-log-concavity/Lean/Turning.md) | For direction IV with $p=P$ at the first odd score and a positive second term, every sufficiently large length wins alone on an interval in the column tail. The optimal length divided by the first failing length tends to **2**. Lean certifies the sign for 486 cutoff pairs. | [Integer comparisons](problems/binary-pattern-log-concavity/Lean/Patterns/TurningMinima.lean) · [Sharp rounding error](problems/binary-pattern-log-concavity/Lean/Patterns/TurningSharp.lean) · [Global hypotheses](problems/binary-pattern-log-concavity/Lean/Turning.md#global) |
| [Can a tangent contact prevent switching?](problems/binary-pattern-log-concavity/Lean/CriticalOrder.md) | For $K\le k\le J$ with $j\le J$, infinitely many formulas can be necessary only to the right of a valid first-order root. There the minimum compares a moving tail with a finite list of contacts. No derivative test is required. | [Exact criterion](problems/binary-pattern-log-concavity/Lean/CriticalOrder.md#switch) · [Any leading order](problems/binary-pattern-log-concavity/Lean/CriticalOrder.md#rates) · [All scores under a finite cover](problems/binary-pattern-log-concavity/Lean/CriticalOrder.md#full) |
| [When does the first failure stabilize?](problems/binary-pattern-log-concavity/Lean/Joint.md) | Just above any finite first-order root $W$, one fixed shortest witness persists or all failing lengths diverge. With a finite cover and transverse contacts, divergence is equivalent to requiring infinitely many rational formulas for the optimum. | [Dichotomy](problems/binary-pattern-log-concavity/Lean/Patterns/JointFirst.lean) · [Criterion and hypotheses](problems/binary-pattern-log-concavity/Lean/Joint.md#switch) |
| [Score five for four-letter extras](problems/binary-pattern-log-concavity/Lean/Axis.md#fifth) | At the septic root $34.40365248\ldots$, every supported finite length beats its column limit for all splits of direction IV with $p=2$. Above it all sufficiently long lengths fail. | [Lean endpoint](problems/binary-pattern-log-concavity/Lean/Patterns/FifthEndpoint.lean) · [Optimal score](problems/binary-pattern-log-concavity/Lean/Patterns/FifthOptimal.lean) |
| [Optimal length at score five](problems/binary-pattern-log-concavity/Lean/Fifth.md) | For the same three splits above the root, every $n\ge24$ is uniquely optimal on an open interval. At $z=35$ the first length below the limit is $461$ and the minimum occurs at $913$. | [Lean rounding rule](problems/binary-pattern-log-concavity/Lean/Patterns/FifthReal.lean) · [Switches](problems/binary-pattern-log-concavity/Lean/Patterns/FifthWinners.lean) · [Exact examples](problems/binary-pattern-log-concavity/Lean/Patterns/FifthLengths.lean) |

</details>

<details>
<summary>Find the proof by starting length, cutoff and actual pattern length</summary>

**Starting parameters and cutoffs**　[Sum over domino counts](problems/binary-pattern-log-concavity/two-run/critical-function/25-edge.md) · [Half-circle integral](problems/binary-pattern-log-concavity/two-run/critical-function/25-four.md) · [Certificates](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_four.txt) · [Finite-family criterion in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/TwoIntervals.lean)

| Scope | Sharp result | Proof |
|---|---|---|
| [All cutoffs at $P=1$](problems/binary-pattern-log-concavity/two-run/critical-function/15-axis.md) | For every $K$ the validity set is a single interval. For $10\le K\le1\,140\,000$ a specified finite center determines the endpoint. For $K\ge1\,212\,000$ every endpoint contact has $p\ge55$. | [Bulk](problems/binary-pattern-log-concavity/two-run/critical-function/15-body.md) · [Support edge](problems/binary-pattern-log-concavity/two-run/critical-function/15-edge.md) · Analysis and computed bounds |
| [Small-parameter classification](problems/binary-pattern-log-concavity/two-run/critical-function/07-small.md) | For 711 specified pairs with $1\le P\le19$, the validity set is a single interval. It is unbounded for 19 pairs. A finite word determines 369 endpoints and a long-word limit determines 323. | [Endpoint table](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_inventory.txt) · [Lookup](problems/binary-pattern-log-concavity/two-run/critical-function/two_inventory.py) · [Extra-hit log-concavity](problems/binary-pattern-log-concavity/two-run/critical-function/07-search-ulc.md) · Analysis and certificates |
| [All cutoffs from 25 to 54](problems/binary-pattern-log-concavity/two-run/critical-function/22-axis.md) | For $25\le P\le54$ every cutoff gives at most two intervals. When $K<10^{18}$, the even and odd thresholds decide between one and two, with positive length for both intervals in the latter case. | [Thresholds](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_saddle.txt) · [Integrals](problems/binary-pattern-log-concavity/two-run/critical-function/22-integral.md) · [Tail](problems/binary-pattern-log-concavity/two-run/critical-function/22-tail.md) |
| [All cutoffs for $P\ge55$](problems/binary-pattern-log-concavity/two-run/critical-function/16-axis.md) | For $88\le K\le277$ the exact threshold $B(K)$ separates one interval below it from two at and above it. For $2\le P\le54$ separate even and odd thresholds solve the comparison restricted to actual $p\ge55$. | [Thresholds](problems/binary-pattern-log-concavity/two-run/critical-function/two_curve_cuts.txt) · [Smaller starting values](problems/binary-pattern-log-concavity/two-run/critical-function/16-offset.md) · [Interval checks](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_saddle.txt) |
| [Low cutoffs](problems/binary-pattern-log-concavity/two-run/critical-function/14-low.md) | For $P\ge55,\ K\le87$ and 2,538 further pairs with $88\le K\le123$, validity holds exactly on $[0,W]$. No finite word attains the infimum there. Infinitely many optimal lengths occur on the failure side if $W<\infty$. | [Integer differences](problems/binary-pattern-log-concavity/two-run/critical-function/11-orthant.md) · [Contact slopes](problems/binary-pattern-log-concavity/two-run/critical-function/11-integral.md) · Analysis and computed bounds |
| [When does the formula recover?](problems/binary-pattern-log-concavity/two-run/critical-function/07-window.md) | For $P\ge381289$, validity is permanent for $K\le87$. For $K\ge88$ let $j$ be the first odd score at least $K$. Recovery is permanent if $j\le P$. For $j>P$ one algebraic weight decides whether a second interval exists. | [Eight exact columns](problems/binary-pattern-log-concavity/two-run/critical-function/07-window.md) · [Rounding law](problems/binary-pattern-log-concavity/two-run/critical-function/07-limits.md) · [Long words](problems/binary-pattern-log-concavity/two-run/critical-function/08-tail.md) · Analysis and interval certificates |
| [One cutoff across all weights](problems/binary-pattern-log-concavity/two-run/critical-function/03-phase.md) | For $P,K$ both sufficiently large, finite minimizers can only be I at $k=K$ or IV at $p=P$ and the first odd $j\ge K$. For every $P\ge1$ and sufficiently large $K$, the formula holds on at most two intervals. | [Two-interval theorem](problems/binary-pattern-log-concavity/two-run/critical-function/03-return-fixed.md) · [Switching threshold](problems/binary-pattern-log-concavity/two-run/critical-function/03-return-count.md) · Analysis |

**Comparisons by actual score, weight and word length**

| Scope | Sharp result | Proof |
|---|---|---|
| [Actual scores through 191](problems/binary-pattern-log-concavity/two-run/critical-function/17-rows.md) | In the remaining cases with $2\le P\le54$, every actual score $k\le191$ is strict up to $W$ except possibly at $p=P=2$, where each contact crosses downwards. | [Coefficient checks](problems/binary-pattern-log-concavity/two-run/critical-function/two_rows.cpp) · [Report](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_rows.txt) |
| [All strings at actual parameter two](problems/binary-pattern-log-concavity/two-run/critical-function/20-double.md) | For $P=2$ and $22\le K<10^{18}$, the actual $p=2$ subfamily gives one interval. It ends at $W$ for $j\le57$ and at a finite contact below it for $j\ge59$. | [Support](problems/binary-pattern-log-concavity/two-run/critical-function/20-support.md) · [Report](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_double.txt) |
| [Comparison at fixed weight and score](problems/binary-pattern-log-concavity/two-run/critical-function/21-compare.md) | For $34\le p\le54,\ k\ge192$, $1\,150\,000\le z\le20\,000\,000$ and $.81\le e\le.965$, some integer length at $p'=55$ gives a strictly smaller gap in the same direction. | [Error bound](problems/binary-pattern-log-concavity/two-run/critical-function/21-model.md) · [Report](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_inner.txt) |
| [High scores at small tilt](problems/binary-pattern-log-concavity/two-run/critical-function/18-contact.md) | For $2\le p\le24$ and $k\ge192$ in range (2), every contact up to $W$ has negative left derivative. The proof uses a slope comparison between odd scores. | [Integral bounds](problems/binary-pattern-log-concavity/two-run/critical-function/18-integrals.md) · [Report](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_shallow.txt) |
| [All small tilts](problems/binary-pattern-log-concavity/two-run/critical-function/19-tilt.md) | For $2\le p\le24$, $k\ge192$ and $K<10^{18}$, all contacts up to $W$ with $t\le6$ and $H\le2$ cross downwards. There is no upper bound on the actual score. | [Second root](problems/binary-pattern-log-concavity/two-run/critical-function/19-tiny.md) · [Report](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_tilt.txt) |
| [Reduction to short strings](problems/binary-pattern-log-concavity/two-run/critical-function/23-belt.md) | Outside the small table, for $2\le P\le24,\ K<10^{18}$, it suffices to compare short strings satisfying $3\le p\le24,\ k\ge192,\ H>2$ against a set with at most two intervals. | [Two roots](problems/binary-pattern-log-concavity/two-run/critical-function/23-wide.md) · [Weight bounds](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_belt_weight.txt) · [Quadrature](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_belt.txt) |
| [Short strings and support](problems/binary-pattern-log-concavity/two-run/critical-function/24-axis.md) | At most two intervals for $P\ge5$ and every $K$. Outside the table with $2\le P\le4,\ K<10^{18}$, the [final step](problems/binary-pattern-log-concavity/two-run/critical-function/25-axis.md) covers $p=4,\ k\ge192,\ H>2$. | [Support](problems/binary-pattern-log-concavity/two-run/critical-function/24-support.md) · [Integral](problems/binary-pattern-log-concavity/two-run/critical-function/24-arc.md) · [Error bounds](problems/binary-pattern-log-concavity/two-run/critical-function/24-error.md) · [Report](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_cone.txt) |

</details>

<details>
<summary>Other patterns, whole rows and relative log-concavity</summary>

| Scope | Sharp result | Proof |
|---|---|---|
| [All extra lengths and orientations](#joint-lengths) | The two-term formula holds at all cutoffs through **$\zeta=4.413436\ldots$**. All infima and minimizers are known for $0\le z\le9/2$. | [Proof](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) · [decisive column in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean) |
| [Entire weight axis](#global-activity) | For fixed minimum pattern length and cutoff, one finite set of pattern lengths and scores suffices for all $z\ge0$. Switches have at most one accumulation point. | [Global proof](problems/binary-pattern-log-concavity/two-run/global-activity.md) · [Tail bound](problems/binary-pattern-log-concavity/two-run/global-tail.md) |
| [Every sufficiently long row](#eventual) | **Any cutoff and weight**. One polynomial root decides strict log-concavity. The limiting endpoint changes status once per minimum pattern length. | [Proof](problems/binary-pattern-log-concavity/two-run/envelope-eventual.md) · [Lean switch](problems/binary-pattern-log-concavity/Lean/Patterns/EventualSwitch.lean) |
| [Relative log-concavity](problems/binary-pattern-log-concavity/two-run/tilts.md) | For two finite positive references with convex adjacent ratios in both directions including natural zeros, one positive tilt replaces both arbitrary truncations. For positive Bessel shapes and scales preservation holds exactly for $a=b\ge3/2,\ t=s$. | [Classification](problems/binary-pattern-log-concavity/two-run/bessel.md) · [Lean scope](CONTRIBUTIONS.md#tilts) · [One-sided comparison](problems/binary-pattern-log-concavity/two-run/review.md#r3) |

</details>

<details>
<summary>Find ten further results and proofs by topic</summary>

**Weights, length restrictions and infinitely many switches**

| Scope | Sharp result | Proof |
|---|---|---|
| [Strict bounds at every cutoff](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) | Two comparisons decide $G>\eta$ for **every nonnegative target** when $0\le z\le9/2$. One odd score suffices for strict log-concavity. | [Integer certificates](problems/binary-pattern-log-concavity/two-run/verify_envelope_endpoint.py) · [critical equation](problems/binary-pattern-log-concavity/Lean/Patterns/LowColumn.lean) · [earlier low targets](problems/binary-pattern-log-concavity/two-run/envelope-low.md) |
| [Which word lengths matter?](problems/binary-pattern-log-concavity/two-run/envelope-extremizers.md) | For any unbounded set of lengths and activity interval $[l,u]\subseteq[0,9/2]$, the upper endpoint suffices. In the exceptional case only two neighboring lengths need comparison. | [Activity order](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointWeight.lean) and [length tails](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointTail.lean) in Lean for score 3. General subsets use analysis. |
| [Every cutoff at any given weight](problems/binary-pattern-log-concavity/two-run/envelope-effective.md) | A finite reduction includes negative gaps. **Rational weights give rational infima.** For algebraic weights the exact infimum is computable and algebraic. | [Proof](problems/binary-pattern-log-concavity/two-run/envelope-tail.md) · [single-column solver](problems/binary-pattern-log-concavity/two-run/verify_envelope_minimum.py) |
| [Infinitely many switches](problems/binary-pattern-log-concavity/two-run/envelope-steps.md) | With extra lengths from 3 up and $K=2$ or $3$, **every integer word length from 283 on** wins on its own interval within $4.4<z<4.5$. The optimal gap is negative. | [Separation proof](problems/binary-pattern-log-concavity/two-run/envelope-separation.md) · [Lean for column 3](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdSwitches.lean) |
| [Arbitrary positive weights](problems/binary-pattern-log-concavity/two-run/envelope.md) | At large cutoffs the worst case moves from a column limit to a long pattern and then to the shortest allowed pattern. All nonnegative sharp constants are determined. | [Analysis](problems/binary-pattern-log-concavity/two-run/envelope-phases.md) · [interval proof](problems/binary-pattern-log-concavity/two-run/envelope-shape.md) |

**Fixed lengths, multiple patterns and worst scores**

| Scope | Sharp result | Proof |
|---|---|---|
| [Worst position at a given large length](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md) | At most five candidates across all orientations, pattern lengths, retained scores and any compact weight interval | [Row minima](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md) · [Every real target](problems/binary-pattern-log-concavity/two-run/eventual-targets.md) |
| [More than two patterns](#multiple-patterns-and-weights) | At unit weight and $K=1$, adding $0111$ to the original pair gives a unique finite minimum at $(29,2)$. Adding $001$ instead gives infimum $-\infty$. | [Global comparison](problems/binary-pattern-log-concavity/two-run/triple-sharp.md) · [unboundedness in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/Multiple.lean) |
| [Fixed word length](problems/binary-pattern-log-concavity/two-run/length-profile.md) | At fixed $0\le z\le1$ and large cutoffs, extra lengths 4–26 need only the first two columns. From 27 on, the minimizer can skip a positive fraction of the row. | [Analysis](problems/binary-pattern-log-concavity/two-run/length-growing.md) · [Lean examples](problems/binary-pattern-log-concavity/Lean/Patterns/LongJumps.lean) |

**Independent scores and ordered compositions**

| Scope | Sharp result | Proof |
|---|---|---|
| [Independent sums](problems/binary-pattern-log-concavity/two-run/sums.md) | With the number of original-pair words unrestricted and the cutoff on their total score, the sharp bound tends to $0.97277777728\ldots$ as $K\to\infty$. | [Asymptotic proof](problems/binary-pattern-log-concavity/two-run/sums.md) |
| [Weighted compositions](problems/binary-pattern-log-concavity/two-run/compositions.md) | For integer steps, increase the part count by $u>0$ and change length by $v$, possibly negative, at admissible positions. Average weights preserve log-concavity for all log-concave part weights of interval support exactly when $v\le u$. | [Nonnegative steps](problems/binary-pattern-log-concavity/Lean/Patterns/LengthDirection.lean) · [rectangle inequality for all steps](problems/binary-pattern-log-concavity/Lean/Patterns/LengthRectangle.lean) |

</details>

[**Contribution review in 17 topics**](CONTRIBUTIONS.md#section-review)　See [uniform sufficiency at the endpoint](problems/binary-pattern-log-concavity/two-run/review.md#r1), [one finite table for all weights](problems/binary-pattern-log-concavity/two-run/review.md#r2) and [simultaneous removal of both truncations](problems/binary-pattern-log-concavity/two-run/review.md#r3).

[**Exact calculator**](problems/binary-pattern-log-concavity/two-run/sharp_bound.py) · [Example commands](problems/binary-pattern-log-concavity/two-run/envelope.md#checks) · [Nested patterns](problems/binary-pattern-log-concavity/RESULTS.md#multiple) · [Arbitrary pattern sets](problems/binary-pattern-log-concavity/two-run/bulk-laws.md) · [Critical weights](problems/binary-pattern-log-concavity/two-run/activity.md) · [All results and proof status](problems/binary-pattern-log-concavity/RESULTS.md) · [Reproduction and audit](problems/binary-pattern-log-concavity/RESULTS.md#verify)

<a name="comparisons"></a>

## Contributions at a glance

[**77 comparisons, with sources and proof status**](CONTRIBUTIONS.md) · [中文对照](CONTRIBUTIONS.zh-CN.md) · [Derivations and search limits](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#scope)

**Review of 19 December 2026.** Of the 48 earlier candidate entries, 23 retain their main assessment and 25 separate out prior steps or deductions. Several entries can share one increment. The [finite odd-column estimate](CONTRIBUTIONS.md#fibonacci) together with the even bound implies the [cutoff infimum and characterization of approaching sequences](CONTRIBUTIONS.md#cutoff). The other 29 entries retain their 18 December assessments.

<details>
<summary>Compare prior results, additional steps and verification scope</summary>

| Result | Closest comparison | What the proof adds | Verification |
|---|---|---|---|
| [Sharp endpoint](CONTRIBUTIONS.md#endpoint) | [Column three](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#critical) forces the quartic by expansion | Uniform sufficiency for every orientation, pattern length, score and finite word, including $\zeta$ | Lean through $z=1$ and for the obstruction. Analysis and certificates for the full range |
| [All weights](CONTRIBUTIONS.md#global) | [Real elimination](https://arxiv.org/pdf/1409.1534#page=5) applies after reduction. [A single-column expansion](problems/binary-pattern-log-concavity/two-run/review.md#r2) gives tail switches | A finite list of patterns and scores for all $z\ge0$, at most one accumulation point, [global switches from length 283](problems/binary-pattern-log-concavity/two-run/envelope-steps.md) for $P=1,K=2,3$ | Analytic. Lean for the decisive column |
| [Fibonacci cutoff](CONTRIBUTIONS.md#fibonacci) | [Ordinary strictness](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex) and the [fixed-column term](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) were public | One argument for every odd column at every finite length. A separate [certificate covers the first 75 odd columns](problems/binary-pattern-log-concavity/two-run/review.md#r9) | Lean from words |
| [Convolution](CONTRIBUTIONS.md#powers) | [Liu A.1](https://arxiv.org/pdf/2610.06338v1#page=49) proves one-power sufficiency. Two powers adapt the symbol | Necessity examples, elementary proof, [interior marked bounds and two-row split estimates](problems/binary-pattern-log-concavity/two-run/review.md#r5) | Lean for the classification, marked and two-input bounds |
| [Bessel references](CONTRIBUTIONS.md#bessel) | [Interval localization](https://arxiv.org/pdf/2004.12005v4#page=9) and [Turán recurrence](https://arxiv.org/pdf/math/0401299#page=4) | Beyond the [one-sided deduction](problems/binary-pattern-log-concavity/two-run/review.md#r3), remove both truncations and classify pairs including the Poisson boundary | Lean for these families |
| [Arbitrary finite pattern sets](CONTRIBUTIONS.md#bulk) | An [existing expansion](problems/binary-pattern-log-concavity/two-run/review.md#r4) handles interior scores after a phase check | A [single-row divisibility test](problems/binary-pattern-log-concavity/two-run/bulk-laws.md) at unit weights, confined to the nondegenerate interior | Analytic proof and [integer checks](problems/binary-pattern-log-concavity/two-run/verify_bulk.py) |
| [Nested chains](CONTRIBUTIONS.md#chains) and [independent sums](CONTRIBUTIONS.md#sums) | [Run counts](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) and [large powers](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) | All-length classification for unit chains, and total-score asymptotics for independently scored words | Analytic with certificates. Lean covers specified cases and reductions |
| [Mixed compositions](CONTRIBUTIONS.md#heterogeneous) and [avoidance](CONTRIBUTIONS.md#avoidance) | Both follow using [Efron monotonicity](problems/binary-pattern-log-concavity/two-run/compositions.md#efron) and [Inoue–Aki run counts](problems/binary-pattern-log-concavity/two-run/avoidance.md#joint-runs) | Merging two parts, four boundary choices and the first-column correction in II | Lean for the original statements. Analytic source reductions |
| [Tilings](CONTRIBUTIONS.md#tiles) and [factorial failures](CONTRIBUTIONS.md#edge-laws) | [Synchronization](problems/binary-pattern-log-concavity/two-run/铺砖计数的对数凹性.md#synchronization) and [uniform integral estimates](problems/binary-pattern-log-concavity/two-run/edge-expansion.md#saddle-comparison) | Local bounds after grouping three or four cells, weighted crossing lengths and a multi-pattern sign test | Analytic proofs and independent arithmetic checks |
| [Johnson's bound](problems/binary-pattern-log-concavity/two-run/johnson.md) | The full-support case follows directly from [Efron monotonicity](https://arxiv.org/pdf/1404.5886#page=27) | A second derivation from the local two-input inequality | Both proofs in Lean |

</details>

**Scope of review, 19 December 2026.** No equivalent of the uniform finite bound for all odd columns, endpoint sufficiency across patterns or simultaneous removal of truncations was found in the public material checked. This is a limited search, with [a preview-only paper](problems/binary-pattern-log-concavity/two-run/review.md#scope), [an unavailable source](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#rays) and a [contemporaneous overlap on compositions](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#parts). A Lean proof verifies the linked statement. It cannot establish priority.

<a name="joint-lengths"></a>

## One sharp bound across all pattern lengths

**[Exact endpoint theorem](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md)** · [Proof of the insertion estimate](problems/binary-pattern-log-concavity/two-run/endpoint-insertion.md) · [Exact calculator](problems/binary-pattern-log-concavity/two-run/sharp_bound.py) · [All weights](#global-activity) · [Arbitrary weights at large word lengths](#eventual)

For each minimum extra length $P+2\ge3$ and score cutoff $K\ge1$, let $j$ be the first odd integer at least $K$. Put $C_0=1,\ C_1=P,\ C_{i+2}=P C_{i+1}+zC_i$. Over all four orientations, all allowed patterns and all supported word lengths and scores, the answer for $0\le z\le\zeta$ is

$$
\boxed{\displaystyle\inf G=\min\left\{\frac{K+1}{K+2},
\frac{j+1}{j+2}\left(1-\frac{(j+1)z^j}{C_j^2}\right)\right\}.}
$$

**The endpoint is sharp.** The unique positive root of $4z^4-10z^3-30z^2-16z-3$ is $\zeta=4.413436023838113\ldots$. Up to and including this root, every finite gap is strictly above the limit of its own column. For **every** $z>\zeta$, score 3 of $10$ paired with $100$ or $110$ falls below the formula at $P=1,\ K=2$ or $3$ for all sufficiently large word lengths.

**Every cutoff is classified through $z=9/2$.** The formula stays sharp and strict except at $P=1,\ K\in\{2,3\},\ z>\zeta$. In that case a [finite word length minimizes the gap](problems/binary-pattern-log-concavity/two-run/envelope-steps.md). At $z=9/2$, the minimum occurs at length 283 for $P=1,\ K=2$. Raising the minimum extra length by one gives $P=2$ and a positive infimum of $623/1690$, approached only at infinity.

[Lean proves the finite-word formula through weight 1](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeUnit.lean), [the infimum of column limits at all weights](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeSharp.lean) and [the sharp obstruction for every weight above the root](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean). The extension through $9/2$ uses analysis, [integer certificates](problems/binary-pattern-log-concavity/two-run/verify_envelope_endpoint.py) and an [insertion theorem in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointInsertion.lean) with explicit hypotheses.

<a name="global-activity"></a>

## One finite set of patterns and scores for the entire weight range

**[Global theorem and proof](problems/binary-pattern-log-concavity/two-run/global-activity.md)** · [Uniform tail estimates](problems/binary-pattern-log-concavity/two-run/global-tail.md) · [Independent integer checks](problems/binary-pattern-log-concavity/two-run/verify_global_activity.py)

For each $P,K$, **one finite list of pattern lengths and scores suffices for every $z\ge0$**, including negative optimal gaps. The list has no prescribed weight cap. Its size is an existence result. On a bounded interval there is also an [effective reduction](problems/binary-pattern-log-concavity/two-run/envelope-effective.md).

Only the shortest descending pattern paired with $10$, at the first retained odd score $j$, can require unbounded minimizing word lengths. If $P\ge j$, finitely many rational functions suffice on the whole axis. If $P<j$, the changes of minimizer have **at most one accumulation point**, approached only from the right. [The quartic example](problems/binary-pattern-log-concavity/two-run/envelope-steps.md) realizes that possibility. These conclusions use analytic estimates, including a sharp $2/3$ tail constant for three-letter patterns.

<a name="eventual"></a>

## Every sufficiently long row, with no upper bound on the weight

**[Sharp threshold and proof](problems/binary-pattern-log-concavity/two-run/envelope-eventual.md)** · [Any target gap](problems/binary-pattern-log-concavity/two-run/eventual-targets.md) · [All row minimizers](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md) · [Exact calculator](problems/binary-pattern-log-concavity/two-run/eventual_bound.py)

Keep $P,K$ fixed. Let $U$ be the unique positive solution of $(j+1)U^j=C_j(P,U)^2$, using the recurrence above. For each $z\ge0$, all four orientations, all extra lengths at least $P+2$ and all scores $k\ge K$ have **$G>0$ at every sufficiently large word length** exactly when

$$
 \boxed{z<U\quad\text{or}\quad (z=U\ \text{and}\ j<J(P)).}
$$

The endpoint changes from included to excluded just once. The first excluded odd scores $J(1),J(2),J(3)$ are **19, 109, 757**, so the first cutoffs with an excluded endpoint are 18, 108, 756. The same test covers a closed weight interval by using its upper end. When the test fails, a shortest descending pattern paired with $10$ gives a negative gap in column $j$ at **every** sufficiently large length.

Short words can behave differently. At $z=17$ and $K=17$ the test passes even for $P=1$, yet $10$ paired with $110$ fails at length 35. [Lean verifies this reversal](problems/binary-pattern-log-concavity/Lean/Patterns/EventualReversal.lean), the [criterion for all fixed columns](problems/binary-pattern-log-concavity/Lean/Patterns/EventualSwitch.lean) and [the three switches](problems/binary-pattern-log-concavity/Lean/Patterns/EventualExamples.lean). The common starting length across all columns uses analysis. For any compact weight interval, the exact minimum of each sufficiently long row requires **at most five candidates**.

<a name="examples"></a>

## Using the formula

Where the formula holds, take the second candidate for odd $K$. For even $K$ the first wins exactly when $(j+1)^3z^j\le C_j^2$, including ties. At $P=2,\ K=2,\ z=1$ the answer is $3/4$. Approaching it requires the extra length to tend to infinity.

**When is every finite gap positive?** For $0\le z\le9/2$, simply test $(j+1)z^j\le C_j^2$. More generally, for any nonnegative target $\eta$, every finite gap is strictly above $\eta$ exactly when

$$
 \eta\le\frac{K+1}{K+2},\qquad (j+1)z^j\le\left(1-\frac{j+2}{j+1}\eta\right) C_j^2.
$$

Equality is allowed in the test. For minimum extra length 3 and $K=2$ or $3$, the threshold for $G>1/8$ is $z=3/2$. Run `python3 sharp_bound.py 1 2 --threshold 1/8` in the two-run directory to reproduce it.

At larger weights a finite word can beat every column limit. For each fixed $P$ and all sufficiently large $K$, the [joint theorem](problems/binary-pattern-log-concavity/two-run/envelope.md) characterizes $G>\eta$ for **every** $0\le\eta\le1$, even when $\eta$ varies with $K$. For $P=1$, the first extra lengths to reach levels $1,1/2,1/4$ in the **continuous density profile** are **57, 138, 398**. For ordinary strict log-concavity the shortest allowed extra pattern fails first.

**Why a finite list of word lengths fails.** In the [switching example](problems/binary-pattern-log-concavity/two-run/envelope-steps.md), $10$ paired with $100$ or $110$ at score 3 determines the infimum. The switch points accumulate at the unique positive root of $4z^4-10z^3-30z^2-16z-3=0$. At $z=4.5$ the minimizing word length is 283. At the exact rational $z=4.41343602383812$ it is **3,534,123,909,962,772**. [Lean proves the length comparison](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdSwitches.lean) in this column from literal word counts. [Analysis and integer certificates](problems/binary-pattern-log-concavity/two-run/envelope-separation.md) exclude all other columns, lengths of the extra pattern and orientations.

From the [two-run directory](problems/binary-pattern-log-concavity/two-run/README.md), run `python3 sharp_bound.py 1 3 4.41343602383812` to reproduce the large minimizer without enumerating word lengths. The inputs are the minimum extra length minus two, the score cutoff and the exact weight. For even lengths only, `python3 sharp_bound.py 1 3 9/2 --min-word 2 --stride 2` gives 282. Even an arbitrarily sparse unbounded set of lengths has infinitely many switches. The original quadratic asymptotic near the endpoint survives exactly when successive retained lengths have ratio tending to 1.

[Two-candidate proof](problems/binary-pattern-log-concavity/two-run/envelope-exact.md) · [Extremizing sequences for $z\le9/2$](problems/binary-pattern-log-concavity/two-run/envelope-extremizers.md) · [Finite-word proof for large cutoffs](problems/binary-pattern-log-concavity/two-run/envelope-finite.md) · [Small-gap expansion](problems/binary-pattern-log-concavity/two-run/envelope-series.md) · [Reproduce the certificates](problems/binary-pattern-log-concavity/two-run/envelope.md#checks)

<a name="ronova"></a>

## 1. The Ronova theorem for every cutoff

[Revised English PDF](problems/binary-pattern-log-concavity/paper/ronova.pdf) · [中文 PDF](problems/binary-pattern-log-concavity/paper/ronova.zh-CN.pdf) · [Paper sources and build](problems/binary-pattern-log-concavity/paper/README.md) · [Prior results and finite-length contribution](CONTRIBUTIONS.md#section-fib)

Count occurrences of $10$ and $011$ in binary words of length $n$ ending in $1$. Overlaps count, so $1011$ scores twice. Let $b_{n,k}$ count words of score $k$ and $d_n=\lfloor(2n-2)/3\rfloor$. For a positive cutoff $K$, let $j$ be the first odd integer at least $K$.

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)
>C_K=1-\frac{j}{F_{j+3}^2}.
$$

Here $F_0=0$, $F_1=1$ and $F_{m+2}=F_{m+1}+F_m$. **The bound is strict at every finite length** for $K\le k\le d_n$. The infimum over these positions is exactly $C_K$. A sequence approaches the infimum exactly when $n\to\infty$ and eventually $k=j$. Every positive even column satisfies $G_{n,k}>1$.

| Cutoff $K$ | Sharp lower bound $C_K$ | Extremal column |
| --- | ---: | ---: |
| $1$ | $8/9$ | $1$ |
| $2$ or $3$ | $61/64$ | $3$ |
| $4$ or $5$ | $436/441$ | $5$ |

[Proof for all cutoffs](problems/binary-pattern-log-concavity/proof.en.md#all-cutoffs) · [Lean proof from word counts](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [Extremizing sequences](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffExtremizers.lean) · [Integer checks](problems/binary-pattern-log-concavity/verify.py)

<a name="extension-to-two-run-factors"></a>

## 2. Two columns suffice for four families of weighted patterns

Choose a base pattern $10$ or $01$ and an extra pattern $0^a1^b$ or $1^a0^b$, where $a,b\ge1$ and $a+b\ge3$. Each hit scores one point. A word with $h$ extra hits has weight $z^h$, with $0\le z\le1$ and $0^0=1$. Now $b_{n,k}$ is the total weight at score $k$.

For each orientation, the split between runs does not affect the counts at a given $a+b$. Write $g_k=\lim_{n\to\infty}G_{n,k}$. For every positive cutoff $K$,

$$
G_{n,k}>g_k,\qquad
\inf_{\substack{n\ge1,\ k\ge K\\b_{n,k}>0}}G_{n,k}=\min\{g_K,g_{K+1}\}.
$$

The first inequality holds at every supported positive score. For extra lengths at least four, **$G>1/3$ is sharp across all four orientations**. For $10$ paired with $0^a1^b$ of length five at unit weight, the [first two distinct cutoff constants](problems/binary-pattern-log-concavity/Lean/Patterns/StripOriginal.lean) are $166/169$ and $20155/20164$.

[Formula for the two limits and proof](problems/binary-pattern-log-concavity/two-run/uniform.md) · [Lean proof for all lengths](problems/binary-pattern-log-concavity/Lean/Patterns/StripFamily.lean) · [Common sharp bound](problems/binary-pattern-log-concavity/Lean/Patterns/StripFloor.lean) · [All reversals](problems/binary-pattern-log-concavity/Lean/Patterns/StripRows.lean)

<a name="convolution"></a>

## 3. Exactly which factorial powers survive convolution?

Let two finite nonnegative sequences have capacities $M,N$ and interval support. Normalize a sequence of capacity $M$ by multiplying entry $i$ by $(i!)^\alpha((M-i)!)^\beta$. Use the same exponents at capacity $N$ and at capacity $M+N$ for the ordinary convolution.

If both normalized inputs are log-concave, the normalized convolution is log-concave for every such pair **if and only if**

$$
(\alpha,\beta)\in[0,1]^2 .
$$

On the diagonal this is division by $\binom{M}{i}^{\alpha}$ up to a constant. A related inequality preserves a common scaled bound in $[0,1]$ when independent scores are added. For any fixed positive number of words scored as in Theorem 1, with arbitrary lengths and cutoff one, the sharp bound stays $8/9$.

**Attribution.** [Liu (2026), Lemma A.1](https://arxiv.org/pdf/2610.06338v3#page=48) already proves sufficiency on the diagonal. The same [Lorentzian symbol](problems/binary-pattern-log-concavity/two-run/convolution-prior.md) admits separate exponents. The necessity examples, elementary proof and Lean equivalence are distinct contributions. [Wang–Yeh (2007)](https://arxiv.org/pdf/math/0504164v7#page=6) gives the one-ended coefficientwise case at $c=1$ and nonnegative integer shifts. The [local bound](problems/binary-pattern-log-concavity/two-run/local-convolution.md) retains the two split distributions. Its [harmonic strengthening](problems/binary-pattern-log-concavity/two-run/local-comparison.md) is analytic. [Johnson's full-support question](problems/binary-pattern-log-concavity/two-run/johnson.md) has two Lean proofs, including one by conditional monotonicity.

[Local inequality](problems/binary-pattern-log-concavity/two-run/local-convolution.md) · [Two-exponent theorem](problems/binary-pattern-log-concavity/two-run/power-convolution.md) · [Lean equivalence](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerSharp.lean) · [Binomial powers](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerRange.lean) · [Independent Fibonacci words](problems/binary-pattern-log-concavity/Lean/Patterns/ConvFibonacci.lean)

<a name="multiple-patterns-and-weights"></a>

## When does a finite word length decide the answer?

| Patterns at unit weight, $K=1$ | Infimum of $G$ | Where it occurs |
| --- | ---: | --- |
| $10,011$ | $8/9$ | Only in the [limit at $k=1$](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) |
| $10,011,0111$ | $500025/528529$ | Only at [$(n,k)=(29,2)$](problems/binary-pattern-log-concavity/two-run/triple-sharp.md) |
| $10,001,011$ | $-\infty$ | [Column one is unbounded below](problems/binary-pattern-log-concavity/Lean/Patterns/Multiple.lean) |

Lean proves the first and third rows. For the middle row it checks the [value at the minimizer](problems/binary-pattern-log-concavity/Lean/Patterns/NestedEval.lean). The global comparison uses an analytic proof with exact checks.

**Fixed positive weight.** For each fixed extra length and sufficiently large cutoff, lengths 3 through 15 always reduce to two column limits. From length 16 on, a large enough weight makes a finite length in column $K$ decisive. The lowest critical weight occurs at extra length 57. [Lean proves the length-16 boundary for the limiting profile](problems/binary-pattern-log-concavity/Lean/Patterns/DensitySharp.lean). The [finite minimizer and ordering of thresholds](problems/binary-pattern-log-concavity/two-run/density.md) use analytic estimates and rational certificates.

**Prescribed gap.** Fix $0\le\eta<1$ and require $G>\eta$ everywhere above or at the cutoff. For each fixed extra length and orientation, the admissible positive weights form an open interval for sufficiently large $K$. Its endpoint can have a finite limit, grow linearly, or grow on the scale $K^2/\log^2 K$. The [threshold theorem](problems/binary-pattern-log-concavity/two-run/activity.md) is analytic. The [three-letter case](problems/binary-pattern-log-concavity/two-run/hermite.md) uses two [sharp Hermite inequalities proved in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteSharp.lean).

## Further results on weights, nested patterns and independent sums

For [arbitrary positive weights](problems/binary-pattern-log-concavity/two-run/positive-pairs.md), minimizing the fixed-column limits can require the fourth retained column. For example, at $10,011$ with weight 20 on each $011$, column 4 beats columns 1 to 3. At weight 2 the sharp infimum is 1 at every positive cutoff and is strict at every finite position.

At extra length four, $K=256$ and $z=5220$, every retained column limit exceeds $0.18$. Each orientation has a gap below $-0.07$ at word length 701. [Exact finite calculations](problems/binary-pattern-log-concavity/two-run/verify_activity.py)

At unit weight, for $10,011,0111,01111,\ldots,01^q$ with $q\ge4$, every supported positive column has $G>1$. The sharp infimum is 1 at every positive cutoff. The [all-length classification](problems/binary-pattern-log-concavity/two-run/chains-uniform.md) covers four orientations with consecutive nested thresholds. [Lean proves](problems/binary-pattern-log-concavity/two-run/nested-lean.md) the counting identities, support, fixed-column limits and the obstruction to a larger bound. The strict finite inequality uses exact integer and interval certificates outside Lean.

With [positive extra-hit weights](problems/binary-pattern-log-concavity/two-run/weighted-caps.md), the chain of four patterns has a [critical weight](problems/binary-pattern-log-concavity/two-run/cap-window.md) of approximately 1.3489683472. An interval of order $\sqrt n$ then fails the factorial comparison, with a triangular limiting law for its centered size. The proof uses asymptotic analysis and exact certificates.

[Convolution preserves a common lower bound](problems/binary-pattern-log-concavity/two-run/convolution.md) and [Lean proves a stronger coefficientwise inequality](problems/binary-pattern-log-concavity/two-run/convolution-lean.md). Imposing a cutoff only on the **sum** leads to a different limit. As the cutoff increases with the number of words unrestricted, the [best constant](problems/binary-pattern-log-concavity/two-run/sums.md) tends to $0.97277777728\ldots$. For sufficiently large cutoffs $K$, two powers of the Fibonacci exponential generating function suffice to compute the infimum. There is no explicit starting $K$ yet.

For $01$ paired with $100$ or $110$, one word has $G>1$ at every positive odd score. At unit weight, the first limiting violation with two equal lengths occurs at score 7. The [Lean proof](problems/binary-pattern-log-concavity/two-run/sums-critical.md) establishes the sharp weight threshold $3/4$ and the exact finite switches at lengths 246127 and 178726 for scores 7 and 9. [Fixed mixtures](problems/binary-pattern-log-concavity/two-run/sums-fixed.md) and [unrestricted sums of such pairs](problems/binary-pattern-log-concavity/two-run/sums-even.md) have separate large-cutoff formulas.

See also the [criterion for arbitrary pattern sets](problems/binary-pattern-log-concavity/two-run/bulk-laws.md) away from both edges.

<a name="reproduce"></a>

## Proof and formalization

[Reproduce the proofs](problems/binary-pattern-log-concavity/Lean/README.md) · [Single Lean import](problems/binary-pattern-log-concavity/Lean/Patterns.lean) · [Axiom audit](problems/binary-pattern-log-concavity/Lean/Audit.lean) · [Verification workflow](.github/workflows/verify.yml) · [Original paper, v0.3.4](https://github.com/sunke251127-debug/solved-math-problems/releases/download/v0.3.4/binary-pattern-log-concavity.pdf)

Lean 4.28.0 proves the main theorems in Sections 1–3. The [two-term formula](#joint-lengths) is formalized for column limits at every nonnegative weight and for finite words on $0\le z\le1$. The uniform classification for large weights uses an analytic proof with rational certificates. The general finite reduction is a computability result. The included solver optimizes one fixed column over all word lengths. For the original word counts, the [verification program](problems/binary-pattern-log-concavity/verify.py) independently checks all 332,667 supported positive positions through $n=1000$. The [citation metadata](CITATION.cff) describes the v0.3.4 release. Cite the commit used for later extensions.

## Relation to earlier work

**Ordinary strictness and quantitative bounds.** The [14 October 2026 source in xzwwwwww/math](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex) already proves ordinary strict log-concavity and gives the support and run sum. Its proof also yields the even-column improvement after retaining Newton's normalization. The [weighted Cassini argument](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#binary) follows from earlier sign comparisons. The additional estimate controls every finite odd column against its own Fibonacci limit. The infimum and the characterization of approaching sequences then follow.

The [earlier fixed-column formula](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) gives an upper bound on the best constant. Theorem 1 proves the matching strict inequality at **every finite length**. It combines Newton's inequalities with a weighted Cassini estimate and a [tiling argument](problems/binary-pattern-log-concavity/tiling-proof.md). [Literature and scope of the extensions](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md)

[Scott Schubr’s December 2026 preprint](https://research.luminaryoddities.org/big-descent-log-concavity-pattern-avoiding-permutations/v/1) also proves ordinary strict log-concavity. Its weighted model assigns an additional factor of $z$ to words starting with 1. The [weight comparison](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#schubr) gives the exact conversion.

[Yu's question (2.9)](https://arxiv.org/pdf/1010.2043#page=8) is addressed for [specific references](CONTRIBUTIONS.md#tilts). The [Bessel classification](problems/binary-pattern-log-concavity/two-run/bessel.md) needs both the elimination of truncated intervals and the reference-matching conditions. The [normalized composition direction and equality test](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#parts) overlap a public manuscript submitted by Zhongjia Xie under the name OpenAI Codex on 17 December 2026. The variable change is explicit. Publication priority is undetermined.

**Terminology and research process.** Ronova is a name chosen for this project. OpenAI Codex assisted with the mathematical development, proof writing, programming, formalization and literature comparison. The author reports relying on the reported Lean checks of the original $8/9$ and $61/64$ results when submitting them. The present axiom audit concerns the linked Lean statements. It establishes neither publication priority nor independent human review of the manuscript.

<details>
<summary>Early comparisons, release history and the author’s original note</summary>

The weighted Cassini lemma follows by combining the coefficient sign change proved by Johnson, Kontoyiannis and Madiman in 2008 with the classical polynomial Cassini identity. We use it to control the gap at odd indices. [2008 preprint, Eq. (32) and proof of Lemma 4.3](https://arxiv.org/pdf/0805.4112v1#page=18)

The 2024 generating function of Elizalde, Rivera Jr. and Zhuang already implies the $k=1$ limit and rules out constants greater than $8/9$ when $r=1$. Their bijection transfers our quantitative bound to big descents in permutations avoiding both $123$ and $132$. In September 2026, Xiaojian Zeng obtained a sharp factor of $2$ in a conditional inequality for two free event positions. [Elizalde, Rivera Jr. and Zhuang, Theorem 3.5 and Lemma 3.6](https://arxiv.org/pdf/2408.15111v2#page=21) · [Zeng's manuscript](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex)

On 1 December 2026, FlareZ123/sniper gave the support, the binomial sum and strict log-concavity at every interior index. For all sufficiently large lengths, its endpoint and uniform asymptotic formulas imply the $8/9$ bound. For $k\ge2$, the same argument gives the eventual $61/64$ bound after expanding the third column to determine the sign of the error. The result proved here covers every length, including all possible finite exceptions. The linked tiling proof identifies the additional estimates needed to recover that result from the earlier recursion. [Strict log-concavity and the tiling recursion](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [Endpoint formulas](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md) · [Uniform asymptotic estimate, Eq. (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

The [project's v0.2.0 release](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.2.0) records the $8/9$ result. The release date documents the project history without establishing priority.

> I just let AI have a go at this. It said the proofs for $8/9$ and $61/64$ passed Lean’s checks, so I turned them in. If you spot any mistakes, please let me know! I made up the theorem names on a whim, so go easy on me ヽ(*≧ω≦)ﾉ

</details>
