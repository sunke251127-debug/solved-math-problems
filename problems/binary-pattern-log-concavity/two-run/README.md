# Sharp cutoff constants for binary pattern counts

[Repository home](../../../README.md) · [中文导读](overview.zh-CN.md) · [Results index](../RESULTS.md) · [Lean theorems and tests](../Lean/README.md) · [Prior work](PRIOR_ART.md)

[**Contribution register**](../../../CONTRIBUTIONS.md) · [Scope of the search](PRIOR_ART.md#scope) · [Corrections](PRIOR_ART.md#correction)

**[Variable minimum length](critical-function/README.md)** gives the [critical weight for every starting parameter](critical-function/03-window-full.md), the [one-cutoff result for large cutoffs](critical-function/03-return-fixed.md) and [reproducible checks](critical-function/README.md#verification). These research drafts use analysis and computation. They are outside the earlier priority review and Lean audit.

Use this page to find proofs. The [original fixed-column term](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) gives the Fibonacci candidates. The extra ingredient is the strict odd-column bound at every finite length. In the joint problem [expanding column three](PRIOR_ART.md#critical) forces the quartic. The main sufficiency argument controls the other columns, all orientations and arbitrarily long patterns as well. [Review of the joint results](../../../CONTRIBUTIONS.md#section-joint)

[**Review by topic**](../../../CONTRIBUTIONS.md#section-review) · [Full derivations](review.md) · [Query log](review-queries.tsv) · [Exact checks](verify_review.py)

The comparisons separate [global switches from tail behavior in one column](review.md#r2), [two-sided truncations from one-sided convex order](review.md#r3) and [a one-row divisibility test from an interior asymptotic expansion](review.md#r4). The [first 75 odd columns](review.md#r9) also have an independent finite-difference certificate. The proof for infinitely many columns remains essential.

## Main results

| Question | Theorem | Proof status |
| --- | --- | --- |
| Can a single finite list cover the entire nonnegative weight axis? | [Yes for lengths of extra patterns and scores](global-activity.md). At most one column can have unbounded minimizing word lengths, with at most one accumulation point of switches. | [Combinatorial and analytic proof](global-tail.md) · [Integer checks](verify_global_activity.py) |
| Which short extra patterns allow at most one negative coefficient in the ordinary determinant, at the top? | [Three bits](dimer-sign.md) and [four to six bits](small-pattern-sign.md) have this property. The extension fails at every larger length. | Finite coefficient proofs with [independent checks](verify_small_sign.py). [Lean for three bits](../Lean/Patterns/DimerSignSigns.lean). |
| How many times can a fixed center change sign? | [Any number](many-roots.md), with every root positive and simple. A [quartic at length 64](many-roots.md#four) has four changes. | [General proof](many-roots.md#construction) · [Finite checks](verify_many_roots.py) · [Two-root family](many-roots.md#eight) · [Lean draft](../Lean/Patterns/ManyRootsTwo.lean) |
| Which centers maximize the large-weight slope after scaling by the score? | [A sharp formula for all cutoffs](fixed-rate.md). The supremum is attained exactly at $P=6$ and $1\le K\le11$. | [Lean bounds](../Lean/Patterns/FixedRateScore.lean) · [Sharp half bound](../Lean/Patterns/FixedRateSharp.lean) · [Polynomial checks](verify_fixed_rate.py) |
| Which activities preserve strict log-concavity in every sufficiently long word length? | [Any cutoff, one limiting root](envelope-eventual.md). The endpoint is included just below a unique switch in the first retained odd score. The first switches are 19, 109 and 757. | [Lean column test](../Lean/Patterns/EventualSwitch.lean) · [Examples](../Lean/Patterns/EventualExamples.lean) · Analytic uniformity |
| Which positions decide the entire row? | [At most five candidates](eventual-minimum.md) for each sufficiently large length, any fixed cutoff and any compact activity interval. [Every real target](eventual-targets.md) has a corresponding row test. | Analysis and density certificates · [Independent checks](verify_eventual.py) |
| How far does the formula hold for all pattern lengths and cutoffs? | [Exactly up to the positive quartic root](envelope-endpoint.md), $\zeta=4.413436023838113\ldots$. Beyond it, the third score of $10$ paired with $100$ or $110$ falls below the formula. | Lean proves the [sharp obstruction](../Lean/Patterns/EndpointQuartic.lean), the [unit interval](../Lean/Patterns/EnvelopeUnit.lean) and [all column limits](../Lean/Patterns/EnvelopeSharp.lean). |
| What are the exact infimum and the test for $G>\eta$? | For $0\le z\le9/2$, [all cutoffs and real targets](envelope-endpoint.md) are decided by two candidates and one exceptional [finite minimum](envelope-steps.md). [Exact calculator](sharp_bound.py). | [Insertion proof](endpoint-insertion.md) and [integer certificates](verify_envelope_endpoint.py). Lean proves the [insertion comparison](../Lean/Patterns/EndpointInsertion.lean) under explicit hypotheses. |
| Does thinning the word lengths change the answer? | [Only in the exceptional case](envelope-extremizers.md) through $u=9/2$. Arbitrary unbounded sets still give infinitely many switches. The quadratic asymptotic survives exactly when successive retained lengths have ratio tending to 1. | Analysis for arbitrary subsets. Lean proves [monotonicity in the weight](../Lean/Patterns/EndpointWeight.lean) and the [tail rule](../Lean/Patterns/EndpointTail.lean) in column 3. |
| Can every given algebraic weight be handled at every cutoff? | [Effective finite reduction](envelope-effective.md), including negative optimal gaps. Rational weights give rational optima. | [Uniform tail bound](envelope-tail.md) and [single-column solver](verify_envelope_minimum.py) |
| How many word lengths can minimize on one compact interval? | [Infinitely many](envelope-steps.md). At cutoff 2 or 3 every integer length from 283 on occurs as $z$ ranges between 4.4 and 4.5. | [Separation proof](envelope-separation.md) with [integer certificate](verify_envelope_steps.py), [Lean for column 3](../Lean/Patterns/ThresholdSwitches.lean) |
| What changes at larger weights? | [Uniform classification](envelope.md) for all nonnegative targets at sufficiently large cutoffs. As activity grows the minimum moves from column limits to a long pattern and finally to the shortest allowed pattern. | [Analysis](envelope-finite.md) and [rational certificates](verify_envelope_shape.py) |
| Which column gives the sharp Fibonacci bound? | [The first retained odd column](../proof.en.md#all-cutoffs) for every positive cutoff. | [Lean](../Lean/Patterns/CutoffOptimal.lean) |
| How many columns suffice for a pair of weighted patterns? | [Two](uniform.md) for the infimum over all lengths, in all four orientations with $0\le z\le1$. | [Lean](../Lean/Patterns/StripFamily.lean) |
| Which normalizations are closed under convolution? | [Exactly the square](power-convolution.md) $[0,1]^2$ for two independent factorial exponents. | [Lean](../Lean/Patterns/ConvPowerSharp.lean) |
| Johnson’s backward ratios on full support | [The local and monotonicity proofs](johnson.md) combine positive increment bounds as $(1/c+1/d)^{-1}$. | [Both in Lean](../Lean/Patterns/ConvJohnson.lean) |
| Can a finite length beat every column limit? | [Yes, starting at extra length 16](density.md) for suitable fixed weights and all sufficiently large cutoffs. | [Lean for the limiting profile](../Lean/Patterns/DensitySharp.lean), analysis for finite lengths |
| How large a weight preserves a given gap? | [Three regimes](activity.md) for fixed lengths, fixed targets in $[0,1)$ and large cutoffs. | Analysis and [finite checks](verify_activity.py) |

[Counting model](计数模型.md) · [Two-run proof in Chinese](任意长度的最优常数.md) · [Independent words](#independent-words) · [Finite rows](#minimizing-columns-in-a-finite-row) · [Reproduction](#checking-the-proof)

## Joint minimum over pattern lengths

Take a base $10$ or $01$ with one extra $0^a1^b$ or $1^a0^b$. Allow every $a,b\ge1$ with $a+b\ge P+2$, where $P\ge1$. Write $j$ for the first odd integer at least $K$. Set $C_0=1$, $C_1=P$, $C_{i+2}=P C_{i+1}+z C_i$. Over all four orientations and all supported positive scores $k\ge K$ the sharp constant at $0\le z\le\zeta$ is

$$
 \min\left\{\frac{K+1}{K+2},\ \frac{j+1}{j+2}
       \left(1-\frac{(j+1)z^j}{C_j^2}\right)\right\}.
$$

Every finite gap exceeds its own column limit for $0\le z\le\zeta$, where $\zeta$ is the positive root of $4z^4-10z^3-30z^2-16z-3$. This [exact endpoint](envelope-endpoint.md) works for arbitrary selections of columns as long as arbitrarily long words remain in each one. For $\zeta<z\le9/2$ only $P=1,\ K=2,3$ need the [finite minimizer rule](envelope-steps.md). The [small-target test](envelope-low.md) has a separate proof.

For even $K$, the first candidate is approached by taking length limits in column $K$ of type IV and then increasing the pattern length. The second uses the shortest type IV pattern in column $j$. For $0\le z\le1$, [all sequences approaching the bound](envelope-extremizers.md) are characterized analytically. Lean proves [when an even cutoff needs the second candidate](../Lean/Patterns/EnvelopeSwitch.lean).

At every $z\ge0$ this expression gives the infimum of the column limits. At large cutoffs, the [two finite regimes](envelope-phases.md) have different orientations. In the long-pattern regime the first retained column of type I wins. For the continuous profile the optimal real length is unique, so at most two neighboring integers have to be compared. At level $\eta\downarrow0$ the first critical activity for this profile is asymptotic to $e^{8/\eta+9}/\eta$. Near loss of ordinary strict log-concavity, the shortest type IV pattern wins in column $j$. See the [global proof](envelope-finite.md), [small-gap expansion](envelope-series.md) and [independent checks](verify_envelope.py).

### Eventual log-concavity at arbitrary activity

With $C_i$ as in the joint formula, solve $(j+1)U^j=C_j(P,U)^2$. All permitted centers are strictly log-concave for all sufficiently large word lengths iff $z<U$, or $z=U$ and $j<J(P)$. The first excluded odd scores $J(P)$ grow as $e^{2P+2}/4$. At the critical weight the literal gap in that column approaches zero with a nonzero coefficient of $1/n$. The [proof](envelope-eventual.md) turns the sign into a quadratic comparison and proves there are no integer ties.

Run `python3 eventual_bound.py 1 19` or `python3 eventual_bound.py 2 --first-open` here. The finite [counterexample at length 35](../Lean/Patterns/EventualReversal.lean) shows why the quantifier over word lengths matters. The [second switch](eventual-minimum.md) concerns two tied column limits when weight zero is allowed. Use `python3 eventual_bound.py 2 --first-odd-tie` for that question.

## The original two-run family

Fix $a,b\ge1$. Count overlapping occurrences of $10$ and $0^a1^b$ together in binary words ending in 1. Let $b_{n,k}$ count the words of length $n$ and score $k$. The distribution depends on the two exponents only through $m=a+b$. Set $p=m-2$ and define

$$
C_{-1}=1,\qquad C_0=p+1,\qquad C_{k+1}=pC_k+C_{k-1}.
$$

For $k\ge1$ with $b_{n,k}>0$, the [computer-assisted proof](任意长度的最优常数.md) gives

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)
> c_k=1+(-1)^k\frac{pk}{C_k^2},\qquad \lim_{n\to\infty} G_{n,k}=c_k.
$$

Equivalently, $k!b_{n,k}/C_k$ is strictly log-concave on the interior of the support. For each positive cutoff $r$, the infimum of $G_{n,k}$ over all supported $k\ge r$ and all lengths is $1-pj/C_j^2$, where $j$ is the least odd integer at least $r$. For example, $0001$, $0011$ and $0111$ all give $47/49$ at $r=1$ and $1675/1681$ at $r=2,3$.

## Extensions to weighted patterns and larger sets

The [Chinese overview](overview.zh-CN.md) collects the precise domains and the verification commands. All occurrences overlap freely, including hits of different patterns at the same position. The word ends in 1.

* [Four orientations](pattern-families.md) allow either base factor, $10$ or $01$, and either direction of an additional two-run factor of length $p+2\ge3$. Give each extra hit a weight $0\le z\le1$. The recurrence becomes $f_{i+2}=p f_{i+1}+z f_i$. The sharp constant for a cutoff $K$ is the smaller of the limiting scaled gaps in columns $K$ and $K+1$. The [first proof](weighted-kernel.md) and the [Lean proof](uniform.md) use different finite checks. [Thresholds](weighted-transition.md) and [exact rounding](exact-transition.md) track the change of sign relative to 1.
* [Optimal weights for a prescribed gap](activity.md). Fix a target in $[0,1)$, a length and an orientation. At large score cutoffs $K$ the admissible positive weights form an open interval. Its endpoint can have a finite limit, grow linearly, or grow as a constant times $K^2/\log^2 K$. The analytic proof identifies the first tying column and narrows the search to at most two word lengths. For extra length four and $K=256$, the [integer test](verify_activity.py) shows a reversal at length 701 despite every retained column limit being positive.
* [Sharp growing weights for three-letter extras](hermite.md). The first failure lies at excess 7 or 20, even with a prescribed scaled gap below 1. Lean proves the [three-step Hermite inequalities](../Lean/Patterns/HermiteSharp.lean), including their exact equality cases. The finite-length argument is analytic.
* [Finite lengths versus column limits](density.md). For fixed weights and sufficiently large cutoffs, length 16 is the first extra length admitting a finite minimum strictly below every retained column limit. Length 57 has the smallest critical activity. [Lean](../Lean/Patterns/DensitySharp.lean) proves the transition for the series ratio profile from literal counts. [Analytic estimates](density-onset.md) locate the integer optimizers.
* [Positive weights beyond one](positive-pairs.md). Four retained columns suffice to minimize the fixed-column limits, sharply. The first two suffice if $K\ge3$, $p\ge3$ or the starting bits agree. The same page gives the thresholds for ordinary strict log-concavity of sufficiently long rows. For a three-letter extra, the only positive activity giving factorial strictness on a whole tail is $z=2$ with opposite starting bits. Lean proves strictness at every length for those pairs.
* [Joint equidistribution](equivalence.md) and a [run-based criterion](run-criterion.md) let several factors replace a single one. [Fixed-column optimization](fixed-column.md) treats more general sets when the zero-score graph has only simple cyclic components.
* For [16 nested triples](triple-sharp.md), the sharp bound is attained at **finite length**. The minimum for $10,011,0111$ is $500025/528529$ at $(n,k)=(29,2)$ alone. The [cutoff theorem](triple-cutoffs.md) locates the worst column and gives the exact rational answer at every cutoff. The limiting minimum as the cutoff grows is $0.991819019\ldots$.
* For $10,011,0111$, [the number of columns with $G\le1$](triple-phase.md) is $0.0397125903820069\ldots\,n+O(1)$. For $10,011$ it is [logarithmic](edge-laws.md). After adding $01111$, the count is zero at **every** word length, even if the chain continues and its length grows with the word.
* [All-length classification](chains-uniform.md). Start with run thresholds $(1,1)$ and raise either coordinate by one at each successive step. At unit weight, $(k+e)!\,b_{n,k}$ is strictly log-concave for every $n$ exactly when the total number of patterns $q$ is 1 or at least 4. Here $e=1$ for $10$ with downward extras and $e=0$ otherwise. For $q\ge4$, every positive cutoff $K$ has sharp infimum $(K+1)/(K+1+e)$ for $G$. The proof covers [four to eight patterns](chains-finite.md) and [all larger chains](chains-bounds.md). In particular it classifies the sum of the lengths of zero runs, each capped at $q$, in fair coin tosses. For [fixed positive weights up to 1](chains.md) the longer-chain result holds for all sufficiently large lengths.
* [Arbitrary positive hit weights](weighted-caps.md). Hold the number of patterns $q$ and the weight $z$ fixed. A sufficiently large score cutoff guarantees factorial log-concavity at every length exactly for $z\le(\sqrt7-1)/2$ at $q=3$, $z<z_4$ at $q=4$, and $z\le3/2$ at $q\ge5$. The conditions for entire rows differ in a few low columns. At $q=2$ the opposite orientations have an isolated positive weight $z=2$ with strictness from the first row.
* [Four-pattern critical window](cap-window.md). At $z_4\approx1.3489683472$ an interval of order $\sqrt n$ fails the factorial comparison near score $0.0531889054n$. The centered failure count has a triangular limiting distribution. The critical weight and density both have algebraic degree 36. At every sufficiently large cutoff, the global minimizing position is unique, with an explicit expansion for its length and value. These are analytic results with exact certificates.
* For arbitrary finite sets of patterns, [the middle-column criterion](bulk-laws.md) decides eventual strict log-concavity with full support on each closed subinterval of the open density range. At unit weights it reduces to a finite polynomial divisibility test. It does not address the two edges. For example, $10,001,011$ passes the middle-column test and fails ordinary log-concavity at $k=1$ for every $n\ge5$.

## Sharp inequalities for a single word

**All lengths in Lean.** The [uniform proof](uniform.md) starts with literal overlapping counts and proves the finite inequality, both scales and the infimum at every positive cutoff for every two-run extra of length at least three, all four orientations and all real weights in $[0,1]$. The [main theorems](../Lean/Patterns/StripFamily.lean) allow arbitrary splits. If only a lower bound $P+2$ on extra length and an upper bound $u$ on weight are given, the [sharp common bound](../Lean/Patterns/StripFloor.lean) at cutoff one is $\frac23(1-2u/P^2)$. Only $10$ with $100$ or $110$ can exhibit a [reversal](../Lean/Patterns/StripRows.lean) or [equality at a positive center](../Lean/Patterns/StripEquality.lean).

**Growth in the length direction.** For any two-run extra of length at least five, let $D_n$ equal $2n-1,2n-1,2n+1,2n$ in types I–IV. For every fixed column pair and every tail of lengths, the minors of order two in $b_{n,k}/\binom{D_n}{k}^{\alpha}$ are all nonnegative [exactly when $\alpha\le1$](../Lean/Patterns/DimerSharp.lean). At the critical exponent the ratio of the columns has an [explicit supremum](../Lean/Patterns/DimerLimits.lean). The [proof](dimer.md) also covers strictness, a uniform insertion estimate starting at score one, and a sharp obstruction to order three. With base $10$ and an upward extra of length eight, the indicated three-row minor becomes negative above weight $28/87$.

**Four-letter extra patterns.** With either transition and any of the six two-run blocks of length four, the [finite proof](weighted-four.md) covers all word lengths and every real $z\in[0,1]$. The [two optimal cutoff formulas](../Lean/Patterns/FourFamily.lean) hold at every positive cutoff. For $10,0011$ at unit weight the first two distinct values are $47/49$ and $1675/1681$. Across all twelve pairs at fixed weight, the smallest uncut constant on the original scale is $(2-z)/3$, achieved as a limit only in type IV. See the [orientation comparison and classification of reversals](../Lean/Patterns/FourClass.lean).

## Independent words

A [coefficientwise convolution theorem](convolution.md) with a [Lean proof](convolution-lean.md) gives a way to combine different models. If both score rows have $(k+s+1)(1-R_k)\ge c$, with their own nonnegative offsets $s$ and a common $0\le c\le1$, their independent sum has the same bound with offsets added. Here $R_k$ is the ratio of the product of the two neighboring coefficients to the square of the central coefficient. The normalized difference in the output inequality dominates the convolution of the input differences. This includes truncating each input before adding the scores. For any fixed positive number of independent Fibonacci words, the [literal tuple theorem](../Lean/Patterns/ConvFibonacci.lean) gives sharp constant $8/9$ when all scores are allowed.

The [local bound](local-convolution.md) uses both neighboring score rows. A [two-sided consequence](power-convolution.md) gives a sharp classification for arbitrary interval-supported rows of finite capacity $M$. Multiplying entry $i$ by $(i!)^\alpha((M-i)!)^\beta$ gives a log-concavity condition preserved under convolution at all capacities exactly for $(\alpha,\beta)\in[0,1]^2$. The common-exponent case is [formalized directly with binomial coefficients](../Lean/Patterns/ConvPowerRange.lean).

If only the **total** is truncated, low scores in individual words still count. Even for three Fibonacci words of length 400, [Lean verifies](../Lean/Patterns/ConvWitness.lean) that the gap at total score 4 falls below $436/441$. Allow arbitrarily many words of any lengths. Then the best constant for total score at least $K$ is
$$
0.97277777728\ldots - \frac{0.01340374631\ldots}{K}+O(K^{-2}).
$$
For every sufficiently large $K$, the worst total is $K$ and the exact infimum is the smaller of two rational gaps for powers of $\sum F_{j+3}x^j/j!$. The exponents bracket $K/\mu_*+\eta$, where $1/\mu_*=1.40381782879\ldots$ and $\eta=0.01085520250\ldots$. The [total-score theorem](sums.md) treats finite mixtures of all four orientations with fixed positive weights up to 1. Its [uniform estimates](sums-analytic.md), [rounding proof](sums-rounding.md) and [ties](sums-ties.md) do not give an explicit starting cutoff. The large-cutoff analysis uses written proofs with independent arithmetic checks.

[Two equal lengths in type II](sums-critical.md) exhibit a sharp weight threshold. For $01$ with a downward extra of length $p+2$, all sufficiently large odd scores have limiting gap below 1 exactly when $p=1$ and $z>3/4$. At unit weight, scores 7 and 9 first drop below 1 at lengths 246127 and 178726. The [weight criterion](../Lean/Patterns/ConvDownLimit.lean), [finite switches](../Lean/Patterns/ConvDownWords.lean) and [unit-weight limit](../Lean/Patterns/ConvDownUnit.lean) have Lean proofs.

**At most $M$ words of arbitrary lengths.** The [bounded-count theorem](sums-budget.md) gives a uniform leading term for finite mixtures of all four orientations via the least nondecreasing concave majorant of the excess variance. For a single type I or III, all sufficiently large cutoffs reduce to two equal-length candidates and a single length ratio. For Fibonacci words the switch to one longer word is at $K=1.45381\ldots M+1.46196\ldots\sqrt M-0.51976\ldots+O(M^{-1/2})$. With $M\ge2$ fixed, the optimal gap is $1-0.02972448535\ldots(M-1)/K+O_M(K^{-2})$. The [proof](sums-budget-proof.md) and [higher-order expansion](sums-budget-series.md) are analytic. The exact starting cutoff is unknown.

**Menus containing type IV.** When the base is $10$ with a downward extra, [the bounded-count rule](sums-budget-iv.md) simplifies for all sufficiently large $K$ and all $M\ge3$. One repeated type with equal lengths suffices, even if other families are available. For $M=2$, [a mixed pair can win](sums-budget-pair.md). For $10,100$ with weights $44/49$ and $161/256$, large odd scores select two copies of the first type. Large even scores select one of each with optimal length ratio approaching $7/8$.

For [any fixed combination](sums-fixed.md), a finite sum of powers gives the eventually unfavorable parities and the leading asymptotic of the transition lengths. This uses a [strict variance estimate](sums-variance.md). For an [unrestricted number of type II words](sums-even.md), the eventual sharp cutoff comes from the first retained even score of one type. If only odd scores are considered, the eventual infimum is 1 below or at the weight threshold and the two-word limit above it.

### Further convolution results

**Convolution and references.** [Liu's Lemma A.1](https://arxiv.org/pdf/2610.06338v1#page=49) includes diagonal sufficiency. Separate powers adapt the two coordinate factors. For the [Wang–Yeh endpoint, real offsets and scalar versus coefficientwise claims](convolution-prior.md), the hypotheses differ. The [local inequality](local-convolution.md) gives [Johnson's harmonic bound](johnson.md) on full support, also a consequence of discrete Efron monotonicity. Both deductions are formalized. A [harmonic refinement of the local inequality](local-comparison.md) has two analytic proofs. [Interval localization and the Turán recurrence](PRIOR_ART.md#references) are existing ingredients. Removing interval endpoints and matching the Bessel parameters address specific cases of Yu's question.

**Two elementary counts.** On separate words ending in 1, choose one of $01,10$ per word and add the scores. With cutoff 1 the sharp constants for $01+01,01+10,10+10$ are $4/3,5/4,6/5$. In the mixed case the length ratio tends to $1/\sqrt5$ with the $01$ word shorter. For any cutoff $K$, the first retained column gives the infimum. The constants rise strictly to 2. The [proof and formulas](parity.md) include [all minimizing sequences](../Lean/Patterns/ParityRigidity.lean) and [first-order asymptotics](../Lean/Patterns/ParityRate.lean).

**Relative log-concavity.** Given finite positive references $F,G$, suppose their forward and backward adjacent ratios are convex, with a zero at the outside endpoint. For each score, the [single-parameter test](tilts.md) gives the exact worst adjacent ratio over all inputs log-concave relative to these references. It suffices to tilt $F_i$ by $t^i$ on its entire interval, for $t>0$, and use $G$ unchanged. Inputs in the original problem may be supported on any subinterval. For output reference $F*G$, preservation forces $(F(X)/F_0)^n=(G(X)/G_0)^m$ at capacities $m,n$, even without convexity of the reference ratios. [Lean criterion](../Lean/Patterns/TiltCriterion.lean) · [power obstruction](../Lean/Patterns/TiltPowers.lean) · [prior work](PRIOR_ART.md).

**Infinite references.** A [finite completion argument](bessel.md) extends the one-parameter test to positive sequences on the nonnegative integers. For the discrete Bessel weights $u_i=t^i/(i!(a)_i)$ and $v_i=s^i/(i!(b)_i)$, closure relative to $u*v$ holds for all relative log-concave inputs exactly when $a=b\ge3/2$ and $t=s$. Below the threshold with equal references, the second column already fails for a prescribed tilt. Poisson references allow different scales. [Lean classification](../Lean/Patterns/BesselMixed.lean) · [Bessel form](../Lean/Patterns/BesselPair.lean).

## Weighted compositions

**Source comparison.** The [contemporaneous manuscript submitted by Zhongjia Xie](PRIOR_ART.md#parts) gives the sufficient directions and corresponding equality criterion after shifting each part. The [slope counterexamples and tail converse](../../../CONTRIBUTIONS.md#parts) are assessed separately. The mixed bound follows from [Efron monotonicity](compositions.md#efron) and gives the finite correction with [the endpoint formulas](avoidance.md#joint-runs). See also [the scope of synchronization](铺砖计数的对数凹性.md#synchronization) and [the saddle-point derivation of the low-column estimates](edge-expansion.md#saddle-comparison). No publication priority is assigned.

The [composition theorem](compositions.md) is independent of the alphabet. For log-concave part weights with interval support, divide the weight of all ordered decompositions of $n$ into $s$ positive parts by $\binom{n-1}{s-1}$. The average is log-concave along every arithmetic progression with step $(u,v)$ in part count and total length, for all such weights, exactly when $v\le u$ for $u>0$. Beyond that range the single weight law $m_i=i$ reverses the inequality at $(u,v),(2u,2v),(3u,3v)$.

The [rectangle inequality](../Lean/Patterns/LengthRectangle.lean), [slope classification](../Lean/Patterns/LengthDirection.lean), [minimum-part equality criterion](../Lean/Patterns/LengthSharp.lean), [tail characterization](../Lean/Patterns/LengthCharacter.lean) and [different boundary factors](../Lean/Patterns/LengthPower.lean) are proved in Lean. Run [the exact checks](verify_compositions.py) for an independent comparison.

## Minimizing columns in a finite row

**Which score minimizes the original Fibonacci gap in a given row?** For any nonempty cutoff, the minimum is unique. Odd $K$ always wins at $K$. Even $K$ wins at $K$ until a single switch to $K+1$. A [Fibonacci and Lucas formula](fibonacci-rows.md) gives the exact switch length, starting with 26, 77, 329, 1690 and 9339. These lengths are strictly log-convex. The [finite-length proof](fibonacci-middle.md) includes [rational enclosures of four integrals](fibonacci-integrals.md) to rule out earlier changes. [Lean proves the full row rule](../Lean/Patterns/FibTrace.lean) for $1\le K\le11$ and a rounding criterion for arbitrary input size.

**What changes at length 27?** For an extra pattern with two runs of total length $p+2\ge4$ and any weight in $[0,1]$, the [finite-row theorem](length-profile.md) has a sharp boundary. Up to length 26, every sufficiently large cutoff needs only its first two scores. From length 27 on, even at unit weight the minimizer can jump a distance proportional to the word length. For $n=6400$, extra length 27 and $K=448$, the four orientations have unique minimizers 501, 503, 503 and 495. [Lean proves the counting formula](../Lean/Patterns/LongLayers.lean), the [support](../Lean/Patterns/LongSupport.lean), and [four unit-weight jumps](../Lean/Patterns/LongJumps.lean) at $n=420$ from literal words.

A [uniform list of at most three scores](length-growing.md) works even when lengths and weights vary with the word. The common starting cutoff is unknown and is at least 11. When $p,n/p$ both grow, crossing a limiting value of $Kp/n$ between 0.83175 and 0.83176 moves the minimizer from $K$ to a score asymptotically much larger than $K$. The proof uses a [uniform coefficient expansion](length-saddle.md) and [42,284 rational interval boxes](length-shape.md).

**Can the worst finite score be far from the cutoff?** Yes. For length 100 and weight 1/1000, retaining scores from 48 gives the unique minimizers 56, 56, 57 and 56 in the four orientations. [Lean checks the full rows](../Lean/Patterns/TiltJumps.lean). For fixed positive weight and sufficiently large cutoffs, a [common finite-row profile](row-profile.md) needs at most four candidate scores. At weights below 0.008793740607228… the distance from the cutoff can be proportional to the length. At the critical weight it can grow like its square root. Above it, only the first two retained scores are needed. These are analytic results with no explicit starting cutoff. The [threshold at finite length](row-critical.md) has a second-order oscillation due to rounding.

**What happens at a fixed finite length?** At all [five type IV switches](switches-finite.md) the critical weight decreases strictly to its limiting value. Even at the limiting tie every nonempty finite row prefers the earlier column. The first lengths at weight one are 9, 18, 62, 2308 for a length-three extra and 68 for a length-four extra. Lean checks the [five adjacent comparisons](../Lean/Patterns/IVWords.lean), the [length-three row minima at weight one](../Lean/Patterns/IVGlobal.lean) for cutoffs through nine, and a [finite correction for all eight pairs](../Lean/Patterns/WeightedThreeAll.lean). The moving thresholds also have a two-term analytic expansion and an [integer checker](verify_switch_finite.py).

**Which column realizes the limiting minimum?** The [four irrational switches](switches.md) occur for $10$ with a descending extra on the original scale. Only $K=2,4,6,8$ can switch. Compare $z/p^2$ with the corresponding threshold. At extra length four only $K=2$ can switch, and at lengths at least five the first retained column always wins. [Lean proves the rule](../Lean/Patterns/SwitchClassification.lean) for the column limits at every length. With an extra of length three, [extremizing sequences](../Lean/Patterns/SwitchExtremizers.lean) eventually use only the minimizing columns at positive weight. At zero weight on the degree scale, [the exact condition](../Lean/Patterns/ZeroMoving.lean) is $k/n\to0$ with the first column eventually excluded in type II.

**Related Lean results.** [WeightedFamily](../Lean/Patterns/WeightedFamily.lean) proves the exact count, asymptotic constant and obstruction to a larger bound for all four orientations, all $p\ge1$ and every $z\in[0,1]$. [WeightedMixtures](../Lean/Patterns/WeightedMixtures.lean) allows each length-three pair in a convolution to have its own hit weight and positive tilt. [WeightedThreeAll](../Lean/Patterns/WeightedThreeAll.lean) proves the finite bound and exact infimum at every cutoff for all eight pairs with $p=1$ and $0\le z\le1$. The [weighted path proof](weighted-three.md) allows a distinguished first edge and avoids polynomial certificates. For $10$ with $100$ or $110$, the first negative ordinary log-concavity determinant occurs only for $z>1/2$ and only at score one. To find the first length, take $j=\lfloor 2+3/(z-1/2)\rfloor+1$. Test the sign at $j$ and use $j+1$ if it is nonnegative. [Lean verifies the entire row](../Lean/Patterns/WeightedThreeRows.lean), including the zero tail. [Multiple](../Lean/Patterns/Multiple.lean) proves the first-column failure and unbounded negative gap for $10,001,011$. [SharpWitness](../Lean/Patterns/SharpWitness.lean) proves the original first-column transition at $n=25$. For [nested chains](nested-lean.md), Lean proves the joint counting identity, support for consecutive thresholds, and the complete base-only case. For any nested list with at least two extras, even with gaps between lengths, it proves the fixed-column leading terms and limits and excludes larger uniform constants. For two and three patterns Lean checks all eight finite witnesses in the four orientations, including the values at the triple minimizers. The global lower bounds for the triples and the strict finite inequality for $q\ge4$ use written proofs with exact certificates. The [reduction](../Lean/Patterns/NestedReduction.lean) states the outstanding finite hypothesis explicitly.

## Lean coverage for the original two-run family

All names below are under `Patterns.TwoRun`. The function `count a b n k` uses the actual exponents. Theorems written for `count (a+1) (b+1) n k` use $p=a+b$.

| Step | Formal result |
|---|---|
| Literal overlapping counts, equality for all splits of one length | [count_eq_of_add_eq](../Lean/Patterns/TwoRunWords.lean) |
| Exact binomial expansion and positive support for $m\ge4$ | [count_eq_rows](../Lean/Patterns/TwoRunBridge.lean), [coeff_eq_rows](../Lean/Patterns/TwoRunDecomp.lean), [count_eq_coeff and count_pos_iff](../Lean/Patterns/TwoRunOptimal.lean) |
| Mass recurrence, Cassini identity and least column limit at every cutoff | [C_cassini, column_firstOdd and cutoff_le_column](../Lean/Patterns/TwoRun.lean) |
| Fixed-column leading term, convergence and impossibility of a larger uniform lower bound, all lengths | [count_leading, scaled_tendsto, scaled_cutoff_tendsto, larger_fails and uniform_le_cutoff](../Lean/Patterns/TwoRunOptimal.lean) |
| Strict finite bounds and exact cutoff infima for $01,001,011$ | [small_column_bound and small_cutoff_sInf](../Lean/Patterns/TwoRunBounds.lean), [even Fibonacci estimate](../Lean/Patterns/EvenLimitBound.lean) |
| Strict finite bounds and exact cutoff infima through length four, including $0001,0011,0111$ | [through_four_column_bound and through_four_sInf](../Lean/Patterns/FourOriginal.lean) |
| Strict finite bounds, integer inequality for $p\ge2$ and exact cutoff infima for every extra length | [all_column_bound, all_integer, all_cutoff and all_sInf](../Lean/Patterns/StripOriginal.lean) |
| Right endpoint for all patterns and the range $n<m$ | [last_column_bound](../Lean/Patterns/TwoRunBounds.lean), [count_short](../Lean/Patterns/TwoRunShort.lean), [short_column_bound](../Lean/Patterns/TwoRunReduction.lean) |

## Varying parameters and intermediate estimates

**No upper length cap.** The [unbounded type IV theorem](open-length.md) allows a positive lower weight as well. There are ten normalized thresholds through weight $9/2$, three in the unit interval. The proof resolves all 14 possible ties between columns. In the growing regime its leading term is $(2K l^K n)^{1/(2K+1)}$. The proof gives the next two switch terms and the asymptotic number of nearest-integer errors. Lean covers the [unit-interval thresholds](../Lean/Patterns/OpenThreshold.lean), the [infimum at all word lengths](../Lean/Patterns/StripBox.lean), [divergence in the original restricted region](../Lean/Patterns/OpenEscape.lean), and the [rounding counterexample at score two](../Lean/Patterns/OpenExample.lean). The moving-length asymptotics use an analytic proof.

**Unknown length and weight.** The [parameter theorem](parameter-window.md) reduces the uniform optimum for an integer interval of extra lengths and a real interval of hit weights to one parameter point, with a second possible point for type IV at even cutoffs on the original scale. If weight zero is included, no upper length bound is needed. In types I and II the interior weight $2/3$ can be decisive. See the [minimum over parameters](../Lean/Patterns/WindowMinimum.lean) and [word-level witnesses](../Lean/Patterns/WindowWords.lean). The [word-level infimum](../Lean/Patterns/StripBox.lean) holds with every word length allowed.

**Score one in Lean.** The [full first-column theorem](first-score.md) covers every length, split and real weight in $[0,1]$. The [infimum over the four orientations together](../Lean/Patterns/FirstClass.lean), allowing any extra length of at least four, is $1/3$ on the original scale. The pair $10,1100$ at unit weight approaches it. All negative first minors are classified, including zero-padded rows.

**All word lengths when the extra pattern is forbidden.** The [weight-zero theorem](avoidance.md) gives the exact support, a finite correction and every sharp cutoff in all four orientations. The proof identifies the three adjacent counts with products of positive-length factors. It uses [the mixed composition inequality](compositions.md) and accounts for the first-column boundary separately. The [support](../Lean/Patterns/AvoidLiteral.lean), [finite inequality](../Lean/Patterns/AvoidBridge.lean) and [infima](../Lean/Patterns/AvoidFormula.lean) are all formalized.

**Long rows in Lean.** For $p\ge2$, [the coupled walk](long-walk.md) proves the strict finite bound and the exact infimum for all four orientations and every real weight in $[0,1]$ when $N\ge2ps(s+1)$. Here $s=k$ except in type IV, where $s=k+1$. Take $N=n-1$ in I and II, $N=n$ in III and IV. See [the finite comparison](../Lean/Patterns/RunLong.lean), [the theorem from literal words](../Lean/Patterns/RunFamily.lean), and [the original unweighted specialization](../Lean/Patterns/RunOriginal.lean). A [finite correction and exact first-order limit](../Lean/Patterns/RunRate.lean) give the speed of convergence. For the first score of $10,0011$ at unit weight the gap is $47/49+1311/(343n)+o(1/n)$.

**The finite proof.** [all_integer](../Lean/Patterns/StripOriginal.lean) proves the following inequality for $p\ge2$, $k\ge1$ and every length with $b_k>0$, using the original [coefficient notation](../Lean/Patterns/TwoRunWeights.lean).

$$
C_k^2(k+1)b_{k-1}b_{k+1}<kC_{k-1}C_{k+1}b_k^2.
$$

The [proof for general weights](uniform.md) orders the shifts of the tiling kernel, controls its Cassini determinant and uses the insertion inequality to settle the infinite ranges. In the remaining cases Lean evaluates 4,379 polynomial bounds by kernel reduction. The [independent script](verify_strip.py) checks all 22,604 coefficients and tests literal counts through word length 36.

## Checking the proof

[Lean tests by topic](../Lean/README.md#tests) · [Verification workflow](../../../.github/workflows/verify.yml)

From this directory, run the following with Python 3.10 or newer and the project's pinned Lean 4.28.0 toolchain. The Fibonacci integral certificate in `check_extensions.py` also uses GNU C++17 with `__int128` support. It builds in a temporary directory and uses only integer arithmetic.

```sh
set -e
python3 check_proof.py
python3 check_extensions.py
python3 verify_sums.py --cutoff 100
python3 verify_sum_even.py
python3 verify_sum_fixed.py
python3 verify_sum_budget.py --score 105 --budget 64
python3 verify_budget_series.py
python3 verify_budget_iv.py
python3 ../verify.py
cd ../Lean
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Patterns/*.lean | sort -u)
lake build
for test in *Test.lean
do
  lake env lean "$test"
done
lake env lean Audit.lean
```

The [proof](任意长度的最优常数.md) explains the parameter regions and polynomial degree bounds. Four exact integer programs rebuild 711,223 Newton coefficients for the [first ten columns](前十列的整数证书.md), [tiling counts](铺砖计数的对数凹性.md), [local slopes](局部斜率证书.md) and [insertion inequality](插入一格砖的统一估计.md). The [four-bit case](四位模式的最优常数.md) has a separate analytic argument. The [independent checks](verify_unified.py) compare literal counts and row recurrences and test 376,160 supported cases. Those finite examples provide a cross-check only.
