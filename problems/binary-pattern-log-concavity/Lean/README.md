# Lean proofs for binary pattern counts

[Main theorems](../../../README.md) · [中文证明索引](../RESULTS.md) · [Full import](Patterns.lean) · [Axiom audit](Audit.lean) · [Expected dependencies](AxiomProfiles.txt)

<a name="proof-map"></a>

## How to check the two-interval claim

A center fixes the orientation, the two run lengths, the word length $n$ and the score $k$. The extra pattern has length $p+2$. The cutoffs require $p\ge P$ and $k\ge K$. Write $G$ for the gap at that center, $D$ for the reference and $z$ for the weight.

| What you want to check | Where to start | Scope |
|---|---|---|
| Does a given weight belong to the validity set? | [Word counts](Axis.md#model) → [`Patterns.Weighted.Axis.valid_iff`](Patterns/AxisWords.lean) | Test $G\ge D$ at every supported center. No assumption of a finite minimizer. |
| What would refute the interval count? | [Three contacts](Axis.md#band) → [`Patterns.Weighted.AxisBand.criterion`](Patterns/AxisBandUniversal.lean) | An exact criterion for all positive cutoffs. The two passing weights still require unrestricted validity. |
| Which cutoffs have a direct Lean proof draft? | [Every starting width](Axis.md#uniform-cutoff) → [Patterns.Weighted.AxisFlow.all_widths_cutoff](Patterns/AxisFlowHighCutoff.lean) | $P\ge1$, $K\ge10^{18}$. Verification pending. The cutoff restriction leaves the score unbounded. |
| Why at most two intervals? | [Local hypotheses](Axis.md#reduction) → [`Patterns.Weighted.Axis.Contacts.two_intervals`](Patterns/AxisRecovery.lean) | Conditional reduction in the remaining range $2\le P\le24$. See the [case split and external certificates](../two-run/critical-function/25-axis.md) for the analytic argument. |
| When do all sufficiently large weights work? | [Recovery for bounded scores](#permanent) → [Unrestricted scores](#unbounded-scores) | Each finite upper cutoff $J$ may have its own starting weight. The unrestricted transfer needs a uniform estimate. |
| What happens at one fixed center? | [Optimal slopes](#fixed-rate) → [Examples](FixedRateTest.lean) | For $P\ge2$ take $z\to\infty$ first, then optimize over centers. The score may vary only in the second step. |

[Full statement in Chinese](../two-run/critical-function/25-axis.md) · [中文证明范围](Axis.zh-CN.md#reduction) · [Run the checks](#reproduce-the-checks) · [What the audit checks](#what-the-audit-checks)

<details>
<summary>Browse the English and Chinese guides by question</summary>

| Question | English guide | 中文导读 |
|---|---|---|
| Where is the formula valid? | [The model and the first root](Axis.md) | [原始模型与一阶根](Axis.zh-CN.md) |
| How can we test for two intervals? | [Returns and finite tests](LocalAxis.md) | [恢复点与有限检验](LocalAxis.zh-CN.md) |
| Is a uniform length cutoff necessary? | [Two finite tables](FiniteAxis.md) | [两张有限表的等价式](FiniteAxis.zh-CN.md) |
| Can either of the first two scores attain the bound? | [Scores one and two](LowScores.md) | [最低两个得分](LowScores.zh-CN.md) |
| Which words can fail through score three? | [Exact interval and first failure](Third.md) | [得分至 3 的精确分类](Third.zh-CN.md) |
| How does the first failure constrain the optimum? | [Three possible lengths](ThirdOptimal.md) | [最短失效与最优长度](ThirdOptimal.zh-CN.md) |
| When is eight the shortest failing length? | [Short words](ShortWords.md) | [最短失效串与恢复点](ShortWords.zh-CN.md) |
| How long can the pattern be at score $k$? | [An explicit cutoff](LongPattern.md) | [显式模式长度界](LongPattern.zh-CN.md) |
| Which columns work for **every** weight? | [One pattern cutoff for the half-line](Uniform.md) | [全部权重共用的模式长度界](Uniform.zh-CN.md) |
| When does a single finite list give the infimum? | [Bounded scores](ScoreBands.md) | [得分范围与有限表](ScoreBands.zh-CN.md) |
| Can the optimum switch forever at large weights? | [One formula and all winners](Ray.md) | [无穷远处的公式与最优中心](Ray.zh-CN.md) |
| Which column can have arbitrarily long winners? | [Continuity and all ties](Cover.md) | [连续性与全部并列](Cover.zh-CN.md) |
| Which parameters force bounded validity? | [Sharp fall and six explicit crossings](Slope.md) | [最优下降界与六组交点](Slope.zh-CN.md) |
| When are all violating centers a finite set? | [Whole-axis criterion](Ratio.md) | [全轴违例与取等](Ratio.zh-CN.md) |
| Which score bands recover? | [Six exceptions and the exact rule](Recovery.md) | [六组例外与充要条件](Recovery.zh-CN.md) |
| Which fixed centers fail at arbitrarily large weights? | [Exact list and sharp bounds](Permanent.md) | [完整名单与最优上界](Permanent.zh-CN.md) |
| Which permanent center crosses first and which center wins eventually? | [Six cases and two switches](Champion.md) | [六组例外与两次切换](Champion.zh-CN.md) |
| Which length wins eventually when $P=1$? | [Three-bit patterns](ThreeBit.md) | [三位模式的最优串长](ThreeBit.zh-CN.md) |
| How does a boundary term affect the normalized Hermite loss? | [Two sharp constants](HermiteRate.md) | [两个锐常数](HermiteRate.zh-CN.md) |
| Which sequences of words approach either bound? | [All excesses](Excess.md) | [任意余量](Excess.zh-CN.md) |
| Which coefficients control a change of sign? | [Finite comparison](../two-run/dimer-sign.md) | [有限系数法](../two-run/dimer-sign.zh-CN.md) |
| Which lower coefficients can be negative at longer patterns? | [Four to six bits and counterexamples](../two-run/small-pattern-sign.md) | [四至六位与反例](../two-run/small-pattern-sign.zh-CN.md) |
| Can a fixed center have arbitrarily many positive roots? | [General construction and a quartic](../two-run/many-roots.md) | [一般构造与四次例子](../two-run/many-roots.zh-CN.md) |
| What is the sharp score factor at a fixed center? | [Limit, supremum and equality](../two-run/fixed-rate.md#lean) | [极限、上确界和等号](../two-run/fixed-rate.zh-CN.md#lean) |
| How does the integer search work? | [The two remainders and sign tests](Space.md) | [两种余长与符号判定](Space.zh-CN.md) |
| Which lengths attain the infimum at a given weight? | [All minimizers in a score band](IntegerSearch.md) | [任意权重下的最优串长](IntegerSearch.zh-CN.md) |
| Can a short word prevent infinite switching? | [Finite contacts and moving lengths](CriticalOrder.md) | [有限取等与无穷切换](CriticalOrder.zh-CN.md) |
| Which columns are needed? | [Density bounds and the minimum](Bulk.md) | [密度界与全局最小值](Bulk.zh-CN.md) |
| When does the density first reach 1? | [Thresholds and a uniform margin](Barrier.md) | [临界权重和统一余量](Barrier.zh-CN.md) |
| Which lengths are first and second? | [Rational certificates for 57 and 58](Peak.md) | [长度 57、58 的有理数证书](Peak.zh-CN.md) |
| What happens at a zero of the first correction? | [Second order](Second.md) | [二阶项与端点](Second.zh-CN.md) |
| Can a finite word attain the bound? | [Ties and degrees](Contacts.md) | [有限取等与代数次数](Contacts.zh-CN.md) |
| Can the shortest failure diverge? | [Failures and rational formulas](Joint.md) | [最短反例与有理函数切换](Joint.zh-CN.md) |
| How do the optimal lengths change? | [Length switches and rounding](Turning.md) | [串长切换与取整误差](Turning.zh-CN.md) |
| Is there a worked example? | [Score five](Fifth.md) | [第 5 列](Fifth.zh-CN.md) |

</details>

[Attribution by theorem](../../../CONTRIBUTIONS.md) · [中文贡献表](../../../CONTRIBUTIONS.zh-CN.md)

The project name Ronova refers to the cutoff theorem below. The audit checks logical dependencies of these declarations. Ordinary strictness, the fixed-column Fibonacci term, Liu's diagonal sufficiency, the shifted integer convolution bounds and classical Turán recurrences all have earlier sources or direct derivations. The Lean development gives separate proofs. See the [prior-work comparison](../two-run/convolution-prior.md), including the distinction between the elementary proof and Lorentzian operators.

The [second review](../../../CONTRIBUTIONS.md#section-review) separates the all-length odd-column estimate from its cutoff corollaries. The [new comparisons](../two-run/review.md) use convex order, Edgeworth expansions and finite differences. Their [Python checks](../two-run/verify_review.py) run separately. No new Lean statements or axioms are attributed to these comparisons.

## Main theorems

Run `lake build` in this directory. A Lean file with `import Patterns` can use all the declarations below.

[Critical weights](#critical) · [Contacts](Contacts.md) · [Switches](#switches) · [Weighted columns](#columns) · [Cutoff and convolution](#original) · [Tests](#tests) · [Reproduce](#reproduce-the-checks)

[Density](#density-bounds) · [Low scores](#score-three) · [Finite search](#finite-search) · [Uniform bounds](#uniform-bounds) · [Recovery and exceptions](#permanent)

[Three-bit patterns](#three-bit) · [Signs of coefficients](#signs) · [Fixed-center optima](#fixed-rate) · [Unrestricted scores](#unbounded-scores)

<a name="critical"></a>

### Critical weights and the validity set

| Statement | Declarations |
| --- | --- |
| Validity for literal word counts, closedness and the sharp long-word obstruction at every positive $P,K$ | [`Patterns.Weighted.Axis.valid_iff`](Patterns/AxisWords.lean) · [`Patterns.Weighted.Axis.valid_closed`](Patterns/AxisClosed.lean) · [`Patterns.Weighted.Axis.endpoint`](Patterns/AxisFailure.lean) |
| Least odd first-correction root, neighbor criterion and 25 exact brackets | [`Patterns.Weighted.Axis.sole_iff`](Patterns/AxisMinimum.lean) · [`Patterns.Weighted.Axis.IntegerTest.table_correct`](Patterns/AxisTable.lean) |
| [Second order at a critical root](Second.md) for four orientations, 256 signs and 26 strict upper bounds | [`Patterns.Weighted.Second.gap_error`](Patterns/SecondGap.lean) · [`Patterns.Weighted.Second.Bounds.certify`](Patterns/SecondCertificate.lean) · [`Patterns.Weighted.Second.strict_endpoint`](Patterns/SecondEndpoints.lean) |
| [Finite ties, count and algebraic degree](Contacts.md#bounds) for every orientation and every positive cutoff | [`Patterns.Weighted.Joint.contact.algebraic`](Patterns/ContactFinite.lean) · [`Patterns.Weighted.Joint.contact_bound`](Patterns/ContactCount.lean) · [`Patterns.Weighted.Joint.contact.length_degree`](Patterns/ContactMinimal.lean) |
| [Boundary and value](Contacts.md#boundary) under explicit detection or attainment conditions | [`Patterns.Weighted.Joint.recurrent_boundary`](Patterns/ContactNearby.lean) · [`Patterns.Weighted.Joint.Decided.in_field`](Patterns/ContactField.lean) |
| Two-interval reduction for $2\le P\le24$ under [explicit analytic hypotheses](Axis.md#reduction) | [`Patterns.Weighted.Axis.Contacts.factor`](Patterns/AxisRecovery.lean) · [`Patterns.Weighted.Axis.Contacts.two_intervals`](Patterns/AxisRecovery.lean) |
| [Two fixed successes and three minimizing centers](Axis.md#band) at every sufficiently large score ceiling | [`Patterns.Weighted.AxisBand.minimizing`](Patterns/AxisBandEdge.lean) · [`Patterns.Weighted.AxisBand.persist`](Patterns/AxisBandTriple.lean) · [`Patterns.Weighted.AxisBand.universal`](Patterns/AxisBandUniversal.lean) |
| [Derivative order across the two branches](Axis.md#slope) for every score ceiling, including the switch itself | [`Patterns.Weighted.AxisBand.branch_deriv`](Patterns/AxisBandOdd.lean) · [`Patterns.Weighted.AxisBand.active`](Patterns/AxisBandSwitch.lean) · [`Patterns.Weighted.AxisBand.necessary`](Patterns/AxisBandOrder.lean) |
| [Hit moments and the two derivative tests](Axis.md#moments) at positive weights, keeping both neighbors of the cutoff | [`Patterns.Weighted.AxisBand.gap_deriv`](Patterns/AxisBandGap.lean) · [`Patterns.Weighted.AxisBand.tilt_deriv`](Patterns/AxisBandCurvature.lean) · [`Patterns.Weighted.AxisBand.Edge.ordinary`](Patterns/AxisBandOrdinary.lean) |
| [Slope from shorter lengths](Axis.md#shorter) for each orientation, $z>0$ and $k\ge2$ | [`Patterns.Weighted.AxisFlow.difference`](Patterns/AxisFlowDifference.lean) · [`Patterns.Weighted.AxisFlow.mean_sum`](Patterns/AxisFlowShares.lean) · [`Patterns.Weighted.AxisFlow.gap_derivative`](Patterns/AxisFlowShares.lean) |
| [Positive first hit coefficient](Axis.md#first-hit) at every finite comparison $G\le D$ with $p\ge8$ | [`Patterns.Weighted.AxisFlow.no_flat`](Patterns/AxisFlowNoFlat.lean) · [`Patterns.Weighted.AxisFlow.first_hit`](Patterns/AxisFlowFirst.lean) · [`Patterns.Weighted.AxisFlow.shorter_witness`](Patterns/AxisFlowPositive.lean) |
| [Length comparison for $p=2,3$ at all weights](Axis.md#length-minor) and the two-slot descent | [`Patterns.Weighted.AxisFlow.length_minor`](Patterns/AxisFlowLengthMinor.lean) · [`Patterns.Weighted.AxisFlow.descend_many`](Patterns/AxisFlowDescent.lean) |
| [The first cutoff for all patterns through five bits](Axis.md#first-short) and the remaining tests | [`Patterns.Weighted.AxisFlow.short_bound`](Patterns/AxisFlowShort.lean) · [`Patterns.Weighted.AxisBand.six_iff`](Patterns/AxisBandSix.lean) |
| [Sharp threshold for regular slot pairs and the interval through $5/4$](Axis.md#first-window) | [`Patterns.Weighted.AxisFlow.regular_iff`](Patterns/AxisFlowThreshold.lean) · [`Patterns.Weighted.AxisBand.first_window`](Patterns/AxisBandFirstWindow.lean) |
| [One column per failed interval](Axis.md#hole) with unrestricted word lengths at both endpoints | [`Patterns.Weighted.AxisBand.pairs`](Patterns/AxisBandHole.lean) · [`Patterns.Weighted.AxisBand.Point.neighbors`](Patterns/AxisBandNeighbors.lean) · [`Patterns.Weighted.AxisBand.obstruction`](Patterns/AxisBandObstruction.lean) |
| [Three-bit patterns at the first cutoff](Axis.md#three) for all scores, word lengths and weights | [`Patterns.Weighted.AxisBand.three_gain`](Patterns/AxisBandGain.lean) · [`Patterns.Weighted.AxisBand.first_three`](Patterns/AxisBandThree.lean) · [`Patterns.Weighted.AxisBand.first_iff`](Patterns/AxisBandThree.lean) |
| [Returns and rational probes](LocalAxis.md) for any positive $P,K$. A supplied length table gives a finite two-interval test | [`Patterns.Weighted.LocalAxis.returns_iff`](Patterns/LocalShape.lean) · [`Patterns.Weighted.LocalAxis.Table.probe_iff`](Patterns/LocalFinite.lean) · [`Patterns.Weighted.LocalAxis.Table.full_test`](Patterns/LocalFinite.lean) |
| [Finite detection](LocalAxis.md#table) on compact sets and a quartic contact bound for a given table | [`Patterns.Weighted.LocalAxis.compact_iff`](Patterns/LocalCompact.lean) · [`Patterns.Weighted.LocalAxis.cuts_count`](Patterns/LocalCount.lean) |

<a name="density-bounds"></a>

#### Density bounds and critical lengths

| Statement | Declarations |
| --- | --- |
| [Capped density](Bulk.md#proof) for all positive weights. Every dip has $16\le p+2<4\sqrt z$ | [`Patterns.Weighted.LocalAxis.weight_bound`](Patterns/LocalProfile.lean) · [`Patterns.Weighted.LocalAxis.compact_least`](Patterns/LocalFloor.lean) · [`Patterns.Weighted.LocalAxis.bulk_continuous`](Patterns/LocalTube.lean) |
| [When does the density force a finite failure?](Bulk.md#pressure) For every positive weight and all cutoffs | [`Patterns.Weighted.AxisPressure.valid_bound`](Patterns/AxisPressureWitness.lean) · [`Patterns.Weighted.AxisPressure.high_failure`](Patterns/AxisPressureWitness.lean) · [`Patterns.Weighted.AxisPressure.score_limit`](Patterns/AxisPressureConvergence.lean) |
| [Large-weight slope test](Bulk.md#share) for $z\ge2000\max(P,55)^2$ | [`Patterns.Weighted.AxisPressure.trial_bound`](Patterns/AxisPressureUpper.lean) · [`Patterns.Weighted.AxisPressure.radial_bound`](Patterns/AxisPressureElasticity.lean) · [`Patterns.Weighted.AxisPressure.large_drop`](Patterns/AxisPressureLarge.lean) |
| [Closed interval of failures](Bulk.md#strip) for $P\ge55$, $K\ge278$ | [`Patterns.Weighted.AxisPressure.excluded_strip`](Patterns/AxisPressureSeparate.lean) · [`Patterns.Weighted.AxisPressure.separate`](Patterns/AxisPressureSeparate.lean) · [`Patterns.Weighted.AxisPressure.remaining`](Patterns/AxisPressureCases.lean) |
| [An excluded interval for all starting parameters at high cutoffs](Axis.md#high) | [`Patterns.Weighted.AxisPressure.full_strip`](Patterns/AxisPressureOffsetStrip.lean) · [`Patterns.Weighted.AxisPressure.high_separation`](Patterns/AxisPressureOffsetSeparate.lean) · [`Patterns.Weighted.AxisPressure.high_obstruction`](Patterns/AxisPressureHigh.lean) |
| [Long words, conditional means and variance](Axis.md#reserve) | [`Patterns.Weighted.AxisFlow.interlace`](Patterns/AxisFlowInterlace.lean) · [`Patterns.Weighted.AxisFlow.variance_bound`](Patterns/AxisFlowInterlace.lean) · [`Patterns.Weighted.AxisFlow.offset_bounds`](Patterns/AxisFlowInterlace.lean) |
| [Diagonal margin and parity reduction](Axis.md#diagonal) | [`Patterns.Weighted.AxisFlow.diagonal`](Patterns/AxisFlowDiagonal.lean) · [`Patterns.Weighted.AxisFlow.cassini_step`](Patterns/AxisFlowCassini.lean) · [`Patterns.Weighted.AxisFlow.cassini_odd`](Patterns/AxisFlowDescentLong.lean) · [`Patterns.Weighted.AxisFlow.cassini_even`](Patterns/AxisFlowDescentLong.lean) |
| [Odd residual at the low end of the separated range](Axis.md#odd-margin) | [`Patterns.Weighted.AxisFlow.rounded`](Patterns/AxisFlowRounded.lean) · [`Patterns.Weighted.AxisFlow.expense`](Patterns/AxisFlowExpense.lean) · [`Patterns.Weighted.AxisFlow.pay_odd`](Patterns/AxisFlowCapacity.lean) |
| [Long words in the original count problem](Axis.md#long-words) | [`Patterns.Weighted.AxisFlow.long_strict`](Patterns/AxisFlowLongWords.lean) · [`Patterns.Weighted.AxisFlow.wider_strict`](Patterns/AxisFlowRemaining.lean) · [`Patterns.Weighted.AxisFlow.remaining`](Patterns/AxisFlowRemaining.lean) |
| [Long-word bounds for all activities](Axis.md#long-cap) | [`Patterns.Weighted.AxisFlow.odd_index`](Patterns/AxisFlowOddIndex.lean) · [`Patterns.Weighted.AxisFlow.long_width`](Patterns/AxisFlowLongCap.lean) · [`Patterns.Weighted.AxisFlow.long_remainder`](Patterns/AxisFlowLongCap.lean) |
| [Lower length bound and the first odd slot count](Axis.md#long-band) | [`Patterns.Weighted.AxisFlow.long_lower`](Patterns/AxisFlowCompensated.lean) · [`Patterns.Weighted.AxisFlow.excess_odd`](Patterns/AxisFlowQuadraticCap.lean) · [`Patterns.Weighted.AxisFlow.first_from_width`](Patterns/AxisFlowQuadraticCap.lean) |
| [Partial recovery of the single-step weight](Axis.md#effective) | [`Patterns.Weighted.AxisFlow.effective_odd`](Patterns/AxisFlowEffective.lean) |
| [Passing the first correction to the actual index](Axis.md#actual-cap) | [`Patterns.Weighted.AxisFlow.actual_cap`](Patterns/AxisFlowActualCap.lean) |
| [The conditional mean comparison left at a long contact](Axis.md#mean-test) | [`Patterns.Weighted.AxisFlow.Tight.misses_mean`](Patterns/AxisFlowTightMean.lean) |
| [Long rows excluded for all positive starting parameters](Axis.md#long-exclusion) | [`Patterns.Weighted.AxisFlow.long_valid`](Patterns/AxisFlowScreen.lean) · [`Patterns.Weighted.AxisFlow.universal_restricted`](Patterns/AxisFlowScreenRows.lean) |
| [A strict length minor from a single geometric second moment](Axis.md#tilt-length) | [`Patterns.Weighted.AxisFlow.Tests.length`](Patterns/AxisFlowTiltLength.lean) · [`Patterns.Weighted.AxisFlow.Concentrated.rise`](Patterns/AxisFlowTiltRise.lean) |
| [A half-width allowance per slot at every activity](Axis.md#middle-length) | [`Patterns.Weighted.AxisFlow.middle_length`](Patterns/AxisFlowGeoRange.lean) · [`Patterns.Weighted.AxisFlow.cost_concentration`](Patterns/AxisFlowGeoSolution.lean) |
| [Changing the number of slots at fixed order in the middle band](Axis.md#middle-minor) | [`Patterns.Weighted.AxisFlow.Inside.minor`](Patterns/AxisFlowInsideMinor.lean) · [`Patterns.Weighted.AxisFlow.Central.odd`](Patterns/AxisFlowCentral.lean) |
| [The order change and strict exclusion of odd slots in the middle band](Axis.md#middle-order) | [`Patterns.Weighted.AxisFlow.Central.diagonal`](Patterns/AxisFlowCentralDiagonal.lean) · [`Patterns.Weighted.AxisFlow.central_odd`](Patterns/AxisFlowCentralGap.lean) |
| [Only shorter words remain at large actual widths and scores](Axis.md#only-short) | [`Patterns.Weighted.AxisFlow.central_strict`](Patterns/AxisFlowCentralStrict.lean) · [`Patterns.Weighted.AxisFlow.universal_reduced`](Patterns/AxisFlowOnlyShortRows.lean) |
| [Lower bounds on the original length at scores from two onward](Axis.md#short-floor) | [`Patterns.Weighted.AxisFlow.floor_of_le`](Patterns/AxisFlowShortFloor.lean) · [`Patterns.Weighted.AxisFlow.above_floor`](Patterns/AxisFlowShortLog.lean) |
| [What the two adjacent lengths imply at a contact](Axis.md#dilation) | [`Patterns.Weighted.AxisFlow.back_bound`](Patterns/AxisFlowDilationBack.lean) · [`Patterns.Weighted.AxisFlow.ahead_bound`](Patterns/AxisFlowDilationAhead.lean) |
| [The slope bounds have positive denominators on short rows](Axis.md#speed) | [`Patterns.Weighted.AxisFlow.speed_counts`](Patterns/AxisFlowSpeedCount.lean) · [`Patterns.Weighted.AxisFlow.slope_range`](Patterns/AxisFlowSpeedSlope.lean) |
| [Extra-hit counts at consecutive lengths](Axis.md#pair-order) | [`Patterns.Weighted.AxisFlow.term_length`](Patterns/AxisFlowStairLength.lean) · [`Patterns.Weighted.AxisFlow.Below.rate_signs`](Patterns/AxisFlowStairShort.lean) |
| [Circle integration and slope bounds at integer lengths](Axis.md#arc-slope) | [`Patterns.Weighted.AxisFlow.ArcSeries.scan`](Patterns/AxisFlowArcExtract.lean) · [`Patterns.Weighted.AxisFlow.ArcPanel.bound_lower`](Patterns/AxisFlowArcBounds.lean) |
| [The canonical radius and its logarithmic bound](Axis.md#saddle) | [`Patterns.Weighted.AxisFlow.saddle_word`](Patterns/AxisFlowSaddleWord.lean) · [`Patterns.Weighted.AxisFlow.SaddlePoint.tilt`](Patterns/AxisFlowSaddleLimit.lean) |
| [Factoring the integrands and bounding the omitted arcs](Axis.md#wave-tail) | [`Patterns.Weighted.AxisFlow.SaddlePoint.factored`](Patterns/AxisFlowWaveResult.lean) · [`Patterns.Weighted.AxisFlow.SaddlePoint.truncate`](Patterns/AxisFlowWaveSpan.lean) |
| [Testing signs and approximating the central roots](Axis.md#centered-roots) | [`Patterns.Weighted.AxisFlow.core_wide`](Patterns/AxisFlowCoreWitness.lean) · [`Patterns.Weighted.AxisFlow.SaddlePoint.frame_single`](Patterns/AxisFlowFrameEstimate.lean) |
| [Full variance and decay of both roots](Axis.md#root-decay) | [`Patterns.Weighted.AxisFlow.SaddlePoint.chord`](Patterns/AxisFlowEllipseWindow.lean) · [`Patterns.Weighted.AxisFlow.SaddlePoint.root_tail`](Patterns/AxisFlowEllipseOutside.lean) |
| [Integrating the first outer interval](Axis.md#outer-track) | [`Patterns.Weighted.AxisFlow.SaddlePoint.slice_track`](Patterns/AxisFlowTrackIntegral.lean) · [`Patterns.Weighted.AxisFlow.SaddlePoint.track_cut`](Patterns/AxisFlowTrackCut.lean) |
| [A single integral at large scores](Axis.md#large-circle) | [`Patterns.Weighted.AxisFlow.SaddlePoint.outer_main`](Patterns/AxisFlowOuterLimit.lean) · [`Patterns.Weighted.AxisFlow.SaddlePoint.focus_signed`](Patterns/AxisFlowFocusSigned.lean) |
| [Large scores with unrestricted share](Axis.md#negative-ratio) | [`Patterns.Weighted.AxisFlow.SaddlePoint.thin_approx`](Patterns/AxisFlowThinApproximation.lean) · [`Patterns.Weighted.AxisFlow.thin_wide`](Patterns/AxisFlowThinProfile.lean) |
| [Width and slope at large scores](Axis.md#radial) | [`Patterns.Weighted.AxisFlow.SaddlePoint.radial_range`](Patterns/AxisFlowRadialBand.lean) · [`Patterns.Weighted.AxisFlow.SaddlePoint.slope_prediction`](Patterns/AxisFlowRadialLower.lean) |
| [Two signed errors](Axis.md#slope-errors) | [`Patterns.Weighted.AxisFlow.precise_drop`](Patterns/AxisFlowPreciseEntrance.lean) · [`Patterns.Weighted.AxisFlow.precise_wide`](Patterns/AxisFlowPreciseWitness.lean) |
| [Scaling the move readings](Axis.md#slope-errors) | [`Patterns.Weighted.AxisFlow.SaddlePoint.normal_slope`](Patterns/AxisFlowSlopeScale.lean) · [`Patterns.Weighted.AxisFlow.SaddlePoint.frequency`](Patterns/AxisFlowSlopeFrequency.lean) |
| [Stability of the nine readings](Axis.md#slope-tolerance) | [`Patterns.Weighted.AxisFlow.SaddlePoint.model_slope`](Patterns/AxisFlowSlopeStability.lean) · [`Patterns.Weighted.AxisFlow.slope_obstruction`](Patterns/AxisFlowSlopeObstruction.lean) |
| [Normalized outer integral](Axis.md#slope-tolerance) | [`Patterns.Weighted.AxisFlow.SaddlePoint.slope_frame`](Patterns/AxisFlowSlopeTailFrame.lean) · [`Patterns.Weighted.AxisFlow.SaddlePoint.central_normalized`](Patterns/AxisFlowSlopeCentral.lean) |
| [Central amplitudes and moments](Axis.md#large-cutoff) | [`Patterns.Weighted.AxisFlow.SaddlePoint.main_fit`](Patterns/AxisFlowCubicMain.lean) · [`Patterns.Weighted.AxisFlow.BellWindow.uniform`](Patterns/AxisFlowCentralReadingError.lean) · [`Patterns.Weighted.AxisFlow.central_major_bound`](Patterns/AxisFlowCentralPrimitive.lean) |
| [Large cutoffs, pending verification](Axis.md#large-cutoff) | [`Patterns.Weighted.AxisFlow.SaddlePoint.model_estimate`](Patterns/AxisFlowLargeCutoff.lean) · [`Patterns.Weighted.AxisFlow.large_cutoff`](Patterns/AxisFlowLargeCutoff.lean) |
| [Restrictions on possible crossings, pending verification](Axis.md#remote-weights) | [`Patterns.Weighted.AxisFlow.small_parameter_alternatives`](Patterns/AxisFlowRemoteObstacle.lean) · [`Patterns.Weighted.AxisFlow.compact_entry_needed`](Patterns/AxisFlowRemoteObstacle.lean) |
| [Long rows at a large score, pending verification](Axis.md#compact-long) | [`Patterns.Weighted.AxisFlow.compact_long`](Patterns/AxisFlowCompactLong.lean) · [`Patterns.Weighted.AxisFlow.crossing_length`](Patterns/AxisFlowCrossingLength.lean) |
| [Length cap for all entry widths, pending verification](Axis.md#all-widths) | [`Patterns.Weighted.AxisFlow.deep_compact_long`](Patterns/AxisFlowCompactLong.lean) · [`Patterns.Weighted.AxisFlow.bounded_entry_needed`](Patterns/AxisFlowCompactLength.lean) |
| [An excluded interval, pending verification](Axis.md#forbidden) | [`Patterns.Weighted.AxisFlow.entry_forbidden`](Patterns/AxisFlowEntryForbidden.lean) · [`Patterns.Weighted.AxisFlow.valid_regions`](Patterns/AxisFlowEntryRegions.lean) |
| [Small-width variance bound, pending verification](Axis.md#packed) | [`Patterns.Weighted.AxisFlow.compact_margin`](Patterns/AxisFlowCompactMargin.lean) · [`Patterns.Weighted.AxisFlow.Packed.covered`](Patterns/AxisFlowPackAll.lean) |
| [One integral, pending verification](Axis.md#single-test) | [`Patterns.Weighted.AxisFlow.full_radius`](Patterns/AxisFlowFullRadius.lean) · [`Patterns.Weighted.AxisFlow.scan_alternatives`](Patterns/AxisFlowScanAlternatives.lean) |
| [Distance from the support, pending verification](Axis.md#edge-spacing) | [`Patterns.Weighted.AxisFlow.edge_rule`](Patterns/AxisFlowEdgeRule.lean) · [`Patterns.Weighted.AxisFlow.edge_quadratic`](Patterns/AxisFlowEdgeRemote.lean) |
| [Width three, pending verification](Axis.md#edge-spacing) | [`Patterns.Weighted.AxisFlow.edge_three`](Patterns/AxisFlowTripleGap.lean) · [`Patterns.Weighted.AxisFlow.SaddleAt.three`](Patterns/AxisFlowEdgeTotal.lean) |
| [Width two, pending verification](Axis.md#edge-spacing) | [`Patterns.Weighted.AxisFlow.DoubleRoot.bound`](Patterns/AxisFlowDoubleBound.lean) · [`Patterns.Weighted.AxisFlow.edge_two`](Patterns/AxisFlowDoubleGap.lean) |
| [Width one and a uniform bound, pending verification](Axis.md#edge-spacing) | [`Patterns.Weighted.AxisFlow.edge_one`](Patterns/AxisFlowUnaryGap.lean) · [`Patterns.Weighted.AxisFlow.CompactScan.total`](Patterns/AxisFlowCompactTotal.lean) |
| [Normalized integral, pending verification](Axis.md#scaled-test) | [`Patterns.Weighted.AxisFlow.SaddleAt.pulse_area`](Patterns/AxisFlowPulseIntegral.lean) · [`Patterns.Weighted.AxisFlow.pulse_alternatives`](Patterns/AxisFlowPulseCases.lean) |
| [Decay of both roots, pending verification](Axis.md#root-decay) | [`Patterns.Weighted.AxisFlow.angle_physical`](Patterns/AxisFlowAngleSuppression.lean) · [`Patterns.Weighted.AxisFlow.CompactScan.powers`](Patterns/AxisFlowAnglePowers.lean) |
| [Tail integral, pending verification](Axis.md#root-decay) | [`Patterns.Weighted.AxisFlow.CompactScan.tiny_tail`](Patterns/AxisFlowCircleBudget.lean) · [`Patterns.Weighted.AxisFlow.CompactScan.tiny_center`](Patterns/AxisFlowCircleBudget.lean) |
| [Cubic error at small radii, pending verification](Axis.md#tiny-expansion) | [`Patterns.Weighted.AxisFlow.tiny_cube`](Patterns/AxisFlowTinyMoment.lean) · [`Patterns.Weighted.AxisFlow.CompactScan.tiny_average`](Patterns/AxisFlowTinyAverage.lean) |
| [Gaussian approximation at small radii, pending verification](Axis.md#tiny-expansion) | [`Patterns.Weighted.AxisFlow.CompactScan.tiny_window`](Patterns/AxisFlowTinyWindow.lean) · [`Patterns.Weighted.AxisFlow.CompactScan.tiny_outer`](Patterns/AxisFlowTinyWindow.lean) |
| [Amplitude at small radii, pending verification](Axis.md#tiny-expansion) | [`Patterns.Weighted.AxisFlow.CompactScan.tiny_envelope`](Patterns/AxisFlowTinyEnvelope.lean) |
| [Compact radius floor, pending verification](Axis.md#tiny-exclusion) | [`Patterns.Weighted.AxisFlow.CompactScan.tiny_integral`](Patterns/AxisFlowTinyExclude.lean) · [`Patterns.Weighted.AxisFlow.CompactScan.radius_floor`](Patterns/AxisFlowTinyExclude.lean) |
| [Remaining compact arc, pending verification](Axis.md#broad-arc) | [`Patterns.Weighted.AxisFlow.CompactScan.band`](Patterns/AxisFlowBroadScale.lean) · [`Patterns.Weighted.AxisFlow.CompactBand.inner_split`](Patterns/AxisFlowBroadResidual.lean) · [`Patterns.Weighted.AxisFlow.CompactBand.waste`](Patterns/AxisFlowBroadDecay.lean) |
| [Remaining compact tail, pending verification](Axis.md#broad-arc) | [`Patterns.Weighted.AxisFlow.BroadWindow.root`](Patterns/AxisFlowBroadRoot.lean) · [`Patterns.Weighted.AxisFlow.CompactScan.center_budget`](Patterns/AxisFlowBroadBudget.lean) |
| [Boundary and power comparison, pending verification](Axis.md#broad-arc) | [`Patterns.Weighted.AxisFlow.BroadWindow.envelope`](Patterns/AxisFlowBroadEnvelope.lean) |
| [Intermediate cutoff split, pending verification](Axis.md#cutoff-reduction) | [`Patterns.Weighted.AxisFlow.CompactScan.impossible`](Patterns/AxisFlowBroadExclude.lean) · [`Patterns.Weighted.AxisFlow.compact_cutoff`](Patterns/AxisFlowCompactExclude.lean) · [`Patterns.Weighted.AxisFlow.global_cutoff`](Patterns/AxisFlowCompactExclude.lean) · [`Patterns.Weighted.AxisFlow.universal_cutoffs`](Patterns/AxisFlowCompactReduction.lean) |
| [High-weight candidates, pending verification](Axis.md#high-share) | [`Patterns.Weighted.AxisFlow.FarCandidate.short_small_share`](Patterns/AxisFlowFarShort.lean) · [`Patterns.Weighted.AxisFlow.far_reduction`](Patterns/AxisFlowFarShort.lean) |
| [Signed level and secondary coefficient, pending verification](Axis.md#high-share) | [`Patterns.Weighted.AxisFlow.far_words`](Patterns/AxisFlowFarWords.lean) · [`Patterns.Weighted.AxisFlow.FarCandidate.level`](Patterns/AxisFlowFarLevel.lean) · [`Patterns.Weighted.AxisFlow.FarCandidate.prefactor`](Patterns/AxisFlowFarExponential.lean) |
| [Secondary root on the central interval, pending verification](Axis.md#high-share) | [`Patterns.Weighted.AxisFlow.FarShort.profile_floor`](Patterns/AxisFlowFarProfile.lean) · [`Patterns.Weighted.AxisFlow.FarShort.second_center`](Patterns/AxisFlowFarBranch.lean) · [`Patterns.Weighted.AxisFlow.FarShort.second_inner`](Patterns/AxisFlowFarBranch.lean) |
| [Elimination of short words at high weights, pending verification](Axis.md#high-share) | [`Patterns.Weighted.AxisFlow.FarShort.impossible`](Patterns/AxisFlowFarExclude.lean) · [`Patterns.Weighted.AxisFlow.far_long_only`](Patterns/AxisFlowFarExclude.lean) |
| [Long words with a common order, pending verification](Axis.md#high-long) | [`Patterns.Weighted.AxisFlow.high_cubic`](Patterns/AxisFlowHighDifferences.lean) · [`Patterns.Weighted.AxisFlow.HighRange.single`](Patterns/AxisFlowHighSingle.lean) · [`Patterns.Weighted.AxisFlow.HighRange.common`](Patterns/AxisFlowHighCassini.lean) |
| [Reduction to two means, pending verification](Axis.md#high-long) | [`Patterns.Weighted.AxisFlow.HighRow.loss_paid`](Patterns/AxisFlowHighLoss.lean) · [`Patterns.Weighted.AxisFlow.HighRow.strict`](Patterns/AxisFlowHighStrict.lean) · [`Patterns.Weighted.AxisFlow.high_obstruction`](Patterns/AxisFlowHighContact.lean) |
| [A uniform second moment, pending verification](Axis.md#high-long) | [`Patterns.Weighted.AxisFlow.HighRow.rare`](Patterns/AxisFlowHighRare.lean) · [`Patterns.Weighted.AxisFlow.HighRow.variance`](Patterns/AxisFlowHighVariance.lean) · [`Patterns.Weighted.AxisFlow.HighRow.right_mean`](Patterns/AxisFlowHighVariance.lean) |
| [Costs of order and position, pending verification](Axis.md#high-long) | [`Patterns.Weighted.AxisFlow.HighRow.charge`](Patterns/AxisFlowHighOrder.lean) · [`Patterns.Weighted.AxisFlow.HighRow.shift`](Patterns/AxisFlowHighShift.lean) · [`Patterns.Weighted.AxisFlow.HighRow.fraction`](Patterns/AxisFlowHighDistance.lean) |
| [Two successive mean decrements, pending verification](Axis.md#high-long) | [`Patterns.Weighted.AxisFlow.HighRow.accumulate`](Patterns/AxisFlowHighAccumulation.lean) · [`Patterns.Weighted.AxisFlow.HighRow.advance`](Patterns/AxisFlowHighAdvance.lean) · [`Patterns.Weighted.AxisFlow.HighRow.estimate`](Patterns/AxisFlowHighMeans.lean) |
| [All starting widths at large cutoffs, pending verification](Axis.md#uniform-cutoff) | [`Patterns.Weighted.AxisFlow.all_widths_cutoff`](Patterns/AxisFlowHighCutoff.lean) · [`Patterns.Weighted.AxisFlow.universal_below`](Patterns/AxisFlowHighCutoff.lean) |
| [High actual scores at any cutoff, pending verification](Axis.md#actual-score) | [`Patterns.Weighted.AxisFlow.compact_score`](Patterns/AxisFlowTailCompact.lean) · [`Patterns.Weighted.AxisFlow.wide_saddle`](Patterns/AxisFlowTailSaddle.lean) · [`Patterns.Weighted.AxisFlow.compact_window`](Patterns/AxisFlowTailWindow.lean) |
| [Uniform window on a bounded weight interval, pending verification](Axis.md#actual-score) | [`Patterns.Weighted.AxisFlow.SaddlePoint.tail_bulk`](Patterns/AxisFlowTailRelative.lean) · [`Patterns.Weighted.AxisFlow.tail_universal`](Patterns/AxisFlowTailUniversal.lean) · [`Patterns.Weighted.AxisFlow.tail_window`](Patterns/AxisFlowTailUniversal.lean) |
| [A global window and finite tests, pending verification](Axis.md#low-window) | [`Patterns.Weighted.AxisFlow.tail_exact`](Patterns/AxisFlowTailExact.lean) · [`Patterns.Weighted.AxisFlow.tail_finite`](Patterns/AxisFlowTailExact.lean) · [`Patterns.Weighted.AxisFlow.tail_bounded`](Patterns/AxisFlowTailBounded.lean) |
| [Finite tests at intermediate starting widths, pending verification](Axis.md#low-window) | [`Patterns.Weighted.AxisFlow.FarBand.sparse`](Patterns/AxisFlowFarShort.lean) · [`Patterns.Weighted.AxisFlow.tail_eighteen`](Patterns/AxisFlowTailMiddle.lean) · [`Patterns.Weighted.AxisFlow.tail_global_list`](Patterns/AxisFlowTailList.lean) |
| [A length-independent ratio and fixed ceiling, pending verification](Axis.md#low-window) | [`Patterns.Weighted.AxisFlow.loose_ratio`](Patterns/AxisFlowLooseRatio.lean) · [`Patterns.Weighted.AxisFlow.loose_extreme`](Patterns/AxisFlowLooseExtreme.lean) · [`Patterns.Weighted.AxisFlow.middle_exact`](Patterns/AxisFlowLooseCut.lean) · [`Patterns.Weighted.AxisFlow.middle_low`](Patterns/AxisFlowLooseCut.lean) |
| [A fixed window from width six and finite minima, pending verification](Axis.md#low-window) | [`Patterns.Weighted.AxisFlow.lowRange.strict`](Patterns/AxisFlowTailFamilies.lean) · [`Patterns.Weighted.AxisFlow.lowRange.window`](Patterns/AxisFlowTailFamilies.lean) · [`Patterns.Weighted.AxisFlow.lowRange.full_cap`](Patterns/AxisFlowTailOptima.lean) |
| [Parity and the width-four boundary, pending verification](Axis.md#small-edge) | [`Patterns.Weighted.AxisFlow.mixed_minor`](Patterns/AxisFlowEdgeMixed.lean) · [`Patterns.Weighted.AxisFlow.edge_four_all`](Patterns/AxisFlowEdgeFourGap.lean) |
| [Moderate activity from width four, pending verification](Axis.md#small-edge) | [`Patterns.Weighted.AxisFlow.four_positive`](Patterns/AxisFlowTailNarrow.lean) · [`Patterns.Weighted.AxisFlow.narrow_linear`](Patterns/AxisFlowTailLinear.lean) |
| [All lengths and weights from width four, pending verification](Axis.md#small-edge) | [`Patterns.Weighted.AxisFlow.strip_ratio`](Patterns/AxisFlowLooseAllRatios.lean) · [`Patterns.Weighted.AxisFlow.four_window`](Patterns/AxisFlowLooseFourAll.lean) |
| [All starting widths at the first cutoffs, pending verification](Axis.md#initial-range) | [`Patterns.Weighted.AxisFlow.low_window`](Patterns/AxisFlowTailAllWidths.lean) · [`Patterns.Weighted.AxisFlow.smallCap.window`](Patterns/AxisFlowTailCap.lean) · [`Patterns.Weighted.AxisFlow.initialRange.full_cap`](Patterns/AxisFlowTailAllMinima.lean) |
| [Conditional comparison for the first cutoff, pending verification](Axis.md#hit-pairs) | [`Patterns.Weighted.AxisFlow.HitULC.variance`](Patterns/AxisFlowHitVariance.lean) · [`Patterns.Weighted.AxisFlow.hit_gap`](Patterns/AxisFlowHitRows.lean) · [`Patterns.Weighted.AxisFlow.first_hit_test`](Patterns/AxisFlowHitFirst.lean) |
| [Ratio and mass after removing two free coordinates, pending verification](Axis.md#hit-pairs) | [`Patterns.Weighted.AxisFlow.pile_cauchy`](Patterns/AxisFlowUlcSquare.lean) · [`Patterns.Weighted.AxisFlow.HitBase.peel_block`](Patterns/AxisFlowUlcOrder.lean) · [`Patterns.Weighted.AxisFlow.HitBase.six_sevenths`](Patterns/AxisFlowUlcFloor.lean) |
| [Length shifts and the mixed product, pending verification](Axis.md#ulc-shift) | [`Patterns.Weighted.AxisFlow.square_pile`](Patterns/AxisFlowUlcSplit.lean) · [`Patterns.Weighted.AxisFlow.HitBase.square_order`](Patterns/AxisFlowUlcWedge.lean) · [`Patterns.Weighted.AxisFlow.HitBase.mixed`](Patterns/AxisFlowUlcTwice.lean) |
| [Two-shift kernel inequality, pending verification](Axis.md#ulc-shift) | [`Patterns.Weighted.AxisFlow.wedge_moment`](Patterns/AxisFlowUlcMoment.lean) · [`Patterns.Weighted.AxisFlow.HitBase.wedge_sum`](Patterns/AxisFlowUlcSum.lean) · [`Patterns.Weighted.AxisFlow.HitBase.shift_bound`](Patterns/AxisFlowUlcShift.lean) |
| [Comparing marked shares, pending verification](Axis.md#ulc-boundary) | [`Patterns.Weighted.AxisFlow.odds_compare`](Patterns/AxisFlowUlcCompare.lean) · [`Patterns.Weighted.AxisFlow.share_third`](Patterns/AxisFlowUlcShare.lean) · [`Patterns.Weighted.AxisFlow.blend_shifts`](Patterns/AxisFlowUlcRestore.lean) |
| [Binomial multiplicities and the endpoint, pending verification](Axis.md#ulc-boundary) | [`Patterns.Weighted.AxisFlow.blend_last`](Patterns/AxisFlowUlcLast.lean) · [`Patterns.Weighted.AxisFlow.marked_cost`](Patterns/AxisFlowUlcCost.lean) · [`Patterns.Weighted.AxisFlow.hit_combine`](Patterns/AxisFlowUlcCombine.lean) |
| [Ultra-log-concavity for the actual row, pending verification](Axis.md#ulc-rows) | [`Patterns.Weighted.AxisFlow.line_ulc`](Patterns/AxisFlowUlcOrderAll.lean) · [`Patterns.Weighted.AxisFlow.hit_ulc`](Patterns/AxisFlowUlcRows.lean) · [`Patterns.Weighted.AxisFlow.hit_pair_gap`](Patterns/AxisFlowUlcRows.lean) |
| [All scores including the short rows, pending verification](Axis.md#ulc-rows) | [`Patterns.Weighted.AxisFlow.HitBase.sharp_shift`](Patterns/AxisFlowUlcSharpShift.lean) · [`Patterns.Weighted.AxisFlow.three_boxes`](Patterns/AxisFlowUlcThree.lean) · [`Patterns.Weighted.AxisFlow.first_pair_test`](Patterns/AxisFlowUlcThrough.lean) |
| [All widths, lengths and scores, pending verification](Axis.md#ulc-rows) | [`Patterns.Weighted.AxisFlow.one_line_ulc`](Patterns/AxisFlowUlcAll.lean) · [`Patterns.Weighted.AxisFlow.all_hit_ulc_at`](Patterns/AxisFlowUlcAll.lean) · [`Patterns.Weighted.AxisFlow.all_hit_adjacent`](Patterns/AxisFlowUlcAll.lean) · [`Patterns.Weighted.AxisFlow.all_pair_gap`](Patterns/AxisFlowUlcAll.lean) |
| [The diagonal across three scores, pending verification](Axis.md#transport) | [`Patterns.Weighted.AxisFlow.core_outer`](Patterns/AxisFlowTransportCore.lean) · [`Patterns.Weighted.AxisFlow.hit_diagonal`](Patterns/AxisFlowTransportDiagonal.lean) · [`Patterns.Weighted.AxisFlow.OffHits.gap`](Patterns/AxisFlowTransportOff.lean) |
| [Two directions and two support edges, pending verification](Axis.md#transport) | [`Patterns.Weighted.AxisFlow.off_of_frame`](Patterns/AxisFlowTransportFrame.lean) · [`Patterns.Weighted.AxisFlow.excess_ratio`](Patterns/AxisFlowTransportRatio.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.pay`](Patterns/AxisFlowTransportCases.lean) |
| [The forward edge at both missing lengths, pending verification](Axis.md#transport) | [`Patterns.Weighted.AxisFlow.edge_count`](Patterns/AxisFlowTransportShortEdge.lean) · [`Patterns.Weighted.AxisFlow.score_upper_step`](Patterns/AxisFlowTransportEarlyRight.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.forward_edge`](Patterns/AxisFlowTransportForwardEdge.lean) |
| [The reverse edge and the interior reduction, pending verification](Axis.md#transport) | [`Patterns.Weighted.AxisFlow.prefix_second`](Patterns/AxisFlowTransportPrefix.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.reverse_edge`](Patterns/AxisFlowTransportReverseEdge.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.interior`](Patterns/AxisFlowTransportInterior.lean) |
| [Ratios inside the support, pending verification](Axis.md#transport-ratio) | [`Patterns.Weighted.AxisFlow.score_rate_move`](Patterns/AxisFlowTransportIteration.lean) · [`Patterns.Weighted.AxisFlow.score_rate_distortion`](Patterns/AxisFlowTransportDistortion.lean) |
| [Reducing all pairs to two one-column tests, pending verification](Axis.md#transport-ratio) | [`Patterns.Weighted.AxisFlow.raw_prev_rate`](Patterns/AxisFlowTransportPrevious.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.forward_excess`](Patterns/AxisFlowTransportForwardRatio.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.reverse_excess`](Patterns/AxisFlowTransportReverseRatio.lean) · [`Patterns.Weighted.AxisFlow.off_of_certificates`](Patterns/AxisFlowTransportCertificate.lean) |
| [The preceding-hit lower bound and the reverse test, pending verification](Axis.md#transport-ratio) | [`Patterns.Weighted.AxisFlow.wedge_mass`](Patterns/AxisFlowTransportWedgeMass.lean) · [`Patterns.Weighted.AxisFlow.prev_rate_floor`](Patterns/AxisFlowTransportRateFloor.lean) · [`Patterns.Weighted.AxisFlow.reverse_certificate`](Patterns/AxisFlowTransportReverseAll.lean) · [`Patterns.Weighted.AxisFlow.off_of_forward`](Patterns/AxisFlowTransportReverseAll.lean) |
| [The gap at width fifteen and above, pending verification](Axis.md#transport-gaps) | [`Patterns.Weighted.AxisFlow.boxes_five`](Patterns/AxisFlowTransportTriangle.lean) · [`Patterns.Weighted.AxisFlow.four_square`](Patterns/AxisFlowTransportFourSquare.lean) · [`Patterns.Weighted.AxisFlow.four_floor`](Patterns/AxisFlowTransportFourRows.lean) · [`Patterns.Weighted.AxisFlow.large_pair_gap`](Patterns/AxisFlowTransportLarge.lean) |
| [The gap at width seven and above, pending verification](Axis.md#transport-gaps) | [`Patterns.Weighted.AxisFlow.sixth_floor`](Patterns/AxisFlowTransportSixthRate.lean) · [`Patterns.Weighted.AxisFlow.sixth_forward`](Patterns/AxisFlowTransportMiddle.lean) · [`Patterns.Weighted.AxisFlow.middle_pair_gap`](Patterns/AxisFlowTransportMiddle.lean) |
| [Reducing the first cutoff, pending verification](Axis.md#transport-gaps) | [`Patterns.Weighted.AxisFlow.first_large_strict`](Patterns/AxisFlowTransportFirstLarge.lean) · [`Patterns.Weighted.AxisFlow.first_middle_strict`](Patterns/AxisFlowTransportFirstLarge.lean) · [`Patterns.Weighted.AxisFlow.first_check_iff`](Patterns/AxisFlowTransportFirstWindow.lean) |
| [A sufficient comparison at length gaps of two or more, pending verification](Axis.md#separated) | [`Patterns.Weighted.AxisFlow.step_double_tiles`](Patterns/AxisFlowSepCombine.lean) · [`Patterns.Weighted.AxisFlow.ApartRows.descend`](Patterns/AxisFlowSepDescent.lean) · [`Patterns.Weighted.AxisFlow.apart_gap`](Patterns/AxisFlowSepGap.lean) · [`Patterns.Weighted.AxisFlow.first_apart_strict`](Patterns/AxisFlowSepFirst.lean) |
| [Common convolution of the length minor, pending verification](Axis.md#separated) | [`Patterns.Weighted.AxisFlow.Bi.entry_minor`](Patterns/AxisFlowBiMinor.lean) · [`Patterns.Weighted.AxisFlow.Bi.Balanced.stable`](Patterns/AxisFlowBiBalanced.lean) · [`Patterns.Weighted.AxisFlow.Bi.apart_rows`](Patterns/AxisFlowBiFree.lean) |
| [Stable remainder at width four, pending verification](Axis.md#bivariate) | [`Patterns.Weighted.AxisFlow.Bi.weak_edge`](Patterns/AxisFlowBiJump.lean) · [`Patterns.Weighted.AxisFlow.Bi.stable_rest`](Patterns/AxisFlowBiCross.lean) · [`Patterns.Weighted.AxisFlow.Bi.mixFactor_split`](Patterns/AxisFlowBiCrossPoly.lean) |
| [Two-term test for cross powers, pending verification](Axis.md#bivariate) | [`Patterns.Weighted.AxisFlow.Bi.stable_twinned`](Patterns/AxisFlowBiEven.lean) · [`Patterns.Weighted.AxisFlow.Bi.ClosedSide.full`](Patterns/AxisFlowBiPass.lean) · [`Patterns.Weighted.AxisFlow.Bi.strong_even`](Patterns/AxisFlowBiRun.lean) |
| [Exceptional layers and the second marked kernel, pending verification](Axis.md#bivariate) | [`Patterns.Weighted.AxisFlow.Bi.weak_of_pair`](Patterns/AxisFlowBiCorrection.lean) · [`Patterns.Weighted.AxisFlow.Bi.run_five`](Patterns/AxisFlowBiFive.lean) · [`Patterns.Weighted.AxisFlow.Bi.run_second`](Patterns/AxisFlowBiSecond.lean) |
| [Cubic compensation for capped and free length rows, pending verification](Axis.md#bivariate) | [`Patterns.Weighted.AxisFlow.Bi.strong_plus`](Patterns/AxisFlowBiPlus.lean) · [`Patterns.Weighted.AxisFlow.Bi.Rise.strong`](Patterns/AxisFlowBiOdd.lean) · [`Patterns.Weighted.AxisFlow.Bi.strong_step`](Patterns/AxisFlowBiStep.lean) |
| [All four width-four kernels, pending verification](Axis.md#bivariate) | [`Patterns.Weighted.AxisFlow.Bi.run_all`](Patterns/AxisFlowBiFirst.lean) · [`Patterns.Weighted.AxisFlow.Bi.run_marked_first`](Patterns/AxisFlowBiMarked.lean) · [`Patterns.Weighted.AxisFlow.Bi.stable_markStep`](Patterns/AxisFlowBiMarkStep.lean) |
| [Width-four order and exclusion at the first cutoff, pending verification](Axis.md#bivariate) | [`Patterns.Weighted.AxisFlow.Bi.apart_four`](Patterns/AxisFlowBiSeparation.lean) · [`Patterns.Weighted.AxisFlow.gap_four`](Patterns/AxisFlowBiFour.lean) · [`Patterns.Weighted.AxisFlow.first_five_iff`](Patterns/AxisFlowBiFour.lean) |
| [Bounding the actual width at the first cutoff, pending verification](Axis.md#first-widths) | [`Patterns.Weighted.AxisFlow.joined_scale`](Patterns/AxisFlowTransportJoined.lean) · [`Patterns.Weighted.AxisFlow.small_wide_gap`](Patterns/AxisFlowTransportSmallWide.lean) · [`Patterns.Weighted.AxisFlow.first_widths_iff`](Patterns/AxisFlowTransportSmallWide.lean) |
| [Reverse pairs by displacement, pending verification](Axis.md#first-widths) | [`Patterns.Weighted.AxisFlow.score_rate_delays`](Patterns/AxisFlowTransportPairedShift.lean) · [`Patterns.Weighted.AxisFlow.shift_previous`](Patterns/AxisFlowTransportShiftFloor.lean) · [`Patterns.Weighted.AxisFlow.all_off_of_forward`](Patterns/AxisFlowTransportShiftAll.lean) |
| [Direct forward comparison, pending verification](Axis.md#first-widths) | [`Patterns.Weighted.AxisFlow.direct_gap`](Patterns/AxisFlowTransportDirectAll.lean) · [`Patterns.Weighted.AxisFlow.direct_by_length`](Patterns/AxisFlowTransportDirectLength.lean) · [`Patterns.Weighted.AxisFlow.direct_wide_gap`](Patterns/AxisFlowTransportDirectWide.lean) |
| [Bounded parts in the length estimate, pending verification](Axis.md#bounded-parts) | [`Patterns.Weighted.AxisFlow.boxes_step_moment`](Patterns/AxisFlowTransportMoment.lean) · [`Patterns.Weighted.AxisFlow.bounded_trade`](Patterns/AxisFlowTransportTangentLoss.lean) · [`Patterns.Weighted.AxisFlow.moment_floor`](Patterns/AxisFlowTransportMomentFloor.lean) · [`Patterns.Weighted.AxisFlow.moment_short`](Patterns/AxisFlowTransportMomentShort.lean) · [`Patterns.Weighted.AxisFlow.moment_long`](Patterns/AxisFlowTransportMomentLong.lean) |
| [Six remaining widths for the first cutoff, pending verification](Axis.md#bounded-parts) | [`Patterns.Weighted.AxisFlow.eleven_gap`](Patterns/AxisFlowTransportEleven.lean) · [`Patterns.Weighted.AxisFlow.first_eleven_strict`](Patterns/AxisFlowTransportElevenFirst.lean) · [`Patterns.Weighted.AxisFlow.first_six_widths_iff`](Patterns/AxisFlowTransportElevenFirst.lean) |
| [Width ten at the first cutoff, pending verification](Axis.md#bounded-parts) | [`Patterns.Weighted.AxisFlow.ten_gap`](Patterns/AxisFlowTransportTen.lean) · [`Patterns.Weighted.AxisFlow.first_ten_strict`](Patterns/AxisFlowTransportTenFirst.lean) · [`Patterns.Weighted.AxisFlow.first_five_widths_iff`](Patterns/AxisFlowTransportTenFirst.lean) |
| [Width nine by length, pending verification](Axis.md#bounded-parts) | [`Patterns.Weighted.AxisFlow.nine_floor`](Patterns/AxisFlowTransportNineFloor.lean) · [`Patterns.Weighted.AxisFlow.nine_length`](Patterns/AxisFlowTransportNineLength.lean) · [`Patterns.Weighted.AxisFlow.nine_short`](Patterns/AxisFlowTransportNineShort.lean) |
| [Width nine at the first cutoff, pending verification](Axis.md#bounded-parts) | [`Patterns.Weighted.AxisFlow.nine_gap`](Patterns/AxisFlowTransportNine.lean) · [`Patterns.Weighted.AxisFlow.first_nine_strict`](Patterns/AxisFlowTransportNineFirst.lean) · [`Patterns.Weighted.AxisFlow.first_four_widths_iff`](Patterns/AxisFlowTransportNineFirst.lean) |
| [Change of the last term in a bounded window, pending verification](Axis.md#window-change) | [`Patterns.Weighted.AxisFlow.box_ratio_span`](Patterns/AxisFlowTransportRatioSpan.lean) · [`Patterns.Weighted.AxisFlow.window_ramp_mass`](Patterns/AxisFlowTransportWindowMass.lean) · [`Patterns.Weighted.AxisFlow.window_peel_bound`](Patterns/AxisFlowTransportWindowPeel.lean) |
| [A block at widths five through eight, pending verification](Axis.md#window-change) | [`Patterns.Weighted.AxisFlow.window_geom_bound`](Patterns/AxisFlowTransportWindowBound.lean) · [`Patterns.Weighted.AxisFlow.window_one`](Patterns/AxisFlowTransportWindowOne.lean) · [`Patterns.Weighted.AxisFlow.window_delay`](Patterns/AxisFlowTransportWindowDelay.lean) |
| [Cost of replacing a bounded part, pending verification](Axis.md#window-change) | [`Patterns.Weighted.AxisFlow.window_price_delay`](Patterns/AxisFlowTransportWindowPriceDelay.lean) · [`Patterns.Weighted.AxisFlow.window_last_share`](Patterns/AxisFlowTransportWindowLastScale.lean) · [`Patterns.Weighted.AxisFlow.window_last_scale`](Patterns/AxisFlowTransportWindowLastScale.lean) |
| [Normalized comparison at widths five through eight, pending verification](Axis.md#window-change) | [`Patterns.Weighted.AxisFlow.window_factor`](Patterns/AxisFlowTransportWindowFactor.lean) · [`Patterns.Weighted.AxisFlow.window_cover`](Patterns/AxisFlowTransportWindowCover.lean) · [`Patterns.Weighted.AxisFlow.score_rate_pair_move`](Patterns/AxisFlowTransportWindowMove.lean) |
| [One test for all forward displacements, pending verification](Axis.md#window-change) | [`Patterns.Weighted.AxisFlow.score_rate_pair_moves`](Patterns/AxisFlowTransportMoveRate.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.move_excess`](Patterns/AxisFlowTransportMoveSquare.lean) · [`Patterns.Weighted.AxisFlow.move_test`](Patterns/AxisFlowTransportMoveTest.lean) |
| [First cutoff with only width five remaining, pending verification](Axis.md#window-change) | [`Patterns.Weighted.AxisFlow.six_gap`](Patterns/AxisFlowTransportSixFirst.lean) · [`Patterns.Weighted.AxisFlow.first_six_strict`](Patterns/AxisFlowTransportSixFirst.lean) · [`Patterns.Weighted.AxisFlow.first_width_five_iff`](Patterns/AxisFlowTransportSixFirst.lean) |
| [Three separate endpoint errors at width five, pending verification](Axis.md#window-change) | [`Patterns.Weighted.AxisFlow.five_end_square`](Patterns/AxisFlowTransportFiveEndpoint.lean) · [`Patterns.Weighted.AxisFlow.five_floor`](Patterns/AxisFlowTransportFiveFloor.lean) |
| [The whole ray and nonattainment at the first cutoff, pending verification](Axis.md#first-ray) | [`Patterns.Weighted.AxisFlow.first_strict`](Patterns/AxisFlowTransportFirstRay.lean) · [`Patterns.Weighted.AxisFlow.first_unattained`](Patterns/AxisFlowTransportFirstRay.lean) · [`Patterns.Weighted.AxisFlow.first_ray`](Patterns/AxisFlowTransportFirstRay.lean) · [`Patterns.Weighted.AxisFlow.universal_remainder`](Patterns/AxisFlowTransportFirstRay.lean) |
| [Stronger diagonal inequality for each hit count, pending verification](Axis.md#diagonal-gain) | [`Patterns.Weighted.AxisFlow.score_rate_gain`](Patterns/AxisFlowPivotRate.lean) · [`Patterns.Weighted.AxisFlow.hit_diagonal_gain`](Patterns/AxisFlowPivotDiagonal.lean) |
| [Conditional gap bound with a positive intercept, pending verification](Axis.md#diagonal-gain) | [`Patterns.Weighted.AxisFlow.LiftPairs.gap`](Patterns/AxisFlowPivotGap.lean) · [`Patterns.Weighted.AxisFlow.LiftPairs.strict`](Patterns/AxisFlowPivotLine.lean) · [`Patterns.Weighted.AxisFlow.lift_of_frame`](Patterns/AxisFlowPivotCut.lean) |
| [Width reduction at minimum score one, pending verification](Axis.md#diagonal-gain) | [`Patterns.Weighted.AxisFlow.lift_of_certificates`](Patterns/AxisFlowPivotCertificates.lean) · [`Patterns.Weighted.AxisFlow.wide_one`](Patterns/AxisFlowPivotScale.lean) · [`Patterns.Weighted.AxisFlow.tall_one`](Patterns/AxisFlowPivotScale.lean) · [`Patterns.Weighted.AxisFlow.second_widths_iff`](Patterns/AxisFlowPivotSecond.lean) |
| [Fixed-degree order and a Newton inequality at width two, pending verification](Axis.md#width-two-newton) | [`Patterns.Weighted.AxisFlow.Fibre.track_order`](Patterns/AxisFlowFibreMinor.lean) · [`Patterns.Weighted.AxisFlow.Fibre.newton`](Patterns/AxisFlowFibreNewton.lean) · [`Patterns.Weighted.AxisFlow.Fibre.rectangle`](Patterns/AxisFlowFibreRectangle.lean) |
| [Two endpoint bounds and the marked fourth row, pending verification](Axis.md#width-two-newton) | [`Patterns.Weighted.AxisFlow.Fibre.loss_odd`](Patterns/AxisFlowFibreEnds.lean) · [`Patterns.Weighted.AxisFlow.Fibre.loss_even`](Patterns/AxisFlowFibreEnds.lean) · [`Patterns.Weighted.AxisFlow.Fibre.marked_fourth`](Patterns/AxisFlowFibreFourth.lean) |
| [A relative error at fixed degree, pending verification](Axis.md#width-two-newton) | [`Patterns.Weighted.AxisFlow.Fibre.odd_binomial`](Patterns/AxisFlowFibreOddTest.lean) · [`Patterns.Weighted.AxisFlow.Fibre.even_bound`](Patterns/AxisFlowFibreEvenBound.lean) · [`Patterns.Weighted.AxisFlow.Fibre.fixed_error`](Patterns/AxisFlowFibreError.lean) |
| [Strictness at actual width two for the second starting width, pending verification](Axis.md#width-two-newton) | [`Patterns.Weighted.AxisFlow.Fibre.literal_gain`](Patterns/AxisFlowFibreWords.lean) · [`Patterns.Weighted.AxisFlow.second_two`](Patterns/AxisFlowFibreSecond.lean) · [`Patterns.Weighted.AxisFlow.second_three_up_iff`](Patterns/AxisFlowFibreSecond.lean) |
| [A convolution criterion for factorial log-concavity, pending verification](Axis.md#row-newton) | [`Patterns.Weighted.AxisFlow.RowNewton.Condition.product`](Patterns/AxisFlowRowProduct.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.factorial_bound`](Patterns/AxisFlowRowSums.lean) |
| [A degree comparison at width three, pending verification](Axis.md#row-newton) | [`Patterns.Weighted.AxisFlow.RowNewton.pair_condition`](Patterns/AxisFlowRowPairTest.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.bare_tiles`](Patterns/AxisFlowRowBatch.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.diagonal`](Patterns/AxisFlowRowDiagonal.lean) |
| [Strictness at width three for the second starting width, pending verification](Axis.md#row-newton) | [`Patterns.Weighted.AxisFlow.RowNewton.literal_gain`](Patterns/AxisFlowRowThreeWords.lean) · [`Patterns.Weighted.AxisFlow.second_three`](Patterns/AxisFlowRowThreeSecond.lean) · [`Patterns.Weighted.AxisFlow.second_four_up_iff`](Patterns/AxisFlowRowThreeSecond.lean) |
| [A scaled product bound conditional on unmarked rows, pending verification](Axis.md#row-blocks) | [`Patterns.Weighted.AxisFlow.Fibre.short_path`](Patterns/AxisFlowFibreBase.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.Certified.track`](Patterns/AxisFlowRowParameters.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.Certified.diagonal`](Patterns/AxisFlowRowScaled.lean) |
| [All lengths for the width-four corner lists, pending verification](Axis.md#row-blocks) | [`Patterns.Weighted.AxisFlow.RowGrid.verify_ok`](Patterns/AxisFlowRowGridCheck.lean) · [`Patterns.Weighted.AxisFlow.RowGrid.short_valid`](Patterns/AxisFlowRowGridSmall.lean) · [`Patterns.Weighted.AxisFlow.RowGrid.triple_valid`](Patterns/AxisFlowRowGridSmall.lean) · [`Patterns.Weighted.AxisFlow.RowGrid.square_valid`](Patterns/AxisFlowRowGridFour.lean) |
| [Continuous weights for the three width-four blocks, pending verification](Axis.md#row-blocks) | [`Patterns.Weighted.AxisFlow.RowNewton.cone_condition`](Patterns/AxisFlowRowGridPolar.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.short_block`](Patterns/AxisFlowRowGridBlocks.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.triple_block`](Patterns/AxisFlowRowGridBlocks.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.square_block`](Patterns/AxisFlowRowGridBlocks.lean) |
| [Assembly of the unmarked rows at width four, pending verification](Axis.md#row-blocks) | [`Patterns.Weighted.AxisFlow.RowNewton.even_split`](Patterns/AxisFlowRowSmallFactor.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.even_batch`](Patterns/AxisFlowRowChunks.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.four_certified`](Patterns/AxisFlowRowFourAssembly.lean) |
| [Fixed-degree error from width four onwards, pending verification](Axis.md#row-blocks) | [`Patterns.Weighted.AxisFlow.WideRow.inside_square`](Patterns/AxisFlowRowWideSquare.lean) · [`Patterns.Weighted.AxisFlow.WideRow.boundary_terms`](Patterns/AxisFlowRowWideExtra.lean) · [`Patterns.Weighted.AxisFlow.WideRow.fixed_error`](Patterns/AxisFlowRowWideError.lean) |
| [Width four at the second cutoff, pending verification](Axis.md#row-blocks) | [`Patterns.Weighted.AxisFlow.WideRow.score_gain`](Patterns/AxisFlowRowWideGain.lean) · [`Patterns.Weighted.AxisFlow.WideRow.literal_gain`](Patterns/AxisFlowRowWideWords.lean) · [`Patterns.Weighted.AxisFlow.second_four`](Patterns/AxisFlowRowFourSecond.lean) · [`Patterns.Weighted.AxisFlow.second_five_up_iff`](Patterns/AxisFlowRowFourSecond.lean) |
| [Adjacent integer tests for every width from five, pending verification](Axis.md#adjacent-lengths) | [`Patterns.Weighted.AxisFlow.LagGrid.strip_ok`](Patterns/AxisFlowLagCover.lean) · [`Patterns.Weighted.AxisFlow.LagGrid.checks_valid`](Patterns/AxisFlowLagPairs.lean) · [`Patterns.Weighted.AxisFlow.LagGrid.low_square_valid`](Patterns/AxisFlowLagFour.lean) · [`Patterns.Weighted.AxisFlow.LagGrid.high_square_valid`](Patterns/AxisFlowLagFourHigh.lean) |
| [From adjacent to arbitrary lengths and the odd path factor, pending verification](Axis.md#adjacent-lengths) | [`Patterns.Weighted.AxisFlow.RowNewton.Adjacent.condition`](Patterns/AxisFlowRowAdjacent.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.single_condition`](Patterns/AxisFlowRowSingle.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.adjacent_ready`](Patterns/AxisFlowRowLagCone.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.odd_split`](Patterns/AxisFlowRowOddFactors.lean) |
| [Two uniform bounds for unmarked rows, pending verification](Axis.md#adjacent-lengths) | [`Patterns.Weighted.AxisFlow.RowNewton.RateTable.all`](Patterns/AxisFlowRowRatePath.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.rate_two`](Patterns/AxisFlowRowRateActual.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.rate_four`](Patterns/AxisFlowRowRateActual.lean) |
| [A shared diagonal comparison, pending verification](Axis.md#adjacent-lengths) | [`Patterns.Weighted.AxisFlow.RowNewton.TrackBudget.diagonal`](Patterns/AxisFlowRowScaled.lean) · [`Patterns.Weighted.AxisFlow.RowNewton.AtRate.diagonal`](Patterns/AxisFlowRowLinear.lean) |
| [An error coefficient proportional to width, pending verification](Axis.md#adjacent-lengths) | [`Patterns.Weighted.AxisFlow.WideRow.scaled_error`](Patterns/AxisFlowRowWideError.lean) · [`Patterns.Weighted.AxisFlow.WideRow.rate_gain`](Patterns/AxisFlowRowWideLinear.lean) |
| [The second cutoff through weight four, pending verification](Axis.md#adjacent-lengths) | [`Patterns.Weighted.AxisFlow.second_initial`](Patterns/AxisFlowRowSecondInitial.lean) · [`Patterns.Weighted.AxisFlow.second_initial_formula`](Patterns/AxisFlowRowSecondInitial.lean) · [`Patterns.Weighted.AxisFlow.second_initial_unattained`](Patterns/AxisFlowRowSecondInitial.lean) |
| [A shifted coefficient bound from width eighteen, pending verification](Axis.md#wide-moments) | [`Patterns.Weighted.AxisFlow.WideMoment.large`](Patterns/AxisFlowPivotMomentScalar.lean) · [`Patterns.Weighted.AxisFlow.WideMoment.rate_lower`](Patterns/AxisFlowPivotMomentRate.lean) |
| [The forward comparison at slope one third, pending verification](Axis.md#wide-moments) | [`Patterns.Weighted.AxisFlow.PairFrame.raised_direct_distortion`](Patterns/AxisFlowPivotDirectSquare.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.wide_forward`](Patterns/AxisFlowPivotExactForward.lean) |
| [The second reference from actual width eighteen, pending verification](Axis.md#wide-moments) | [`Patterns.Weighted.AxisFlow.lift_eighteen`](Patterns/AxisFlowPivotWider.lean) · [`Patterns.Weighted.AxisFlow.eighteen_gap`](Patterns/AxisFlowPivotWider.lean) · [`Patterns.Weighted.AxisFlow.second_eighteen`](Patterns/AxisFlowPivotEighteen.lean) |
| [Reduction to thirteen actual widths, pending verification](Axis.md#wide-moments) | [`Patterns.Weighted.AxisFlow.second_thirteen_iff`](Patterns/AxisFlowPivotRemaining.lean) · [`Patterns.Weighted.AxisFlow.second_ray_iff`](Patterns/AxisFlowPivotRemaining.lean) |
| [The interior reverse comparison from width six, pending verification](Axis.md#wide-moments) | [`Patterns.Weighted.AxisFlow.spare_rate`](Patterns/AxisFlowPivotDelay.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.six_reverse`](Patterns/AxisFlowPivotDelayBudget.lean) |
| [Reverse comparisons from width six, pending verification](Axis.md#wide-moments) | [`Patterns.Weighted.AxisFlow.PairFrame.fifth_edge`](Patterns/AxisFlowPivotFifthEdge.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.six_reverse_all`](Patterns/AxisFlowPivotFifthEdge.lean) |
| [Two early lengths at slope one third, pending verification](Axis.md#wide-moments) | [`Patterns.Weighted.AxisFlow.PairFrame.pivot_edge`](Patterns/AxisFlowPivotEarly.lean) |
| [One tangent estimate from width seven, pending verification](Axis.md#window-slope) | [`Patterns.Weighted.AxisFlow.WindowSlope.contact`](Patterns/AxisFlowPivotContact.lean) · [`Patterns.Weighted.AxisFlow.WindowSlope.geometric`](Patterns/AxisFlowPivotGeometric.lean) |
| [Scaled forward shifts at all widths from five, pending verification](Axis.md#window-slope) | [`Patterns.Weighted.AxisFlow.WindowSlope.iterate`](Patterns/AxisFlowPivotIterate.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.raised_move_excess`](Patterns/AxisFlowPivotDistortion.lean) |
| [Last term of the reversed window, pending verification](Axis.md#window-slope) | [`Patterns.Weighted.AxisFlow.SevenMoment.endpoint`](Patterns/AxisFlowPivotEndpoint.lean) · [`Patterns.Weighted.AxisFlow.SevenMoment.trade`](Patterns/AxisFlowPivotEndpoint.lean) |
| [Coefficient bound at slope one third, pending verification](Axis.md#window-slope) | [`Patterns.Weighted.AxisFlow.SevenMoment.square`](Patterns/AxisFlowPivotSevenSquare.lean) · [`Patterns.Weighted.AxisFlow.SevenMoment.rate`](Patterns/AxisFlowPivotSevenLength.lean) |
| [Only two actual widths remain at the second cutoff, pending verification](Axis.md#window-slope) | [`Patterns.Weighted.AxisFlow.second_seven`](Patterns/AxisFlowPivotTwoWidths.lean) · [`Patterns.Weighted.AxisFlow.second_pair_ray_iff`](Patterns/AxisFlowPivotTwoWidths.lean) |
| [Five binomial terms at width six, pending verification](Axis.md#six-slots) | [`Patterns.Weighted.AxisFlow.SixMoment.endpoint`](Patterns/AxisFlowPivotSixMean.lean) · [`Patterns.Weighted.AxisFlow.SixMoment.floor_bound`](Patterns/AxisFlowPivotSixFloor.lean) |
| [The slot-dependent length bound, pending verification](Axis.md#six-slots) | [`Patterns.Weighted.AxisFlow.SixMoment.scalar`](Patterns/AxisFlowPivotSixScalar.lean) · [`Patterns.Weighted.AxisFlow.SixMoment.rate`](Patterns/AxisFlowPivotSixRate.lean) |
| [The reduction to width five at the second cutoff, pending verification](Axis.md#six-slots) | [`Patterns.Weighted.AxisFlow.second_six`](Patterns/AxisFlowPivotSixLift.lean) · [`Patterns.Weighted.AxisFlow.second_five_ray_iff`](Patterns/AxisFlowPivotFiveOnly.lean) |
| [One gate and the width-five reverse ratio, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.five_delays`](Patterns/AxisFlowPivotSingleRate.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.five_reverse`](Patterns/AxisFlowPivotSingleBudget.lean) |
| [Keeping the slot factor and handling both endpoints, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.HitULC.slot_price`](Patterns/AxisFlowPivotSlotPrice.lean) · [`Patterns.Weighted.AxisFlow.PairFrame.five_ends`](Patterns/AxisFlowPivotShortEdge.lean) |
| [Conditioning on the total number of hits, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.HitULC.fixed_spread`](Patterns/AxisFlowPivotBalanceFixed.lean) · [`Patterns.Weighted.AxisFlow.SpreadTest.second`](Patterns/AxisFlowPivotBalanceTest.lean) |
| [The length-dependent diagonal estimate at width five, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.five_diagonal`](Patterns/AxisFlowPivotPaceDiagonal.lean) · [`Patterns.Weighted.AxisFlow.five_discount`](Patterns/AxisFlowPivotPacePaid.lean) |
| [The corrected reverse and diagonal estimates, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.PairFrame.five_pay_turn`](Patterns/AxisFlowPivotTurnApply.lean) · [`Patterns.Weighted.AxisFlow.five_same_pay`](Patterns/AxisFlowPivotSamePay.lean) |
| [One sufficient inequality for the second ray, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.FiveForward.gap`](Patterns/AxisFlowPivotMeanRay.lean) · [`Patterns.Weighted.AxisFlow.FiveForward.ray`](Patterns/AxisFlowPivotMeanRay.lean) |
| [A cubic lower bound for the previous hit at width five, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.FiveMoment.average`](Patterns/AxisFlowPivotFiveMean.lean) · [`Patterns.Weighted.AxisFlow.FiveMoment.floor_bound`](Patterns/AxisFlowPivotFivePoly.lean) |
| [Forward comparison for long residual lengths at width five, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.FiveMoment.long_ratio`](Patterns/AxisFlowPivotFiveLong.lean) · [`Patterns.Weighted.AxisFlow.FiveMoment.long_test`](Patterns/AxisFlowPivotFiveLongPay.lean) |
| [Short residual lengths and growth of the scaled ratio, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.FiveMoment.early_level`](Patterns/AxisFlowPivotFiveBoost.lean) · [`Patterns.Weighted.AxisFlow.FiveMoment.early_step`](Patterns/AxisFlowPivotFiveStep.lean) |
| [A sufficient condition restricted to shorter lengths, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.FiveMoment.early_lead`](Patterns/AxisFlowPivotFiveRepeat.lean) · [`Patterns.Weighted.AxisFlow.FiveShort.ray`](Patterns/AxisFlowPivotScaledTest.lean) |
| [Signed integer certificates for polynomials in four variables, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.Packed.checked_nonneg`](Patterns/AxisFlowPackSign.lean) · [`Patterns.Weighted.AxisFlow.Packed.Term.nonneg`](Patterns/AxisFlowPackTerm.lean) |
| [Eleven cones and the three boundary cases, pending verification](Axis.md#five-slots) | [`Patterns.Weighted.AxisFlow.FiveCheck.cones`](Patterns/AxisFlowPackFiveJoinRight.lean) · [`Patterns.Weighted.AxisFlow.FiveCheck.covered`](Patterns/AxisFlowPackFiveCover.lean) |
| [The second ray and the remaining universal statement, pending verification](Axis.md#second-ray) | [`Patterns.Weighted.AxisFlow.second_formula`](Patterns/AxisFlowPivotSecondRay.lean) · [`Patterns.Weighted.AxisFlow.second_ray`](Patterns/AxisFlowPivotSecondRay.lean) · [`Patterns.Weighted.AxisFlow.universal_after_second`](Patterns/AxisFlowPivotSecondRay.lean) |
| [Two upper bounds for the third odd reference, pending verification](Axis.md#third-cutoff) | [`Patterns.Weighted.AxisFlow.Third.far`](Patterns/AxisFlowTipTarget.lean) · [`Patterns.Weighted.AxisFlow.Third.two`](Patterns/AxisFlowTipWords.lean) · [`Patterns.Weighted.AxisFlow.Third.six`](Patterns/AxisFlowTipTarget.lean) |
| [Reducing the two cutoffs to width one, pending verification](Axis.md#third-cutoff) | [`Patterns.Weighted.AxisFlow.Third.middle`](Patterns/AxisFlowTipMiddle.lean) · [`Patterns.Weighted.AxisFlow.Third.outer`](Patterns/AxisFlowTipOuter.lean) · [`Patterns.Weighted.AxisFlow.Third.only_one`](Patterns/AxisFlowTipOuter.lean) |
| [The width-one Newton inequality at arbitrary weight, pending verification](Axis.md#third-cutoff) | [`Patterns.Weighted.AxisFlow.Stem.factor_roots`](Patterns/AxisFlowStemFactor.lean) · [`Patterns.Weighted.AxisFlow.Stem.newton`](Patterns/AxisFlowStemNewton.lean) · [`Patterns.Weighted.AxisFlow.Stem.rectangle`](Patterns/AxisFlowStemRectangle.lean) |
| [Horizontal errors at width one, pending verification](Axis.md#third-cutoff) | [`Patterns.Weighted.AxisFlow.Stem.longer`](Patterns/AxisFlowStemTwoTerms.lean) · [`Patterns.Weighted.AxisFlow.Stem.even_loss`](Patterns/AxisFlowStemLoss.lean) · [`Patterns.Weighted.AxisFlow.Stem.marked`](Patterns/AxisFlowStemMarked.lean) |
| [Five signs for the remaining width-one rows, pending verification](Axis.md#third-cutoff) | [`Patterns.Weighted.AxisFlow.Stem.odd_valid`](Patterns/AxisFlowStemValid.lean) · [`Patterns.Weighted.AxisFlow.Stem.odd`](Patterns/AxisFlowStemOdd.lean) · [`Patterns.Weighted.AxisFlow.Stem.even`](Patterns/AxisFlowStemEven.lean) |
| [The common quartic endpoint, pending verification](Axis.md#third-interval) | [`Patterns.Weighted.AxisFlow.Third.formula`](Patterns/AxisFlowTipStrict.lean) · [`Patterns.Weighted.AxisFlow.Third.common`](Patterns/AxisFlowTipQuartic.lean) · [`Patterns.Weighted.AxisFlow.Third.locate`](Patterns/AxisFlowTipQuartic.lean) · [`Patterns.Weighted.AxisFlow.universal_after_third`](Patterns/AxisFlowTipRemaining.lean) |
| [The width-three estimate, pending verification](Axis.md#trio-ray) | [`Patterns.Weighted.AxisFlow.Trio.words`](Patterns/AxisFlowTrioWords.lean) · [`Patterns.Weighted.AxisFlow.Trio.strict`](Patterns/AxisFlowTrioWords.lean) · [`Patterns.Weighted.AxisFlow.Trio.third_ray_iff`](Patterns/AxisFlowTrioRange.lean) |
| [Six widths in the third ray criterion, pending verification](Axis.md#trio-ray) | [`Patterns.Weighted.AxisFlow.Trio.square`](Patterns/AxisFlowTrioSquare.lean) · [`Patterns.Weighted.AxisFlow.Trio.ten_gap`](Patterns/AxisFlowTrioTen.lean) · [`Patterns.Weighted.AxisFlow.Trio.six_widths_iff`](Patterns/AxisFlowTrioNarrow.lean) |
| [Five terms for the forward product at widths eight and nine, pending verification](Axis.md#trio-ray) | [`Patterns.Weighted.AxisFlow.EightNine.five_terms`](Patterns/AxisFlowOctWeights.lean) · [`Patterns.Weighted.AxisFlow.EightNine.scalar`](Patterns/AxisFlowOctScalar.lean) · [`Patterns.Weighted.AxisFlow.EightNine.forward`](Patterns/AxisFlowOctForward.lean) |
| [Four widths in the third ray criterion, pending verification](Axis.md#trio-ray) | [`Patterns.Weighted.AxisFlow.SlotDelay.triple`](Patterns/AxisFlowDelayThird.lean) · [`Patterns.Weighted.AxisFlow.SlotDelay.reverse`](Patterns/AxisFlowDelayPay.lean) · [`Patterns.Weighted.AxisFlow.SlotDelay.eight_strict`](Patterns/AxisFlowDelayFour.lean) · [`Patterns.Weighted.AxisFlow.SlotDelay.four_widths_iff`](Patterns/AxisFlowDelayFour.lean) |
| [Six terms reduce the third ray criterion to three widths, pending verification](Axis.md#trio-ray) | [`Patterns.Weighted.AxisFlow.Seven.short_share`](Patterns/AxisFlowSevenShare.lean) · [`Patterns.Weighted.AxisFlow.Seven.costs`](Patterns/AxisFlowSevenCosts.lean) · [`Patterns.Weighted.AxisFlow.Seven.seven_strict`](Patterns/AxisFlowSevenThree.lean) · [`Patterns.Weighted.AxisFlow.Seven.three_widths_iff`](Patterns/AxisFlowSevenThree.lean) |
| [Both support boundaries and the reverse bound at width six, pending verification](Axis.md#trio-ray) | [`Patterns.Weighted.AxisFlow.ReverseBound.product`](Patterns/AxisFlowReverseBoundProduct.lean) · [`Patterns.Weighted.AxisFlow.ReverseBound.reverse`](Patterns/AxisFlowReverseBoundPay.lean) · [`Patterns.Weighted.AxisFlow.SixEdge.ends`](Patterns/AxisFlowSixEdgeEnds.lean) |
| [The third ray reduces to widths four and five](Axis.md#trio-ray) | [`Patterns.Weighted.AxisFlow.SixSpread.forward`](Patterns/AxisFlowSixSpreadForward.lean) · [`Patterns.Weighted.AxisFlow.SixSpread.gap`](Patterns/AxisFlowSixSpreadGap.lean) · [`Patterns.Weighted.AxisFlow.SixSpread.two_widths_iff`](Patterns/AxisFlowSixSpreadGap.lean) |
| [The exact infimum through weight five](Axis.md#trio-ray) | [`Patterns.Weighted.AxisFlow.PathPairs.even`](Patterns/AxisFlowPathPairsArrange.lean) · [`Patterns.Weighted.AxisFlow.PathPairs.odd`](Patterns/AxisFlowPathPairsArrange.lean) · [`Patterns.Weighted.AxisFlow.PathLine.four`](Patterns/AxisFlowPathLineMedium.lean) · [`Patterns.Weighted.AxisFlow.PathLine.five`](Patterns/AxisFlowPathLineMedium.lean) · [`Patterns.Weighted.AxisFlow.PathLine.formula`](Patterns/AxisFlowPathLineInitial.lean) · [`Patterns.Weighted.AxisFlow.PathLine.remaining`](Patterns/AxisFlowPathLineRemainder.lean) |
| [All weights at width four and the single remaining width](Axis.md#trio-ray) | [`Patterns.Weighted.AxisFlow.Spare.penalty_bound`](Patterns/AxisFlowSpareBoundary.lean) · [`Patterns.Weighted.AxisFlow.Spare.retain`](Patterns/AxisFlowSpareRetain.lean) · [`Patterns.Weighted.AxisFlow.Spare.gap`](Patterns/AxisFlowSpareLine.lean) · [`Patterns.Weighted.AxisFlow.Spare.four`](Patterns/AxisFlowSpareLine.lean) · [`Patterns.Weighted.AxisFlow.Spare.just_five`](Patterns/AxisFlowSpareLine.lean) |
| [Compositions at fixed dimer counts](Axis.md#pieces) | [`Patterns.Weighted.AxisFlow.boxes_top`](Patterns/AxisFlowBoxes.lean) · [`Patterns.Weighted.AxisFlow.boxes_bottom`](Patterns/AxisFlowBoxes.lean) · [`Patterns.Weighted.AxisFlow.unchanged`](Patterns/AxisFlowTwoPieces.lean) |
| [Moving one dimer from the upper neighbor](Axis.md#to-left) | [`Patterns.Weighted.AxisFlow.transfer`](Patterns/AxisFlowTransfer.lean) · [`Patterns.Weighted.AxisFlow.full_piece`](Patterns/AxisFlowFullCost.lean) |
| [Moving one dimer from the lower neighbor](Axis.md#to-right) | [`Patterns.Weighted.AxisFlow.return_dimer`](Patterns/AxisFlowReturnDimer.lean) · [`Patterns.Weighted.AxisFlow.drop_dimer`](Patterns/AxisFlowDropDimer.lean) |
| [Short words at large weights, in every orientation](Axis.md#short-words) | [`Patterns.Weighted.AxisFlow.short_product`](Patterns/AxisFlowShortProduct.lean) · [`Patterns.Weighted.AxisFlow.short_contact`](Patterns/AxisFlowShortGap.lean) |
| [A departure arbitrarily close to the last success](Axis.md#tight) | [`Patterns.Weighted.AxisFlow.tight_wide`](Patterns/AxisFlowTight.lean) |
| [Critical weights](Barrier.md#contact), depth of a dip and rational upper certificates | [`Patterns.Density.Barrier.fixed`](Patterns/BulkCritical.lean) · [`Patterns.Density.Barrier.firstWeight_min`](Patterns/BulkGlobal.lean) · [`Patterns.Density.Barrier.depth_bound`](Patterns/BulkBarrier.lean) · [`Patterns.Density.Barrier.fifty_five`](Patterns/BulkWitness.lean) · [`Patterns.Density.Barrier.bracket`](Patterns/BulkCritical.lean) |
| [First two pattern lengths](Peak.md) and the [certificate for each row](Peak.md#row) | [`Patterns.Density.Peak.bounds`](Patterns/PeakOrder.lean) · [`Patterns.Density.Peak.earliest`](Patterns/PeakOrder.lean) · [`Patterns.Density.Peak.runner_up`](Patterns/PeakOrder.lean) · [`Patterns.Density.Peak.certify`](Patterns/PeakCertificate.lean) · [`Patterns.Density.Peak.depth`](Patterns/PeakWindow.lean) |
| [Relative margin](Barrier.md#region) for all $K\le89$ and beyond. [Finite search](Barrier.md#tail) assumes one high-score estimate | [`Patterns.Density.Barrier.Region.test`](Patterns/BulkRegion.lean) · [`Patterns.Density.Barrier.margin`](Patterns/BulkMargin.lean) · [`Patterns.Density.Barrier.finite_test`](Patterns/BulkCases.lean) · [`Patterns.Density.Barrier.solve`](Patterns/BulkTail.lean) · [`Patterns.Density.Barrier.two`](Patterns/BulkAxis.lean) |
| [One comparison length for all parameters](FiniteAxis.md#box) at each fixed horizon | [`Patterns.Weighted.FiniteAxis.universal_counts`](Patterns/FiniteAxisUniversal.lean) · [`Patterns.Weighted.FiniteAxis.cofinal`](Patterns/FiniteAxisUniversal.lean) |
| [Counting and locating the returns](FiniteAxis.md#limit) that have short witnesses | [`Patterns.Weighted.FiniteAxis.count_all`](Patterns/FiniteAxisCount.lean) · [`Patterns.Weighted.FiniteAxis.positions`](Patterns/FiniteAxisPositions.lean) |

<a name="score-three"></a>

#### Scores one through three

| Statement | Declarations |
| --- | --- |
| [Strict comparison at all lengths and weights](LowScores.md#proof) | [`Patterns.Weighted.SingleScore.strict`](Patterns/SingleScoreStrict.lean) · [`Patterns.Weighted.ScoreTwo.strict`](Patterns/ScoreTwoStrict.lean) · [`Patterns.Weighted.ScoreTwo.score_ge_three`](Patterns/ScoreTwoStrict.lean) |
| [Removing low scores](LowScores.md#infimum) while preserving the reference | [`Patterns.Weighted.ScoreTwo.lower_iff`](Patterns/ScoreTwoBounds.lean) · [`Patterns.Weighted.ScoreTwo.infimum`](Patterns/ScoreTwoBounds.lean) · [`Patterns.Weighted.ScoreTwo.optimizer_iff`](Patterns/ScoreTwoOptimal.lean) |
| [Coincident tests and optimizers](LowScores.md#same) for cutoffs two and three at $P=1$ | [`Patterns.Weighted.ScoreTwo.shortest_equal`](Patterns/ScoreTwoCutoffs.lean) · [`Patterns.Weighted.ScoreTwo.shortest_first`](Patterns/ScoreTwoOptimal.lean) · [`Patterns.Weighted.ScoreTwo.shortest_optimizer`](Patterns/ScoreTwoOptimal.lean) |
| [Validity through score three](Third.md#window) and the test for all scores | [`Patterns.Weighted.ScoreThree.exact_window`](Patterns/ScoreThreeWindow.lean) · [`Patterns.Weighted.ScoreThree.valid_test`](Patterns/ScoreThreeWindow.lean) |
| [All possible contacts](Third.md#columns) and the sign on each side | [`Patterns.Weighted.ScoreThree.eligible_iff`](Patterns/ScoreThreeClassify.lean) · [`Patterns.Weighted.ScoreThree.Eligible.threshold`](Patterns/ScoreThreeClassify.lean) |
| [The first failing length](Third.md#length) and its limiting weight | [`Patterns.Weighted.ScoreThree.first_length`](Patterns/ScoreThreeLengths.lean) · [`Patterns.Weighted.ScoreThree.Track.cut_limit`](Patterns/ScoreThreeLimit.lean) · [`Patterns.Weighted.ScoreThree.located`](Patterns/ScoreThreeSamples.lean) |
| [Reduced interlacing test](Third.md#full) for the full question | [`Patterns.Weighted.ScoreThree.mixed_iff`](Patterns/ScoreThreeReduced.lean) · [`Patterns.Weighted.ScoreThree.reduced_universal`](Patterns/ScoreThreeReduced.lean) |
| [Every optimizer through score three](ThirdOptimal.md#minima), including all splits | [`Patterns.Weighted.ScoreThree.Track.FirstSwitch.winners`](Patterns/ThirdMinima.lean) · [`Patterns.Weighted.ScoreThree.Track.all_lengths`](Patterns/ThirdMinima.lean) |
| [Ordering of failure and switching weights](ThirdOptimal.md#bounds) | [`Patterns.Weighted.ScoreThree.Track.interlace`](Patterns/ThirdOffset.lean) · [`Patterns.Weighted.ScoreThree.Track.switch_limit`](Patterns/ThirdLimit.lean) |
| [The three possible lengths](ThirdOptimal.md#examples) and the inverse calculation | [`Patterns.Weighted.ScoreThree.Track.twice_first`](Patterns/ThirdOffset.lean) · [`Patterns.Weighted.ScoreThree.Track.attainable`](Patterns/ThirdSharp.lean) |
| [Why a whole tail cannot minimize](IntegerSearch.md#constant) and the number of ties | [`Patterns.Weighted.LastShift.flat_failure`](Patterns/LastShiftWitness.lean) · [`Patterns.Weighted.LastShift.band_count`](Patterns/LastShiftTotal.lean) |

<a name="finite-search"></a>

#### Finite search and the first failure

| Statement | Declarations |
| --- | --- |
| [All minimizers at a given weight](IntegerSearch.md#search) and the value of the infimum | [`Patterns.Weighted.IntegerSearch.all_weights`](Patterns/IntegerSearchMinimum.lean) · [`Patterns.Weighted.IntegerSearch.band_field`](Patterns/IntegerSearchField.lean) |
| [Comparison count and higher scores](IntegerSearch.md#search) | [`Patterns.Weighted.IntegerSearch.search_count`](Patterns/IntegerSearchTable.lean) · [`Patterns.Weighted.IntegerSearch.full_iff`](Patterns/IntegerSearchAll.lean) |
| [The first possible failure](ShortWords.md#onset) and its quintic | [`Patterns.Weighted.FiniteAxis.shortest_eight`](Patterns/FiniteAxisFirst.lean) · [`Patterns.Weighted.FiniteAxis.quintic_enclosure`](Patterns/FiniteAxisQuintic.lean) |
| [Persistent failure through length fifteen](ShortWords.md#kernel), verified by kernel reduction | [`Patterns.Weighted.FiniteAxis.irreversible`](Patterns/FiniteAxisFifteen.lean) · [`Patterns.Weighted.FiniteAxis.before_valid`](Patterns/FiniteAxisFifteen.lean) |

<a name="uniform-bounds"></a>

#### Pattern length and word length on the whole axis

| Statement | Declarations |
| --- | --- |
| [Explicit exclusion](LongPattern.md) for every supported length, weight and orientation | [`Patterns.Weighted.LongPattern.third`](Patterns/LongPatternReference.lean) · [`Patterns.Weighted.LongPattern.optimizer_lt`](Patterns/LongPatternBound.lean) |
| [Linear loss at arbitrary weights](Uniform.md#product) and the all-activity pattern cutoff | [`Patterns.Weighted.Uniform.fall`](Patterns/UniformGap.lean) · [`Patterns.Weighted.Uniform.third`](Patterns/UniformCutoff.lean) |
| [One set of columns for the whole axis](Uniform.md#finite), candidate counts and ties | [`Patterns.Weighted.Uniform.search`](Patterns/UniformSearch.lean) · [`Patterns.Weighted.Uniform.search_count`](Patterns/UniformCount.lean) · [`Patterns.Weighted.Uniform.band_count`](Patterns/UniformCount.lean) |
| [One table throughout the first-order cap](ScoreBands.md#compact), including unbounded caps | [`Patterns.Weighted.Ray.cap_table`](Patterns/RayCap.lean) · [`Patterns.Weighted.Ray.whole_axis`](Patterns/RayCap.lean) · [`Patterns.Weighted.Ray.pieces`](Patterns/RayCap.lean) |
| [Joint limit at infinite weight and length](Ray.md#corner), including the zero linear coefficient | [`Patterns.Weighted.Ray.separate`](Patterns/RaySeparate.lean) · [`Patterns.Weighted.Ray.second_positive`](Patterns/RayDerivatives.lean) · [`Patterns.Weighted.Ray.eventually_complete`](Patterns/RayBound.lean) |
| [Final formula and complete set of tied minimizers](Ray.md#formula), and the global switching criterion in a band | [`Patterns.Weighted.Ray.eventual_law`](Patterns/RayChoice.lean) · [`Patterns.Weighted.Ray.eventual_winners`](Patterns/RayWinners.lean) · [`Patterns.Weighted.Ray.finite_iff`](Patterns/RayGlobal.lean) · [`Patterns.Weighted.Ray.obstruction`](Patterns/RayGlobal.lean) |
| [Finite valid contacts](ScoreBands.md#ties) at bounded scores, and the [criterion for all scores](Ray.md#scores) | [`Patterns.Weighted.Ray.finite_pairs`](Patterns/RayContacts.lean) · [`Patterns.Weighted.Ray.escape`](Patterns/RayContacts.lean) · [`Patterns.Weighted.Ray.stabilizes_iff`](Patterns/RayDetect.lean) · [`Patterns.Weighted.Ray.global_test`](Patterns/RayDetect.lean) |

<a name="permanent"></a>

#### Recovery and the six exceptional parameter pairs

| Statement | Declarations |
| --- | --- |
| [Best possible rate and intercept](Slope.md#rate) of a line above the reference | [`Patterns.Weighted.Slope.optimal`](Patterns/SlopeOptimal.lean) · [`Patterns.Weighted.Slope.corrected_limit`](Patterns/SlopeAsymptote.lean) · [`Patterns.Weighted.Slope.least_intercept`](Patterns/SlopeAsymptote.lean) |
| [Permanent failure and six explicit witnesses](Slope.md#six), including a criterion for parallel lines | [`Patterns.Weighted.Slope.classify`](Patterns/SlopeParallel.lean) · [`Patterns.Weighted.Slope.exceptional_crossing`](Patterns/SlopeExceptions.lean) · [`Patterns.Weighted.Slope.fixed_failure`](Patterns/SlopeExceptions.lean) · [`Patterns.Weighted.Slope.necessary`](Patterns/SlopeExceptions.lean) |
| [Binomial quotient and all four leading terms](Ratio.md#product) when the middle row has full degree | [`Patterns.Weighted.Ratio.bound`](Patterns/RatioChoose.lean) · [`Patterns.Weighted.Ratio.leading`](Patterns/RatioLeading.lean) · [`Patterns.Weighted.Ratio.needed_iff`](Patterns/RatioSupport.lean) |
| [All violations and all contacts](Ratio.md#axis) in a score band, including invalid weights | [`Patterns.Weighted.Ratio.table`](Patterns/RatioTable.lean) · [`Patterns.Weighted.Ratio.finite_iff`](Patterns/RatioDichotomy.lean) · [`Patterns.Weighted.Ratio.pairs_iff`](Patterns/RatioDichotomy.lean) |
| [Two possible residual lengths](Space.md#strips) and the stable set of all failing centers for $j\le P$ | [`Patterns.Weighted.Space.coeff_iff`](Patterns/SpaceLimit.lean) · [`Patterns.Weighted.Space.restrict`](Patterns/SpaceStrip.lean) · [`Patterns.Weighted.Space.stable`](Patterns/SpaceStable.lean) |
| [Final validity in a score band](Space.md#test) for any positive parameters, including [slope ties](Space.md#ties) | [`Patterns.Weighted.Space.late_iff`](Patterns/SpaceCheck.lean) · [`Patterns.Weighted.Space.scan_iff`](Patterns/SpaceScan.lean) · [`Patterns.Weighted.Space.decides`](Patterns/SpaceDecision.lean) · [`Patterns.Weighted.Space.window_bounded`](Patterns/SpaceDecision.lean) |
| [Exact recovery rule](Recovery.md#rule) for every bounded score band | [`Patterns.Weighted.Recovery.positive_strip`](Patterns/RecoveryBracket.lean) · [`Patterns.Weighted.Recovery.zero_strip`](Patterns/RecoveryZero.lean) · [`Patterns.Weighted.Recovery.recovery_iff`](Patterns/RecoveryClassification.lean) · [`Patterns.Weighted.Recovery.closed_form`](Patterns/RecoveryDecision.lean) |
| [Every permanent failure](Permanent.md#list) when $j\le P$, including all splits | [`Patterns.Weighted.Permanent.frequent_iff`](Patterns/PermanentClassification.lean) · [`Patterns.Weighted.Permanent.crossing_iff`](Patterns/PermanentClassification.lean) · [`Patterns.Weighted.Permanent.sharp`](Patterns/PermanentSharp.lean) |
| [First contact on the list](Champion.md#first) and the [ultimate minimum for all scores in a fixed band](Champion.md#last) | [`Patterns.Weighted.Champion.Root.reduce`](Patterns/ChampionFirst.lean) · [`Patterns.Weighted.Champion.minimum_iff`](Patterns/ChampionMinimum.lean) · [`Patterns.Weighted.Champion.winners`](Patterns/ChampionBand.lean) · [`Patterns.Weighted.Champion.formula`](Patterns/ChampionBand.lean) |
| [Eventual minimizers at $P=1$](ThreeBit.md#formula), [two slope ties](ThreeBit.md#ties) and sharpness of the high-score constant | [`Patterns.Weighted.ThreeBit.winners`](Patterns/ThreeBitBand.lean) · [`Patterns.Weighted.ThreeBit.resolve`](Patterns/ThreeBitTies.lean) · [`Patterns.Weighted.ThreeBit.sharp`](Patterns/ThreeBitSharp.lean) |
| [One list and one column](Cover.md#column) over all weights, with [right-hand convergence](Cover.md#root) of any sequence of long winners | [`Patterns.Weighted.Cover.band_continuous`](Patterns/CoverContinuous.lean) · [`Patterns.Weighted.Cover.band_entries`](Patterns/CoverColumn.lean) · [`Patterns.Weighted.Cover.long_winners`](Patterns/CoverSequences.lean) |

<a name="three-bit"></a>

#### Three-bit patterns and the effect of the boundary

The next four rows start with actual width $p=1$. To extend a claim to a minimum width $P=1$, the transfer also needs an estimate for actual widths $p\ge2$.

| Statement | Declarations |
| --- | --- |
| [All scores at exactly length three](ThreeBit.md#cap), strict upper bound and eventual minimizing centers | [`Patterns.Weighted.DimerSign.cap_bound`](Patterns/DimerSignCeiling.lean) · [`Patterns.Weighted.ThreeBit.cap_lub`](Patterns/ThreeBitCap.lean) · [`Patterns.Weighted.ThreeBit.restricted`](Patterns/ThreeBitRestricted.lean) |
| [Sharp three-step losses](HermiteRate.md#peaks) of $2/3$ and $40/147$ in the Hermite limit | [`Patterns.Weighted.HermiteRate.sharp`](Patterns/HermiteRateSharp.lean) · [`Patterns.Weighted.HermiteRate.optimal_iff`](Patterns/HermiteRateSequences.lean) |
| For $p=1$ with bounded excess, [one score cutoff for all positive weights](Excess.md#result) and all maximizing sequences | [`Patterns.Weighted.Excess.cutoff`](Patterns/ExcessCut.lean) · [`Patterns.Weighted.Excess.band_iff`](Patterns/ExcessBounded.lean) · [`Patterns.Weighted.Excess.sharp`](Patterns/ExcessSharp.lean) |
| [All excesses](Excess.md#scope) and the transfer from longer patterns | [`Patterns.Weighted.DimerSign.uniform`](Patterns/DimerSignHigh.lean) · [`Patterns.Weighted.DimerSign.optimal_iff`](Patterns/DimerSignOptimal.lean) · [`Patterns.Weighted.Excess.transfer`](Patterns/ExcessUnbounded.lean) |

<a name="signs"></a>

#### Coefficient signs at finite weights

For three bits the argument runs from the tiling counts to the sign change. The last three rows record the proved steps for longer patterns, including counterexamples at every positive odd degree.

| Statement | Declarations |
| --- | --- |
| Steps in the [finite coefficient comparison](../two-run/dimer-sign.md#layers) | [`Patterns.Weighted.DimerSign.telescope`](Patterns/DimerSignKernel.lean) · [`Patterns.Weighted.DimerSign.move`](Patterns/DimerSignMove.lean) · [`Patterns.Weighted.DimerSign.boundary_sign`](Patterns/DimerSignBoundary.lean) · [`Patterns.Weighted.DimerSign.upper_rate`](Patterns/DimerSignRate.lean) |
| [Exchange of the two tiling lengths](../two-run/dimer-sign.md#cassini) | [`Patterns.Weighted.DimerSign.cassini`](Patterns/DimerSignCassini.lean) · [`Patterns.Weighted.DimerSign.paired_eq`](Patterns/DimerSignExchange.lean) · [`Patterns.Weighted.DimerSign.paired_sum`](Patterns/DimerSignOrder.lean) |
| [Comparison (6)](../two-run/dimer-sign.md#cassini) at every lower degree and at the top when even | [`Patterns.Weighted.DimerSign.crossing`](Patterns/DimerSignCrossing.lean) · [`Patterns.Weighted.DimerSign.lower`](Patterns/DimerSignLength.lean) · [`Patterns.Weighted.DimerSign.even_top`](Patterns/DimerSignLength.lean) |
| [Products at odd row length](../two-run/dimer-sign.md#limit) and the two top coefficients | [`Patterns.Weighted.DimerSign.decompose`](Patterns/DimerSignDet.lean) · [`Patterns.Weighted.DimerSign.odd_lower`](Patterns/DimerSignPositive.lean) · [`Patterns.Weighted.DimerSign.odd_strict`](Patterns/DimerSignStrict.lean) · [`Patterns.Weighted.DimerSign.top_odd`](Patterns/DimerSignLast.lean) · [`Patterns.Weighted.DimerSign.top_square`](Patterns/DimerSignLast.lean) |
| [Entire coefficient pattern](../two-run/dimer-sign.md#combine) for excess at least three | [`Patterns.Weighted.DimerSign.Frame.lower`](Patterns/DimerSignSigns.lean) · [`Patterns.Weighted.DimerSign.Frame.odd_negative`](Patterns/DimerSignSigns.lean) · [`Patterns.Weighted.DimerSign.Frame.odd_positive`](Patterns/DimerSignSigns.lean) · [`Patterns.Weighted.DimerSign.Frame.even_positive`](Patterns/DimerSignSigns.lean) |
| Evaluation of the products and [bound on the leading ratio](../two-run/dimer-sign.md#limit) | [`Patterns.Weighted.DimerSign.Frame.polynomial`](Patterns/DimerSignPolynomial.lean) · [`Patterns.Weighted.DimerSign.Frame.rate_eq`](Patterns/DimerSignLeading.lean) · [`Patterns.Weighted.DimerSign.Frame.rate_bound`](Patterns/DimerSignLeading.lean) |
| From the literal word counts to the determinant polynomial | [`Patterns.Weighted.DimerSign.literal_row`](Patterns/DimerSignRows.lean) · [`Patterns.Weighted.DimerSign.literal_det`](Patterns/DimerSignLiteral.lean) · [`Patterns.Weighted.DimerSign.literal_gap`](Patterns/DimerSignBound.lean) |
| Strict positivity in the even case and the loss bound for every positive weight | [`Patterns.Weighted.DimerSign.even_gap`](Patterns/DimerSignBound.lean) · [`Patterns.Weighted.DimerSign.odd_rate`](Patterns/DimerSignBound.lean) · [`Patterns.Weighted.DimerSign.bound`](Patterns/DimerSignBound.lean) |
| Simple zero, sign on both sides and strict increase of the loss after crossing | [`Patterns.Weighted.DimerSign.word_crossing`](Patterns/DimerSignCross.lean) · [`Patterns.Weighted.DimerSign.Crossing.unique`](Patterns/DimerSignCross.lean) · [`Patterns.Weighted.DimerSign.crossing_iff`](Patterns/DimerSignCross.lean) |
| The exact least upper bound over all positive weights at a fixed odd center | [`Patterns.Weighted.DimerSign.exact_limit`](Patterns/DimerSignGap.lean) · [`Patterns.Weighted.DimerSign.rate_lub`](Patterns/DimerSignCross.lean) |
| [Explicit cutoff by score](../two-run/dimer-sign.md#score) with both boundary constants | [`Patterns.Weighted.DimerSign.peak_bound`](Patterns/DimerSignPeak.lean) · [`Patterns.Weighted.DimerSign.second_bound`](Patterns/DimerSignPeak.lean) · [`Patterns.Weighted.DimerSign.threshold`](Patterns/DimerSignPeak.lean) |
| [Four to six bits](../two-run/small-pattern-sign.md#kernel), algebraic elimination and the parity estimate | [`Patterns.Weighted.SmallSign.determinant`](Patterns/SmallSignSeries.lean) · [`Patterns.Weighted.SmallSign.parity`](Patterns/SmallSignParity.lean) |
| [Even penultimate coefficient](../two-run/small-pattern-sign.md#last) after reducing to binomials, with the boundary step | [`Patterns.Weighted.SmallSign.slot`](Patterns/SmallSignShift.lean) · [`Patterns.Weighted.SmallSign.even_boundary`](Patterns/SmallSignEven.lean) |
| [Negative leading coefficients](../two-run/small-pattern-sign.md#negative) at arbitrary odd degrees, starting at seven bits | [`Patterns.Weighted.SmallSign.polynomial`](Patterns/SmallSignLiteral.lean) · [`Patterns.Weighted.SmallSign.negative`](Patterns/SmallSignFailure.lean) · [`Patterns.Weighted.SmallSign.every_split`](Patterns/SmallSignFailure.lean) |
| Constant and final coefficients, existence of a positive root without intermediate sign assumptions | [`Patterns.Weighted.SmallSign.initial_pos`](Patterns/SmallSignConstant.lean) · [`Patterns.Weighted.SmallSign.high_iff`](Patterns/SmallSignHighest.lean) · [`Patterns.Weighted.SmallSign.sign_root`](Patterns/SmallSignRoot.lean) · [`Patterns.Weighted.SmallSign.lower_odd_root`](Patterns/SmallSignRoot.lean) |
| [Four distinct positive roots](../two-run/many-roots.md#four) at a single center, all splits | [`Patterns.Weighted.ManyRoots.one_correction`](Patterns/ManyRootsWalk.lean) · [`Patterns.Weighted.ManyRoots.compute`](Patterns/ManyRootsCount.lean) · [`Patterns.Weighted.ManyRoots.Match64.determinant`](Patterns/ManyRootsQuartic.lean) · [`Patterns.Weighted.ManyRoots.four_roots`](Patterns/ManyRootsQuartic.lean) |
| [Two-root family](../two-run/many-roots.md#eight) in every orientation, exact score cutoff | [`Patterns.Weighted.ManyRoots.determinant_test`](Patterns/ManyRootsQuadratic.lean) · [`Patterns.Weighted.ManyRoots.FamilyAt.margin`](Patterns/ManyRootsComparison.lean) · [`Patterns.Weighted.ManyRoots.all_pairs`](Patterns/ManyRootsTwo.lean) · [`Patterns.Weighted.ManyRoots.ten_strict`](Patterns/ManyRootsTen.lean) |

<a name="fixed-rate"></a>

#### Optimal slopes with the center fixed

[Notation and proof guide](../two-run/fixed-rate.md#lean) · [中文](../two-run/fixed-rate.zh-CN.md#lean) · [Tests](FixedRateTest.lean)

| Statement | Declarations |
| --- | --- |
| [Sharp supremum after taking the weight limit](../two-run/fixed-rate.md#lean), all cutoffs and all equality cases | [`Patterns.Weighted.FixedRate.best_lub`](Patterns/FixedRateMaximum.lean) · [`Patterns.Weighted.FixedRate.attained_iff`](Patterns/FixedRateMaximum.lean) · [`Patterns.Weighted.FixedRate.best_iff`](Patterns/FixedRateMaximum.lean) |
| [Weight limit at a fixed center](../two-run/fixed-rate.md#result), all widths from two onward | [`Patterns.Weighted.FixedRate.limit`](Patterns/FixedRateScore.lean) · [`Patterns.Weighted.FixedRate.full_shape`](Patterns/FixedRateScore.lean) · [`Patterns.Weighted.FixedRate.four`](Patterns/FixedRateScore.lean) |
| [Evaluating the curve maximum](../two-run/fixed-rate.md#moment) by its unique critical point for widths at least three | [`Patterns.Weighted.FixedRate.equation`](Patterns/FixedRateEquation.lean) · [`Patterns.Weighted.FixedRate.evaluate_root`](Patterns/FixedRateEquation.lean) · [`Patterns.Weighted.FixedRate.closed_max`](Patterns/FixedRateEquation.lean) |
| [Change of the optimal curve value with the width](../two-run/fixed-rate.md#result) | [`Patterns.Weighted.FixedRate.cap_decreases`](Patterns/FixedRateOptimizer.lean) · [`Patterns.Weighted.FixedRate.cap_strict`](Patterns/FixedRateOptimizer.lean) · [`Patterns.Weighted.FixedRate.cap_upper`](Patterns/FixedRateOptimizer.lean) |
| [Full-degree supremum](../two-run/fixed-rate.md#full), every score cutoff, via integer lengths | [`Patterns.Weighted.FixedRate.trial_limit`](Patterns/FixedRateApproximation.lean) · [`Patterns.Weighted.FixedRate.long_lub`](Patterns/FixedRateCap.lean) · [`Patterns.Weighted.FixedRate.long_omitted`](Patterns/FixedRateCap.lean) |
| [Sharp bound at cutoffs two and three](../two-run/fixed-rate.md#result), including short rows | [`Patterns.Weighted.FixedRate.cap_two`](Patterns/FixedRateLow.lean) · [`Patterns.Weighted.FixedRate.low_lub`](Patterns/FixedRateLow.lean) · [`Patterns.Weighted.FixedRate.low_omitted`](Patterns/FixedRateLow.lean) |
| [Sharp bound at cutoffs four and five](../two-run/fixed-rate.md#short) after normalizing the slope | [`Patterns.Weighted.FixedRate.half_all`](Patterns/FixedRateScore.lean) · [`Patterns.Weighted.FixedRate.half_lub`](Patterns/FixedRateSharp.lean) · [`Patterns.Weighted.FixedRate.half_omitted`](Patterns/FixedRateSharp.lean) |
| [Excluding short rows at widths six and up](../two-run/fixed-rate.md#wide), except the rational family | [`Patterns.Weighted.FixedRate.wide`](Patterns/FixedRateWide.lean) · [`Patterns.Weighted.FixedRate.compare_orientations`](Patterns/FixedRateSwitch.lean) · [`Patterns.Weighted.FixedRate.dichotomy`](Patterns/FixedRateSwitch.lean) |
| [Eight-bit switch](../two-run/fixed-rate.md#eight), best score on the rational curve and both strict comparisons | [`Patterns.Weighted.FixedRate.eight_best`](Patterns/FixedRateEight.lean) · [`Patterns.Weighted.FixedRate.beats_shapes`](Patterns/FixedRateSix.lean) · [`Patterns.Weighted.FixedRate.beaten`](Patterns/FixedRateSix.lean) · [`Patterns.Weighted.FixedRate.eight_mem`](Patterns/FixedRateCandidate.lean) |

[Back to the proof map](#proof-map) · [Verification by example](#tests)

<a name="unbounded-scores"></a>

#### Transfers to unrestricted scores and to short contacts

| Statement | Declarations |
| --- | --- |
| [The remaining obstruction at unrestricted scores](Recovery.md#tail) and the conditional transfer | [`Patterns.Weighted.Recovery.strict_tail_iff`](Patterns/RecoveryEscape.lean) · [`Patterns.Weighted.Recovery.valid_of_estimate`](Patterns/RecoveryTransfer.lean) |
| [All scores](Bulk.md#columns) under the high-score estimate and strict improvement at low density | [`Patterns.Weighted.LongPattern.uniform_minimum`](Patterns/LongPatternApplications.lean) · [`Patterns.Weighted.LongPattern.full_cap`](Patterns/LongPatternFull.lean) |
| [Return criterion](LocalAxis.md#transfer) for $1\le P\le55$ under long-family, contact and high-score hypotheses | [`Patterns.Weighted.LocalAxis.two_intervals`](Patterns/LocalTwo.lean) · [`Patterns.Weighted.LocalAxis.two_of_estimates`](Patterns/LocalScoreSide.lean) |
| [Location of short contacts](Contacts.md#location) and a switch test in the remaining small-parameter case | [`Patterns.Weighted.Joint.contact.location`](Patterns/ContactLocation.lean) · [`Patterns.Weighted.Joint.short_switch`](Patterns/ContactSwitch.lean) |

<a name="switches"></a>

### First failures, optimal lengths and changes of formula

| Statement | Declarations |
| --- | --- |
| [Shortest failures](Joint.md#first) at every finite first-order root and all ties among fixed column limits at $z\ge1$ | [`Patterns.Weighted.Joint.root_dichotomy`](Patterns/JointFirst.lean) · [`Patterns.Weighted.Joint.active_iff`](Patterns/JointActive.lean) · [`Patterns.Weighted.Joint.negative_stable`](Patterns/JointExamples.lean) |
| [Rational formulas near a root](Joint.md#switch) with a finite cover and transverse contacts | [`Patterns.Weighted.Joint.escapes.no_finite`](Patterns/JointRational.lean) · [`Patterns.Weighted.Joint.infinite_iff`](Patterns/JointSwitch.lean) |
| [Finite formulas and a fixed optimizer](CriticalOrder.md#switch) under attainment, with no slope condition | [`Patterns.Weighted.CriticalOrder.global_formulas`](Patterns/CriticalOrderFormula.lean) · [`Patterns.Weighted.CriticalOrder.Literal.formulas_iff`](Patterns/CriticalOrderFormula.lean) |
| [Exact finite exceptions](CriticalOrder.md#list) and all ties in a band at a valid root | [`Patterns.Weighted.CriticalOrder.early_table`](Patterns/CriticalOrderEarly.lean) · [`Patterns.Weighted.CriticalOrder.Switches.split`](Patterns/CriticalOrderEarly.lean) · [`Patterns.Weighted.CriticalOrder.Split.winners`](Patterns/CriticalOrderEnvelope.lean) |
| [Where infinite switching is possible](CriticalOrder.md#switch) in any band, and [all scores](CriticalOrder.md#full) under a finite cover | [`Patterns.Weighted.CriticalOrder.band_switching_iff`](Patterns/CriticalOrderLocation.lean) · [`Patterns.Weighted.CriticalOrder.global_switching_iff`](Patterns/CriticalOrderSwitching.lean) · [`Patterns.Weighted.CriticalOrder.two_sides`](Patterns/CriticalOrderLocal.lean) |
| [Length ratios and corners](CriticalOrder.md#rates) without assuming a nonzero second term | [`Patterns.Weighted.CriticalOrder.positive_order`](Patterns/CriticalOrderSign.lean) · [`Patterns.Weighted.CriticalOrder.Switches.band_ratio`](Patterns/CriticalOrderCounts.lean) · [`Patterns.Weighted.CriticalOrder.Switches.count`](Patterns/CriticalOrderCounts.lean) |
| [First failure vs. optimal length](Turning.md) on the active column tail for a positive second correction, including 486 certified pairs | [`Patterns.Weighted.Turning.certified_switches`](Patterns/TurningCertified.lean) · [`Patterns.Weighted.Turning.Ladder.ratio`](Patterns/TurningValue.lean) · [`Patterns.Weighted.Turning.Ladder.next_phase`](Patterns/TurningSharp.lean) |
| [Value and corners](Turning.md#global) under escape and a finite cover. All minimizing lengths with bounded winning columns | [`Patterns.Weighted.Turning.Ladder.global_least`](Patterns/TurningGlobal.lean) · [`Patterns.Weighted.Turning.Ladder.ties`](Patterns/TurningAll.lean) · [`Patterns.Weighted.Turning.Ladder.global_count`](Patterns/TurningCount.lean) |
| Score five of $10$ with $1000$, $1100$ or $1110$. All finite lengths at the root and all fixed odd scores eventually | [`Patterns.Weighted.Fifth.tail_iff`](Patterns/FifthEndpoint.lean) · [`Patterns.Weighted.Fifth.columns_iff`](Patterns/FifthOptimal.lean) |
| [Minimizing lengths at score five](Fifth.md) for all weights, all ties and all five examples | [`Patterns.Weighted.Fifth.Steps.rounding`](Patterns/FifthReal.lean) · [`Patterns.Weighted.Fifth.Steps.tie`](Patterns/FifthWinners.lean) · [`Patterns.Weighted.Fifth.Steps.length_1039011070`](Patterns/FifthLengths.lean) |
| Nondifferentiability at every switch, rate of escape and asymptotic spacing | [`Patterns.Weighted.Fifth.Steps.corner`](Patterns/FifthCorner.lean) · [`Patterns.Weighted.Fifth.Steps.integer_speed`](Patterns/FifthSpacing.lean) · [`Patterns.Weighted.Fifth.Steps.spacing`](Patterns/FifthSpacing.lean) |

<a name="columns"></a>

### Weighted columns, endpoints and asymptotic comparisons

| Statement | Declarations |
| --- | --- |
| Arbitrary activity, minimum length and cutoff. Each fixed column is eventually strict exactly under the stated test for the full family | [`Patterns.Weighted.Eventual.FirstOpen.columns`](Patterns/EventualSwitch.lean) · [`Patterns.Weighted.Eventual.rejected_words`](Patterns/EventualColumns.lean) |
| First variation at any literal column and isolation of the critical column | [`Patterns.Weighted.Eventual.gap_first`](Patterns/EventualRate.lean) · [`Patterns.Weighted.Eventual.only_zero`](Patterns/EventualIsolation.lean) |
| Critical roots, no quadratic coincidence and the strict eventual sign | [`Patterns.Weighted.Eventual.odd_root_no_quadratic`](Patterns/EventualQuadratic.lean) · [`Patterns.Weighted.Eventual.critical_words`](Patterns/EventualDecision.lean) |
| One switch per minimum length, exactly 19, 109 and 757 for lengths 3, 4 and 5 | [`Patterns.Weighted.Eventual.first_open`](Patterns/EventualSwitch.lean) · [`Patterns.Weighted.Eventual.first_open_three`](Patterns/EventualExamples.lean) |
| A strict failure at weight 17 and word length 35 despite eventual positivity in each fixed column | [`Patterns.Weighted.Eventual.reversal`](Patterns/EventualReversal.lean) |
| Sharp endpoint for score 3 of $10$ with $100$ or $110$, all nonnegative activities | [`Patterns.Weighted.Threshold.quartic_root`](Patterns/EndpointQuartic.lean) · [`Patterns.Weighted.Threshold.third_endpoint`](Patterns/EndpointQuartic.lean) · [`Patterns.Weighted.Threshold.envelope_failure`](Patterns/EndpointQuartic.lean) |
| Score 3 decreases strictly in the weight for $n\ge7$. Exact exceptional minima after any word-length cutoff through $9/2$ | [`Patterns.Weighted.Threshold.third_strict_anti`](Patterns/EndpointWeight.lean) · [`Patterns.Weighted.Threshold.third_tail`](Patterns/EndpointTail.lean) |
| Shifted insertion, with explicit order and moment hypotheses | [`Patterns.Weighted.Endpoint.Budget.insert`](Patterns/EndpointBudget.lean) · [`Patterns.Weighted.Endpoint.shifted_square`](Patterns/EndpointMarker.lean) · [`Patterns.Weighted.Endpoint.marker_upper`](Patterns/EndpointDegree.lean) · [`Patterns.Weighted.Endpoint.insertion_gap`](Patterns/EndpointInsertion.lean) |
| All extra lengths and orientations, column formula for every cutoff | [`Patterns.Weighted.Family.envelope_eq`](Patterns/EnvelopeColumns.lean) · [`Patterns.Weighted.Family.envelope_even_iff`](Patterns/EnvelopeSwitch.lean) · [`Patterns.Weighted.Family.envelope_even`](Patterns/EnvelopeSwitch.lean) |
| Infimum over finite words, $0\le z\le u\le1$, every word-length tail | [`Patterns.Weighted.Family.envelope_words_sInf`](Patterns/EnvelopeUnit.lean) · [`Patterns.Weighted.Family.envelope_words_fixed_sInf`](Patterns/EnvelopeUnit.lean) · [`Patterns.Weighted.Family.envelope_uniform_iff`](Patterns/EnvelopeUnit.lean) |
| Infimum of the column limits, arbitrary $u\ge0$ | [`Patterns.Weighted.Family.envelope_fixed_sInf`](Patterns/EnvelopeSharp.lean) · [`Patterns.Weighted.Family.envelope_capped_sInf`](Patterns/EnvelopeSharp.lean) · [`Patterns.Weighted.Family.envelope_fails`](Patterns/EnvelopeSharp.lean) |
| Odd-column threshold and finite counterexamples above it at any weight | [`Patterns.Weighted.Low.critical_weight`](Patterns/LowColumn.lean) · [`Patterns.Weighted.Low.column_test`](Patterns/LowColumn.lean) |
| Exact strict test for score 3 of $10$ paired with $100$ or $110$, all nonnegative weights and targets | [`Patterns.Weighted.Low.third_test`](Patterns/LowThird.lean) · [`Patterns.Weighted.Low.third_positive`](Patterns/LowThird.lean) · [`Patterns.Weighted.Low.third_eighth`](Patterns/LowThird.lean) |
| From ordered rows and a growth bound to the quantitative gap | [`Patterns.Weighted.Low.Growth.product`](Patterns/LowSlope.lean) · [`Patterns.Weighted.Low.Growth.neighbors`](Patterns/LowSlope.lean) · [`Patterns.Weighted.Low.Growth.tail`](Patterns/LowTail.lean) |
| Column 3 of $10$ paired with $100$ or $110$, every minimizing length from 283 on | [`Patterns.Weighted.Threshold.words_winning_interval`](Patterns/ThresholdSwitches.lean) · [`Patterns.Weighted.Threshold.large_integer`](Patterns/ThresholdSwitches.lean) · [`Patterns.Weighted.Threshold.quartic_limit`](Patterns/ThresholdInfimum.lean) · [`Patterns.Weighted.Threshold.quartic_minimum`](Patterns/ThresholdInfimum.lean) |

<a name="original"></a>

### Original cutoff and convolution

| Statement | Declarations |
| --- | --- |
| Ronova theorem from literal word counts | [`Patterns.wordCount_cutoff_bound`](Patterns/CutoffOptimal.lean) · [`Patterns.wordCount_cutoff_sInf`](Patterns/CutoffOptimal.lean) |
| Only the first retained odd column approaches the bound | [`Patterns.wordCount_cutoff_extremizing_sequence`](Patterns/CutoffExtremizers.lean) |
| Four orientations at every cutoff, extra length at least three and $0\le z\le1$ | [`Patterns.Weighted.Family.all_column_bound`](Patterns/StripFamily.lean) · [`Patterns.Weighted.Family.all_sInf`](Patterns/StripFamily.lean) |
| Johnson's question on full support. Two proofs, including index zero | [`Patterns.Conv.Johnson.convolve_curvature`](Patterns/ConvJohnson.lean) · [`Patterns.Conv.Johnson.curvature_via_monotonicity`](Patterns/ConvJohnson.lean) |
| Exact exponent ranges for convolution | [`Patterns.Conv.powerClosed_iff`](Patterns/ConvPowerSharp.lean) · [`Patterns.Conv.binomial_convolution_iff`](Patterns/ConvPowerRange.lean) |
| Independent Fibonacci words with a fixed number of summands | [`Patterns.Conv.fixed_tuple_sInf`](Patterns/ConvFibonacci.lean) |

~~~lean
import Patterns

#check Patterns.Weighted.Axis.endpoint
#check Patterns.Weighted.Axis.IntegerTest.certify
#check Patterns.Weighted.Second.gap_error
#check Patterns.Weighted.Second.strict_endpoint
#check Patterns.Weighted.Joint.root_dichotomy
#check Patterns.Weighted.Joint.contact.algebraic
#check Patterns.Weighted.Joint.contact.length_degree
#check Patterns.Weighted.Joint.infinite_iff
#check Patterns.Weighted.Turning.certified_switches
#check Patterns.Weighted.Turning.Ladder.global_description
#check Patterns.Weighted.Fifth.tail_iff
#check Patterns.Weighted.Axis.Contacts.two_intervals
#check Patterns.Weighted.Threshold.third_endpoint
#check Patterns.Weighted.Threshold.envelope_failure
#check Patterns.Weighted.Endpoint.insertion_gap
#check Patterns.Weighted.Threshold.third_tail
#check Patterns.Weighted.Family.envelope_eq
#check Patterns.Weighted.Family.envelope_words_sInf
#check Patterns.Weighted.Family.envelope_fixed_sInf
#check Patterns.Weighted.Low.critical_weight
#check Patterns.Weighted.Low.third_eighth
#check Patterns.Weighted.Low.Growth.tail
#check Patterns.Weighted.Threshold.words_winning_interval
#check Patterns.Weighted.Threshold.quartic_minimum
#check Patterns.wordCount_cutoff_bound
#check Patterns.wordCount_cutoff_sInf
#check Patterns.wordCount_cutoff_extremizing_sequence
#check Patterns.Weighted.Family.all_sInf
#check Patterns.Conv.Johnson.convolve_curvature
#check Patterns.Conv.Johnson.curvature_via_monotonicity
#check Patterns.Conv.powerClosed_iff
#check Patterns.Conv.binomial_convolution_iff
~~~

In the weighted statements, `useDegree = false` selects the original factor $k+1$ and `true` selects the degree-based scale. The [parameter table](../two-run/uniform.md) translates between the four orientations and their Lean representation.

## Two-interval criterion

The [word model](Axis.md#model) handles all positive starting parameters and cutoffs. The [conditional reduction](Axis.md#reduction) uses a left derivative at equality, including at a corner in the reference. It intersects the individual tests over infinitely many centers. The [return criterion](LocalAxis.md#transfer) uses only signs at valid contacts and high-score control near them. The [finite sampling criterion](LocalAxis.md#probe) takes a proven word-length table as input. [Two length bounds](FiniteAxis.md) give a criterion without a prior cutoff. The remaining quantifier requires a successful test for arbitrarily large horizons. [Bounded scores](ScoreBands.md) admit a [finite validity test on the whole axis](Ray.md) without additional hypotheses. The [density argument](Bulk.md) specifies the additional inputs used to remove the score bound.

The following earlier criterion concerns finite families.

[TwoIntervals.lean](Patterns/TwoIntervals.lean) proves that a finite family of continuous gaps stays nonnegative after recovery if every active gap has positive derivative whenever all gaps are nonnegative. The derivative test only applies inside the specified window. Given independent proofs for the first window and the final ray, [`Patterns.TwoIntervals.two_intervals`](Patterns/TwoIntervals.lean) gives the exact union of two intervals. [`Patterns.TwoIntervals.uniform_bound`](Patterns/TwoIntervals.lean) combines uniform and fixed-cutoff hypotheses with a finite component count at each pair.

These are conditional deductions. The [binary pattern analysis](../two-run/critical-function/07-overview.md) supplies the parameter reductions and estimates separately. The analytic and interval certificates have not been formalized.

## Formal scope of the extensions

| Result in Lean | What needs the accompanying proof |
| --- | --- |
| The [third-score obstruction](Patterns/EndpointQuartic.lean) is exact through all nonnegative activities. The [shifted insertion](Patterns/EndpointInsertion.lean) works under explicit hypotheses, with arbitrary activity cap. | The [sharp range across all patterns](../two-run/envelope-endpoint.md) uses the [grouping proof](../two-run/endpoint-insertion.md), [integer certificates](../two-run/verify_envelope_endpoint.py), and analytic estimates for the other columns. |
| [Infinitely many switches](../two-run/envelope-steps.md) in column 3, including the exact word-length comparison at 3,534,123,909,962,772. | [Separation across all other columns, lengths and orientations](../two-run/envelope-separation.md) uses analysis and an integer certificate. The [finite reduction](../two-run/envelope-effective.md) uses effective estimates and quantifier elimination. |
| One odd score controls all column limits. There is an exact finite-word test for the indicated third column. The abstract slope and Cassini hypotheses imply the large-score bound. | [The all-cutoff criterion](../two-run/envelope-low.md) also needs the factor estimates, [integer certificates](../two-run/verify_envelope_low.py) and comparison across the remaining patterns and scores. |
| For $J\ge j$ the score band recovers exactly when $j\le P$ and [six pairs are excluded](Recovery.md). These conditions are necessary at unrestricted scores too. | The [transfer to all scores](Recovery.md#tail) assumes the [high-score estimate](../two-run/global-tail.md). The [final minimizing formula](../two-run/critical-function/03-last.md) uses additional integer comparisons. |
| For $j\le P$ all [fixed permanent failures](Permanent.md) have $k\le14$ and $n\le30$. Both bounds are sharp. | The onset for a fixed score band may depend on its upper limit. [Uniformity for unbounded scores](Permanent.md#tail) uses a separate estimate. |
| In the six exceptional cases [the first permanent contact and the eventual winners in any fixed band](Champion.md) are explicit. | Identifying the global endpoint requires comparisons with all centers outside the list. Removing the score limit in the final minimum uses [an additional assumption](Champion.md#last). |
| For $P=1$ and $K\ge2$, [the same score and length](ThreeBit.md) eventually win for each fixed $J\ge j$. With $p=1$ they win without any score bound. | [`Patterns.Weighted.ThreeBit.from_longer`](Patterns/ThreeBitRestricted.lean) uses the [estimate for longer patterns](../two-run/global-tail.md) to pass to unrestricted $p\ge1$. |
| For $J\ge j$ the band infimum is continuous. Only the column $p=P,k=j$ in orientation IV can require unbounded lengths. | [`Patterns.Weighted.Cover.envelope`](Patterns/CoverAll.lean) uses [two assumptions](Cover.md#all) for all scores. The compact-interval bound alone gives [continuity](Patterns/CoverFull.lean). |
| [The two candidates](../two-run/envelope-exact.md) give the finite-word infimum for $z\le1$ and the infimum of the column limits for every $z\ge0$. | [Uniformity in the target, the two switches and first ties at large cutoffs](../two-run/envelope.md) use analysis and rational certificates. |
| [`Patterns.Density.wordProfile_iff`](Patterns/DensitySharp.lean) proves the length-16 boundary for the limiting profile. | [Which finite length minimizes the gap and why length 57 has the lowest critical weight](../two-run/density.md) |
| [`Patterns.Hermite.all_iff`](Patterns/HermiteSharp.lean) and [`Patterns.Hermite.equality_iff`](Patterns/HermiteSharp.lean) give the two sharp step-three inequalities. | [How the Hermite thresholds determine the first tie for finite words](../two-run/hermite.md) |
| [Normalized Hermite losses](HermiteRate.md) at all positive parameters and [literal counts at every excess](Excess.md) for $p=1$ | [`Patterns.Weighted.Excess.growing`](Patterns/ExcessUnbounded.lean) closes the growing-excess case. The tail estimate for $p\ge2$ is separate. |
| The [coefficient signs](../two-run/dimer-sign.md#combine), exact crossing criterion, sharp loss and explicit score threshold for all three-bit centers | Inequality (10) estimates the location of the root separately. Comparison with a positive reference still requires another argument. |
| [`Patterns.Nested.Chain.triple_value`](Patterns/NestedEval.lean) checks the finite values for the nested triples. | [The global comparison over all lengths and scores](../two-run/triple-sharp.md) |

The [results index](../RESULTS.md) distinguishes the finite inequalities, exact examples and limiting statements for the other families.

For the [eventual theorem](../two-run/envelope-eventual.md), the starting length in `FirstOpen.columns` may depend on the family, weight and score. [`Patterns.Weighted.Eventual.necessary`](Patterns/EventualColumns.lean) also rules out a common bound on any unbounded subsequence when the test fails. Sufficiency with a common starting length, the [general target](../two-run/eventual-targets.md) and [row minimizers](../two-run/eventual-minimum.md) use separate analysis.

<a name="tests"></a>

## Independent tests

| Topic | Files |
| --- | --- |
| Equality at the first score, all three odd switches, a whole interval of activities, an unbounded set of lengths and the word-length 35 reversal | [EventualTest](EventualTest.lean) |
| Quartic endpoint, two rational neighbors, activities 0 and 100, and an arbitrary length tail | [EndpointTest](EndpointTest.lean) |
| Joint extrema over lengths, orientations and activities | [EnvelopeTest](EnvelopeTest.lean) |
| Critical equality, strict failure above it and a large odd index | [LowTest](LowTest.lean) |
| Quartic threshold, adjacent switches and exact large minimizer | [ThresholdTest](ThresholdTest.lean) |
| Fibonacci cutoffs and finite rows | [CutoffTest](CutoffTest.lean) · [FibRowTest](FibRowTest.lean) |
| Two-run formulas and all-length bounds | [TwoRunTest](TwoRunTest.lean) · [WeightedTest](WeightedTest.lean) · [StripTest](StripTest.lean) |
| Three- and four-letter extras | [WeightedThreeAllTest](WeightedThreeAllTest.lean) · [FourTest](FourTest.lean) |
| Changing the column or word length | [SwitchTest](SwitchTest.lean) · [IVSwitchTest](IVSwitchTest.lean) · [FiniteRowTest](FiniteRowTest.lean) · [LongRowTest](LongRowTest.lean) · [RunLongTest](RunLongTest.lean) |
| First column and ranges of parameters | [FirstTest](FirstTest.lean) · [WindowTest](WindowTest.lean) · [OpenTest](OpenTest.lean) |
| Zero, balanced and arbitrary positive weights | [AvoidTest](AvoidTest.lean) · [ResTest](ResTest.lean) · [WideTest](WideTest.lean) |
| Length profiles and Hermite inequalities | [DensityTest](DensityTest.lean) · [HermiteTest](HermiteTest.lean) |
| Sharp Hermite loss, two runner-up values and both sequence criteria | [HermiteRateTest](HermiteRateTest.lean) |
| Uniform score cutoffs, a sharp sequence and reduction to growing excess | [ExcessTest](ExcessTest.lean) |
| A zero slack, both boundary corrections and the finite rate | [DimerSignTest](DimerSignTest.lean) |
| Negative coefficients at degrees one and three, and the smallest boundary case | [SmallSignTest](SmallSignTest.lean) |
| The 64-bit quartic and the sharp two-root threshold | [ManyRootsTest](ManyRootsTest.lean) |
| Full-degree limit, small cutoffs, eight-bit switch and all equality cases | [FixedRateTest](FixedRateTest.lean) |
| Nested patterns, shifts in length and score | [NestedTest](NestedTest.lean) · [DimerTest](DimerTest.lean) |
| [Full-support backward ratios](../two-run/johnson.md) via the local inequality and a finite proof of conditional monotonicity, including the sharp Poisson example | [JohnsonTest](JohnsonTest.lean) |
| Literal support, a derivative at a corner, a singleton, a ray and integer certificates through $P=500$ | [AxisTest](AxisTest.lean) |
| Fixed success weights, coincident edges and minimization over unrestricted lengths | [AxisBandTest](AxisBandTest.lean) |
| Density compared to the reference, unbounded failure scores and different reference and witness lengths | [AxisPressureTest](AxisPressureTest.lean) |
| Finite rows, derivatives, the first cutoff and conditional variance | [AxisFlowTest](AxisFlowTest.lean) |
| Four orientations, valid and invalid sign certificates, and strict endpoint bounds | [SecondTest](SecondTest.lean) |
| Fixed columns, first failures, algebraic boundaries and the hypotheses for rational switching | [JointTest](JointTest.lean) |
| Algebraic degrees, tie counts, transcendental weights and the contact hypotheses | [ContactTest](ContactTest.lean) |
| Isolated returns, rational probes, split reduction and escaping failures | [LocalAxisTest](LocalAxisTest.lean) |
| A shared comparison bound, a singleton and ordered returns | [FiniteAxisTest](FiniteAxisTest.lean) |
| First two scores, the infimum and coincident optimizers | [LowScoresTest](LowScoresTest.lean) |
| All columns through score three, both endpoints and exact first lengths | [ThirdTest](ThirdTest.lean) |
| The minimizing length, switches, equality cases and exact pairs | [ThirdOptimalTest](ThirdOptimalTest.lean) |
| Constant tails, selection at any weight, all minimizers and the value at algebraic weights | [IntegerSearchTest](IntegerSearchTest.lean) |
| Finite exceptions, all orders, corner counts, tangent contacts and the hypotheses for all scores | [CriticalOrderTest](CriticalOrderTest.lean) |
| Strict thresholds, integer parameter tests, the relative margin and conditional search | [BarrierTest](BarrierTest.lean) |
| Ranking and depth estimates for all radii, with the enlarged score ranges | [PeakTest](PeakTest.lean) |
| Shortest failing length, its exact root and persistent failures | [ShortWordsTest](ShortWordsTest.lean) |
| Explicit pattern cutoffs, the endpoint margin and zero neighbors | [LongPatternTest](LongPatternTest.lean) |
| Both branches of the all-weight cutoff, the reference margin, the minimum and ties | [UniformTest](UniformTest.lean) |
| The vanishing first coefficient, the whole cap, eventual minimizers and two global criteria | [RayTest](RayTest.lean) |
| Exact slope, parallel asymptote, six bounded cases and the first-order obstruction | [SlopeTest](SlopeTest.lean) |
| Binomial estimate at equality, full degree, the finite set of all failures and the opposite case | [RatioTest](RatioTest.lean) |
| The residual length, three integer coefficients, six positive comparisons and a negative one | [SpaceTest](SpaceTest.lean) |
| Six exceptions, neighboring parameters, a large score band and conditional transfer | [RecoveryTest](RecoveryTest.lean) |
| A score-fourteen witness, changes of orientation and simultaneous failure sets | [PermanentTest](PermanentTest.lean) |
| Two rational ties, truncation of the list and the final minimizing length | [ChampionTest](ChampionTest.lean) |
| Odd scores 3, 5, 7 and 101, both slope ties and the conditional transfer | [ThreeBitTest](ThreeBitTest.lean) |
| Continuity, the sole possible long column, a closed ray and two transfers | [CoverTest](CoverTest.lean) |
| Even starting score, unbounded cap and two signs at a critical root | [ScoreBandsTest](ScoreBandsTest.lean) |
| The density cutoff, an interior minimum and finite-column reduction | [BulkTest](BulkTest.lean) |
| Integer switches, rounding errors, global hypotheses and the score-689 example | [TurningTest](TurningTest.lean) |
| Compare public theorems reported by Lean with the audit list | [InventoryTest](InventoryTest.lean) |
| The fifth score, exact switches, optimal lengths, spacing and the conditional cross-pattern result | [FifthTest](FifthTest.lean) |
| Two simultaneous gaps and an infinite family with no common safe right neighborhood | [TwoIntervalsTest](TwoIntervalsTest.lean) |
| Convolution and sums of scores | [ConvolutionTest](ConvolutionTest.lean) · [LocalConvolutionTest](LocalConvolutionTest.lean) · [DownwardTest](DownwardTest.lean) · [ParityTest](ParityTest.lean) |
| Compositions and reference sequences | [LengthTest](LengthTest.lean) · [TiltTest](TiltTest.lean) · [BesselTest](BesselTest.lean) |

## Reproduce the checks

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and Mathlib to 4.28.0. Run the following in Bash from this directory with elan installed. The Python command checks the 256 second-order signs before the build. The cache command fetches compiled dependencies for the Mathlib imports used here.

~~~sh
set -e
python3 check_second.py
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Patterns/*.lean | sort -u)
lake build
for test in *Test.lean
do
  lake env lean "$test"
done
python3 check_axioms.py
~~~

On machines with limited memory, build the score-three coefficient proofs in pairs before the main build. CI follows this order to avoid running all eight kernel checks at once.

~~~sh
for dir in I II III IV
do
  lake build "Patterns.ScoreThreeNear${dir}" "Patterns.ScoreThreeFar${dir}"
done
lake build
~~~

### What the audit checks

[InventoryTest.lean](InventoryTest.lean) reads the compiled `Patterns` environment and uses source positions to identify public declarations written with `theorem`, `lemma` or `alias`. It compares those names with [Audit.lean](Audit.lean). This separates authored results from generated projections and equation lemmas. Run `lake env lean InventoryTest.lean` after the build to check coverage.

[Audit.lean](Audit.lean) requests the axioms of each named declaration. The independent [profile list](AxiomProfiles.txt) specifies the expected dependency set for each name in the same order. [The checker](check_axioms.py) compares each report with its full profile. Lean sometimes wraps a long list after each comma. The checker joins only those exact line breaks within a recognized list. A missing or extra declaration, different order, unexpected warning or changed dependency fails the check.

Run `python3 -m unittest test_check_axioms` to check both Lean layouts and rejection of altered output.

* `python3 check_axioms.py --list-only` checks the two name lists without compiling Lean.
* `python3 check_axioms.py` runs the full audit after the build.
* `python3 check_axioms.py --batch` shares the dependency traversal across declarations. CI checks this faster collector against the complete profile list before running Lean’s original commands for every declaration.
* `python3 check_axioms.py --jobs 3` runs the same requests in three Lean processes, as in CI. It checks the full source order before splitting and compares every report in each group. Use the single process on machines with less memory.
* `python3 check_axioms.py path/to/axioms.txt` verifies saved output from `lake env lean Audit.lean`.

[BatchAudit.lean](BatchAudit.lean) starts with Lean's own axiom collector on the requested names. For each axiom it traces the reverse dependencies in the checked kernel environment. Every reported dependency therefore has a path from the declaration. To check for omissions it runs the original collector again on each group of names with identical results, using a fresh visited set. The union for that group must equal the reported set. The Lean script does not read the expected profiles. Use the original commands above to check it independently.

When adding a theorem, include its `#print axioms` request and inspect the exact dependencies before adding a profile. Put examples in a file ending in `Test.lean` and link it in the [test guide](#independent-tests).

The [workflow](../../../.github/workflows/verify.yml) runs the [integer, interval and documentation checks](../README.md#复算) alongside the Lean build, examples and audit. Both jobs must pass.

For pull requests from this repository, the workflow caches Lake build products for shared dependencies. The key includes the toolchain, the Lake configuration, the manifest and the tracked prerequisite sources. The `AxisBand`, `AxisPressure` and `AxisFlow` modules are built after the cache is saved. Every run still checks the full library, all examples and both axiom reports. A manual run or a push to `main` skips this project cache.

On an internal pull request, if the score distribution build fails, [a diagnostic pass](diagnose_flow.py) combines the unbuilt `AxisFlow` modules in dependency order and maps messages back to their original lines. This pass writes no compiled modules. Earlier errors or additional imports may affect its messages. Only the regular build, examples and audits establish verification.
