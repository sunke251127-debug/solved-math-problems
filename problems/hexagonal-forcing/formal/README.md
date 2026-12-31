# Lean proof of the threshold for hexagonal systems

[中文说明](../notes/06-形式化验证说明.md) · [Results](../RESULTS.md) · [Core declarations](Audit.lean) · [Supplementary proof registry](twelve/verify.py)

The main result is [`Hex.Honey.answer`](Direct.lean). Its quantifiers range over the requested forcing number and the total number of cells. The graph is the union of the six edges of every cell. Exterior connectivity is defined by paths of missing cells that escape every finite set.

~~~lean
theorem answer (k h : ℕ) :
    (∃ A : Finset Pt, A.card=h ∧ Hexagonal A ∧ HasPerfect A ∧ forcing A=k) ↔
    (k=1 ∧ 1 ≤ h) ∨ (k=2 ∧ 13 ≤ h) ∨ (3 ≤ k ∧ 35*k ≤ 4*h+17)
~~~

The left side uses [`Maximum` and `Witness`](Sized.lean) on the original vertices. Incident cells can share coordinates, so the graph is constructed using sets. [`forcing`](Direct.lean) is implemented with `Nat.find` and characterized by `forcing_minimum`. [`H`](Exact.lean) is also a minimum defined by existence. In particular, neither integer is defined by the proposed formula.

| Read in order | What it proves |
|---|---|
| [Honey](Honey.lean), [Grid](Grid.lean), [Outside](Outside.lean), [Boundary](Boundary.lean) | Coordinate model and equivalence of the hole, Euler and simple-boundary tests |
| [World](World.lean), [OrderMap](OrderMap.lean), [Extrema](Extrema.lean) | Matched pairs, strongly connected components and the cost of forcing an order state |
| [TreeExact](TreeExact.lean), [ExpandRegion](ExpandRegion.lean), [Hourglass](Hourglass.lean), [DiskLower](DiskLower.lean) | Decomposition, cell bounds and the general lower bound |
| [AllSizes](AllSizes.lean), [Exact](Exact.lean), [Direct](Direct.lean) | Constructions at every admissible size, the minimum and the first counterexample |
| [Asymptotic](Asymptotic.lean), [Inverse](Inverse.lean) | Limit and attainable forcing numbers at a fixed size |
| [WeightedLocal](WeightedLocal.lean), [WeightedRare](WeightedRare.lean) | One-region criterion with signed weights and bounds on exceptional regions |
| [OuterLayer](OuterLayer.lean), [OuterWheel](OuterWheel.lean), [OuterEstimate](OuterEstimate.lean) | Outer-cell lower bound and necessary conditions for equality |
| [Excess](Excess.lean), [Coupling](Coupling.lean), [Offset](Offset.lean) | Sharper source/sink bound and optimal reflected extensions for $0\le d\le k-2$ |
| [SixCells](SixCells.lean), [EdgeWeight](EdgeWeight.lean), [Catalogue](Catalogue.lean) | Six-cell bound, signed weights, 22 necessary arithmetic alternatives |
| [WheelStep](WheelStep.lean), [OuterExact](OuterExact.lean) | The repeating construction, the two exceptional certificates and the exact interval of interior counts at minimum outer size |
| [CoreCycles](CoreCycles.lean), [ClusterWidth](ClusterWidth.lean) | A basis of the internal cycle space and the treewidth bound in terms of the largest cluster of interior cells |
| [MinorBags](MinorBags.lean), [BareWidth](BareWidth.lean) | General lower certificates and the complete width-two and width-three criteria |
| [ExactWidth](ExactWidth.lean), [TightWidth](TightWidth.lean) | The optimal treewidth, the one-extra-cell threshold and the joint classification of size, interior count and width |
| [Sextet](Sextet.lean), [OuterCeiling](OuterCeiling.lean) | The three-source split at zero defect with six terminals and the upper bound on interior cells at minimum outer size |
| [Growth](Growth.lean), [RimModel](RimModel.lean), [SmallCover](SmallCover.lean) | Completeness of core growth and the three cyclic placement phases |
| [Coding](Coding.lean), [FrontRecur](FrontRecur.lean), [SpectrumCheck](SpectrumCheck.lean) | Bijection, forcing costs, histogram recurrence and certificate checker |
| [SmallResult](SmallResult.lean), [JointTables](JointTables.lean), [Collision](Collision.lean) | All optimal shapes through $k=4$, simultaneous minimizers and the unique first pair with the same histogram |
| [ShapeBank](ShapeBank.lean), [HigherMoment](HigherMoment.lean), [BankResults](BankResults.lean) | Pairwise noncongruence of 232 and 167 optima and the full distribution on each representative |
| [ShelfSummary](ShelfSummary.lean), [FourSamples](FourSamples.lean) | Class counts by mass on each list and two failures of distribution reconstruction in order six |
| [PinForest](PinForest.lean), [SingleSeat](SingleSeat.lean) | Short forcing witnesses and a three-phase coverage criterion for a single region |
| [Complete5](Complete5.lean), [Complete7](Complete7.lean) | Coverage, uniqueness, exact secondary minimum and all joint minimizers for $k=5,7$ |
| [PrivatePins](PrivatePins.lean), [LeafCoverage](LeafCoverage.lean), [TenCoverage](TenCoverage.lean) | Conditional forcing on a truncated region, lists of oriented branches, and the ten-port case |
| [SharedFrame](SharedFrame.lean), [Wings](Wings.lean), [ForkTree](ForkTree.lean) | Four-cell terminals, separation and reconstruction in a common coordinate system |
| [SharpFibre](SharpFibre.lean), [FirstFailure](FirstFailure.lean) | Sharp bounds on families with the same spectrum and the first parameter at which two leading frequencies fail |
| [ClassCount](ClassCount.lean), [ShapeNumber](ShapeNumber.lean) | Exact definition of $N$, its first proved values and general upper and lower bounds |
| [TouchVertices](TouchVertices.lean), [CellQuestions](CellQuestions.lean), [RootNumber](RootNumber.lean) | Distinct buried vertices, perimeter estimate and rooted count |
| [Mounted](Mounted.lean), [WordBook](WordBook.lean), [DecodeWords](DecodeWords.lean), [WordPower](WordPower.lean) | End conditions and forcing bounds for 120 tiles, congruences of arbitrary words and the billion-class example |
| [SeamCost](SeamCost.lean), [PatchRows](PatchRows.lean), [ReadBins](ReadBins.lean) | Conditional prices on glued matchings and exact coefficients on the original graph |
| [Period](Period.lean), [LawCounts](LawCounts.lean), [ChainSpan](ChainSpan.lean), [AllLengths](AllLengths.lean) | Arbitrary-length recurrence, upper bound for $J$, full support and arbitrary terminal extensions |
| [ReverseMaps](ReverseMaps.lean), [FamilyIff](FamilyIff.lean), [FamilyCount](FamilyCount.lean), [Equispectral](Equispectral.lean) | Exact congruence classification of a subfamily sharing the full spectrum, including 1,693,052,928 classes at $k=46$ |
| [ClipFlat](ClipFlat.lean), [MenuResult](MenuResult.lean), [MinimumCells](MinimumCells.lean) | From a region of an arbitrary optimum to the classified local cell shapes and all admissible shared positions |
| [IntegerBasis](IntegerBasis.lean), [IntegerCone](IntegerCone.lean), [TreeMinimum](TreeMinimum.lean) | Nonnegative integral expansion, deletion of a leaf and its hub, necessary and sufficient equality test |
| [JointRegular](JointRegular.lean), [MinimumPath](MinimumPath.lean) | Exact $J(4n+3)$ for $n>0$ and a path classification in the original lattice for every perfect matching |
| [Reversible](Reversible.lean), [CountMoves](CountMoves.lean), [RateRule](RateRule.lean) | Single-coordinate reversals, shared cost and the full marked tables on all eligible pairs |
| [PathPayout](PathPayout.lean), [AllJoint](AllJoint.lean) | The entire distribution is the same on every joint minimizer with $k=4n+3$, $n>0$ |
| [WordRead](WordRead.lean), [WordBuild](WordBuild.lean), [Labels](Labels.lean) | Read an intrinsic sequence on every joint optimum, realize every sequence and retain its distribution at larger sizes |
| [PulseBoth](PulseBoth.lean), [PairRead](PairRead.lean), [TwoVariations](TwoVariations.lean) | Reconstruct the sequence up to reversal from two integer moments |
| [MeanHistogram](MeanHistogram.lean), [GapGraph](GapGraph.lean), [MomentLaw](twelve/MomentLaw.lean) | Count spectra and means, classify first-moment multiplicities and attain the smallest second-moment gap |
| [BoundState](BoundState.lean), [ForkCap](ForkCap.lean), [LeafRules](LeafRules.lean) | Certify each wing once and bound the global number of maximum independent sets through both interfaces |
| [Multiplicity](Multiplicity.lean), [WingGroups9](twelve/WingGroups9.lean), [WingGroups10](twelve/WingGroups10.lean), [JointWings](twelve/JointWings.lean) | All joint optima through order 10, with exact class counts for both spectral bands at nine and ten |
| [LegSpace](LegSpace.lean), [Charged](Charged.lean), [LongFork](LongFork.lean), [SpanDivision](SpanDivision.lean), [DeepKeys](twelve/DeepKeys.lean), [LongResult](twelve/LongResult.lean) | Complete joint catalogues at eleven and twelve, exact spectral multiplicities, recovery of the extra unit from the bottom coefficient |
| [MiddleNode](MiddleNode.lean), [FourFloors](FourFloors.lean), [WideCover](WideCover.lean), [Phase](Phase.lean), [WideResult](twelve/WideResult.lean) | Full area classification at eleven and uniqueness of the marked central configuration |
| [CrossCenter](CrossCenter.lean), [CenterHue](CenterHue.lean), [SharedResult](twelve/SharedResult.lean) | The sixteen groups by central contacts, exact counts by hue and the two intersections with the joint catalogue |
| [Semantic](Semantic.lean), [ContactEquiv](ContactEquiv.lean), [RouteEquiv](RouteEquiv.lean), [StaticNumbers](StaticNumbers.lean) | Matching independence of the order, clipped regions, incidence, projections and signed weights |
| [TrineLimit](twelve/TrineLimit.lean), [TrineSigns](twelve/TrineSigns.lean), [TrineBalance](twelve/TrineBalance.lean) | Bound the multiplicity of three-way terminals, locate negative incidences, determine the regional degrees at the first two orders |
| [TrineSeed](twelve/TrineSeed.lean), [TrineRetract](twelve/TrineRetract.lean), [TrineResult](twelve/TrineResult.lean) | Iterate twelve concrete placements and prove all nine possibilities, exact thresholds and the least period for the set of parameters |
| [NonaBond](twelve/NonaBond.lean), [NonaMap](twelve/NonaMap.lean), [NonaResult](twelve/NonaResult.lean) | Allow overlaps of the two sockets in the same terminal. Classify all 5,561 order-nine area minimizers with a three-way terminal up to congruence |
| [DuoLocate](twelve/DuoLocate.lean), [DuoChiral](twelve/DuoChiral.lean), [SignedCount](twelve/SignedCount.lean) | Identify a negative incidence by its hub and its contact. Exclude nonidentity symmetries for all positive orders. Count 1,950 classes at ten, or 3,900 with reflections excluded. |
| [NinthFlat](twelve/NinthFlat.lean), [NinthBendCover](twelve/NinthBendCover.lean), [NineCoverage](twelve/NineCoverage.lean) | Reduce every order-nine area minimizer to one of seven paths or the three-way junction. Check placements with two marked terminals |
| [QuarticReport](twelve/QuarticReport.lean), [NineKeys](twelve/NineKeys.lean), [NineResults](twelve/NineResults.lean) | Classify all 82,017 classes and their symmetry groups. Prove completeness of the 31-bit and 32-bit invariants at order nine |
| [ThirdOrder](twelve/ThirdOrder.lean), [ThirdCore](twelve/ThirdCore.lean), [SixthExclude](twelve/SixthExclude.lean) | Determine the two possible residues for threefold rotation and exclude sixfold rotation for all orders at least three |
| [RenewArm](twelve/RenewArm.lean), [ThreeSocket](twelve/ThreeSocket.lean), [SpinSpectrum](twelve/SpinSpectrum.lean) | Realize both residues by extending three arms with conditional lower bounds for forcing |
| [TreeFixed](twelve/TreeFixed.lean), [MirrorRays](twelve/MirrorRays.lean), [MirrorStop](twelve/MirrorStop.lean) | Prove uniqueness of a reflected region in the threefold case and exclude all six-terminal centers above order six |
| [PortQueue](twelve/PortQueue.lean), [DihedralSpectrum](twelve/DihedralSpectrum.lean), [RotatingOnly](twelve/RotatingOnly.lean) | Attach a list of arms with conditional bounds. Classify the orders admitting either or both threefold symmetry types |
| [OneMirror](twelve/OneMirror.lean), [PairStop](twelve/PairStop.lean), [PairSpectrum](twelve/PairSpectrum.lean) | Show a reflection fixes at most one region, rule out 142 local continuations and construct every permitted two-axis order |
| [TwinSpectrum](twelve/TwinSpectrum.lean), [TypeSpectrum](twelve/TypeSpectrum.lean), [TypePeriod](twelve/TypePeriod.lean) | Determine the exact set of planar symmetry types. Prove that its least period is 48 from order four |
| [SignedSpectrum](twelve/SignedSpectrum.lean), [SignedCounts](twelve/SignedCounts.lean), [HalfMiddle](twelve/HalfMiddle.lean) | Separate the actions of a reflection on the bipartition and locate half-turn centres by Euler parity |
| [GridType](twelve/GridType.lean), [GridEquivalence](twelve/GridEquivalence.lean), [TenModels](twelve/TenModels.lean), [GridSeason](twelve/GridSeason.lean) | Classify stabilizers up to lattice conjugacy, give all ten models and prove the earliest periodic order is five |
| [TreeTwelve](twelve/TreeTwelve.lean), [FiveClasses](twelve/FiveClasses.lean), [SymPorts](twelve/SymPorts.lean) | Identify the exceptional area, prove the five-way partition at order twelve and rule out nontrivial symmetry in three classes |
| [StarFinish](twelve/StarFinish.lean), [Star12](twelve/Star12.lean) | Attach four leaves, recover all shared terminals, prove 55 classes and 110 oriented classes |
| [WindowRoot](twelve/WindowRoot.lean), [NoNest](twelve/NoNest.lean), [MedianUnique](twelve/MedianUnique.lean), [CutRim](twelve/CutRim.lean) | Recognize subconfigurations by the restriction of legal states, balanced clips and single-cell cuts |
| [AnchorEight](twelve/AnchorEight.lean), [Ledger12](twelve/Ledger12.lean), [TwelveReport](twelve/TwelveReport.lean) | Count all 114,144 classes with an eight-port middle and all 820 symmetric classes across the five trees |
| [ForkCovers](twelve/ForkCovers.lean), [ForkReport](twelve/ForkReport.lean) | Identify a six-port root with three neighbours and count 32,110 forks |
| [PathCriterion](twelve/PathCriterion.lean), [PathBadge12](twelve/PathBadge12.lean), [PathData12](twelve/PathData12.lean) | Align the common centre, check disjointness across right-arm lists and count 380,491 and 265,436 paths |
| [TagMatrix](twelve/TagMatrix.lean), [FullTwelve](twelve/FullTwelve.lean) | Prove the bit test for contact, finish all 792,236 classes, give the exact symmetry counts and the 1,584,141 orientation-preserving classes |
| [LeafReserve](twelve/LeafReserve.lean), [SixteenPartition](twelve/SixteenPartition.lean) | Relate leaves to the root degree for every positive n at order 4n+4, prove eleven possible signatures at order 16 and restrict symmetry to two of them |
| [BranchComplete16](twelve/BranchComplete16.lean), [SevenCheck](twelve/SevenCheck.lean), [FifteenPairs](twelve/FifteenPairs.lean) | Recover the directed tree for any perfect matching and classify all fifteen combinations of trees and lattice stabilizers, each with a distinct 136-cell example |
| [TreeRecovery](twelve/TreeRecovery.lean), [ProfileTen](twelve/ProfileTen.lean), [ThirtyNinePairs](twelve/ThirtyNinePairs.lean) | At order ten distinguish all 32 weighted trees, the 29 size and degree profiles, the three ambiguous pairs and all 39 combinations with lattice stabilizers |
| [JointLattice](twelve/JointLattice.lean), [JointCounts](twelve/JointCounts.lean), [JointGallery](twelve/JointGallery.lean) | Classify all junction and stabilizer pairs, establish the exact period and prove that the 23 earliest representatives use 1,712 cells in total |
| [SpotLaw](twelve/SpotLaw.lean), [RoomLaw](twelve/RoomLaw.lean), [SpotAcross](twelve/SpotAcross.lean) | Recognize terminal footprints from one ring, give their exact order spectrum and recover possible footprints from contacts |
| [CrestRoutes](twelve/CrestRoutes.lean), [CrestCount](twelve/CrestCount.lean), [RoomPartition](twelve/RoomPartition.lean) | Classify terminal arities and count the three order-nine terminal subclasses |
| [CutDetect](twelve/CutDetect.lean), [CutIndex](twelve/CutIndex.lean) | Recover the order-ten weighted tree from six fixed side counts or one quadratic sum |
| [ShoreCensus](twelve/ShoreCensus.lean), [TideIndex](twelve/TideIndex.lean), [TidePeriod](twelve/TidePeriod.lean) | Recover directed side counts from cells and invert the signed tree parameters |
| [PathReport](twelve/PathReport.lean), [DeckReport](twelve/DeckReport.lean), [DeckOpt](twelve/DeckOpt.lean) | Optimal adaptive plans and the full fixed-test, erasure and error-correction criteria for the 32 trees |
| [HarborSwap](twelve/HarborSwap.lean), [HarborPairs](twelve/HarborPairs.lean) | Construct two pairs of optimal shapes with identical directed counts and different trees at every order $14+4n$, $n\ge0$ |
| [SkeletonGraph](twelve/SkeletonGraph.lean), [SkeletonLedger](twelve/SkeletonLedger.lean), [SkeletonMotion](twelve/SkeletonMotion.lean) | Recover all incidence weights from the region sizes and ordinary adjacency. The result is independent of the matching |
| [EstuaryBridge](twelve/EstuaryBridge.lean), [EstuaryNarrow](twelve/EstuaryNarrow.lean), [CanopyCover](twelve/CanopyCover.lean), [CanopyTruth](twelve/CanopyTruth.lean) | Cover the possible trees, certify actual realizations and distinguish the rows at all sixteen recoverable orders |
| [SurfFamily](twelve/SurfFamily.lean), [SurfRays](twelve/SurfRays.lean), [CanopySpectrum](twelve/CanopySpectrum.lean) | Three further families of indistinguishable drawings, the first failure at 14 and permanent failure starting at 24 |
| [CanopyFixed](twelve/CanopyFixed.lean), [SkeletonAtlas](twelve/SkeletonAtlas.lean) | Count 134 weighted trees over the largest recoverable domain. Prove the minimum of eight fixed tests, all eleven minimizers and the four required indices |
| [OrchardDual](twelve/OrchardDual.lean), [OrchardCatalog](twelve/OrchardCatalog.lean), [OrchardFinal](twelve/OrchardFinal.lean) | Exact fixed budgets on every subset of orders, with and without labels. The sharp bounds for the number of orders in an obstruction are two and six |
| [ShoreCount](twelve/ShoreCount.lean), [ZeroFinal](twelve/ZeroFinal.lean), [SummitTen](twelve/SummitTen.lean), [SummitAll](twelve/SummitAll.lean) | At order ten count all 177,638 zero-defect classes, all 1,512 classes with nontrivial symmetry and the union of eight trees with 252,025 classes |
| [TrioReport](twelve/TrioReport.lean), [ReedReport](twelve/ReedReport.lean), [LarkReport](twelve/LarkReport.lean), [WrenReport](twelve/WrenReport.lean), [CrestReport](twelve/CrestReport.lean) | Thirteen further geometric catalogues, 997,659 classes in 21 trees at order ten and the lower bound of 997,670 |
| [CrestDecision](twelve/CrestDecision.lean), [CrestSharp](twelve/CrestSharp.lean) | Four shortest fixed tests and the sharp three-query adaptive bound for membership in the 21 trees |
| [DeltaCases](twelve/DeltaCases.lean), [DeltaSpectrum](twelve/DeltaSpectrum.lean), [DeltaBook](twelve/DeltaBook.lean) | Multiplicities left after complement cancellation, all attainable totals and periods, and exactly three double-trivalent signatures at order eighteen |
| [DeltaEqual](twelve/DeltaEqual.lean), [SplitThreshold](twelve/SplitThreshold.lean), [SplitCollision](twelve/SplitCollision.lean) | First failure to reconstruct the groups of three from all directed sizes at order 38. Two actual optimal shapes with different maximum-set counts |
| [OutpostLimit](twelve/OutpostLimit.lean), [FiveIndex](twelve/FiveIndex.lean) | At most two repairs from all the directed sizes. Necessary orders, the special case 42 and the exact parameter count |
| [CinderCensus](twelve/CinderCensus.lean), [HearthKeys](twelve/HearthKeys.lean), [SoleCensus](twelve/SoleCensus.lean), [AnnualFundamental](twelve/AnnualFundamental.lean) | Arithmetic of the possible groups and sharp quasiperiods of the coefficient model. The unbounded realizations in notes 93, 96, 98 and 99 also use geometric arguments outside Lean |
| [CliffReport](twelve/CliffReport.lean), [ReefReport](twelve/ReefReport.lean), [GableEnd](twelve/GableEnd.lean), [AtlasWorld](twelve/AtlasWorld.lean) | The remaining eleven order-ten families. All orders through twelve have 3,127,437 classes in total |
| [TrellisReport](twelve/TrellisReport.lean), [TrellisFull](twelve/TrellisFull.lean), [TrellisErrors](twelve/TrellisErrors.lean) | The five outputs, their exact multiplicities and all shortest error-correcting measurements of the positive differences |
| [MeadowEnd](twelve/MeadowEnd.lean), [RepeatEnd](twelve/RepeatEnd.lean), [PollenEnd](twelve/PollenEnd.lean) | Fixed and adaptive measurements of the directed counts. All inclusion-minimal sets for the profiles, sharp costs with repetitions and weighted mean frontiers |
| [RayForm](RayForm.lean), [FirstApprox](FirstApprox.lean), [MixCarry](MixCarry.lean), [BottomRecover](BottomRecover.lean) | Exact real expansion and recovery of a word up to reversal from just one coefficient |
| [BottomGraph](BottomGraph.lean), [BottomSample](BottomSample.lean), [BottomAtlas](BottomAtlas.lean), [BottomLaw](twelve/BottomLaw.lean) | Decoder on natural numbers, attained values, count and extremal readings for joint minimizers |
| [TouchWords](TouchWords.lean), [DistanceWords](DistanceWords.lean), [StepAll](StepAll.lean), [StepLaw](twelve/StepLaw.lean) | Exact distance between the closest distinct counts, every attaining pair and sharp tolerance for reconstruction |
| [SplitSmall](SplitSmall.lean), [CostMoments](CostMoments.lean), [Pair17](Pair17.lean) | Equal masses, equal first moments and different second moments in an explicit pair of 145-cell optima |
| [OneRoot](OneRoot.lean), [RootProfile](RootProfile.lean), [RootTables](RootTables.lean) | Unique exceptional region, three ordinary region counts and full local clip tables |
| [PortMass](PortMass.lean), [MarkReduce](MarkReduce.lean), [RootCone](RootCone.lean) | Strict weighted comparisons, leaf elimination and integer interpolation for one unit of slack |
| [JointExtra](JointExtra.lean), [ExtraPath](ExtraPath.lean) | Exact second extremum for $k=4n+4$ and the two possible exceptional clips for $n>0$ |
| [WideWitness](WideWitness.lean), [PayAtMark](PayAtMark.lean), [Position](Position.lean) | Physical 44-cell insertion and exact recovery of the exceptional region from a frequency |
| [TinyT](TinyT.lean), [ExtraT](ExtraT.lean), [MeanOrder](MeanOrder.lean) | Counts of joint spectra, first-moment criterion, exact lists at 16 and 20 |
| [CrossingFactor](CrossingFactor.lean), [PositiveOrder](PositiveOrder.lean), [AtTheRoot](AtTheRoot.lean) | Universal positive crossings and rational-point separation |
| [MarkedClip](MarkedClip.lean), [Locate8](Locate8.lean), [Plans8](Plans8.lean) | Read a port from a verified clip and classify attachments at eight |
| [Sandwich](Sandwich.lean), [CompleteJoint8](CompleteJoint8.lean), [JointNumber](JointNumber.lean) | Bijection between 80 admissible designs and 80 noncongruent joint optima, with counts |
| [CommonDisk](CommonDisk.lean), [Overlay](Overlay.lean), [QuietChange](QuietChange.lean), [TwoSocket](TwoSocket.lean) | Overlapping regions, compatible matchings and additive conditional forcing costs |
| [PairCost](PairCost.lean), [TwoMarks](TwoMarks.lean), [OctCover](OctCover.lean) | Read two shared terminals in a single chart and cover every optimum at order eight |
| [Angular](Angular.lean), [OctKeys](OctKeys.lean), [Complete8](Complete8.lean) | Integer separation, six matching-independent classes and 2,101 distinct shapes |
| [SixProfiles](SixProfiles.lean), [BalancedLeaf](BalancedLeaf.lean), [ShortKind](ShortKind.lean) | Six possible profiles, exclusion of a three-way contact, and ordered attachments |
| [OneSocket](OneSocket.lean), [PairPanels](PairPanels.lean), [TwinMarks](TwinMarks.lean) | Glue a pair of regions, or account for both reflection axes of a two-terminal centre |
| [SixKeys](SixKeys.lean), [SixReduction](SixReduction.lean) | 4,309 distinct optima, multi-region coverage, and a reduction to one region |
| [ClipMass](ClipMass.lean), [TreeMass](TreeMass.lean), [MultiFloor](MultiFloor.lean) | Strict product inequality for any region tree, sharp lower bound 2,080 with equality criterion for several regions at order six |
| [LightFlow](LightFlow.lean), [CentralCone](CentralCone.lean), [FlatMass](FlatMass.lean) | Compare the count and track equality on all trees with zero regional defects |
| [EvenArms](EvenArms.lean), [FrozenTree](FrozenTree.lean), [PositiveMass](PositiveMass.lean) | Quantitative lower bound in the presence of a positive defect |
| [Tiling](Tiling.lean), [ChartJoin](twelve/ChartJoin.lean), [GeneralJoint](twelve/GeneralJoint.lean) | Prove the local tables, the uniform formula for $J(k)$ and the nineteen-tile test for $k\ge7$ |
| [TwelveRules](TwelveRules.lean), [Complete6](twelve/Complete6.lean) | Finish one-region coverage, classify all 4,309 optimal shapes and prove the first eleven attainable totals and their class counts |
| [LineStats](LineStats.lean), [SpecLine7](SpecLine7.lean) | Straight examples through $k=12$, including the original 57-cell witness |

## Run the same check locally

Use Lean 4.28.0, Python 3.10+ and Git. From this directory, with elan installed, run the following Bash commands. The first phase obtains mathlib at the revision in [lake-manifest.json](lake-manifest.json) and the cached files needed by the imports. The second phase uses the local toolchain and does not download anything.

~~~bash
set -euo pipefail
export MATHLIB_NO_CACHE_ON_UPDATE=1
lean --version
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
lake exe cache get "${modules[@]}"
bin="$(lean --print-prefix)/bin"
python3 -B -u twelve/verify.py local --lean "$bin/lean" --leanchecker "$bin/leanchecker" \
  --mathlib .lake/packages/mathlib --workers 3
~~~

With a prebuilt standalone checkout, pass its root to `--mathlib`. The checker also accepts the path to the Lean executable on Windows. [Full verification](twelve/verify.py) builds 17,845 modules in an empty directory, checks 59,674 axiom reports and performs a fresh kernel replay with `Audit` and `LastAudit` as imports. Allow several hours. The 2,796 core reports are in `Audit`. The supplementary 56,878 are distributed over `EarlierAudit`, `StageAudit1` to `StageAudit63` and `LastAudit`.

GitHub runs a core job and 26 parts from scratch. Each replays its import closure. Next 25 jobs build shared dependencies and 35 jobs complete the individual reports. They check the source digest, bundle contents, file hashes and toolchain before using verified modules from this run. Each job builds and replays its remaining imports. Shared dependencies can be rebuilt in more than one job, but every exported module has a single owner. The final job verifies all 87 bundles and builds and replays the remaining 112 modules including `LastAudit`. Run `python3 -B -S twelve/verify.py plan` to inspect this partition.

For just the core, run `python3 -B -u check.py --mathlib .lake/packages/mathlib --workers 3 --replay`. [check.py](check.py) starts with empty project output. It checks the source inventory, imports, build order, exit statuses, warnings and the axiom sets of 2,796 declarations. All 2,067 core modules must occur in the transitive import closure of `Audit`. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. By default the build is sequential. The optional `--workers 3` used on GitHub schedules only independent modules concurrently, with a shared memory budget. It keeps the final audit and replay sequential. The final step runs `leanchecker --fresh -v Audit` using the same Lean kernel. It provides a replay of the proof terms.

The generation of the small integer tables can be checked with `python3 ../code/lean57.py` and `python3 ../code/tiles.py`. For the classification and histograms also run `python3 ../code/lean_shapes.py` and `python3 ../code/lean_spectra.py`. The outer-area construction is reproduced by `python3 ../code/lean_wheels.py`. Run `python3 ../code/lean_banks.py` and `python3 ../code/lean_distribution.py` for the larger witness sets and counterexamples. Run `python3 ../code/lean_five.py`, `python3 ../code/lean_leaves.py` and `python3 ../code/lean_join.py` for coverage at $k=5,7$. Use `python3 ../code/lean_strings.py --search` to reproduce the 120 building blocks and their comparison certificates. Run `python3 ../code/check_strings.py` for the independent small-word counts. For glued spectra and their multiplicities, run `python3 ../code/lean_transfer.py`, `python3 ../code/lean_twins.py` and `python3 ../code/check_twins.py`. The last test works from the cells in the generated files. For the local region tests also run `python3 ../code/lean_menus.py`. For explicit counterexamples run `python3 ../code/lean_split.py`. Run `python3 -S ../code/lean_more_menus.py` to reproduce the exceptional-region tables. Use `python3 -S ../code/lean_special.py` for the marked step and `python3 -S ../code/crossing.py` to check coefficient identities. Run `python3 -S ../code/lean_eight.py` to verify the eight-end attachments and their [coordinate index](../data/plans8.csv). Use `python3 -S ../code/lean_assembly.py`, `python3 -S ../code/lean_catalogue8.py` and `python3 -S ../code/lean_coverage8.py` for the full order-eight [assembly index](../data/assembly8.csv) and local certificates. See the [order-six checks](../notes/30-六阶最优图的区域归约与分组.md) for the five additional generators. The tables are part of the source, and Lean verifies their needed properties. The proof of the threshold does not call Python, C++ or the large catalogue. For the single-region proof at $k=6$ and the sharp multi-region bound run the [three additional checks](../notes/31-六阶的完整分类与多区域下界.md). See the [four additional checks](../notes/32-所有余类的次级极值与十九种截短格形.md) for the general secondary minimum. The shape counts from $k=9$ onward use separate finite computations.

The command `python3 -S code/lean_packets.py` from the problem directory checks the generated proofs for the eleven final trees. It groups independent source units before comparing them with `formal/twelve`. Run the combined generator for these modules. The individual generators are also useful for inspecting a single local proof.
