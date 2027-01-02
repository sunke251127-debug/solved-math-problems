# Lean verification

The sources use Lean 4.28.0 and the corresponding pinned Mathlib release. In this directory run

```bash
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
lake exe cache get "${modules[@]}"
python3 -u check.py --lean "$(elan which lean)" --mathlib .lake/packages/mathlib
```

For a standard Lake build, run `lake build` after fetching the cache. To build only the rank-three theorem and the intrinsic recovery lemmas, run `lake build +SplitIntrinsic`. The [Lake module list](lakefile.toml) also supplies the build order used by `check.py`. The Python command above starts with an empty output directory and verifies every axiom report even when a Lake build is already cached.

The [workflow](../../../.github/workflows/refusal-screening.yml) runs on a GitHub-hosted Linux runner. The checker builds in an empty temporary directory and checks the exact declaration list in [Audit.lean](Audit.lean). It rejects local placeholders, unexpected warnings and reported axioms outside `propext`, `Classical.choice` and `Quot.sound`. The imported Lean and Mathlib environment is trusted.

The development separates the decision game, batches, set pairs and minimal hitting sets. The scope of any particular machine check is its Lean statement. In particular [HitDual.lean](HitDual.lean) and [HitGap.lean](HitGap.lean) concern the finite-universe reduction and the bound outside a critical support. They do not assert the exterior-algebra inequality, the entire two-parameter asymptotic formula or its equality classification.

## Minimal transversals in rank three

[SplitAll](SplitAll.lean) gives the complete result of [the paper](../proofs/split.pdf) for every minimum transversal size $t\ge3$ and every slack $s\ge1$. The namespace is `Screening.Split`.

* `full` gives the universal upper bound, a necessary and sufficient condition for equality relative to any given minimum transversal, and a construction on exactly the specified number of points.
* `greatest` proves that the set of attainable union sizes over finite linearly ordered universes has the claimed greatest member. A finite set can always be ordered.
* `formula` identifies $M_3(t+s,t)$ with the integer maximum and determines its unique optimizer. `triples_at_three` specializes it to $t=3$.
* `capped` gives the separate weighted graph theorem for $t\ge3$, $c\ge2$, $2c\le t+2$ with a vertex cover of size at most $t$.
* [SplitIntrinsic](SplitIntrinsic.lean) recovers the minimum transversals, core and groups from an extremal family. The labelled count in Corollary 2.3 is a separate deduction in the paper.

### Independent analytic ranges

[SplitCertified](SplitCertified.lean) gives an independent analytic proof in the window of the theorem `Screening.Split.Recovery.certified`. It requires $s\ge1$ and at least one of

* $t=3$,
* $t\ge97$ and $2s\ge t$,
* $t\ge4$ and $4(s+2)\ge7t$.

The statement quantifies over rank-at-most-three families on arbitrary finite linearly ordered types with a specified minimum transversal. It proves the upper bound, an iff characterization of equality and existence on a universe of that exact size.

| Part | Main files |
|---|---|
| Integer optimizer, lower bound, construction on the target universe | [SplitOpt](SplitOpt.lean), [TripleSharp](TripleSharp.lean) |
| Preserve small transversal tests, compress with a prescribed cover | [TripleSelect](TripleSelect.lean), [TripleCompress](TripleCompress.lean), [SplitReduce](SplitReduce.lean) |
| All four internal graphs at $t=3$ without enumeration of row sizes | [SplitThree](SplitThree.lean), [SplitThreeTight](SplitThreeTight.lean) |
| Large slack, including nonminimum prescribed covers | [SplitArc](SplitArc.lean), [SplitRows](SplitRows.lean), [SplitTicket](SplitTicket.lean), [SplitWide](SplitWide.lean) |
| Probability and vertex accounting | [SplitPrimary](SplitPrimary.lean), [SplitArenaPrice](SplitArenaPrice.lean), [SplitAllocation](SplitAllocation.lean), [SplitBridge](SplitBridge.lean) |
| $t\ge80,\ 2s\ge t$ with a minimum graph cover, then arbitrary prescribed covers at $t\ge97$ | [SplitMinimum](SplitMinimum.lean), [SplitCover](SplitCover.lean), [SplitExact](SplitExact.lean) |
| Necessity from graph rigidity, unconditional sufficiency, small transversal list | [SplitForced](SplitForced.lean), [SplitList](SplitList.lean), [SplitRigidity](SplitRigidity.lean) |

The [finite comparisons](../checks/README.md) are run separately. The Lean theorem above assumes no output from those programs.

### The proof across the former gap

[SplitMiddle](SplitMiddle.lean) proves the full conclusion for $t\ge3,\ s\ge1$ and either $t=3$ or $2s\ge t$. Its name is `Screening.Split.Direct.middle`. In particular it includes the transition $t=2s$ and the entire former gap $t/2<s<9t/4+1$.

The numerical hypothesis in [SplitDirect](SplitDirect.lean) is proved by the theorem `scalar` in [SplitMiddle](SplitMiddle.lean). The stronger theorem `arithmetic` there supplies [Prices](SplitRates.lean) for every $t\ge4,\ 2s\ge t$. [SplitPairCost](SplitPairCost.lean) shows that one orientation comparison suffices, [SplitReceipts](SplitReceipts.lean) totals the costs and [SplitFlat](SplitFlat.lean) excludes the exceptional zero from graph equality.

**How the kernel check works.** [SplitTest](SplitTest.lean) gives the exact integer polynomial and the row rules. [SplitBranches](SplitBranches.lean) proves coverage of the two types of subdivision. The 21 files from [SplitBatch01](SplitBatch01.lean) to [SplitBatch21](SplitBatch21.lean) use `decide +kernel` on subtrees. [SplitReplays](SplitReplays.lean) assembles twelve roots with $6\,949$ leaves. Of these, $36$ have $q<3$, one is the exceptional zero, and $6\,912$ have a strictly positive gap. A leaf represents an entire integer region, which can be unbounded.

[SplitIndices](SplitIndices.lean) verifies distinct addresses for monomials of total degree at most six. [SplitRadix](SplitRadix.lean) and [SplitPacket](SplitPacket.lean) justify the integer sign test by checking bounds and excluding carries. [SplitScopes](SplitScopes.lean) interprets a successful test, and [SplitArithmetic](SplitArithmetic.lean) proves it sufficient for all the prices. The twelve roots are included in the formal sources. No program output is assumed by the theorem.

### Capped weights for the high-transversal range

[SplitHighStart](SplitHighStart.lean) uses the prescribed-cover result at $t=3$ and $t=2c-2$. [SplitHighDrop](SplitHighDrop.lean) shortens surviving tests. [SplitHighLeaves](SplitHighLeaves.lean) proves the strict improvement when one endpoint is a leaf. [SplitHighRivals](SplitHighRivals.lean) and [SplitHighLocal](SplitHighLocal.lean) bound and evaluate the shares of a uniform order. The two numerical obligations are stated in [SplitHighParameters](SplitHighParameters.lean).

[SplitHighRegular](SplitHighRegular.lean) and [SplitHighPendant](SplitHighPendant.lean) discharge both obligations. The unbounded estimates include the [six rational tangents](SplitHighTangents.lean). The finite part uses kernel reduction in [SplitHighFinite](SplitHighFinite.lean), with proofs of [directed rounding](SplitHighRounding.lean), [uniform estimates for all leaf counts](SplitHighProxy.lean) and [coverage](SplitHighSmall.lean). An [external replay](../checks/split_high.py) checks the same bounds independently.

[SplitHighInduction](SplitHighInduction.lean) assembles the graph inequality. [SplitHighMarks](SplitHighMarks.lean) and [SplitHighSupport](SplitHighSupport.lean) obtain capped weights and a cover without assuming that the original transversal avoids the marks. [SplitHighLift](SplitHighLift.lean) returns to rank-at-most-three hypergraphs and combines both ranges.

## Further finite statements

* [PlanePairs](PlanePairs.lean) proves `Screening.Plane.weighted_pairs` by interpolation in two variables over the rationals. For pairs meeting a fixed $t$-set, the denominator for a witness bound $b$ is $\sum_{j=0}^b\min(t,j+1)$. Witness bounds may vary, and the conditions are symmetric between distinct pairs.
* [TripleSharp](TripleSharp.lean) proves `Screening.Hits.profile_lower`. On a universe of size $R_3(K,t)$ it constructs a rank-at-most-three family with a minimum transversal of size $t$ and the full union at budget $K$. No lower bound is taken as input.
* [TripleError](TripleError.lean) proves `Screening.Hits.rank_three_error`. In any finite ordered universe, $1\le t\le K$, for an actual critical subfamily $F$ it gives $|U_K|+\binom{t+2}{2}\le |\bigcup F|+R_3(K,t)+2t(K-t)$. See also [the intermediate compression](TripleCount.lean).
* [PackSpan](PackSpan.lean) proves `Screening.Packing.spanning`. Suppose every edge has size $k+1$, $k\ge1$, every transversal has size at least $t$, and every vertex of the support occurs in a minimal transversal of size at most $t+s$, $s\ge1$. A subfamily spans the support with all $k$-set codegrees at most $s+1$. The proof extends a single exchange of [Bai](https://doi.org/10.5281/zenodo.25522003) by tracking all reachable uncovered vertices.

## Three-layer routes

[RoutePack](RoutePack.lean) defines the model. The function `Net.col` fixes the layer of a vertex, and `Net.join` requires that routes can be spliced at a common middle vertex. A vertex is pivotal when a blocking set within budget stops being a blocking set after this vertex is removed.

* [RouteSupport](RouteSupport.lean) proves `pivotal_iff_irred`, `determines_iff` and `pivotal_iff_protect`. These identify the union of small inclusion-minimal cuts, prove its minimality as a set of variables, and reduce a single membership test to a vertex cut with protected vertices.
* [RouteHall](RouteHall.lean) and [RouteDisjoint](RouteDisjoint.lean) derive a packing from the lower bound on cut size using Mathlib's finite Hall theorem. No disjoint-path certificate is an input to the final upper bounds.
* [RouteBound](RouteBound.lean) reduces the outside pivotal vertices to [ternary rows](SeatRows.lean). The [count](SeatBound.lean) uses [two spanning forests](ArcTrees.lean) and [a triangle-free quotient](ArcQuot.lean). [RouteSharp](RouteSharp.lean) proves both bounds for arbitrary finite networks.
* [RoutePeak](RoutePeak.lean) proves `Screening.Layers.exact_zero` and `Screening.Layers.exact_one`. Each `Peak` includes a universal upper bound and actual finite networks attaining it. The [tree](RouteTree.lean) and [crossing](RouteCross.lean) constructions give both lower bounds for all excesses, including zero.

## Reachability under mixed faults

* [ArcLimit](ArcLimit.lean) proves `Needed.bound` and `arc_maximum` for graphs with no detour at any arc. Both extremal families are constructed on actual finite types.
* [ArcFault](ArcFault.lean) relates inclusion minimality to indispensability for each label on its own ordered pair. [ArcBlock](ArcBlock.lean) charges failed copies and converts the remaining failures to internal vertices.
* [ArcCost](ArcCost.lean) proves `minimal_iff_cost` for any preserver and `preserver_cost` for a graph used as its own input. The converse uses vertex faults. [ArcParallel](ArcParallel.lean) gives the lower construction for every fault budget. The large-order positive-fault upper bound is outside these statements.

## Fixed end sizes

The [written argument](../proofs/layers.pdf), Section 9, counts pivotal middle vertices. The minimum cut size may vary. The formal proofs start from the same three-layer networks used for the single-excess theorem.

* [CellChoose](CellChoose.lean) and [CellProject](CellProject.lean) choose one restored route for each pivotal middle vertex. Starting with the original blocking sets, they produce covers of all other contacts avoiding both ends of the selected contact. Multiple original routes may share a middle vertex.
* [CellLabels](CellLabels.lean), [CellDiagram](CellDiagram.lean) and [CellRow](CellRow.lean) use Hall's theorem to assign distinct diagonals to incomparable rows and bound all their deficits. [CellCost](CellCost.lean) and [CellGrid](CellGrid.lean) compare with a nested diagram. [CellMiddle](CellMiddle.lean) states the upper bound and a sufficient condition in terms of the row degrees.
* [CellMass](CellMass.lean), [CellStairs](CellStairs.lean) and [CellAttain](CellAttain.lean) construct finite networks of the stated sizes at every budget. [CellMaximum](CellMaximum.lean) proves `Screening.Cells.fixed_end_exact` when the network admits a choice of witnesses meeting the local row condition.
* [CellUnconditional](CellUnconditional.lean) proves `Screening.Cells.fixed_end_lower` for all parameters and `dense_fixed_end_exact` for $K+4\ge 2(a+b)$ without a degree condition. [CellDense](CellDense.lean) uses one summation over all pairs of ends. The wider ranges from the [finite certificates](../checks/fixed_ends.py) and [bounded-side argument](../checks/thin_ends.py) are outside the Lean statements.

## The second transition

The 38 extra declarations in `Screening.Transition` verify parts of Theorem 7.2 in the [layered manuscript](../proofs/layers.pdf).

* [TransitionPayers](TransitionPayers.lean) and [TransitionShare](TransitionShare.lean) verify finite price allocations, the sizes of disjoint eligible sets, positive parts and the reciprocal estimate. [TransitionPair](TransitionPair.lean) checks the polynomial inequalities for a pair of rows.
* [TransitionSum](TransitionSum.lean) proves the dispersion identity, the double count for column differences and the product bound. [TransitionParity](TransitionParity.lean) and [TransitionSmall](TransitionSmall.lean) cover the scalar estimates for active pairs, odd and unbalanced splits, small outer sets and deletion.
* [TransitionRoot](TransitionRoot.lean) proves existence of a root in the stated interval and optimality of the coefficient in the one-variable family. [TransitionMix](TransitionMix.lean) proves `mixed_beats_split` over the reals, assuming the counts, the nearest-integer inequalities and the bound on the budget.

Constructing cuts from the graph, counting the mixed network and combining the estimates over the network still require the written arguments.

## Ordered components and equality

The 43 declarations in `Screening.Forest` cover parts of Theorems 7.4 and 7.6.

* [ForestPair](ForestPair.lean) and [ForestOrdered](ForestOrdered.lean) handle the two normalized charge expressions. [ForestCross](ForestCross.lean) controls the residual on small outer sets and the strict deletion comparison.
* [ForestOrder](ForestOrder.lean) bounds repeated incidences along a rooted forest and expresses the absolute differences in a common order. [ForestEnergy](ForestEnergy.lean) proves the finite sum estimate in that order. [ForestConstants](ForestConstants.lean) handles the component coefficient and the strict unbalanced comparison.
* [ForestLift](ForestLift.lean) proves how preservation at budget one less, privacy and uniqueness of an isolating set imply the original witness. [ForestChoice](ForestChoice.lean) proves the one-center route alternatives from the intersection tests. [ForestScale](ForestScale.lean) checks degree, rounding, size and recognition inequalities.

These lemmas assume the local hypotheses stated in their files. The whole graph reduction, the proof that the forced isolator is unique on the stated structures, the complete characterization, the labelled enumeration and the program proofs require the manuscript.

## Binary tests on hidden groups

The 58 declarations in `Screening.Observation` concern the decision trees and covering arguments in Section 7.10.

* [Core](ObserveCore.lean) defines two-colour queries and indistinguishability. [Weight](ObserveWeight.lean), [Freeze](ObserveFreeze.lean), [Twins](ObserveTwins.lean) and [Reply](ObserveReply.lean) construct the adversary. [Lower](ObserveLower.lean) and [Scan](ObserveScan.lean) give both directions of the exact $2m-1$ bound. [Joint](ObserveJoint.lean) adds free bits and specializes the lower bound to 637.
* [Size](ObserveSize.lean) bounds the number of leaves and the capacity of a tree with small positive branches. [Contain](ObserveContain.lean) proves the binomial lower bound, and [Guess](ObserveGuess.lean) gives both directions when the cap allows a single candidate per positive answer.
* [Table](ObserveTable.lean) proves equivalence given isolation and threshold hypotheses. [Covers](ObserveCovers.lean) treats blocks of the critical size and one below full size. [Fixed](ObserveFixed.lean) proves that deleting one optional bit needs a test isolating that bit and that these costs add.

The route reduction, blocking-count formula, greedy coverage and complete fixed-list theorem rely on the written proof. The query files work with abstract finite binary decision trees.

## Labelled trees and two rounds

The 74 declarations of `Screening.TreeTests` are independent of the three-layer hypotheses. The state is an address and one additional bit. The test predicate in [TreeCore](TreeCore.lean) checks the two neighbourhoods directly.

* [TreeMask](TreeMask.lean), [TreePrice](TreePrice.lean), [TreeCount](TreeCount.lean) and [TreeLower](TreeLower.lean) bound the positive states of a sensitive test and prove the fixed-list lower bound even on a partially known address set. [TreeProbe](TreeProbe.lean) and [TreeUpper](TreeUpper.lean) supply explicit questions and a matching fixed list.
* [TreeRounds](TreeRounds.lean) expands two rounds into one and proves the round bounds. [TreeDecide](TreeDecide.lean) proves impossibility below the cap and the information bound for arbitrary decision trees. [TreeReach](TreeReach.lean) constructs the decision tree. [TreeTight](TreeTight.lean) combines the exact costs at arbitrary address sizes and gives the extremal comparison.
* [TreeCube](TreeCube.lean) and [TreeRestrict](TreeRestrict.lean) restrict one coordinate per first-round question while keeping both values of the last bit. [TreeDelay](TreeDelay.lean) applies the residual lower bound. [TreeSchedule](TreeSchedule.lean) and [TreeTrade](TreeTrade.lean) give matching lists and the theorem `batch_exact` for every first-round limit.

The identification result uses the five-part representation of a deletion set. The interpretation as isomorphic bipartite trees, the classification of all optimal lists in Section 3 of [the note](../proofs/tree.pdf), and executable tests have separate written or finite checks.

## Uniform and zero-error expected costs

The 39 declarations of `Screening.TreeMean` use the same neighbourhood tests. [MeanLine](MeanLine.lean), [MeanCell](MeanCell.lean), [MeanPairs](MeanPairs.lean) and [MeanSupport](MeanSupport.lean) prove the supporting inequality for any number of paired addresses. [MeanSum](MeanSum.lean) and [MeanMixed](MeanMixed.lean) sum the conditional costs. [MeanFibre](MeanFibre.lean) and [MeanSpill](MeanSpill.lean) bound how many states can be touched by sensitive first queries.

[MeanExact](MeanExact.lean) defines the actual total over all states. Theorem `mean_exact` gives a lower bound independent of the strategy's finite worst-case bound, with a matching two-batch construction. Theorem `first_independent` forces a full first batch without any sensitive question when $w+j<m$. [MeanCoins](MeanCoins.lean) proves `no_random_saving` for arbitrary real weights on a finite family of correct deterministic strategies. The reduction of almost-sure correctness to such mixtures, the equality classification, and the compulsory-guess results in [Sections 5 and 6](../proofs/mean.pdf) are separate written arguments.

## Audit

The [source audit](Audit.lean) covers 1,559 declarations in a build of 330 files. The checker accepts Lean's explicit reports of no axioms as well as the three standard axioms above. The general upper bounds for excess at least two, the unrestricted capped graph argument of the earlier paper, assignment realizations and the implementations of the flow algorithms have separate written arguments or checks.
