# Lean verification

The sources use Lean 4.28.0 and the corresponding pinned Mathlib release. In this directory run

```bash
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
lake exe cache get "${modules[@]}"
python3 -u check.py --lean "$(elan which lean)" --mathlib .lake/packages/mathlib
```

The [workflow](../../../.github/workflows/refusal-screening.yml) runs on a GitHub-hosted Linux runner. The checker builds in an empty temporary directory and checks the exact declaration list in [Audit.lean](Audit.lean). It rejects local placeholders, unexpected warnings and reported axioms outside `propext`, `Classical.choice` and `Quot.sound`. The imported Lean and Mathlib environment is trusted.

The development separates the decision game, batches, set pairs and minimal hitting sets. The scope of any particular machine check is its Lean statement. In particular [HitDual.lean](HitDual.lean) and [HitGap.lean](HitGap.lean) concern the finite-universe reduction and the bound outside a critical support. They do not assert the exterior-algebra inequality, the entire two-parameter asymptotic formula or its equality classification.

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

The [source audit](Audit.lean) covers 355 declarations in a build of 106 files. The checker accepts Lean's explicit reports of no axioms as well as the three standard axioms above. The general upper bounds for excess at least two, the exact capped-weight inequalities, assignment realizations and the implementations of the flow algorithms have separate written arguments or checks.
