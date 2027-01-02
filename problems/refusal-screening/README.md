# Bounded refusals before irreversible decisions

[中文证明索引](RESULTS.md) · [Lean sources](formal) · [Axiom audit](formal/Audit.lean) · [Finite checks](checks) · [Synthetic example](examples/先读案例.md)

This directory contains proof manuscripts and verification material for a research project on ranked assignments. The manuscripts are open to review. They have not undergone external peer review. The proof files were developed with AI assistance. No claim of exclusive priority follows from these deposits.

A fixed refusal set contains at most $r$ people. A preliminary question costs one. An offer is free, and an accepted offer must be honored. Let $T$ be the guaranteed improvement on any allowed refusal set. The joint objective also requires maximum total improvement when nobody refuses. Unless stated otherwise, gains are positive integers and the path graph is acyclic. Costs below are deterministic worst-case costs.

## Results and supporting arguments

* One additional place gives a path problem. The [Chinese reduction](proofs/assignment.zh-CN.md) proves this and the one-refusal test. The [timing paper](proofs/probes.pdf) proves the worst interleaved cost $r(T-1)$ and the same worst cost for unrestricted preliminary batches for $1\le T\le F_r$, where $F_r$ is the minimum, over refusal sets, of the best attainable gain with full information. At $r=2$ and $T\ge2$, the maximum ratio of single-batch to interleaved cost on instances of positive interleaved cost is $T-1$. [Source](proofs/probes.tex)
* At $r=2$, the exact worst single-batch cost for the joint objective on strict rankings is $\max(2(T-1),\lfloor(5T-9)/2\rfloor)$. Arbitrary acyclic graphs replace $9$ by $7$. [Proof](proofs/onebatch.pdf) · [Source](proofs/onebatch.tex)
* For a different comparison, fix the optimal cost $b$ with unrestricted preliminary batches. For every $r,p\ge1$ the worst cost with $p$ batches is given by an exact recurrence. With one batch it is $\sum_{j=1}^{\min(r,b)}\binom bj$. A single construction attains the bounds for all $p$. [Proof and covering variant](proofs/rounds.pdf) · [Source](proofs/rounds.tex)
* At fixed $T=3$ for the floor objective, the worst one-batch cost is $(1/2+o(1))r^2$ and two batches cost at most $3r$. A specific synthetic quota instance has exact one- and two-batch costs $53$ and $15$ at $r=13$. [Proof](proofs/hamming.pdf) · [Source](proofs/hamming.tex) · [Certificate](examples/十六核心证书.json)
* At fixed $T\ge5$ we obtain a lower bound $r^{3-o(1)}$, and at fixed $T\ge8$ a lower bound $r^{4-o(1)}$, for the single-batch cost with strict rankings. The optimal exponents are not settled here. [Proof](proofs/ports.pdf) · [Source](proofs/ports.tex)
* For related purchasing problems, [laminar coverage](proofs/laminar.pdf) studies two failures and two batches, and [successful paths](proofs/positive.pdf) studies intact certificates and general monotone success. Purchasing an item is required for it to count. The price of a purchasing policy cannot be transferred directly to a roster of preliminary questions. [Laminar source](proofs/laminar.tex) · [Path source](proofs/positive.tex)

## Three-layer assignments

For three disjoint layers and **all** routes through them, let $t$ be the minimum number of refusals that destroy every route. At most $3t$ students can change feasibility under a budget of $t$. With one more refusal the sharp maximum becomes $\max\{5t,4t+\lfloor t^2/4\rfloor\}$. For $1\le s=o(t)$ extra refusals the sharp leading term is $st^2/4$. For $s\ge2,\ t\ge500s$ the exact maximum is $(s+3)t+s\lfloor t^2/4\rfloor$. Both constructions arise from strict two-choice assignment instances. Individual thresholds are computable by vertex cuts. In a synthetic 91-student instance 83 responses can matter by budget 13. These numbers count relevant variables. The cost of an irreversible process is a separate question.

Section 7 gives a second exact range. For $t\ge3$ and $s\ge t(t+1)$, put $C=s+3$ and $\phi(z)=\lfloor z^2/4\rfloor$. The maximum equals

$$
\max_{p+q=t}\bigl[t+(s+2)pq+p\phi(C-q)+q\phi(C-p)\bigr].
$$

At $t=4,s=20$ this gives 533, one more than the disjoint trees. Nested neighborhoods strictly beat the displayed formula throughout $24\le t\le s\le t^2/24$. At $t=1,2$ the tree answer holds for all budgets. [Large-excess checks](checks/large_excess.py)

Theorem 7.4 gives equality for $t\ge6$ and $s+3\ge13t^2/72+5t$. If $s_*(t)$ is the first excess from which equality persists, the lower and upper limits of $s_*(t)/t^2$ lie in $[0.05325275597\ldots,13/72]$. Combining nested neighbors with private sets gives 10,848 pivotal vertices at $(t,s)=(24,38)$, beating the split value by 23. [Mixed construction](checks/transition.py) · [Rounding proof given the counts](formal/TransitionMix.lean)

Theorem 7.6 and Corollary 7.7 classify and count all labelled extremal route families in the range of Theorem 7.4. At $t=6$, $K=40$ the maximum is 2,064. Keeping the compulsory triples and their labels fixed can still leave 600 independent optional triples. [Test equality directly](checks/recognize.py) · [Generate the example and verify the witnesses](checks/forest.py) · [Formal scope](formal/README.md)

When each active middle student has exactly one pair of ends, [contacts.py](checks/contacts.py) replaces the protected flows by bipartite matchings. The proof in Section 8.1 computes all 91 thresholds with 49 matchings. Enlarging the same group to 10,001 students takes the same number of matching calls. Changing any positive group size affects only that group's thresholds. [Independent comparison](checks/contacts_check.py)

Section 9 of [the proof](proofs/layers.pdf) fixes the two end sizes $a,b$ and counts only pivotal middle vertices. The exact maximum is $\sum_{i=0}^{a-1}\sum_{j=0}^{b-1}(K-2i-2j)_+$ for $K\le8$, for $K\ge2(a+b)-12$ or when $\min(a,b)\le6$. The upper bound allows middle vertices to belong to many routes. The proof includes a separate degree criterion, [two budget ranges](checks/fixed_ends.py), [bounded sides](checks/thin_ends.py), [six rows and any width](checks/six_rows.py) and [a witness generator](checks/staircase.py). The [six-by-eight instance](examples/三层调剂.md) gives 166 pivotal middle vertices and 180 in all at budget 14. Corollary 9.5 lets both sides grow by splitting the selected support into ordered components. The Lean proofs give the [lower construction for all parameters and the upper bound](formal/CellUnconditional.lean) for $K\ge 2(a+b)-4$ and the [degree criterion](formal/CellMaximum.lean) for every budget. The result does not settle $P(t,s)$ in general.

Section 6 also gives a sharp bound of $(f+1)\lfloor n^2/4\rfloor$ arcs for inclusion-minimal all-pairs reachability preservers in directed **multigraphs** under up to $f$ mixed vertex or arc faults, $f\ge1,\ n\ge500(f+1)$. The lower example uses parallel arcs. For any order, a preserver is minimal under mixed faults exactly when every contact $uv$ of multiplicity $m$ has an internal vertex blocker of size at most $f+1-m$ for all paths from $u$ to $v$ avoiding its copies. Lean proves the [equivalence](formal/ArcCost.lean), the [construction](formal/ArcParallel.lean) and the [unweighted comparison](formal/ArcLimit.lean). The large-order upper estimate for positive fault budgets is a written proof. [Fault checks](checks/reach_faults.py) · [Linear threshold and local charges](checks/linear_charge.py)

The [formal theorem](formal/RoutePeak.lean) covers the two exact values at excess zero and one for all finite three-layer networks. It also constructs both lower bounds for every excess. The [packing proof](formal/RouteHall.lean) derives the needed disjoint paths from finite Hall matching. [Variable relevance](formal/RouteSupport.lean) and the protected-route characterization are formalized separately.

[Proof](proofs/layers.pdf) · [中文证明](proofs/layers.zh-CN.md) · [Source](proofs/layers.tex) · [Worked example](examples/三层调剂.md) · [Threshold calculator](checks/layers.py) · [Independent checks](checks/layers_check.py) · [Weighted matching](checks/ranked_flow.py) · [Matching tests](checks/ranked_check.py)

### Reset tests with a cap on refusals

Each question simulates one refusal set and returns one bit indicating whether any route survives. Theorems 7.8–7.11 in [Section 7.10](proofs/layers.pdf) count the small cuts, locate the first observable optional routes, and give the exact cost of a fixed list versus two rounds when two groups of labels and the optional routes are unknown. For groups of size $m$, examples require $4m-3$ tests in two rounds and $2m-1+2(m-1)\binom{2m}m$ tests with a single list. This is reconstruction of a network by hypothetical tests. It has different inputs and costs from probing individual students before a commitment.

[Proof in Chinese](proofs/layers.zh-CN.md) · [Test generator and independent checks](checks/observations.py) · [Two-colour adversary](formal/ObserveLower.lean) · [Covering lemmas](formal/ObserveCovers.lean)

### A tight two-round bound on a tree

The note [Learning a tree with capped vertex-cover tests](proofs/tree.pdf) isolates an exact case with vertex-cover number two. A fixed unknown labelled tree on $3m+4$ vertices is tested by deleting at most $2m+2+w$ vertices at a time and asking if any edge survives. Every test starts over. With at most $j$ tests before feedback and one final list, the optimal total on this family is

$$m+2^{\max\{m-w-j,0\}}.$$

For $w=0$ the cost drops from $m+2^m$ with one list to $m+1$ in two rounds. This reaches the universal bound on the one-list cost given the two-round cost. The note classifies all optimal fixed lists and records the additional equality case when $w=m-1$. These are hypothetical tests for reconstructing a labelled graph.

[Chinese proof](proofs/tree.zh-CN.md) · [Chinese PDF](proofs/tree-cn.pdf) · [Source](proofs/tree.tex) · [Lean theorem for every first-batch limit](formal/TreeTrade.lean) · [Finite checks and test generator](checks/tree_tests.py)

### Uniform inputs and randomized policies

[The cost of an early test on a hidden tree](proofs/mean.pdf) proves that the same formula holds for the uniform average and worst-input expected cost with zero error. The first-batch and per-test caps apply on every run. The uniform proof gives the same lower bound even if ordinary queries may split addresses arbitrarily, provided that each sensitive query can be positive on at most $2^w$ addresses and at only one polarity.

For $w=0$ and $1\le j\le m$, require at least one sensitive first-round test. Put $n=m-j+1$ and $M=2^n$. The uniform mean and randomized minimax optimum are now $m+1+M-(3M+n-1)/2^{m+1}$. The deterministic worst cost is $m+1+M$, decreased by one if $j=1$. This additional rule is treated in the written proof in Sections 5 and 6.

[Chinese proof](proofs/mean.zh-CN.md) · [Chinese PDF](proofs/mean-cn.pdf) · [Source](proofs/mean.tex) · [Uniform mean](formal/MeanExact.lean) · [Real mixtures](formal/MeanCoins.lean) · [Independent checks](checks/tree_mean.py)

## Extremal set theory

### Exact union in rank three at every positive slack

[Manuscript](proofs/split.pdf) · [Source](proofs/split.tex) · [中文证明](proofs/split.zh-CN.md) · [中文 PDF](proofs/split-cn.pdf) · [Checks](checks/README.md) · [Formal scope](formal/README.md)

Let $t\ge3$ be the minimum transversal size. For every integer $s\ge1$ the largest union of inclusion-minimal transversals of size at most $t+s$ among hypergraphs of rank at most three is

$$
 M_3(t+s,t)=t+b+(s+2-b)\left(tb+\binom{t}{2}\right),\qquad
 b=\max\left(1,\left\lfloor\frac{2s+7-t}{4}\right\rfloor\right).
$$

Section 1 describes every equality family. Corollary 2.2 lists all its small minimal transversals. Corollary 2.3 recovers the core and counts the labelled families. The proof covers arbitrary nonuniform edge weights after compression and does not assume that the prescribed cover remains minimum. For $t=3$ the formula is $5s+10+\lceil3s^2/4\rceil$ by an elementary proof.

The full result is **computer-assisted**. It closes the interval $t/2<s<9t/4+1$ left by the previous paper and classifies equality at $t=2s$. Sections 4–7 use an ordering whose rule changes at the second cover point and a finite rational comparison. Section 8 gives a separate induction using missing pairs with two exact polynomial checks on unbounded ranges. Both use the elementary argument of Section 3 at $t=3$. Section 10 proves the high-transversal case using a spanning subfamily, deletion at leaves and a uniform ordering.

The [Lean theorems](formal/SplitAll.lean) prove the formula, its unique optimizer, attainment and the equality classification for all $t\ge3$, $s\ge1$. [SplitMiddle](formal/SplitMiddle.lean) covers $t=3$ or $2s\ge t$ using [twelve polynomial regions](formal/SplitReplays.lean). The [high-transversal proof](formal/SplitHighLift.lean) uses a separate [kernel check](formal/SplitHighFinite.lean) of the remaining bounded inequalities. Neither proof assumes the output of external software. [Intrinsic recovery](formal/SplitIntrinsic.lean) is formalized. The factorial count, graph enumeration and seeded stress tests are separate from the kernel proof.

### Earlier bounds and related problems

[Exact bounds above the critical budget](proofs/above.pdf) fixes the minimum blocking size $t$ and lets $s=K-t$. For each fixed $k\ge2$, plans of size at most $k+1$, sufficiently large $t$, and **all** integers $1\le s\le t/k$, the maximum number of pivotal variables is

$$
 t+k-1+(s+1)\binom{t+k-1}{k}.
$$

The manuscript characterizes equality for $t>ks$. For $k=2$ the formula holds throughout $s\ge1,\ t\ge2s$ except at $(t,s)=(2,1)$, where the maximum is ten. Section 7 supplies the [rational](checks/capped_profit.py) and [integer](checks/capped_integer.py) certificates. Section 8 gives exact values for $t\le2$ at all budgets and for $t\ge3,\ s\ge9t/4+1$, with [checks](checks/cover_graph.py). For each fixed rank the relative error in the general estimate is $O(1/K)$ uniformly in $1\le t<K$. Section 2 adapts Bai's exchange to codegrees bounded by $s+1$. The stability argument in Sections 4–5 allows unequal witnesses. The integer boundary uses unrestricted rigidity. This is a written proof with [source](proofs/above.tex) and [finite tests](checks/capped_check.py).

[Ground sets and linear stability](proofs/setpairs.pdf) proves a linear-in-deficit bound for almost full ordinary intersecting set-pair systems, a quadratic sufficient threshold for the full ground-set formula and a finite classification in the two-element case. For side sizes $k,B$, $k\ge2$, $B\ge128k^2$ suffices. The alternative threshold in the paper gives $B\ge219$ at $k=3$. These are sufficient thresholds. [Source](proofs/setpairs.tex)

The source credits the closing-pair exchange and the earlier eventual exact result, including the entire numerical two-element range, to [X. Bai's public project](https://github.com/Gtorens/tuza-set-pair-lean/tree/a18b8cc2a4fca632410e3b5d38baa046d12ca637). The classical construction is due to [Tuza](https://doi.org/10.1016/0095-8956(85)90043-7). The comparisons in the paper distinguish these results from the improved dependence on $k$ and the response to [Bai's Question 10.4](https://doi.org/10.5281/zenodo.25522003).

[Weighted set pairs and small minimal hitting sets](proofs/hitsets.pdf) studies the people whose refusal can be pivotal to blocking all cooperation plans. A plan is a set of required participants. The union of inclusion-minimal blocking sets of size at most $K$ is exactly the set of relevant variables. If each plan has at most three participants and the minimum blocking size is $t$, the maximum size of the union satisfies, uniformly for $1\le t\le K$,

$$
 M_3(K,t)=\big(1+O(K^{-1/3})\big)
       \max_{1\le m\le K-t+1}tm\left(K+2-\frac{t+1}{2}-m\right),
$$

where $m$ is integral. This addresses the near-minimum question of [Damaschke and Molokov](https://doi.org/10.1016/j.jda.2009.01.003). Section 2 supplies an exterior-algebra inequality with one fixed subspace and a separate argument for covered graphs. Section 6 treats a full flag of subspaces and proves a uniform asymptotic formula for nested participation quotas without prescribing the minimum blocking size. This earlier two-parameter result is asymptotic. [Source](proofs/hitsets.tex)

For a proof of the application using polynomial interpolation alone, see Section 7.1. Encode a set by the monic polynomial with those roots. Products of evaluations distinguish the points. Section 7.2 also proves the two-sided flag inequality for sets with varying sizes. [Finite checks of the polynomial argument](checks/interpolation_check.py)

For finite parameters let $R_3$ be the maximum in the display with $K+2-m$ added **inside** the maximum. Section 3.1 gives

$$
  0\le M_3(K,t)-R_3(K,t)
 \le M_3(t,t)-\binom{t+2}{2}+2t(K-t).
$$

This comparison does not require the exact critical bound. If one uses [Bai’s recent triple-system result](https://doi.org/10.5281/zenodo.25513378), the first two terms on the right cancel and $M_3(K,t)\le (1+8/K)R_3(K,t)$.

In Lean, [the lower bound](formal/TripleSharp.lean) constructs a family on exactly $R_3(K,t)$ vertices. The [upper comparison](formal/TripleError.lean) bounds the excess using a critical subfamily of the input, with no appeal to an exact critical-case theorem. It uses [a polynomial inequality for pairs](formal/PlanePairs.lean). The [spanning lemma](formal/PackSpan.lean) in Section 2 of the positive-slack manuscript is also formalized for all uniformities $k+1\ge2$.

## Verification boundary

The [declaration list](formal/Audit.lean) describes the Lean checks. In particular the finite game bounds, selected reductions, parameter inequalities and counting results are proved under the definitions in the sources. The stronger ground-set threshold, assignment realizations, the exterior-algebra arguments and the entire two-parameter formula are separate written proofs. Read [the scope table](RESULTS.md) before citing the formalization.

The [verification guide](checks/README.md) describes the four suites and clean replay. No raw student preference data are included. The ranked witness under [examples](examples) is synthetic. The observational section of the timing manuscript concerns a counterfactual replay of [PrefLib 00038](https://preflib.org/dataset/00038), separate from the proofs. The graph files included with the TeX sources are vector figures for the proofs.

For local typesetting use Tectonic in the [proofs directory](proofs), for example `tectonic hitsets.tex`. No private files are needed to build the thirteen English manuscripts and the two Chinese tree notes.
