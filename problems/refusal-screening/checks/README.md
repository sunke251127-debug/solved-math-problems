# Finite proof checks

Run the following from [the project directory](../README.md) with CPython 3.10 or later, assertions enabled. The Python checks use the standard library. The pairs suite also uses g++ with C++17 and signed 128-bit integer support for the independent rank-three replays. GitHub Actions can run these on a hosted runner without using the reader's computer.

```bash
python3 -B -X utf8 checks/run_all.py pairs
python3 -B -X utf8 checks/run_all.py bridges
python3 -B -X utf8 checks/run_all.py ports
python3 -B -X utf8 checks/run_all.py general
```

With no suite name the driver runs all four. The [workflow](../../../.github/workflows/refusal-certificates.yml) keeps the stages distinct.

| Suite | Main evidence | Limit |
|---|---|---|
| pairs | [Rank-three checks](split_run.py), [exact optimization over ordered pairs](hit_shadow.py), [nested conditions](flag_check.py), [polynomial interpolation](interpolation_check.py), [bounded codegrees and capped weights](capped_check.py), [threshold reduction and grouping](union_check.py), [weighted closing pairs](exchange_check.py), [nonuniform sweeps](sweep_check.py) | Exhaustive within the sizes specified by the code, with additional seeded tests. It cannot establish an infinite theorem by sampling. |
| bridges | [Rebuild the finite case](verify_bridges.py), [test the policy](clebsch_play.py), [dual bounds](clebsch_dual.py) | One synthetic example and the finite test families in the paper. The small worst-case histories are enumerated directly. |
| ports | [Induced matchings and graph checks](verify_ports.py) | Small instances of the constructions, including explicit tests of the modular midpoint argument. |
| general | [All mathematical programs in the general replay](run_all.py), including [rational](isp2.py) and [integer](isp2_integer.py) versions of the small-side calculation, [two](isp_rigidity.py) [generators](isp_rigidity_integer.py) for tight cases, and the [classification audit](isp_class_audit.py) | Both two-element checks rely on the reductions in Section 5 of [the ground-set paper](../proofs/setpairs.pdf). They are separate implementations of the finite step. |

The general suite reconstructs 55 outputs in an empty temporary directory and compares their SHA-256 digests after converting CRLF to LF. [Reference digests](expected.sha256) and a [selection of the finite certificates](certificates) are provided. The mathematical suite excludes the separate empirical replay on external preferences. The [example files](../examples) encode only a constructed instance. The [formal checker](../formal/README.md) uses a separate workflow.

The threshold test additionally checks the two witness budgets for each compressed group and the two-part counts. It compares the finite error expressions for every rank from 3 through 13 and every pair $1\le t\le K\le64$ (22,880 parameter triples). These are checks of the proof's inequalities, not a search over hypergraphs of that scale.

## Exact union of small minimal transversals in rank three

For [the rank-three paper](../proofs/split.pdf) run the whole replay from the project directory with

```bash
python3 -B -X utf8 checks/split_run.py
```

The following checks have different mathematical roles.

* [Local inequalities](split_local.py) implement Section 7 for $4\le t\le79$. After $755\,079$ first comparisons there are $615\,457$ exact price tests and $8\,758$ remaining cases. The final $361$ comparisons over complete rows have minimum margin $7/88$.
* [Integer polynomials](split_symbolic.py) and [forward differences](split_newton.py) check the alternative induction in Section 8. Both read [the subdivisions](split_trees.txt). These instructions only split cases. They contain no trusted truth values. Each replay covers $5\,546$ initial regions and $7\,977$ final regions of **unbounded** integers. Two zero origins represent the same tuple, excluded from graph equality by the proof. The Newton check uses $733\,018$ exact function values. The option `python3 checks/split_symbolic.py --generate` writes regenerated instructions to standard output.
* [Three cover points](split_three.py) independently verifies the count of $705\,934$ labelled configurations by a coefficient recurrence. The maxima at $s=1,\ldots,7$ are $16,23,32,42,54,67,82$. Section 3 proves the result without this calculation.
* [Small covers](split_base.cpp) and [independent price comparison](split_replay.cpp) give a further replay of the finite step at $t=4,5$ and $6\le t\le79$ respectively. [Order and stress tests](split_test.py) check small distributions and try mixed, irregular and nonuniform examples. The randomized trials are experiments.
* [Capped weights](split_high.py) independently verifies the strict local inequalities of Section 10 on $8\,425$ nonleaf and $59\,874$ leaf tuples. It also checks $88$ zero-deficit cases and all six rational tangents. It computes rational payments for each possible outside-neighbour count and separately uses directed integer rounding at scale $2^{40}$.

Each Python script also runs on its own with the standard library. [Lean](../formal/SplitAll.lean) proves the full assertion for all $t\ge3,\ s\ge1$ independently of the programs. Its proof uses its [own polynomial subdivision](../formal/SplitReplays.lean) and [bounded arithmetic](../formal/SplitHighFinite.lean). The older capped-weight comparison below is a separate proof with different graph hypotheses.

## Two tests that exclude stronger statements

The family of four triples with masks 7, 25, 224 and 800 has transversal number two. Its minimal transversals of size at most three use ten points. A single split core of the stated form gives at most nine.

In [the transport test](exchange_check.py), the two edges with masks 7 and 25 have witnesses 8 and 2. Both can explain the same bad closing pair with prefix mask 30 and closing point mask 1. They are not one-swap neighbors. Counting inverse choices by counting their present one-swap neighbors would be invalid. The proof uses a different count for sparse incidences.

## Extra checks in the pairs suite

[Positive slack](../proofs/above.pdf) uses two arithmetic checks for Section 7. [Exact fractions](capped_profit.py) and [outward integer rounding](capped_integer.py) generate the 23 exceptional degree rows separately. The tests finish the finite inequalities after the mathematical reductions in that section. [Prescribed covers](cover_graph.py) enumerates graph and cover instances for Section 8 and checks the scalar estimates.

[Layered networks](layers_check.py) compares [the flow calculator](layers.py) against the full family of inclusion-minimal cuts for 6,400 small networks. It checks irredundant clauses, alternative paths, the constructions, and the example CSV interface. [Input format and worked example](../examples/三层调剂.md).

[Detour tests](reach_faults.py) compare minimum internal vertex blockers with explicit failures on 4,825 directed multigraphs, check 32,768 graph-and-partition pairs and verify the balanced constructions. [Local charges](linear_charge.py) checks the rational comparisons for $n\ge500s$, all 15,625 four-vertex supports with directions chosen on double contacts, twelve additional examples, 19,171 directed bipartite supports with double contacts and 16,384 candidate rows at excess two. These tests do not exhaust the parameter range of Section 6 of [the layered proof](../proofs/layers.pdf).

[Two-choice min-cost flow](ranked_flow.py) uses project capacities and supervisory bounds. The [matching checks](ranked_check.py) compare the score to a direct enumeration on all 512 refusal sets of the nine-person instance and on 800 additional seeded scenarios. They also solve the 182 weighted assignments attached to the 91 threshold witnesses. [Synthetic two-choice input](../examples/三层志愿.json).


[The large-excess tests](large_excess.py) verify all witnessing cuts for 277 constructions, compute exact edge-wise savings on 11,552 graphs with specified covers, and check the rational and parity identities in Section 7 of the layered proof. The program requires no packages.

[The second transition](transition.py) checks 38,100 local estimates, 32,768 configurations of one side, 45,430 split comparisons and 5,938 rounded choices of parameters. It also constructs four actual networks and checks cuts and restored routes for every vertex. At $t=24,s=38$ all 10,848 vertices qualify. These checks use exact integers and fractions. The bounds for unrestricted parameters use the proof in Sections 7.5–7.7.

[Ordered components and equality](forest.py) checks 129,444 rooted forests with neighbourhoods, 183,196 local estimates, 2,303,940 comparisons and explicit shared-middle constructions. For two layers of three distinguished points it checks 3,122,997 possible triples against the forced cuts. The [recognition test](recognize.py) reads the same JSON format as [layers.py](layers.py). To generate and check the example in Section 7.9 from this directory, use a new output name.

```sh
python -B -X utf8 forest.py --network shared.json
python -B -X utf8 recognize.py shared.json 6 40
```

The second command expects a proposed minimum cut size followed by the total refusal budget. The output includes the cut and group counts if accepted. This test applies under the hypotheses of Theorem 7.4. It does not compute arbitrary pivotal thresholds.

[End-layer compression](contacts.py) uses one bipartite matching per contact and at most one per active end in addition to the original matching. [Tests](contacts_check.py) compare 2,307 networks against split flows and verify 100,270 middle thresholds on 4,165 directed supports of orders one to four by direct path blocking. The 91- and 10,084-student examples both use 49 matching calls. These counts measure subproblems, not running time.

For Section 9 of [the fixed-end proof](../proofs/layers.pdf), [fixed_ends.py](fixed_ends.py) verifies both matrix inequalities through $h=10$ with a largest-degree deletion bound. [thin_ends.py](thin_ends.py) truncates column types for up to five rows and uses a separate Hall-deficiency search on the $6$ by $6$ square. [ends_check.py](ends_check.py) directly covers all but one edge on 65,536 labelled four-by-four supports. It checks both deletion inequalities, the degree criterion with its error term, the sorting counterexample and the [staircase construction](staircase.py). [six_rows.py](six_rows.py) covers six rows and any number of columns. It verifies the stabilizer counts, affine bounds and transfers on intervals of multiplicities. The two-choice examples with 51 and 180 students are synthetic. All four checks also run under `python -B -X utf8 checks/run_all.py pairs`.

## Reproducing capped observations

[observations.py](observations.py) tests all 41 blocking counts by multiplying contact polynomials, enumerates the 124 minimal cuts, and checks the queries on five partitions and three optional-route configurations. It also solves small adaptive and covering problems independently. Run from this directory under Python 3.10+ with assertions enabled.

```text
python -B -S -X utf8 observations.py
python -B -S -X utf8 observations.py --plan round-one --output first.json
python -B -S -X utf8 observations.py --output example.json
python -B -S -X utf8 observations.py --plan fixed-76 --output fixed76.json
python -B -S -X utf8 observations.py --plan fixed-77 --output fixed77.json
```

The script writes only new files. Each answer is 1 if every route was blocked, and 0 otherwise. The default 637-test file uses the sample partition from [forest.py](forest.py). For another partition supply `--answers` followed by the 37 digits in the order of the first file and use a new `--output` path. The two fixed plans work for all partitions. In each plan use a route test only if its required group, when present, is contained in the refusal set. The much larger fixed cost at cap 58 is counted analytically. No file of that length is produced.

## Capped vertex-cover queries on a tree

[tree_tests.py](tree_tests.py) builds every small labelled graph from its edges. It enumerates 74,880 refusal sets at sizes 1 through 4 of the address, verifies 54 schedules, and independently optimizes 20 small two-round strategies. It enumerates the entire family of optimal fixed lists for addresses of one or two bits, including the exceptional lists. It runs in the pairs suite.

```text
python -B -S -X utf8 tree_tests.py
python -B -S -X utf8 tree_tests.py --m 3 --answers 01 --output example.json
python -B -S -X utf8 tree_tests.py --m 10 --extra 0 --answers 01011 --output schedule.json
```

The number of initial answers sets the first batch size. The first list reads that many coordinates, starting at 1, with a reply of 1 for a vertex cover. The second list is conditional on the supplied bits. The first list is independent of their values. Use `--answers=` for a fixed list. The output includes every requested test, so allowing only a short first list can produce an exponentially large file. The examples above write 5 and 42 tests.

## Mean cost and a compulsory early test

[tree_mean.py](tree_mean.py) uses the tree generator in the same directory. It optimizes the fixed second list in each nonempty cell separately and weights that cost by the exact number of states. For address lengths 1 through 3 it compares 195,901 first lists after merging reversed answers and omitting constants and duplicate splits. The 59 attaining lists agree with the predicted first coordinates at each fixed length. No time or probability sampling enters the calculation.

It also solves 56 integer allocation problems, with arbitrary first-round partitions allowed, for address length at most 6. For the [compulsory early test](../proofs/mean.pdf) it replays all 2,048 trees on 34 vertices from their actual edges. One tree uses 5 tests, 127 use 74 and 1,920 use 75. The total is 153,403.

```sh
python -B -S -X utf8 tree_mean.py
```
