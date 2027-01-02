# How many hexagons force $k$ choices?

[中文结果与复核](RESULTS.md) · [Paper in Chinese, PDF](output/pdf/六角系统中最大独立集强迫数的精确极值.pdf) · [Proof in Markdown](论文.md) · [Lean proof](formal/README.md) · [Prior work](notes/03-文献查新.md)

For a maximum independent set $I$ of a graph $G$, a forcing set is a subset of $I$ contained in no other maximum independent set. Let $f(G)$ be the minimum size over **all** $I$ and their forcing sets. We consider finite, connected, hole-free patches of the hexagonal tiling with a perfect matching. The graph consists of the vertices and edges of the cells. Only membership in the independent set is prescribed.

## Exact minimum

Let $H(k)$ be the fewest hexagons in a patch with $f(G)=k$. For positive integers $k$,

$$
H(1)=1,\qquad H(2)=13,\qquad H(k)=\left\lceil\frac{35k-17}{4}\right\rceil \quad(k\ge3).
$$

Every integer size at least $H(k)$ occurs. For $k\ge3$ the four successive increments starting at $k=3$ are $9,9,9,8$, repeated indefinitely. Thus $H(k+4)=H(k)+35$ and $H(k)/k\to35/4$.

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $H(k)$ | 1 | 13 | 22 | 31 | 40 | 49 | **57** | 66 | 75 | 84 | 92 | 101 |

![Two 22-hexagon patches joined by a 13-hexagon patch. The two shared sides are highlighted.](figures/chain57.svg)

**The first saving occurs at $k=7$.** The two 22-cell pieces need at least three pins each. Even with the states at both seams fixed, the middle piece needs one more. Pinning seven source components suffices. The resulting 57-cell system has 208 vertices, 264 edges and 26,880 maximum independent sets. Exactly 504 of the sets have forcing number seven. [Lean checks every coefficient and the original coordinates](formal/SpecLine7.lean). [Coordinates, maximum sets and forcing certificates](data/certificate7.json.gz) · [Lean witness](formal/Bridge57.lean)

## Why the bound is sharp

A maximum independent set chooses one end of each edge in a perfect matching. Edges between pairs impose implications. After contracting strongly connected components, solutions are monotone binary states on a poset. To force a state, pin its minimal ones and maximal zeros.

The source and sink components, together with the remaining connected regions, form an incidence tree. Charging boundary vertices to the terminal components and expanding each remaining region by one layer gives an exact area identity. The cheapest four-terminal region has a small, rigid order. Its ability to change the forcing cost at both sources at once limits how many such regions can appear. Sections 2–10 give the lower bound. Sections 11–14 construct a chain whose area meets it for every parameter.

A second counting argument in sections 36–38 also accounts for surplus terminals. If $s,t$ are the source and sink counts and $0\le d\le k-2$, the minimum subject to $f(G)\ge k$ and $s+t\ge2k+d$ is

$$
H(k-d)+13d.
$$

The same minimum holds with the condition $|s-t|\ge d$ in place of the condition on the sum. A single construction has $s=f(G)=k$, $t=k+d$ and every cell on the outside. [Proof notes](notes/15-源汇约束与稳定性.md) · [Lean theorem](formal/Offset.lean) · [Coordinates](code/offset.py)

## Which shapes attain the minimum?

Up to translation, rotation and reflection, the numbers of optimal shapes for $k=1,2,3,4$ are **1, 1, 4, 8**. [Lean proves coverage and uniqueness](formal/SmallResult.lean). Among the optimal shapes, the least numbers of maximum independent sets are **2, 12, 44, 128**, attained by [1, 1, 1, 3 classes](formal/JointTables.lean).

At $k=4$ two distinct optimal shapes first share a forcing polynomial, $30X^4+62X^5+34X^6+2X^7$. [This pair is unique at that size](formal/Collision.lean). The coefficient of $X^j$ counts maximum independent sets whose smallest forcing subset has size $j$. [Full table and proof guide, in Chinese](notes/17-最优形状与强迫谱的形式化.md)

The [complete classification for $k=5$](formal/Complete5.lean) has **232** classes and [the one for $k=7$](formal/Complete7.lean) has **167**. The two minima for the number of maximum independent sets are 256 and 26,880, attained by 4 and 17 classes. The [36 and 10 full distributions](formal/SharpFibre.lean) have largest groups of 42 and 28 classes, respectively. The first two frequencies determine the entire distribution through $k=5$. [This first fails at $k=6$ and holds again at $k=7$](formal/FirstFailure.lean). [Proof and finite tests](notes/20-五阶和七阶的完整分类.md)

[Shape counts at all orders](formal/ShapeNumber.lean) satisfy $N(4n+3+r)\ge\lceil 9\cdot21^n\binom{n+r}{n}/2\rceil$ for $n\ge1$ and $0\le r\le3$. In particular, at $k=26$ there are [at least 1,029,193,452 noncongruent optima with 224 cells](formal/WordPower.lean). The [proof guide](notes/21-最优形状数的统一上下界.md) includes a binomial upper bound and the exact scope of the finite comparisons.

[One full forcing distribution](formal/AllLengths.lean) is realized at every admissible size. At minimum size, [a family with exactly classified congruences](formal/Equispectral.lean) gives at least $6^{\lfloor(k-3)/4\rfloor}$ noncongruent optima **with the very same coefficients** for each $k\ge7$. At $k=46$ the family has 1,693,052,928 classes on 399 cells. [Proof guide and independent tests](notes/22-最优链的完整强迫谱与同谱形状.md)

[The general secondary minimum](formal/twelve/GeneralJoint.lean) counts maximum independent sets among the shapes of least area. Write $k=4n+3+r$ with $0\le r\le3$. For $k\ge4$ it is $J(k)=2^r a_n$, where $a_0=64$, $a_1=26880$ and $a_{n+2}=416a_{n+1}-256a_n$. For $k\ge7$, [nineteen local shapes](notes/tiles19.svg), the types of the shared ends and the number of 13-cell regions give a [necessary and sufficient criterion](notes/32-所有余类的次级极值与十九种截短格形.md). Any optimal system with a positive regional defect has strictly more than $649J(k)/362$ maximum independent sets for $k\ge3$.

For $n\ge1$, the [first path theorem](formal/MinimumPath.lean) specializes this criterion to $k=4n+3$. At $k=51$, at least 4,353,556,544 classes simultaneously attain both minima and share all coefficients. [Integer proof](notes/23-联合最优图的整数递推与路径判据.md)

[Every joint minimizer at $k=4n+3$ for $n>0$ shares the entire distribution](formal/AllJoint.lean). For all positive orders, [two moments determine the entire distribution](formal/twelve/MomentLaw.lean) among joint minimizers. For $k\ge7$ two readings give the same distribution exactly when they agree up to reversal. The [sharp count and separation formulas](notes/33-联合最优谱的重构与二阶矩最小间隔.md) give the number of distributions with each mean and the smallest possible difference between second factorial moments at a common mean. The [order-17 pair](formal/Pair17.lean) attains this gap of 262,144.

[Classifying the joint minima at orders 9 and 10](formal/twelve/JointWings.lean) gives 364 and 1,428 congruence classes. The two spectra at each order account for 234 and 130 classes at nine, then 732 and 696 at ten. The [proof and tables](notes/34-九阶与十阶的联合最优格形.md) include a [coordinate crosswalk](data/wing_join.csv).

[At orders 11 and 12](formal/twelve/LongResult.lean) there are 651 and 5,592 joint minima. All 651 share a spectrum. At twelve the end and middle positions give 3,694 and 1,898 classes respectively. See the [local inequalities and counts](notes/37-十一阶与十二阶的联合最优格形.md) and [archive index](data/long_join.csv).

[The full area catalogue at eleven](notes/38-十一阶的全部最优形状与中央接口.md) has [35,561 classes](formal/twelve/WideResult.lean), partitioned by the central shape and the two contacts into 16 groups. Of these shapes 13,881 have equal central source/sink types and 21,680 have opposite types. The [joint minimizers](formal/twelve/SharedResult.lean) occupy just two groups in the latter set, with 274 and 377 classes respectively. The [regions, projections and weights](notes/39-匹配无关的区域与接口权重.md) do not depend on which perfect matching is used.

[Three-way terminals in area minimizers](notes/40-最优形状中三方共用端的完整参数表.md) first occur at order nine. Two can occur together from order fourteen in residue class 2 modulo 4, and three can never occur. A negative incidence is possible exactly when $k\ge10$ and $k\equiv2\pmod4$. The [Lean classification](formal/twelve/TrineResult.lean) gives the complete set of triples of counts and central valency, with least period four starting at order fifteen. The [twelve coordinate sets](data/junctions) generate infinite families under a 35-cell attachment. [Python and C++](code/lean_junctions.py) cross-check their counts.

At $k=9$ and 75 cells, [minimizers with a three-way terminal](notes/41-九阶最优形状中三方共用端的全部全等类.md) form [exactly 5,561 congruence classes](formal/twelve/NonaResult.lean). Lean verifies four families of sizes 1,022, 1,694, 1,809 and 1,036 and proves that every such shape has exactly one representative. A [row index](data/pivot_join.csv) connects these representatives to the coordinate archive.

For every $k\ge 1$, [a negative incidence rules out every nonidentity grid symmetry](formal/twelve/DuoChiral.lean). A unique marked contact fixes the 13-cell hub. At $k=10$ the [negative subclass](notes/42-负权最优图的不对称性与十阶完整分类.md) gives [1,950 congruence classes](formal/twelve/DuoResult.lean) or [3,900 classes under translations and rotations](formal/twelve/SignedCount.lean). Both counts are proved in Lean. The [archive index](data/negative_join.csv) also identifies each representative by coordinates.

At $k=9$, [all 75-cell minimizers](notes/43-九阶最优形状的完整分类与三十二位判别.md) form [82,017 congruence classes](formal/twelve/NineResults.lean). Exactly 154 have a mirror, 156 have a half-turn and 81,707 have trivial symmetry. With reflections excluded there are 163,880 classes. [A 32-bit label](code/nine_id.py) distinguishes the oriented classes using moments of the cell centers.

For $k\ge 3$, [a minimizer with a $120^\circ$ rotation exists](formal/twelve/SpinSpectrum.lean) exactly when $k\equiv 3,6\pmod{12}$. No minimizer in this range has a $60^\circ$ rotation. See [the proof for all orders](notes/44-三重旋转对称的精确参数谱.md) and [coordinate generator](code/threefold.py).

[A threefold minimizer with a reflection](formal/twelve/DihedralSpectrum.lean) exists exactly at $k=3$ or $k\equiv6\pmod{24}$ in this range. [A chiral one](formal/twelve/RotatingOnly.lean) exists at all the threefold orders except $3$. See [both proofs](notes/45-三重旋转最优图的镜轴与手性.md) and [construct either type](code/dihedral.py).

[The complete set of planar symmetry types](notes/47-最优形状的平面对称类型与最小周期.md) has [least period 48 starting at order four](formal/twelve/TypePeriod.lean). [Two perpendicular axes](notes/46-双镜轴最优形状的模十六分类.md) require one of seven residues modulo 16, apart from the single cell. [Classifying the stabilizers inside the lattice isometry group](notes/49-格等距群中稳定子的十种共轭类.md) gives [ten conjugacy classes](formal/twelve/TenModels.lean), all present by order six.

[Distinguishing the two kinds of reflection](notes/48-保色镜轴和换色镜轴的精确分类.md) moves the first periodic order from four to five. Two optimal systems, even at different orders, have [conjugate stabilizers](formal/twelve/GridEquivalence.lean) exactly when all four entries of their label agree. See the [earliest examples](data/stabilizers.svg), [coordinate generator](code/lattice_types.py) and [census](data/grid_types.json). The census finds 3,340 nontrivial stabilizers among 3,127,437 shapes. The per-type frequencies are computational.

At order 12, [five area trees](notes/50-十二阶的五类有向区域树.md) reduce the symmetry problem to two families. Lean proves that [exactly 820 classes have a nonidentity symmetry](formal/twelve/TwelveReport.lean). There are 489 half-turns, 73 colour-preserving reflections and 258 colour-exchanging reflections. The [four-arm atlas](data/stars12.svg) shows all 55 stars.

The [four-arm family](notes/51-四臂星形的五十五个全等类.md) and the [eight-port middle family](notes/52-十二阶的全部对称形状.md) contain 55 and 114,144 classes, respectively. Together they give 228,067 classes when reflections are excluded. An [independent cut test](notes/53-截短图的识别与断点核查.md) compares the exact coordinates against both archives. Its [five numerical profiles](data/cuts12.json) are computational.

[All five families](notes/56-十二阶最优形状的完整计数.md) give [792,236 classes up to isometry](formal/twelve/FullTwelve.lean), or 1,584,141 under translations and rotations. The counts include 32,110 [forks](notes/54-十二阶叉形的三接口分类.md) and 645,927 [paths with an ordinary centre](notes/55-十二阶两类路径与共同中心.md).

At order 16, [leaf counts](notes/57-普通叶数恒等式与十六阶的十一种区域树.md) determine eleven rooted area trees. All eleven admit asymmetric realizations. Two also admit both a half-turn and a colour-exchanging reflection in separate examples. Lean verifies [all fifteen combinations](notes/58-十六阶区域树与格点对称群的十五种组合.md) from [the coordinates](data/sixteen.json) and [the classification theorem](formal/twelve/FifteenPairs.lean) rules out every other combination. The [gallery](data/sixteen.svg) gives one example per combination.

At order 10, the [32 weighted incidence trees](notes/59-十阶最优图的三十二种带权区域树.md) have just 29 size and degree profiles. [One extra bit](formal/twelve/ProfileTen.lean) separates all three ambiguous pairs. Lean proves the exact list of [39 tree and stabilizer pairs](notes/60-十阶的三十九种树型与对称类型组合.md) with a [gallery of witnesses](data/books10.svg).

[All 32 trees at order ten](notes/102-十阶最优形状的完整计数.md) account for **2,210,800** congruence classes, or **4,421,076** with reflections distinguished. The [classification theorem](formal/twelve/GableEnd.lean) counts 2,209,288 asymmetric classes. The other 1,512 have a half-turn (988), a colour-preserving mirror (47) or a colour-exchanging mirror (477). [Orders 1 through 12 together](formal/twelve/AtlasWorld.lean) account for **3,127,437** classes.

For the [five ternary profiles](notes/103-十阶三方端的五类读数与全部最短容错方案.md) at order ten, the [minimal fixed tests](notes/104-原始读数的全部极小分组方案.md) and the [exact cost of repeated tests](notes/105-重复读数的奇偶下界与精确容错代价.md) allow missing and erroneous readings. Under a uniform prior on congruence classes, every [minimum-mean policy](notes/106-按最优形状均匀抽取时的最短识别树.md) starts at size 37 for the profiles and size 64 for the full tree.

The [orders with ambiguous grouping](notes/93-五臂构造与分组歧义的全部阶数.md) from the full directed sizes are exactly 38 and $46+4n$ for $n\ge0$. The counts of groupings and of excess profiles have [least quasiperiods 16 and 240](notes/100-全部三方端分组与差额表的最小拟周期.md). Lean covers the necessary geometric conditions and the arithmetic models. Realizability for unbounded sizes also uses geometric proofs with finite computational certificates.

Group the three directed side sizes at each terminal shared by three regions. The first order where the complete histogram fails to recover these groups is [38](notes/90-三方端读数分组的首次歧义.md). [Two 329-cell examples](data/split38.json) have the same multiset of 94 sizes but different groupings and different numbers of maximum independent sets. See the [sharp threshold](formal/twelve/SplitCollision.lean) and the [exact spectrum of the uncancelled counts](notes/87-互补差额的精确参数谱.md).

For every positive order, the junction profile and lattice stabilizer together give [23 possible signatures](notes/62-联合分类的二十三种标签和精确周期.md) across all orders. With a three-way junction, nontrivial symmetry occurs in exactly [five families](notes/61-三方共用端与对称性的五族例外.md). A [minimum gallery](notes/63-完整图册的最少阶数和最小总面积.md) uses [1,712 cells](data/joint_gallery.svg), and four distinct orders suffice to see every signature.

For order two and above, [seven patterns](data/room_windows.svg) identify every terminal from one ring of neighbours. The [recognition theorem](notes/64-七种端形与一圈邻格识别.md) and [exact arity counts](notes/65-正缺陷区域的端数与三类端的联合分布.md) apply to all optima. At order ten, [six fixed side counts](notes/67-十阶带权树的单侧格数与最少测量.md) recover the weighted tree.

From the cells of any optimum of order at least three, [recover the weighted tree](notes/68-从格子恢复单侧格数和有符号区域树.md) and [decode six parameters](notes/69-单侧格数的六个参数与最小权重.md) from the side counts. At order ten, [adaptive queries](notes/70-十阶区域树的最优自适应识别.md) need five counts in the worst case. [All 574 minimal fixed tests](notes/73-十阶固定测量的全部极小方案与容错界.md) are known. Tolerating a missing answer takes ten queries and correcting one unknown error takes seventeen. At every order $14+4n$ with $n\ge0$, [two distinct pairs of trees](notes/71-相同单侧格数分布的无穷多对最优图.md) have identical side counts within each pair.

For $k\ge3$, [the labelled simple graph of regions](notes/74-从带格数的普通区域图恢复全部边权.md) determines every incidence weight. The directed side counts alone determine the tree for every optimum [exactly at orders](notes/76-单侧格数能唯一恢复区域树的全部阶数.md) $3,\ldots,13,15,16,19,20,23$. These orders have [134 distinct weighted trees](notes/75-可重构各阶的带权区域树完整分类.md). [Eight fixed counts](notes/77-一百三十四种区域树的最少固定测量.md) identify both the order and the tree. There are eleven shortest choices. For [any subset of these orders](notes/78-任意阶数组合的固定测量和最小障碍.md), eight queries are necessary exactly when the subset includes both 10 and 13.

[Look up a drawing or decode eight counts](code/region_graph.py) using the [134-row index](data/region_graph.json). For example, `python3 -S code/region_graph.py --example 23 6` prints axial coordinates. [Choose a shortest list of queries](code/order_subsets.py) with `python3 -S code/order_subsets.py --orders 3 7 8 12 15 20`. Add `--known` if the order is supplied at the decoding step.

A [single count determines the whole frequency table](formal/twelve/BottomLaw.lean) for joint optima of any fixed positive order. Count just the maximum independent sets with forcing number $k$. The [decoder](code/bottom_counts.py) recovers both the table and, for $k\ge7$, the path reading up to reversal. See [the proof and all extremal readings](notes/35-最低项重构与两个极值.md).

The [sharp spacing theorem](formal/twelve/StepLaw.lean) classifies every closest pair of attainable counts and gives the exact tolerance for integer errors. At order 17 the minimum distance is 128. The [decoder with an error bound](code/bottom_steps.py) recovers one table with a guaranteed error at most 63. See [the formula and equality cases](notes/36-最低项最小间隔与取等对.md).

[One extra unit](notes/26-一个余量的形状分类与次级极值.md) gives three region profiles for every optimum at $k=4n+4$, $n>0$. Lean proves [$J(4n+4)=2a_n$](formal/JointExtra.lean) for $n\ge0$ and the [complete path criterion](formal/ExtraPath.lean) for $n>0$.

[Recover the exceptional region from one coefficient](notes/27-位置分类与共同交点.md). For $n>0$ there are [exactly $1+\lfloor n/2\rfloor$ joint spectra](formal/ExtraT.lean) at $k=4n+4$. Any two distinct ones meet on the positive axis at [exactly 1 and a common irrational number near 0.30053222](formal/PositiveOrder.lean).

At $k=8$ the [80 joint optima](formal/CompleteJoint8.lean) admit [two complete parameterizations](notes/28-八阶联合最优形状的完整分类.md). The 48 and 32 possible placements give distinct shapes. See the [coordinate index](data/plans8.csv).

[All 2,101 optimal shapes at order eight](notes/29-八阶全部最优形状的分类.md) now have a [Lean classification](formal/Complete8.lean). Exactly 1,188 use a hub and 913 have three six-terminal regions. The six geometric types are independent of the choice of perfect matching. The [assembly index](data/assembly8.csv) links every attachment to the coordinates.

The [complete order-six classification](formal/twelve/Complete6.lean) gives **4,309** classes, with 128, 1,048 and 3,133 on one, two and three regions. [The 11 minimizers of $J(6)=512$](notes/31-六阶的完整分类与多区域下界.md) share one forcing polynomial. Among shapes with at least two regions the minimum is **2,080**, achieved by exactly 125 classes. This completes the Lean counts of shapes, joint optima and joint spectra for $1\le k\le8$.

## Outer area and treewidth

At least $H(k)$ hexagons touch the exterior. If exactly $H(k)$ do, then [the possible numbers of interior hexagons](formal/OuterExact.lean) are all integers from zero through

$$
B(k)=\max(0,\lfloor(k-5)/4\rfloor)+\mathbf{1}_{\{10,12\}}(k).
$$

[The original graph has treewidth](formal/TightWidth.lean) 4 whenever this minimum outer layer surrounds at least one interior hexagon. At the minimum total area the treewidth is 2 for $k=1$ and 3 for $k\ge2$. For **one extra hexagon** and $k\ge2$, width 3 always occurs and width 4 first occurs at $k=9$. [These are the only possibilities](formal/ExactWidth.lean).

Even without a perfect matching, [the treewidth is at most $3+c$](formal/ClusterWidth.lean), where $c$ is the size of the largest edge-connected cluster of interior hexagons, or zero if none exist. [Proof and references in Chinese](notes/18-外层取等与树宽的联合分类.md).

## Verification

- [`Hex.Honey.answer`](formal/Direct.lean) starts from finite cell sets and maximum independent sets. [`main_result`](formal/Exact.lean) and [`limit`](formal/Asymptotic.lean) give the period and limit. [Run the 18,448-module Lean check and fresh kernel replay](formal/README.md).
- With Python 3.10+ and the standard library, `python3 code/chain.py 7 --spectrum` reconstructs the example and its histogram. [The direct vertex-level checker](code/independent.py) also verifies it without contracting matching edges.
- [A memoized algorithm](code/frontier.py) computes the full forcing histogram from coordinates. Try `python3 code/frontier.py --chain 100` or `python3 code/frontier.py --offset 10 8`. [Lean verifies the recurrence](formal/FrontRecur.lean) and [checks finite certificates from coordinates](formal/SpectrumCheck.lean). The [Python and C++ comparisons](notes/16-强迫谱的状态压缩算法.md) provide additional tests.
- The coordinate catalogue through $k=12$ lists 3,127,437 optimal shapes up to translation, rotation and reflection. [The combined count in Lean](formal/twelve/AtlasWorld.lean) is independent of the coordinate files. [Scope and method](notes/12-最优形状的树上分类.md) · [Offline viewer, download the raw HTML](图册.html) · [Reproduction commands](RESULTS.md)
- The general minimum number of maximum independent sets uses a separate [computer-assisted proof](notes/11-最优规模下的最大独立集最少数.md). It is independent of the proof of $H(k)$.

## Background

Larson and Van Cleemput asked whether a perfect matching guarantees forcing number one in a benzenoid and discussed realizability of larger forcing numbers in [Forcing Independence, pp. 474–475](https://hrcak.srce.hr/file/166555#page=6). Their Table 2 already reports the unrestricted counts at 13 and 14 hexagons. The normal-component digraph has precedents in [Bo and Chen, 2010](https://match.pmf.kg.ac.rs/electronic_versions/Match64/n2/match64n2_497-511.pdf#page=5). The [literature comparison](notes/03-文献查新.md) records the scope and limitations of the search.
