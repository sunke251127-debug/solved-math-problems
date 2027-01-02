<a name="solved-math-problems"></a>

# Solved math problems

**English** · [简体中文](README.zh-CN.md) · [Hexagonal systems](problems/hexagonal-forcing/README.md) · [Binary patterns and convolutions](#sharp-log-concavity-bounds-for-binary-patterns-and-convolutions) · [Refusal screening](problems/refusal-screening/README.md)

## How many people must be asked before an irreversible offer?

With at most $r$ fixed refusals and a feasible positive integer target $T$, the sharp worst-case cost of interleaving preliminary questions and binding offers is $r(T-1)$. The [Lean minimax theorem](problems/refusal-screening/formal/Audit.lean) uses abstract ordered certificates. The [assignment reduction](problems/refusal-screening/proofs/assignment.zh-CN.md) connects the game to ranked projects. With only two possible refusals, a single batch can cost exactly $T-1$ times as much as interleaving for $T\ge2$.

[All proofs](problems/refusal-screening/README.md) · [Exact batch costs](problems/refusal-screening/proofs/rounds.pdf) · [Ground sets and stability](problems/refusal-screening/proofs/setpairs.pdf) · [Small minimal hitting sets](problems/refusal-screening/proofs/hitsets.pdf) · [Finite certificates](problems/refusal-screening/checks/README.md)

[Exact union in rank three](problems/refusal-screening/proofs/split.pdf) · [中文证明](problems/refusal-screening/proofs/split-cn.pdf). If the minimum transversal size is $t\ge3$, $s\ge1$ and $b=\max(1,\lfloor(2s+7-t)/4\rfloor)$, the largest union of minimal transversals of size at most $t+s$ is $t+b+(s+2-b)(tb+\binom t2)$. The paper classifies all equality families and gives two proofs for $2s\ge t$. The general proof is computer-assisted. The [polynomial certificate](problems/refusal-screening/checks/split_symbolic.py) covers unbounded integer ranges. [Lean](problems/refusal-screening/formal/SplitMiddle.lean) proves the bound, construction and equality classification throughout $t=3$ or $2s\ge t$, including the entire previously open interval. It checks the arithmetic in the kernel. The proof for $t\ge4,\ t>2s$ uses separate certificates.

The manuscripts are available for review. The [weighted inequality for nested subspaces](problems/refusal-screening/proofs/hitsets.pdf) covers any finite chain and any field, assuming the two dimension orders in Section 6. It and the stronger ground-set threshold have written proofs outside the formal checks.

[Exact blocking-set union](problems/refusal-screening/proofs/above.pdf). For fixed $k\ge2$ with plans of size at most $k+1$, minimum blocking size $t$ sufficiently large and $1\le s\le t/k$, the maximum at budget $t+s$ is $t+k-1+(s+1)\binom{t+k-1}{k}$. For triples this holds for every $s\ge1,\ t\ge2s$ except $(t,s)=(2,1)$, where the answer is ten. For [three-layer directed paths](problems/refusal-screening/proofs/layers.pdf) the sharp bound at $s=1$ is $\max\{5t,4t+\lfloor t^2/4\rfloor\}$. At $s\ge2,\ t\ge500s$ the exact value is $(s+3)t+s\lfloor t^2/4\rfloor$. Section 7 gives an exact split formula at $s\ge t(t+1)$ and classifies all extremal route families for $t\ge6$, $s+3\ge13t^2/72+5t$. It gives their labelled count and a [linear-time recognition test](problems/refusal-screening/checks/recognize.py). A mixed construction requires a quadratic threshold with lower coefficient $0.053252\ldots$. The same extremizers give an [exact comparison of one list and two rounds of binary observations](problems/refusal-screening/checks/observations.py) in Theorem 7.11. For [a tree with vertex-cover number two](problems/refusal-screening/proofs/tree.pdf), the exact two-round cost with a limited first batch has a [Lean proof](problems/refusal-screening/formal/TreeTrade.lean). The [same exact cost](problems/refusal-screening/proofs/mean.pdf) holds in uniform mean and for [zero-error randomized strategies](problems/refusal-screening/formal/MeanCoins.lean) under both caps. [Lean proof for $s=0,1$](problems/refusal-screening/formal/RoutePeak.lean) · [Matching check](problems/refusal-screening/checks/ranked_check.py) · [Matching thresholds](problems/refusal-screening/checks/contacts.py) · [Lean criterion for mixed faults](problems/refusal-screening/formal/ArcCost.lean)

[Fixed end sizes](problems/refusal-screening/proofs/layers.pdf). With $a,b$ first and last places, the maximum number of pivotal **middle** vertices at budget $K$ is $\sum_{i=0}^{a-1}\sum_{j=0}^{b-1}(K-2i-2j)_+$ if $K\le8$, $K\ge2(a+b)-12$ or $\min(a,b)\le6$. Section 9 includes [finite checks](problems/refusal-screening/checks/fixed_ends.py) and a [certificate for six rows with arbitrary width](problems/refusal-screening/checks/six_rows.py). The Lean proofs give the [lower construction for all parameters and the upper bound](problems/refusal-screening/formal/CellUnconditional.lean) for $K\ge 2(a+b)-4$ and the [degree criterion](problems/refusal-screening/formal/CellMaximum.lean) for every budget.

For plans of size at most three, let $t$ be the minimum blocking size and $K\ge t$ the refusal budget. Section 3.1 bounds the gap above the explicit construction by the critical-case gap plus $2t(K-t)$. The [Lean proof](problems/refusal-screening/formal/TripleError.lean) works with the support of an actual critical subfamily. It includes [the lower bound](problems/refusal-screening/formal/TripleSharp.lean) and [bivariate interpolation](problems/refusal-screening/formal/PlanePairs.lean). The [spanning lemma](problems/refusal-screening/formal/PackSpan.lean) applies to every uniformity $k+1\ge2$ at positive slack.

## Minimum size for forcing a maximum independent set

For a hole-free hexagonal system with a perfect matching, how many hexagons are needed if the smallest subset that singles out a maximum independent set has size $k$? The exact threshold is

$$
H(1)=1,\qquad H(2)=13,\qquad H(k)=\left\lceil\frac{35k-17}{4}\right\rceil\quad (k\ge3).
$$

All larger sizes occur. The first improvement on $9k-5$ is **57 hexagons at $k=7$**. Lean verifies the threshold, the limit $35/4$ and the sharper minimum with a prescribed source/sink gap. [Lean also classifies all optimal shapes](problems/hexagonal-forcing/formal/SmallResult.lean) for $k=1,2,3,4$ with **1, 1, 4, 8 classes**. The [first pair with the same forcing polynomial](problems/hexagonal-forcing/formal/Collision.lean) occurs at $k=4$.

[Lean also determines the treewidth](problems/hexagonal-forcing/formal/TightWidth.lean). It is 2 for the single hexagon and 3 at every other minimum size. With one extra hexagon and $k\ge2$, width 3 is always attainable and width 4 is attainable exactly when $k\ge9$. The [joint classification](problems/hexagonal-forcing/notes/18-外层取等与树宽的联合分类.md) covers every size with the minimum number of exterior hexagons.

The complete Lean catalogues give [232 classes at $k=5$](problems/hexagonal-forcing/formal/Complete5.lean) and [167 at $k=7$](problems/hexagonal-forcing/formal/Complete7.lean). The first two frequencies [first fail to determine the full distribution at $k=6$](problems/hexagonal-forcing/formal/FirstFailure.lean). [A general count](problems/hexagonal-forcing/formal/ShapeNumber.lean) yields at least **1,029,193,452** noncongruent optimal shapes at $k=26$, each with 224 cells. The [same distribution at all admissible sizes](problems/hexagonal-forcing/formal/AllLengths.lean) occurs on [1,693,052,928 noncongruent optima for $k=46$](problems/hexagonal-forcing/formal/Equispectral.lean).

For $n>0$, the [secondary minimum at $k=4n+3$](problems/hexagonal-forcing/formal/JointRegular.lean) has a [complete path criterion](problems/hexagonal-forcing/formal/MinimumPath.lean). At $k=51$ at least **4,353,556,544** classes with the same forcing distribution achieve both minima. [Lean also proves that the spectrum is unique among all these joint minimizers](problems/hexagonal-forcing/formal/AllJoint.lean). [The next residue](problems/hexagonal-forcing/notes/26-一个余量的形状分类与次级极值.md) now has a [Lean path characterization](problems/hexagonal-forcing/formal/ExtraPath.lean) and $J(4n+4)=2J(4n+3)$ for $n>0$. [One coefficient determines the position of the unique eight-terminal region](problems/hexagonal-forcing/notes/27-位置分类与共同交点.md), yielding exactly $1+\lfloor n/2\rfloor$ spectra and a common irrational crossing. At $k=8$ the [80 joint optima](problems/hexagonal-forcing/notes/28-八阶联合最优形状的完整分类.md) are indexed by two finite lists and a choice of attachment, with [uniqueness proved in Lean](problems/hexagonal-forcing/formal/CompleteJoint8.lean).

Lean also proves that [all 2,101 shapes minimizing area at $k=8$](problems/hexagonal-forcing/notes/29-八阶全部最优形状的分类.md) split into [six matching-independent classes](problems/hexagonal-forcing/formal/Complete8.lean). Of these shapes, 1,188 have a hub and 913 have three six-terminal regions.

The [complete order-six classification](problems/hexagonal-forcing/formal/twelve/Complete6.lean) gives [4,309 optimal shapes](problems/hexagonal-forcing/notes/31-六阶的完整分类与多区域下界.md), including 11 with the minimum of 512 maximum independent sets. Requiring multiple regions raises that minimum to 2,080, attained by 125 shapes. This completes all four counts of shapes, secondary minima, joint minimizers and joint spectra through $k=9$.

For $k=4n+3+r\ge4$ and $0\le r<4$, [Lean proves the secondary minimum](problems/hexagonal-forcing/formal/twelve/GeneralJoint.lean) $J(k)=2^r a_n$, with $a_0=64$, $a_1=26880$, $a_{n+2}=416a_{n+1}-256a_n$. From $k=7$ the [nineteen local shapes](problems/hexagonal-forcing/notes/tiles19.svg), the shared ends and the number of 13-cell regions [characterize joint minimizers](problems/hexagonal-forcing/notes/32-所有余类的次级极值与十九种截短格形.md).

[Lean proves the two-moment reconstruction theorem](problems/hexagonal-forcing/formal/twelve/MomentLaw.lean) for all positive orders. Among joint minimizers, one mean can correspond to 1, 2 or 4 different distributions. The first ambiguity occurs at $k=17$ and the first four-way example at $k=26$. The [counts and sharp second-moment gap](problems/hexagonal-forcing/notes/33-联合最优谱的重构与二阶矩最小间隔.md) hold at every applicable order.

[Lean classifies the joint optima at orders nine and ten](problems/hexagonal-forcing/formal/twelve/JointWings.lean). The 364 classes at order nine split into groups of 234 and 130 with different forcing distributions. At ten the counts are 732 and 696. See [geometric certificates and tables](problems/hexagonal-forcing/notes/34-九阶与十阶的联合最优格形.md).

[The classification through order twelve](problems/hexagonal-forcing/formal/twelve/LongResult.lean) gives 651 joint optima at eleven, all with the same distribution. At twelve, the position of the extra unit splits the 5,592 classes into 3,694 with the unit at an end and 1,898 with it in the middle. [Proof and assembly counts](problems/hexagonal-forcing/notes/37-十一阶与十二阶的联合最优格形.md) give both directions of the classification.

[All 35,561 area minimizers at eleven](problems/hexagonal-forcing/notes/38-十一阶的全部最优形状与中央接口.md) split into 16 central configurations. Exactly 13,881 have two sources or two sinks at the center. The remaining 21,680 have opposite types, including all 651 joint minimizers. [Lean counts their two groups of 274 and 377](problems/hexagonal-forcing/formal/twelve/SharedResult.lean). [The regions and weights](problems/hexagonal-forcing/notes/39-匹配无关的区域与接口权重.md) are independent of the chosen perfect matching at every order.

[Three-way terminals in area minimizers](problems/hexagonal-forcing/notes/40-最优形状中三方共用端的完整参数表.md) first occur at order nine. Two can occur together from order fourteen in residue class 2 modulo 4, and three can never occur. A negative incidence is possible exactly when $k\ge10$ and $k\equiv2\pmod4$. The [Lean classification](problems/hexagonal-forcing/formal/twelve/TrineResult.lean) gives the complete set of triples of counts and central valency, with least period four starting at order fifteen.

At $k=9$ and 75 cells, [minimizers with a three-way terminal](problems/hexagonal-forcing/notes/41-九阶最优形状中三方共用端的全部全等类.md) form [exactly 5,561 congruence classes](problems/hexagonal-forcing/formal/twelve/NonaResult.lean). Lean verifies four families of sizes 1,022, 1,694, 1,809 and 1,036 and proves that every such shape has exactly one representative.

For every $k\ge 1$, [a negative incidence rules out every nonidentity grid symmetry](problems/hexagonal-forcing/formal/twelve/DuoChiral.lean). A unique marked contact fixes the 13-cell hub. At $k=10$ the [negative subclass](problems/hexagonal-forcing/notes/42-负权最优图的不对称性与十阶完整分类.md) gives [1,950 congruence classes](problems/hexagonal-forcing/formal/twelve/DuoResult.lean) or [3,900 classes under translations and rotations](problems/hexagonal-forcing/formal/twelve/SignedCount.lean). Both counts are proved in Lean. The [archive index](problems/hexagonal-forcing/data/negative_join.csv) also identifies each representative by coordinates.

At $k=9$, [all 75-cell minimizers](problems/hexagonal-forcing/notes/43-九阶最优形状的完整分类与三十二位判别.md) form [82,017 congruence classes](problems/hexagonal-forcing/formal/twelve/NineResults.lean). Exactly 154 have a mirror, 156 have a half-turn and 81,707 have trivial symmetry. With reflections excluded there are 163,880 classes. [A 32-bit label](problems/hexagonal-forcing/code/nine_id.py) distinguishes the oriented classes using moments of the cell centers.

For $k\ge 3$, [a minimizer with a $120^\circ$ rotation exists](problems/hexagonal-forcing/formal/twelve/SpinSpectrum.lean) exactly when $k\equiv 3,6\pmod{12}$. No minimizer in this range has a $60^\circ$ rotation. See [the proof for all orders](problems/hexagonal-forcing/notes/44-三重旋转对称的精确参数谱.md) and [coordinate generator](problems/hexagonal-forcing/code/threefold.py).

[A threefold minimizer with a reflection](problems/hexagonal-forcing/formal/twelve/DihedralSpectrum.lean) exists exactly at $k=3$ or $k\equiv6\pmod{24}$ in this range. [A chiral one](problems/hexagonal-forcing/formal/twelve/RotatingOnly.lean) exists at all the threefold orders except $3$. See [both proofs](problems/hexagonal-forcing/notes/45-三重旋转最优图的镜轴与手性.md) and [construct either type](problems/hexagonal-forcing/code/dihedral.py).

[The complete set of planar symmetry types](problems/hexagonal-forcing/notes/47-最优形状的平面对称类型与最小周期.md) has [least period 48 starting at order four](problems/hexagonal-forcing/formal/twelve/TypePeriod.lean). [Two perpendicular axes](problems/hexagonal-forcing/notes/46-双镜轴最优形状的模十六分类.md) require one of seven residues modulo 16, apart from the single cell. [Classifying the stabilizers inside the lattice isometry group](problems/hexagonal-forcing/notes/49-格等距群中稳定子的十种共轭类.md) gives [ten conjugacy classes](problems/hexagonal-forcing/formal/twelve/TenModels.lean), all present by order six.

At order 12, [five area trees](problems/hexagonal-forcing/notes/50-十二阶的五类有向区域树.md) reduce the symmetry problem to two families. Lean proves that [exactly 820 classes have a nonidentity symmetry](problems/hexagonal-forcing/formal/twelve/TwelveReport.lean). There are 489 half-turns, 73 colour-preserving reflections and 258 colour-exchanging reflections. The [four-arm atlas](problems/hexagonal-forcing/data/stars12.svg) shows all 55 stars.

[All five families](problems/hexagonal-forcing/notes/56-十二阶最优形状的完整计数.md) give [792,236 classes up to isometry](problems/hexagonal-forcing/formal/twelve/FullTwelve.lean), or 1,584,141 under translations and rotations. The counts include 32,110 [forks](problems/hexagonal-forcing/notes/54-十二阶叉形的三接口分类.md) and 645,927 [paths with an ordinary centre](problems/hexagonal-forcing/notes/55-十二阶两类路径与共同中心.md).

At order 16, [leaf counts](problems/hexagonal-forcing/notes/57-普通叶数恒等式与十六阶的十一种区域树.md) determine eleven rooted area trees. All eleven admit asymmetric realizations. Two also admit both a half-turn and a colour-exchanging reflection in separate examples. Lean verifies [all fifteen combinations](problems/hexagonal-forcing/notes/58-十六阶区域树与格点对称群的十五种组合.md) from [the coordinates](problems/hexagonal-forcing/data/sixteen.json) and [the classification theorem](problems/hexagonal-forcing/formal/twelve/FifteenPairs.lean) rules out every other combination. The [gallery](problems/hexagonal-forcing/data/sixteen.svg) gives one example per combination.

At order 10, the [32 weighted incidence trees](problems/hexagonal-forcing/notes/59-十阶最优图的三十二种带权区域树.md) have just 29 size and degree profiles. [One extra bit](problems/hexagonal-forcing/formal/twelve/ProfileTen.lean) separates all three ambiguous pairs. Lean proves the exact list of [39 tree and stabilizer pairs](problems/hexagonal-forcing/notes/60-十阶的三十九种树型与对称类型组合.md) with a [gallery of witnesses](problems/hexagonal-forcing/data/books10.svg).

[All 32 trees at order ten](problems/hexagonal-forcing/notes/102-十阶最优形状的完整计数.md) account for **2,210,800** congruence classes, or **4,421,076** with reflections distinguished. The [classification theorem](problems/hexagonal-forcing/formal/twelve/GableEnd.lean) counts 2,209,288 asymmetric classes. The other 1,512 have a half-turn (988), a colour-preserving mirror (47) or a colour-exchanging mirror (477). [Orders 1 through 12 together](problems/hexagonal-forcing/formal/twelve/AtlasWorld.lean) account for **3,127,437** classes.

For the [five ternary profiles](problems/hexagonal-forcing/notes/103-十阶三方端的五类读数与全部最短容错方案.md) at order ten, the [minimal fixed tests](problems/hexagonal-forcing/notes/104-原始读数的全部极小分组方案.md) and the [exact cost of repeated tests](problems/hexagonal-forcing/notes/105-重复读数的奇偶下界与精确容错代价.md) allow missing and erroneous readings. Under a uniform prior on congruence classes, every [minimum-mean policy](problems/hexagonal-forcing/notes/106-按最优形状均匀抽取时的最短识别树.md) starts at size 37 for the profiles and size 64 for the full tree.

The [orders with ambiguous grouping](problems/hexagonal-forcing/notes/93-五臂构造与分组歧义的全部阶数.md) from the full directed sizes are exactly 38 and $46+4n$ for $n\ge0$. The counts of groupings and of excess profiles have [least quasiperiods 16 and 240](problems/hexagonal-forcing/notes/100-全部三方端分组与差额表的最小拟周期.md). Lean covers the necessary geometric conditions and the arithmetic models. Realizability for unbounded sizes also uses geometric proofs with finite computational certificates.

Group the three directed side sizes at each terminal shared by three regions. The first order where the complete histogram fails to recover these groups is [38](problems/hexagonal-forcing/notes/90-三方端读数分组的首次歧义.md). [Two 329-cell examples](problems/hexagonal-forcing/data/split38.json) have the same multiset of 94 sizes but different groupings and different numbers of maximum independent sets. See the [sharp threshold](problems/hexagonal-forcing/formal/twelve/SplitCollision.lean) and the [exact spectrum of the uncancelled counts](problems/hexagonal-forcing/notes/87-互补差额的精确参数谱.md).

For every positive order, the junction profile and lattice stabilizer together give [23 possible signatures](problems/hexagonal-forcing/notes/62-联合分类的二十三种标签和精确周期.md) across all orders. With a three-way junction, nontrivial symmetry occurs in exactly [five families](problems/hexagonal-forcing/notes/61-三方共用端与对称性的五族例外.md). A [minimum gallery](problems/hexagonal-forcing/notes/63-完整图册的最少阶数和最小总面积.md) uses [1,712 cells](problems/hexagonal-forcing/data/joint_gallery.svg), and four distinct orders suffice to see every signature.

For order two and above, [seven patterns](problems/hexagonal-forcing/data/room_windows.svg) identify every terminal from one ring of neighbours. The [recognition theorem](problems/hexagonal-forcing/notes/64-七种端形与一圈邻格识别.md) and [exact arity counts](problems/hexagonal-forcing/notes/65-正缺陷区域的端数与三类端的联合分布.md) apply to all optima. At order ten, [six fixed side counts](problems/hexagonal-forcing/notes/67-十阶带权树的单侧格数与最少测量.md) recover the weighted tree.

From the cells of any optimum of order at least three, [recover the weighted tree](problems/hexagonal-forcing/notes/68-从格子恢复单侧格数和有符号区域树.md) and [decode six parameters](problems/hexagonal-forcing/notes/69-单侧格数的六个参数与最小权重.md) from the side counts. At order ten, [adaptive queries](problems/hexagonal-forcing/notes/70-十阶区域树的最优自适应识别.md) need five counts in the worst case. [All 574 minimal fixed tests](problems/hexagonal-forcing/notes/73-十阶固定测量的全部极小方案与容错界.md) are known. Tolerating a missing answer takes ten queries and correcting one unknown error takes seventeen. At every order $14+4n$ with $n\ge0$, [two distinct pairs of trees](problems/hexagonal-forcing/notes/71-相同单侧格数分布的无穷多对最优图.md) have identical side counts within each pair.

For $k\ge3$, [the labelled simple graph of regions](problems/hexagonal-forcing/notes/74-从带格数的普通区域图恢复全部边权.md) determines every incidence weight. The directed side counts alone determine the tree for every optimum [exactly at orders](problems/hexagonal-forcing/notes/76-单侧格数能唯一恢复区域树的全部阶数.md) $3,\ldots,13,15,16,19,20,23$. These orders have [134 distinct weighted trees](problems/hexagonal-forcing/notes/75-可重构各阶的带权区域树完整分类.md). [Eight fixed counts](problems/hexagonal-forcing/notes/77-一百三十四种区域树的最少固定测量.md) identify both the order and the tree. There are eleven shortest choices. For [any subset of these orders](problems/hexagonal-forcing/notes/78-任意阶数组合的固定测量和最小障碍.md), eight queries are necessary exactly when the subset includes both 10 and 13.

For joint optimizers at fixed $k$, [one count suffices](problems/hexagonal-forcing/formal/twelve/BottomLaw.lean) to recover the entire forcing distribution. The [decoder](problems/hexagonal-forcing/code/bottom_counts.py) takes the number of maximum independent sets with forcing number $k$.

[Exact spacing and equality cases](problems/hexagonal-forcing/notes/36-最低项最小间隔与取等对.md) give the [sharp recovery threshold](problems/hexagonal-forcing/formal/twelve/StepLaw.lean) for a noisy count. At order 17 an error of 63 is safe and an error of 64 can be ambiguous.

[Proof guide and example](problems/hexagonal-forcing/README.md) · [Paper, Chinese PDF](problems/hexagonal-forcing/output/pdf/六角系统中最大独立集强迫数的精确极值.pdf) · [Lean theorem](problems/hexagonal-forcing/formal/Direct.lean) · [GitHub checks](https://github.com/sunke251127-debug/solved-math-problems/actions/workflows/hexagonal-forcing.yml)

---

# Sharp log-concavity bounds for binary patterns and convolutions

**English** · [简体中文](README.zh-CN.md) · [Proof guide](problems/binary-pattern-log-concavity/two-run/README.md) · [Results index (中文)](problems/binary-pattern-log-concavity/RESULTS.md) · [Lean theorems and tests](problems/binary-pattern-log-concavity/Lean/README.md) · [Contributions and sources](CONTRIBUTIONS.md)

**Start with one word.** In `1011`, the first two symbols give `10` and the last three give `011`. The two occurrences share a position and score two points. [Count with a path and a subset](problems/binary-pattern-log-concavity/matchings.md) · [Fibonacci bound](#ronova) · [Worked examples](#examples) · [Reproduce the checks](#reproduce)

In binary words ending in 1, pair $10$ or $01$ with a pattern $0^a1^b$ or $1^a0^b$ of length at least 3, with $a,b\ge1$. Count all hits, including overlaps. Each occurrence of the longer pattern multiplies the weight by $z\ge0$. Let $b_{n,k}$ be the total weight at length $n$ and score $k$. For scores $k\ge K$, we seek the **best uniform lower bound** on the scaled gap

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)
\qquad (k\ge K\ge1,\ b_{n,k}>0).
$$

<a name="highlights"></a>

## Main results

| Scope | Sharp result | Proof |
|---|---|---|
| [All extra lengths and orientations](#joint-lengths) | The two-term formula holds at all cutoffs through **$\zeta=4.413436\ldots$**. All infima and minimizers are known for $0\le z\le9/2$. | [Proof](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) · [decisive column in Lean](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean) |
| [Original pair $10,011$](problems/binary-pattern-log-concavity/proof.en.md#all-cutoffs) | **$1-j/F_{j+3}^2$** for the first odd $j\ge K$. Every finite gap is strictly larger. The first values are $8/9,\ 61/64,\ 436/441$. | [Lean](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [extremizers](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffExtremizers.lean) |
| [Entire weight axis](#global-activity) | For fixed minimum pattern length and cutoff, one finite set of pattern lengths and scores suffices for all $z\ge0$. Switches have at most one accumulation point. | [Global proof](problems/binary-pattern-log-concavity/two-run/global-activity.md) · [Tail bound](problems/binary-pattern-log-concavity/two-run/global-tail.md) |
| [Every sufficiently long row](#eventual) | **Any cutoff and weight**. One polynomial root decides strict log-concavity. The limiting endpoint changes status once per minimum pattern length. | [Proof](problems/binary-pattern-log-concavity/two-run/envelope-eventual.md) · [Lean switch](problems/binary-pattern-log-concavity/Lean/Patterns/EventualSwitch.lean) |
| [Relative log-concavity](problems/binary-pattern-log-concavity/two-run/tilts.md) | For two finite positive references with convex adjacent ratios in both directions including natural zeros, one positive tilt replaces both arbitrary truncations. For positive Bessel shapes and scales preservation holds exactly for $a=b\ge3/2,\ t=s$. | [Classification](problems/binary-pattern-log-concavity/two-run/bessel.md) · [Lean scope](CONTRIBUTIONS.md#tilts) · [One-sided comparison](problems/binary-pattern-log-concavity/two-run/review.md#r3) |
| [Convolution](problems/binary-pattern-log-concavity/two-run/power-convolution.md) | The exact range of the two factorial exponents is **$[0,1]^2$**. A common scaled lower bound in $[0,1]$ survives addition of independent scores. | [Lean equivalence](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerSharp.lean) · [coefficient bounds](problems/binary-pattern-log-concavity/Lean/Patterns/ConvSum.lean) |

[**Contribution review in 17 topics**](CONTRIBUTIONS.md#section-review)　See [uniform sufficiency at the endpoint](problems/binary-pattern-log-concavity/two-run/review.md#r1), [one finite table for all weights](problems/binary-pattern-log-concavity/two-run/review.md#r2) and [simultaneous removal of both truncations](problems/binary-pattern-log-concavity/two-run/review.md#r3).

[**Exact calculator**](problems/binary-pattern-log-concavity/two-run/sharp_bound.py) · [Example commands](problems/binary-pattern-log-concavity/two-run/envelope.md#checks) · [Nested patterns](problems/binary-pattern-log-concavity/RESULTS.md#multiple) · [Arbitrary pattern sets](problems/binary-pattern-log-concavity/two-run/bulk-laws.md) · [Critical weights](problems/binary-pattern-log-concavity/two-run/activity.md) · [All results and proof status](problems/binary-pattern-log-concavity/RESULTS.md) · [Reproduction and audit](problems/binary-pattern-log-concavity/RESULTS.md#verify)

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
