# 研究结果与证明索引

[中文首页](../../README.zh-CN.md) · [English](../../README.md) · [中文导读](two-run/overview.zh-CN.md) · [English guide](two-run/README.md) · [Lean 定理与测试](Lean/README.md) · [文献对照](two-run/PRIOR_ART.md) · [多人拒绝](../refusal-screening/RESULTS.md)

[一般三元超图的精确式](../refusal-screening/proofs/split-cn.pdf) · [英文证明](../refusal-screening/proofs/split.pdf)　若最小横截数 $t\ge3$、余量 $s\ge1$，取 $b=\max(1,\lfloor(2s+7-t)/4\rfloor)$，则所有大小至多 $t+s$ 的极小横截集并集的最大值为 $t+b+(s+2-b)(tb+\binom t2)$。[Lean](../refusal-screening/formal/SplitAll.lean) 对全部这些参数证明了最大值公式、最优整数的唯一性、可达性和取等充要条件。全参数证明使用计算机辅助，[无界整数区域的多项式比较](../refusal-screening/formal/SplitReplays.lean)和[有权重上限时的有限检查](../refusal-screening/formal/SplitHighFinite.lean)均由内核验证。英文稿推论 2.3 的有标号计数另有书面证明。

**调剂中的多人拒绝问题**　[英文与中文证明索引](../refusal-screening/RESULTS.md)及 [Lean 定理](../refusal-screening/formal/Audit.lean)单列在独立目录。对可行正整数收益 $T$ 和至多 $r$ 个固定拒绝者，允许穿插征询时，统一最坏费用为 $r(T-1)$。按批次与阻断名单分开的界见相应书面证明。[嵌套人数下限](../refusal-screening/proofs/hitsets.pdf)的结论固定方案人数上限，允许嵌套层数变化。该稿第 3.1 节还给出固定最小阻断人数时的有限误差界。集合情形的多项式证明见第 7 节。[正余量下的书面证明](../refusal-screening/proofs/above.pdf)给出三人方案在 $s\ge1,\ t\ge2s$ 且 $(t,s)\ne(2,1)$ 时的精确值 $t+1+(s+1)\binom{t+1}{2}$，其中 $t$ 是最少阻断人数，$s$ 为额外预算。[三人方案的有限误差界](../refusal-screening/formal/TripleError.lean)、[下界构造](../refusal-screening/formal/TripleSharp.lean)和[有容量的覆盖引理](../refusal-screening/formal/PackSpan.lean)已有 Lean 证明。完整三层路径的[紧界和最小割算法](../refusal-screening/proofs/layers.pdf)另列，第六节给出 $s\ge2,\ t\ge500s$ 时的精确值，第七节给出 $t\ge6$ 且 $s+3\ge13t^2/72+5t$ 时的精确公式、取等分类和[识别算法](../refusal-screening/checks/recognize.py)，定理 7.11 比较[固定名单与两轮测试](../refusal-screening/checks/observations.py)，[树上两轮测试](../refusal-screening/proofs/tree.zh-CN.md)另有[精确式的 Lean 证明](../refusal-screening/formal/TreeTrade.lean)和[零误差随机化补证](../refusal-screening/proofs/mean.zh-CN.md)，第八节给出[按端点合并计算的算法](../refusal-screening/checks/contacts.py)，另附[中文证明](../refusal-screening/proofs/layers.zh-CN.md)、[点弧混合失效的判据](../refusal-screening/formal/ArcCost.lean)和[同时给出上界与构造的 Lean 定理](../refusal-screening/formal/RoutePeak.lean)。

[固定首尾人数](../refusal-screening/proofs/layers.pdf)为 $a,b$ 后，若 $K\le8$、$K\ge 2(a+b)-12$ 或 $\min(a,b)\le6$，预算 $K$ 下**中间层**关键学生的最大人数为 $\sum_{i=0}^{a-1}\sum_{j=0}^{b-1}(K-2i-2j)_+$。第九节使用书面证明和[有限证书](../refusal-screening/checks/fixed_ends.py)，其中[六行证明](../refusal-screening/checks/six_rows.py)允许任意列数。[Lean 证明](../refusal-screening/formal/CellUnconditional.lean)覆盖任意参数的取等构造和 $K\ge 2(a+b)-4$ 时的上界，另有适用于所有预算的[度数判据](../refusal-screening/formal/CellMaximum.lean)。

**另一项研究**　[六角系统中最大独立集的强迫数](../hexagonal-forcing/RESULTS.md)。当 $k\ge3$ 时，最小面数为 $\lceil(35k-17)/4\rceil$。[Lean 证明](../hexagonal-forcing/formal/Direct.lean)与二进制模式问题分开验证。[形状分类与强迫谱](../hexagonal-forcing/notes/17-最优形状与强迫谱的形式化.md)给出 $k=1,2,3,4$ 时的 1、1、4、8 个最优全等类及首次同谱现象，均有 Lean 证明。另见[外层取等与树宽的联合分类](../hexagonal-forcing/notes/18-外层取等与树宽的联合分类.md)及[相应定理](../hexagonal-forcing/formal/TightWidth.lean)。[五阶和七阶的完整分类](../hexagonal-forcing/notes/20-五阶和七阶的完整分类.md)同时确定了这两个参数的最大独立集最少数及所有联合最优图。[最优图类数的一般上下界](../hexagonal-forcing/notes/21-最优形状数的统一上下界.md)附有 [Lean 证明](../hexagonal-forcing/formal/ShapeNumber.lean)，其中 $k=26$ 至少有 1,029,193,452 类。[直排链递推与同谱构造](../hexagonal-forcing/notes/22-最优链的完整强迫谱与同谱形状.md)给出了所有阶的多项式和一族[精确分类的同谱最优图](../hexagonal-forcing/formal/Equispectral.lean)。另见[联合最优图的整数递推与路径判据](../hexagonal-forcing/notes/23-联合最优图的整数递推与路径判据.md)及[形式化分类](../hexagonal-forcing/formal/MinimumPath.lean)。[谱刚性](../hexagonal-forcing/notes/24-联合最优图的强迫谱刚性.md)与[两阶矩分类](../hexagonal-forcing/notes/25-联合最优谱的两阶矩分类.md)给出了联合最优图的完整频数表与判别依据。另见[四的倍数阶区域配比与联合取等路径](../hexagonal-forcing/notes/26-一个余量的形状分类与次级极值.md)。[位置与频数的关系](../hexagonal-forcing/notes/27-位置分类与共同交点.md)还给出一个与长度无关的共同交点。 另见[八阶的 80 类联合最优形状](../hexagonal-forcing/notes/28-八阶联合最优形状的完整分类.md)。 [八阶全部最优形状](../hexagonal-forcing/notes/29-八阶全部最优形状的分类.md)共 2,101 类，已证明分类与完美匹配的选择无关。 [六阶完整分类](../hexagonal-forcing/notes/31-六阶的完整分类与多区域下界.md)确定 4,309 类最优图，$J(6)=512$，恰有 11 类取等。[一至八阶的四行精确计数](../hexagonal-forcing/formal/twelve/Complete6.lean)均有 Lean 证明。

[所有余类的次级极值和取等判据](../hexagonal-forcing/notes/32-所有余类的次级极值与十九种截短格形.md)已经[写成 Lean 定理](../hexagonal-forcing/formal/twelve/GeneralJoint.lean)。对于 $k\ge3$，若某个完美匹配的分解有正几何缺陷，则 $362I(G)>649J(k)$。

[频数表重构与二阶矩最小间隔](../hexagonal-forcing/notes/33-联合最优谱的重构与二阶矩最小间隔.md)给出联合最优图两阶矩判据、各阶不同谱数和均值重数。$k=26$ 时的 28 张谱分成 19 个均值组，大小为 1、2、4 的分别有 12、6、1 组。[一般公式和实例](../hexagonal-forcing/formal/twelve/MomentLaw.lean)均有 Lean 证明。

[联合最优形状的 Lean 分类](../hexagonal-forcing/formal/twelve/JointWings.lean)给出以下计数。九阶 364 类按两种频数表分为 234、130 类，十阶 1,428 类分为 732、696 类。见[几何证书和计数表](../hexagonal-forcing/notes/34-九阶与十阶的联合最优格形.md)。

[十一阶与十二阶的 Lean 完整联合分类](../hexagonal-forcing/formal/twelve/LongResult.lean)给出十一阶 651 类且同谱。十二阶 5,592 类中，额外费用在端部的有 3,694 类，在中央的有 1,898 类。两组的最低项系数分别为 38,112、37,888。见[拼接计数与逐图索引](../hexagonal-forcing/notes/37-十一阶与十二阶的联合最优格形.md)。

[十一阶的全部 35,561 类面积最优图](../hexagonal-forcing/notes/38-十一阶的全部最优形状与中央接口.md)分成 16 组。中央两处同为源或同为汇的有 13,881 类，异色的有 21,680 类。[Lean 交叉分类](../hexagonal-forcing/formal/twelve/SharedResult.lean)把联合最优图定位到异色中的两组，分别有 274、377 类。[区域、投影和有符号权重](../hexagonal-forcing/notes/39-匹配无关的区域与接口权重.md)在所有阶数上都与完美匹配的选择无关。

[所有阶数的三方共用端分类](../hexagonal-forcing/notes/40-最优形状中三方共用端的完整参数表.md)给出最优形状中三方共用端数、负权关联数和中心端数的[精确参数表](../hexagonal-forcing/formal/twelve/TrineResult.lean)。三方共用端最多两个，首次出现于九阶，首次成对出现于十四阶。负权只在 $k\ge10$ 且 $k\equiv2\pmod4$ 时可能出现，至多一处。参数表从十五阶起以 4 为最小周期。

在 $k=9$、75 格的面积最优图中，[含三方共用端的形状](../hexagonal-forcing/notes/41-九阶最优形状中三方共用端的全部全等类.md)恰有 [5,561 个全等类](../hexagonal-forcing/formal/twelve/NonaResult.lean)。Lean 证明四组代表的大小分别为 1,022、1,694、1,809、1,036，并证明任一合格图与其中唯一一个代表全等。

对任意 $k\ge1$，有负权关联的最优图[没有非恒等的六角格对称](../hexagonal-forcing/formal/twelve/DuoChiral.lean)。负权所在的枢纽及其一处接触格唯一确定。[十阶负权子类](../hexagonal-forcing/notes/42-负权最优图的不对称性与十阶完整分类.md)有 [1,950 个全等类](../hexagonal-forcing/formal/twelve/DuoResult.lean)，禁止镜像后有 [3,900 个定向类](../hexagonal-forcing/formal/twelve/SignedCount.lean)。两项计数均由 Lean 证明，另有[原始档案行号](../hexagonal-forcing/data/negative_join.csv)可逐图核对。

[九阶全部 75 格最优图](../hexagonal-forcing/notes/43-九阶最优形状的完整分类与三十二位判别.md)共有 [82,017 个全等类](../hexagonal-forcing/formal/twelve/NineResults.lean)。154 类有镜轴，156 类有半转，81,707 类只有恒等对称。只允许平移和旋转时有 163,880 类。[32 位判据](../hexagonal-forcing/code/nine_id.py)用格心矩区分这些定向全等类。

当 $k\ge 3$ 时，[具有三重旋转对称的最优图](../hexagonal-forcing/notes/44-三重旋转对称的精确参数谱.md)存在[当且仅当](../hexagonal-forcing/formal/twelve/SpinSpectrum.lean) $k\equiv 3,6\pmod {12}$。这些阶数的最优图都没有六重旋转对称。见[任意阶坐标生成器](../hexagonal-forcing/code/threefold.py)。

其中[有镜轴](../hexagonal-forcing/formal/twelve/DihedralSpectrum.lean)的三重旋转最优图恰在 $k=3$ 或 $k\equiv6\pmod{24}$ 存在。除 $k=3$ 外，其余允许三重旋转的阶数都能实现[无镜轴的例子](../hexagonal-forcing/formal/twelve/RotatingOnly.lean)。参见[证明](../hexagonal-forcing/notes/45-三重旋转最优图的镜轴与手性.md)与[两类构造](../hexagonal-forcing/code/dihedral.py)。

[双镜轴的模十六分类](../hexagonal-forcing/notes/46-双镜轴最优形状的模十六分类.md)补齐了[全部平面对称类型](../hexagonal-forcing/notes/47-最优形状的平面对称类型与最小周期.md)。可实现的类型集合[从四阶起以 48 为最小周期](../hexagonal-forcing/formal/twelve/TypePeriod.lean)。进一步区分[镜轴的颜色作用](../hexagonal-forcing/notes/48-保色镜轴和换色镜轴的精确分类.md)和半转中心后，得到[十种稳定子共轭类](../hexagonal-forcing/notes/49-格等距群中稳定子的十种共轭类.md)，至第六阶全部出现。

十二阶的[五种区域树](../hexagonal-forcing/notes/50-十二阶的五类有向区域树.md)中只有两种可能对称。Lean 证明全部最优形状中[恰有 820 类具有非恒等对称](../hexagonal-forcing/formal/twelve/TwelveReport.lean)，其中 489 类有半转，73 类有保色镜轴，258 类有换色镜轴。[四臂星形图册](../hexagonal-forcing/data/stars12.svg)列出该树型的全部 55 类。

[十二阶完整分类](../hexagonal-forcing/notes/56-十二阶最优形状的完整计数.md)给出[792,236 个全等类和 1,584,141 个保向类](../hexagonal-forcing/formal/twelve/FullTwelve.lean)。其中[叉形](../hexagonal-forcing/notes/54-十二阶叉形的三接口分类.md)有 32,110 类，两种[中点为普通区域的路径](../hexagonal-forcing/notes/55-十二阶两类路径与共同中心.md)合计 645,927 类。

十六阶的[十一种有向区域树](../hexagonal-forcing/notes/57-普通叶数恒等式与十六阶的十一种区域树.md)都能实现无对称图。其中两种还各有半转和换色反射的例子。[十五种组合](../hexagonal-forcing/notes/58-十六阶区域树与格点对称群的十五种组合.md)均已从[每张 136 格的坐标](../hexagonal-forcing/data/sixteen.json)给出 [Lean 证明](../hexagonal-forcing/formal/twelve/FifteenPairs.lean)。[图册](../hexagonal-forcing/data/sixteen.svg)每种列一例。

十阶有[32 种带权区域树](../hexagonal-forcing/notes/59-十阶最优图的三十二种带权区域树.md)。只看区域格数和共用端数得到 29 种记录，[增加一个邻接判据](../hexagonal-forcing/formal/twelve/ProfileTen.lean)恰好区分三对冲突。Lean 证明[树型与对称类型共有 39 种组合](../hexagonal-forcing/notes/60-十阶的三十九种树型与对称类型组合.md)，[图册](../hexagonal-forcing/data/books10.svg)逐种列出 84 格实例。十阶全部 2,210,800 个几何全等类的计数仍属计算结果。

把三方共用端参数与格点对称类型合并，全部阶数共有 [23 种联合标签](../hexagonal-forcing/notes/62-联合分类的二十三种标签和精确周期.md)。有三方共用端的对称图恰有[五族参数](../hexagonal-forcing/notes/61-三方共用端与对称性的五族例外.md)。单阶至多 17 类，最少选四阶就能覆盖全部类别。[每类各取一张最小图](../hexagonal-forcing/data/joint_gallery.svg)共需 [1,712 格](../hexagonal-forcing/notes/63-完整图册的最少阶数和最小总面积.md)。

二阶起，只看一圈邻格就能认出[七种端形](../hexagonal-forcing/notes/64-七种端形与一圈邻格识别.md)，并有[三类端数量的联合公式](../hexagonal-forcing/notes/65-正缺陷区域的端数与三类端的联合分布.md)。[九阶含三方端的 5,561 类](../hexagonal-forcing/notes/66-九阶三方端细分与坐标档复核.md)按端形分成 1,022、1,694、2,845 类。十阶预选[六个单侧格数](../hexagonal-forcing/notes/67-十阶带权树的单侧格数与最少测量.md)就能从计数恢复带权树，且六个最少。

固定阶数后，联合最优图的[最低项系数即可恢复整张频数表](../hexagonal-forcing/formal/twelve/BottomLaw.lean)。[解码方法与极值取等条件](../hexagonal-forcing/notes/35-最低项重构与两个极值.md)覆盖任意正整数阶。

[最低项最小间隔与取等对](../hexagonal-forcing/notes/36-最低项最小间隔与取等对.md)给出[带误差重构的准确阈值](../hexagonal-forcing/formal/twelve/StepLaw.lean)。例如十七阶的最小正差为 128，误差 63 内保证唯一，误差 64 时已有歧义。

**第一次阅读**　[用路径图和子集复算一个串](matchings.zh-CN.md) · [English walkthrough](matchings.md) · [双向编码测试](verify_matchings.py) · [从游程求和到有限锐界](main-theorem.md#all-cutoffs)

在末位为 1 的二进制串中，按连续模式的总命中数计分，允许重叠。对计数行 $b$ 的正列 $k\ge1$，写

$$
R_k=\frac{b_{k-1}b_{k+1}}{b_k^2},\qquad G_k=(k+1)(1-R_k),\qquad
G_k^{(s)}=(k+s+1)(1-R_k).
$$

截断 $K$ 只限制比较位置 $k\ge K$，仍用原行的 $k-1,k,k+1$ 三项。$G>0$ 等价于普通严格对数凹，$G^{(s)}>1$ 对应 $(k+s)!\,b_k$ 的严格对数凹（整数 $s\ge0$）。

<a name="main-results"></a>

[**77 项贡献分类**](../../CONTRIBUTIONS.zh-CN.md) · [English](../../CONTRIBUTIONS.md) · [核查范围与全文限制](two-run/PRIOR_ART.md#scope) · [首一 Jacobi 归一化更正](two-run/PRIOR_ART.md#correction)

**第二轮逐项复核（2026-12-19）**　[17 组对照及 48 条记录](../../CONTRIBUTIONS.zh-CN.md#section-review) · [逐式推导](two-run/review.zh-CN.md) · [英文版](two-run/review.md) · [检索记录](two-run/review-queries.tsv) · [独立精确核算](two-run/verify_review.py)

优先核对[四次根处的全参数充分性](two-run/review.zh-CN.md#r1)、[从 283 起的全局切换](two-run/review.zh-CN.md#r2)和[双侧去截断](two-run/review.zh-CN.md#r3)。[任意模式集的单行整除检验](two-run/review.zh-CN.md#r4)还要区别于已有的高阶局部展开。原题的[有限长度奇列界](../../CONTRIBUTIONS.zh-CN.md#fibonacci)是[截断最优性](../../CONTRIBUTIONS.zh-CN.md#cutoff)的关键前提。两项均有 Lean 证明。复核中另给的推导和数值例子不扩大 Lean 覆盖范围。

[四项补充对照](two-run/PRIOR_ART.md#four-comparisons)给出[异质估计的条件期望证明](two-run/compositions.md#efron)、[四方向边界的游程代换](two-run/avoidance.md#joint-runs)、[逐因子同步的适用范围](two-run/铺砖计数的对数凹性.md#synchronization)和[低列展开的鞍点证明](two-run/edge-expansion.md#saddle-comparison)。这些补充为解析推导。下表的 Lean 范围沿用原证明。

本文是数学结果及复验索引。各命题的先行定理、直接推论、证明增量和最近查新日期见上方逐项对照。Ronova 为项目命名。Lean 只核实对应声明，不承担优先权判断。

## 核心定理

**[跨模式长度的最佳常数与精确端点](two-run/envelope-endpoint.md)** 同时优化四种方向、模式长度、串长和保留列。令 $\zeta=4.413436023838113\ldots$ 为 $4z^4-10z^3-30z^2-16z-3$ 的唯一正根。所有截断都适用两项公式，当且仅当 $0\le z\le\zeta$。对 $z\le9/2$ 的所有例外，[第三列的有限串长规则](two-run/envelope-steps.md)给出最优值与取等位置。[第三列的一阶展开](two-run/PRIOR_ART.md#critical)直接给出端点必要性，主要的有限估计用于包括临界根在内的统一充分性。可用[精确计算器](two-run/sharp_bound.py)直接复算。

**[全权重有限性与唯一可能的聚点](two-run/global-activity.md)** 固定 $P,K$ 后，所有 $z\ge0$ 共用有限个模式长度和分数。至多一列可能需要无界串长。当 $P\ge j$ 时连串长也可用同一个有限列表。$P<j$ 时给出唯一候选权重和从右侧切换的判据。

**[任意权重，统一的充分大串长判据](two-run/envelope-eventual.md)** 对每个固定的最短额外长度和截断，一个正根决定整行的普通严格对数凹性。极限端点只切换一次，前三个奇数分界点为 **19、109、757**。对任意实数 $\eta$，[逐行判据](two-run/eventual-targets.md)决定 $G>\eta$。允许权重跑遍任意有界闭区间时，每个充分长的串长上[至多比较五个位置](two-run/eventual-minimum.md)就得到全部最坏情形。

[任意截断的有限归约](two-run/envelope-effective.md)覆盖给定代数权重下的负值。对充分大的截断，[所有非负最优值](two-run/envelope-phases.md)由列极限、长模式和最短模式三段给出。下表区分完整形式化、局部形式化与解析证明。

| 问题 | 数学结果与证明 | Lean 覆盖范围 |
|---|---|---|
| 所有 $z\ge0$ 同时取全局最优 | [全权重定理](two-run/global-activity.md)与[大权重估计](two-run/global-tail.md)。模式长度、分数的有限列表只依赖 $P,K$。切换点至多有一个聚点 | 分析与组合证明。[`Patterns.Weighted.Eventual.gap_first`](Lean/Patterns/EventualRate.lean) 给出一阶极限。[整数复核](two-run/verify_global_activity.py)另查七类项对 |
| 任意 $P,K$，每个充分大的串长，$0\le z<\infty$ | [首个奇数列的判据](two-run/envelope-eventual.md)。$J(P)\sim e^{2P+2}/4$，$j<J(P)$ 时包含端点，否则排除。可用[整数计算器](two-run/eventual_bound.py) | [`Patterns.Weighted.Eventual.FirstOpen.columns`](Lean/Patterns/EventualSwitch.lean) 逐列充要条件、[`Patterns.Weighted.Eventual.necessary`](Lean/Patterns/EventualColumns.lean) 统一必要性。统一充分性用解析证明 |
| 临界端点的方向与短串反例 | [前三个分界点](Lean/Patterns/EventualExamples.lean)和权重 17、串长 35 的[字面反例](Lean/Patterns/EventualReversal.lean) | [`Patterns.Weighted.Eventual.first_open_three`](Lean/Patterns/EventualExamples.lean) · [`Patterns.Weighted.Eventual.reversal`](Lean/Patterns/EventualReversal.lean) |
| 充分长的每一行，任意实目标及最优位置 | [临界权重](two-run/eventual-targets.md)及[精确最小值](two-run/eventual-minimum.md)，每种问题至多五个候选。零权重下限的两列平局另有唯一切换 | [`Patterns.Weighted.Eventual.gap_first`](Lean/Patterns/EventualRate.lean) 证明任意固定列一阶极限。其余用解析证明、密度证书和[独立复核](two-run/verify_eventual.py) |
| 全部方向、额外长度 $p+2\ge P+2$ 和正截断 $K$ | [精确端点](two-run/envelope-endpoint.md)。$z\le\zeta$ 时有限位置严格高于各自的列极限，删去任意有限个初始串长仍得[两项公式](two-run/envelope-exact.md)。$z>\zeta$ 时 $P=1,K=2,3$ 必失效 | [任意权重的列极限](Lean/Patterns/EnvelopeSharp.lean)与[单位区间的有限串公式](Lean/Patterns/EnvelopeUnit.lean)已形式化。[`Patterns.Weighted.Threshold.third_endpoint`](Lean/Patterns/EndpointQuartic.lean) 及同文件的 `envelope_failure` 给出决定性一列的精确端点和反例 |
| 任意无界串长子集、任意权重区间 $[l,u]\subseteq[0,9/2]$ | [全部逼近序列与有限取等](two-run/envelope-extremizers.md)。上端权重决定答案。例外时只比较相邻的两个保留串长，切换仍有无穷多次，保留原二次渐近式当且仅当相邻串长之比趋于 1 | [`Patterns.Weighted.Threshold.third_strict_anti`](Lean/Patterns/EndpointWeight.lean) 和 [`Patterns.Weighted.Threshold.third_tail`](Lean/Patterns/EndpointTail.lean) 证明第 3 列的权重与串长截断比较。一般子集及渐近式为解析结论 |
| $0\le z\le9/2$ 的所有最优值 | 只有 $P=1,\ K=2,3,\ z>\zeta$ 时会[有限取等](two-run/envelope-steps.md)。对任意非负目标 $\eta$，两项比较就是 $G>\eta$ 的充要条件 | [插入估计](two-run/endpoint-insertion.md)中的[定量比较](Lean/Patterns/EndpointInsertion.lean)已形式化。充分性还用[整数证书](two-run/verify_envelope_endpoint.py)与解析证明 |
| 小目标的独立证明，$0\le z\le9/2$ | [严格界 $G>\eta$ 的充要条件](two-run/envelope-low.md)，$0\le\eta\le1/8$。只需检验最短模式首个保留奇数列的极限。还求出这一权重段内全部不超过 $1/8$ 的最优值 | [整数证书](two-run/verify_envelope_low.py)配合解析证明。[`Patterns.Weighted.Low.critical_weight`](Lean/Patterns/LowColumn.lean) 给出列极限临界值及有限反例，[`Patterns.Weighted.Low.third_eighth`](Lean/Patterns/LowThird.lean) 证明第 3 列，[`Patterns.Weighted.Low.Growth.tail`](Lean/Patterns/LowTail.lean) 证明大列估计的推论 |
| $10,011$，任意 $K\ge1$ | [普通严格性、偶数加强与候选值来源](two-run/PRIOR_ART.md#binary)。 [严格下界与最优性](proof.en.md)。$j$ 为首个保留奇数，$F$ 为斐波那契数，$\inf G=1-j/F_{j+3}^2$。趋近下确界当且仅当最终固定 $k=j$ 且 $n\to\infty$ | 全部。[`Patterns.wordCount_cutoff_sInf`](Lean/Patterns/CutoffOptimal.lean) 和 [`Patterns.wordCount_cutoff_extremizing_sequence`](Lean/Patterns/CutoffExtremizers.lean) |
| 基础 $10$ 或 $01$，另计 $0^a1^b$ 或 $1^a0^b$，$a+b\ge3$ | [四方向定理](two-run/pattern-families.md)及[加权证明](two-run/weighted-kernel.md)。每次额外命中乘 $0\le z\le1$。最佳常数取第 $K,K+1$ 列极限的较小者 | [全长证明](two-run/uniform.md)。[`Patterns.Weighted.Family.all_column_bound`](Lean/Patterns/StripFamily.lean)、[`Patterns.Weighted.Family.all_uniform_iff`](Lean/Patterns/StripFamily.lean)、[`Patterns.Weighted.Family.all_sInf`](Lean/Patterns/StripFamily.lean) 和 [`Patterns.Weighted.Family.larger_fails`](Lean/Patterns/WeightedFamily.lean) |
| 归一化后卷积何时保留对数凹性 | [双端定理](two-run/power-convolution.md)。将容量 $M$ 的数列第 $i$ 项乘以 $(i!)^\alpha((M-i)!)^\beta$，卷积保持归一化对数凹的充要范围为 $[0,1]^2$。等幂对应除以二项式系数的幂。[Liu 引理 A.1](https://arxiv.org/pdf/2610.06338v1#page=49)已证等幂充分性。[两坐标推广及必要性](two-run/convolution-prior.md) | [`Patterns.Conv.PairedLaw.convolve`](Lean/Patterns/ConvProfilePair.lean)、[`Patterns.Conv.powerClosed_iff`](Lean/Patterns/ConvPowerSharp.lean) 和 [`Patterns.Conv.binomial_convolution_iff`](Lean/Patterns/ConvPowerRange.lean) |
| [Johnson 全支撑问题](two-run/johnson.md) | 在 $\mathbb N$ 上全正。两输入后向比的一阶差至少为 $c,d>0$，则卷积后至少为 $(1/c+1/d)^{-1}$。[Efron 单调性](https://arxiv.org/pdf/1404.5886#page=27)直接推出。另证局部不等式推导，零点单列 | [`Patterns.Conv.Johnson.convolve_curvature`](Lean/Patterns/ConvJohnson.lean) 与 [`Patterns.Conv.Johnson.curvature_via_monotonicity`](Lean/Patterns/ConvJohnson.lean) |
| 局部式的调和平均加强 | [两份证明](two-run/local-comparison.md)将外侧两行均正时的 $1-\mathbb E_mP$ 加强为 $1/\mathbb E_m[(1-P)^{-1}]$ | 解析证明。原双行式已形式化，加强式另有[精确样例](two-run/verify_prior_art.py) |
| 一般卷积 | [逐系数不等式](two-run/convolution.md)。区间支撑、偏移非负、共同下界 $0\le c\le1$。卷积保留 $c$，偏移相加。归一化余量至少是输入余量的卷积。[Wang–Yeh 的整数偏移情形与实偏移比较](two-run/convolution-prior.md) | 全部。[`Patterns.Conv.Bound.defect_test`](Lean/Patterns/ConvCoefficients.lean) 和 [`Patterns.Conv.Bound.convolve_bound`](Lean/Patterns/ConvSum.lean) |

## 按问题查找

| 要解决的问题 | 入口 |
| --- | --- |
| 不限权重，哪些行最终严格，最坏位置在哪里？ | [普通判据](two-run/envelope-eventual.md) · [任意目标](two-run/eventual-targets.md) · [全部最小点](two-run/eventual-minimum.md) |
| 模式长度无上限时，哪种模式先达到目标？ | [跨模式长度的极值](RESULTS.md#joint) |
| 命中权重能有多大，固定列极限什么时候失效？ | [正权重与有限最小点](RESULTS.md#weights) |
| 任意长度与方向的模式对有哪些全长界？ | [单串全长界](RESULTS.md#single) |
| 固定串长后怎么找最坏下标？ | [有限行与换列](RESULTS.md#rows) |
| 再加入模式时会出现什么变化？ | [多个额外模式](RESULTS.md#multiple) |
| 多条串分别计分后怎样求最优界？ | [独立计分再相加](RESULTS.md#sums) |
| 怎样推广到带权有序拆分？ | [按段数计数的有序拆分](RESULTS.md#compositions) |
| 怎样复算结果并检查依赖？ | [复现与审计](RESULTS.md#verify) |

下表中，**解析证明**有时包含有限整数或有理区间证书。Lean 只核实**取值**时，全局比较另有证明。单列的**极限**能排除更大的统一下界，证明最优性还需所有有限位置的下界。

<a name="joint"></a>

## 跨模式长度的极值

固定最小参数 $P\ge1$，允许全部 $p=a+b-2\ge P$ 和四个方向。与下节逐个固定模式的结果分开。

| 问题 | 数学结果与证明 | 复核范围 |
|---|---|---|
| 权重 $0\le z\le9/2$，任意截断 | [严格最优界与唯一例外](two-run/envelope-endpoint.md)，含所有负下确界及端点 | [插入证明](two-run/endpoint-insertion.md) · [精确整数复核](two-run/verify_envelope_endpoint.py) · [字面计数复核](two-run/verify_envelope_endpoint_words.py) |
| 权重在 $[0,1]$，任意截断 | [两项判据](two-run/envelope-exact.md)与[所有逼近序列](two-run/envelope-extremizers.md)。偶数截断只有 $P=1$ 且 $K=2,4,6$ 时可能需要第二项 | [`Patterns.Weighted.Family.envelope_odd`](Lean/Patterns/EnvelopeSwitch.lean)、[`Patterns.Weighted.Family.envelope_even`](Lean/Patterns/EnvelopeSwitch.lean)、[`Patterns.Weighted.Family.envelope_words_fixed_sInf`](Lean/Patterns/EnvelopeUnit.lean)。逼近序列分类另有解析证明 |
| 任意截断，给定代数权重或代数端点的闭区间 | [有限归约](two-run/envelope-effective.md)给出包括负最优值的精确算法，固定有理权重时答案是有理数 | [有效大列估计](two-run/envelope-tail.md)与实量词消去。[精确程序](two-run/verify_envelope_minimum.py)实现固定模式与列上的整数串长比较 |
| $P=1$，$K=2,3$，$4.4\le z\le4.5$ | [最坏串长的无穷次切换](two-run/envelope-steps.md)，从 283 起不跳过任何整数，最优值函数有无穷多个不可微点 | [分离引理](two-run/envelope-separation.md)和[整数证书](two-run/verify_envelope_steps.py)排除其他模式与列。第 3 列的 [`Patterns.Weighted.Threshold.words_winning_interval`](Lean/Patterns/ThresholdSwitches.lean)、[`Patterns.Weighted.Threshold.quartic_limit`](Lean/Patterns/ThresholdInfimum.lean)、[`Patterns.Weighted.Threshold.quartic_minimum`](Lean/Patterns/ThresholdInfimum.lean) 从字面计数出发 |
| 任意正权重，$K$ 充分大 | [统一充要条件](two-run/envelope-finite.md)允许 $0\le\eta\le1$ 随 $K$ 变化，给出全部临界位置。[短模式](two-run/envelope-short.md)取最短下降模式，[长模式](two-run/envelope-phases.md)取方向 I、第 $K$ 列 | [同时增长的系数估计](two-run/envelope-saddle.md)与[独立复算](two-run/verify_envelope.py)。有限串分类为解析证明 |
| 哪个长度先达到给定密度间隙 | [实长度最小点唯一](two-run/envelope-shape.md)，整数逐个切换。[小间隙展开](two-run/envelope-series.md)确定整数振荡 | [有理区间证书](two-run/verify_envelope_shape.py)和[有理幂级数复算](two-run/verify_envelope_series.py) |

<a name="weights"></a>

## 正权重与有限最小点

固定一个额外模式及方向。先比较给定权重下的最坏位置，再看给定目标间隙后允许哪些权重。此处 $K$ 表示分数截断，$n$ 可以变化。

| 问题 | 数学结果与证明 | Lean 覆盖范围 |
|---|---|---|
| 正权重固定，截断充分大 | [全部长度的分类](two-run/density.md)。从额外长度 16 起可以有有限最小点，最低临界权重出现在长度 57 | 从字面计数得到 [`Patterns.Density.series_ratio`](Lean/Patterns/DensityWords.lean)、[`Patterns.Density.wordProfile_eq`](Lean/Patterns/DensitySharp.lean)、[`Patterns.Density.wordProfile_iff`](Lean/Patterns/DensitySharp.lean) 与 [`Patterns.Density.long_words`](Lean/Patterns/DensitySharp.lean)。[有限修正及排序](two-run/density-onset.md)用解析证明和[有理检查](two-run/verify_density.py) |
| 目标 $0\le\eta<1$，给定方向和额外长度 | [使 $G>\eta$ 的全部正权重](two-run/activity.md)。截断充分大时为开区间，端点可能收敛、线性增长或按 $K^2/\log^2 K$ 增长。首个取等列至多有两个相邻串长 | [两根积分](two-run/activity-saddle.md)和[高分端](two-run/activity-edge.md)用解析证明。[程序](two-run/verify_activity.py)独立检验 701 位反例和有限位置的符号 |
| 额外长度 3，权重随截断增长 | [第一处失效](two-run/hermite.md)。临界权重渐近线性，危险余量只有 7 或 20，给定任意固定 $0\le\eta<1$ 可判定 $G>\eta$ | 步长 3 的 [`Patterns.Hermite.all_iff`](Lean/Patterns/HermiteSharp.lean)、[`Patterns.Hermite.equality_iff`](Lean/Patterns/HermiteSharp.lean) 和 [`Patterns.Hermite.unique_root`](Lean/Patterns/HermiteThreshold.lean)。[临界列与有限长度](two-run/hermite.md)用解析证明和[精确检查](two-run/verify_hermite.py) |
| 双模式，任意正权重 | [固定列极限的四列规则及普通严格对数凹性的最终阈值](two-run/positive-pairs.md)。$10,011$ 在 $z=20$ 时最小极限出现在第 4 列 | [`Patterns.Weighted.Family.four_isLeast`](Lean/Patterns/WideCutoff.lean) 与 [`Patterns.Weighted.Family.all_limits_sign`](Lean/Patterns/WideSigns.lean)。临界点下一项和移动列依靠解析证明 |
| 额外模式长三，两模式起始位不同，$z=2$ | [特殊正权重](two-run/positive-pairs.md)下每个有限正位置 $G>1$，任意正截断的下确界为 1 | [`Patterns.Weighted.Family.balanced_sInf`](Lean/Patterns/ResSharp.lean)、[`Patterns.Nested.Chain.pair_nonnegative_iff`](Lean/Patterns/ResAvoid.lean) |

<a name="single"></a>

## 一条串

这一节取 $0\le z\le1$，$p$ 为额外模式长度减二。$G$ 用原始缩放，$G^{(s)}$ 的偏移见各定理。

| 问题 | 数学结果与证明 | Lean 覆盖范围 |
|---|---|---|
| 跨方向的共同界（$K=1$）与所有反转 | [共同锐界](two-run/uniform.md)。$p\ge P\ge1,0\le z\le u\le1$ 时 $\inf G=\frac23(1-2u/P^2)$。固定模型的下确界只有第四类可达到该值 | [`Patterns.Weighted.Family.common_sInf`](Lean/Patterns/StripFloor.lean)、[`Patterns.Weighted.Family.common_eq_iff`](Lean/Patterns/StripFloor.lean)、[`Patterns.Weighted.Family.all_reversal_iff`](Lean/Patterns/StripRows.lean)、[`Patterns.Weighted.Family.all_equality_iff`](Lean/Patterns/StripEquality.lean) |
| 原方向 $10,0^a1^b$，含 $a=b=1$ | [整数形式](two-run/任意长度的最优常数.md)，任意切分和任意截断。额外长度 5 的前两项为 $166/169,20155/20164$ | [`Patterns.TwoRun.all_integer`](Lean/Patterns/StripOriginal.lean)（$p\ge2$）、[`Patterns.TwoRun.all_cutoff`](Lean/Patterns/StripOriginal.lean) 和 [`Patterns.TwoRun.all_sInf`](Lean/Patterns/StripOriginal.lean)（$p\ge0$） |
| 额外长度和实权重都在给定区间 | [一至两个参数点的最优规则](two-run/parameter-window.md)。允许零权重时模式长度可无上限。I、II 的全参数首个截断常数是 $7/8,3/4$ | 区间极限 [`Patterns.Weighted.Window.Box.isLeast`](Lean/Patterns/WindowMinimum.lean)，字面串逼近 [`Patterns.Weighted.Window.Box.witness`](Lean/Patterns/WindowWords.lean)，任意串长的 [`Patterns.Weighted.Window.Box.all_sInf`](Lean/Patterns/StripBox.lean) 和 [`Patterns.Weighted.Window.allFrom_full_sInf`](Lean/Patterns/StripBox.lean) |
| 额外模式禁止出现，$z=0$ | [四方向的全长度定理](two-run/avoidance.md)。精确支撑、有限余量及所有截断。原缩放常数在 IV 型为 $(K+1)/(K+2)$，其余为 1 | 完整 Lean。[`Patterns.Weighted.Family.avoid_support`](Lean/Patterns/AvoidLiteral.lean)、[`Patterns.Weighted.Family.avoid_cross`](Lean/Patterns/AvoidBridge.lean)、[`Patterns.Weighted.Family.avoid_sInf_formula`](Lean/Patterns/AvoidFormula.lean) |
| 额外模式长度四，12 组带权模式 | [无长度限制的证明](two-run/weighted-four.md)。$10,0011$ 在单位权重的首两个不同常数为 $47/49,1675/1681$。跨四方向的首个截断常数为 $(2-z)/3$ | 全部。[`Patterns.Weighted.Family.weighted_four_sInf`](Lean/Patterns/FourFamily.lean)、[`Patterns.Weighted.Family.through_four_reversal_iff`](Lean/Patterns/FourClass.lean) 和 [`Patterns.TwoRun.through_four_sInf`](Lean/Patterns/FourOriginal.lean) |
| 哪一列决定最佳常数 | [四个无理临界值](two-run/switches.md)。$10$ 配下降模式在原缩放下只有 $K=2,4,6,8$ 可能随 $z/p^2$ 换列。有理权重时极小列唯一 | 任意额外长度的极限列选择。[`Patterns.Weighted.Family.descending_switch`](Lean/Patterns/SwitchClassification.lean) 和 [`Patterns.Weighted.Family.descending_rational_unique`](Lean/Patterns/SwitchClassification.lean) |
| 八组长度三模式的所有极小序列 | [正权重与零权重](two-run/switches.md)。正权重时列号最终落在极小列上，串长趋于无穷。零权重、次数缩放时要求 $k/n\to0$，II 型最终避开第一列 | 全部。[`Patterns.Weighted.Family.weighted_three_extremizers`](Lean/Patterns/SwitchExtremizers.lean) 和 [`Patterns.Weighted.Family.weighted_three_zero_moving`](Lean/Patterns/ZeroMoving.lean) |
| 长度三的八组何时违反普通对数凹性 | [精确分界](two-run/weighted-three.md)仅 $10$ 配 $100$ 或 $110$ 且 $z>1/2$ 时会在第一列违反。首个反例仅需一次比较，$z=1$ 时恰为 $n=9$ | 全部。[`Patterns.Weighted.Family.weighted_three_first_violation`](Lean/Patterns/WeightedThreeThreshold.lean) 和 [`Patterns.Weighted.Family.weighted_three_row_iff`](Lean/Patterns/WeightedThreeRows.lean) |
| 何时越过 $G^{(s)}=1$ | [带权单次变号](two-run/weighted-transition.md)、[精确取整](two-run/exact-transition.md)。原问题的第一列在 $n=25$ 取等 | 原问题第一列的[`Patterns.wordCount_first_transition`](Lean/Patterns/SharpWitness.lean)。一般变号用解析证明 |
| 任意两段模式的第一列 | [四方向在全部合法长度的第一列锐界](two-run/first-score.md)。额外模式长度至少为 4 时，允许方向、长度和权重同时变化的下确界为 $1/3$ | [`Patterns.Weighted.Family.first_sInf`](Lean/Patterns/FirstBound.lean)、[`Patterns.Weighted.Family.first_third_sInf`](Lean/Patterns/FirstClass.lean)、[`Patterns.Weighted.Family.first_reversal_iff`](Lean/Patterns/FirstClass.lean) |
| 任意模式长度的长串范围 | [反射递推](two-run/long-walk.md)在 $p\ge2,\ N\ge2ps(s+1)$ 证明两种缩放的严格界和任意截断下确界。原方向只需 $n\ge1+2pk(k+1)$ | 四方向、区间 $0\le z\le1$ 内的实权重的 [`Patterns.Weighted.Family.long_column`](Lean/Patterns/RunFamily.lean) 和 [`Patterns.Weighted.Family.long_sInf`](Lean/Patterns/RunFamily.lean)。有限余量 [`Patterns.Weighted.Family.long_correction`](Lean/Patterns/RunRate.lean) 与精确一阶系数 [`Patterns.Weighted.Family.long_rate`](Lean/Patterns/RunRate.lean) |
| 固定两列，改变串长，额外模式长度至少 5 | [二项式归一化的临界指数](two-run/dimer.md)。每对列、每个长度尾部的阈值都是 1，临界比值有精确上确界，三阶存在整族反例 | 全部。[`Patterns.Weighted.Family.exponent_iff`](Lean/Patterns/DimerSharp.lean)、[`Patterns.Weighted.Family.third_negative`](Lean/Patterns/DimerThird.lean) 和 [`Patterns.Weighted.Family.reserve_drop`](Lean/Patterns/DimerLiteral.lean) |

<a name="rows"></a>

## 有限行与换列

固定串长 $n$ 后，只在这一行的合法位置中求最小值。这里的最小列可以不同于所有串长共同的极值列。

| 问题 | 数学结果与证明 | Lean 覆盖范围 |
|---|---|---|
| 原 Fibonacci 模型所有有限行的唯一最小列 | [逐行定理与换列整数公式](two-run/fibonacci-rows.md)、[取整误差](two-run/fibonacci-error.md)与[短行比较](two-run/fibonacci-middle.md)。奇数截断不换列，偶数恰好换列一次。换列长度严格对数凸，前五个是 26、77、329、1690、9339 | 解析与整数证书。Lean 证明了 $1\le K\le11$ 的所有行 [`Patterns.FibRow.original_row`](Lean/Patterns/FibTrace.lean) 和一般舍入准则 [`Patterns.FibRow.stable_round`](Lean/Patterns/FibRound.lean) |
| 额外模式长 4 至 26 和至少 27 有何差别 | [长度 27 的分界](two-run/length-profile.md)、[导数符号](two-run/length-shape.md)。对充分大截断，前者只比前两列，后者即使单位权重也能跳过与串长成正比的列数。[统一三候选定理](two-run/length-growing.md)允许长度和权重一起变化，临界比例 $0.83175<\alpha_0<0.83176$ | 一般选列结论为解析。Lean 从字面计数证明长度 87 的四个 $n=420$ 整行例子，包括 [`Patterns.Weighted.LongRow.jump_up10`](Lean/Patterns/LongJumps.lean)、[`Patterns.Weighted.LongRow.jump_down10`](Lean/Patterns/LongJumps.lean)。任意长度的 双和公式 [`Patterns.Weighted.LongRow.words_table`](Lean/Patterns/LongLayers.lean) 与 正支撑 [`Patterns.Weighted.LongRow.words_support`](Lean/Patterns/LongSupport.lean) 都允许实权重 |
| 固定行的最小列可以远离截断 | [四候选定理](two-run/row-profile.md)、[鞍点证明](two-run/row-saddle.md)、[14 次临界权重和取整波动](two-run/row-critical.md)。固定正权重、充分大截断下，跳列距离有有界、平方根和线性三种尺度 | 解析。$n=100,K=48,z=1/1000$ 的四个整行唯一最小列 56、56、57、56 已在 Lean 核验，包括 [`Patterns.Weighted.FiniteRow.jump_up10`](Lean/Patterns/TiltJumps.lean) 和 [`Patterns.Weighted.FiniteRow.jump_up01`](Lean/Patterns/TiltJumps.lean) |
| 固定串长与换列时刻 | [IV 型五种换列](two-run/switches-finite.md)。单位权重的首次换列长度为 9、18、62、2308 和 68。一般权重有严格单调性、二阶展开和精确整数证书 | 单位权重的[五组相邻列](Lean/Patterns/IVWords.lean)、长度三且 $1\le K\le9$ 的整行比较 [`Patterns.Weighted.Down.unit_odd`](Lean/Patterns/IVGlobal.lean) 和 [`Patterns.Weighted.Down.unit_winner`](Lean/Patterns/IVGlobal.lean)。另有八组长度三的有限余项 [`Patterns.Weighted.Family.weighted_three_correction`](Lean/Patterns/WeightedThreeAll.lean) |
| 固定串长，如何选择最坏的额外模式长度 | [无长度上限的 IV 型优化](two-run/open-length.md)。$0\le z\le9/2$ 时有十个归一化临界值、14 组平局，偶数列胜出且权重下限为正时，最坏额外长度的主项为 $(2K l^K n)^{1/(2K+1)}$。下限为零时还可出现趋零的内部权重 | 单位区间的 [`Patterns.Weighted.Switch.three_open_roots`](Lean/Patterns/OpenThreshold.lean)、全部串长的 [`Patterns.Weighted.Switch.Band.all_sInf`](Lean/Patterns/StripBox.lean) 和限定区域的 [`Patterns.Weighted.Switch.Band.escape`](Lean/Patterns/OpenEscape.lean)，第 2 列所有长度的 [`Patterns.Weighted.LongRow.rounding_example`](Lean/Patterns/OpenExample.lean)。变长渐近和取整项为解析结果 |

<a name="multiple"></a>

## 多个额外模式

逐级嵌套链从 $(1,1)$ 开始，每次将一个坐标加一，加入对应的两段模式，直至共 $q-1$ 个额外模式。$s=1$ 仅用于基础 $10$ 配下降方向，其余 $s=0$。

| 问题 | 数学结果与证明 | Lean 覆盖范围 |
|---|---|---|
| $q=3$，单位权重 | 16 组的[全局最小值](two-run/triple-sharp.md)与[任意截断](two-run/triple-cutoffs.md)。例如 $10,011,0111$ 仅在 $(29,2)$ 取 $500025/528529$ | [`Patterns.Nested.Chain.triple_value`](Lean/Patterns/NestedEval.lean) 核实四种方向的取值。排除其他位置用解析证明 |
| 全部 $q$，单位权重 | [全长分类](two-run/chains-uniform.md)。每一行的 $G^{(s)}>1$ 当且仅当 $q=1$ 或 $q\ge4$。$q\ge4$ 时 $\inf G=(K+1)/(K+1+s)$ | [`Patterns.Nested.Chain.plain_sInf`](Lean/Patterns/NestedBase.lean) 处理 $q=1$，[`Patterns.Nested.Chain.strict_requires_length`](Lean/Patterns/NestedReduction.lean) 排除 $q=2,3$。$q\ge4$ 的全长严格界用解析证明 |
| $10,001,011$ | 同一串同时计三种模式。$k=1$ 当且仅当 $n\ge5$ 时违反对数凹性，且下无界 | 全部。[`Patterns.Multiple.fails_iff`](Lean/Patterns/Multiple.lean) 和 [`Patterns.Multiple.unbounded_below`](Lean/Patterns/Multiple.lean) |
| 两个及以上嵌套的额外模式 | [联合分布与固定列极限](two-run/nested-lean.md)允许长度跳级。固定正列的 $G^{(s)}$ 趋于 1，唯独 $01$ 配下降方向的第一列趋于 $1+1/(p+1)$，其中 $p$ 为首个额外模式的长度减二 | [`Patterns.Nested.Chain.joint_congr`](Lean/Patterns/NestedTransfer.lean) 和 [`Patterns.Nested.Chain.gap_tendsto`](Lean/Patterns/NestedLimit.lean) |
| 任意非空嵌套额外模式，$z=0$ | [只需禁止第一个额外模式](two-run/nested-lean.md)，允许任意跳级 | [`Patterns.Nested.Chain.zero_count`](Lean/Patterns/ResZero.lean)、[`Patterns.Nested.Chain.zero_sInf`](Lean/Patterns/ResAvoid.lean) |
| 固定链长 $q\ge3$，任意固定 $z>0$ | [充分大的分数与充分长的整行](two-run/weighted-caps.md)分别分类。前者的临界权重依次为 $(\sqrt7-1)/2$、$1.34896834719741984\ldots$、$3/2$，仅四模式排除临界点 | [系数及区间证书](two-run/triple/weighted_cap.py)与解析证明 |
| $q=4$，权重在临界点附近 | [平方根宽度、三角分布、有限行阈值和唯一最坏串长](two-run/cap-window.md)。两种缩放均在足够大的截断首列取得最小值 | [36 次代数数与共轭判据](two-run/triple/cap_degree.py)、[逐字核验](two-run/triple/cap_checks.py)和解析证明，尚未在 Lean 中形式化 |
| 任意有限模式集合 | [等价替换](two-run/equivalence.md)、[固定列算法](two-run/fixed-column.md)（对零分图有条件）、[中间密度判据](two-run/bulk-laws.md) | 解析与[穷举检查](two-run/verify_bulk.py)。中间密度判据不覆盖两端或所有短行 |

<a name="sums"></a>

## 独立计分再相加

各串内部计分，串间没有跨界命中。卷积定理还适用于与二进制串无关的非负序列。 一般卷积的封闭性与幂次范围见[核心定理](RESULTS.md#main-results)。在每条串上先截断和只对总分截断会给出不同常数。

| 问题 | 数学结果与证明 | Lean 覆盖范围 |
|---|---|---|
| 每条 Fibonacci 串先删去低于 $d$ 的分数，合并后只看总分大于 $md$ 的列 | [逐串截断](two-run/convolution-lean.md)。条数 $m$ 可变时最佳常数为单串截断 $d+1$ 的常数。$d=0$ 时每个固定 $m\ge1$ 都有 $8/9$ | 全部。[`Patterns.Conv.tuple_gap_sInf`](Lean/Patterns/ConvFibonacci.lean) 和 [`Patterns.Conv.fixed_tuple_sInf`](Lean/Patterns/ConvFibonacci.lean) |
| 保留每条串的所有分数，仅要求总分 $\ge K$ | [总分截断](two-run/sums.md)。条数和长度可变，Fibonacci 情形的最优常数趋于 $0.97277777728\ldots$。充分大 $K$ 的取整公式尚无显式起点 | [`Patterns.Conv.three_below_cutoff`](Lean/Patterns/ConvWitness.lean) 证明三条长度 400 的串在总分 4 处低于 $436/441$。一般渐近公式用解析证明 |
| 最多 $M$ 条串，长度任意 | [混合类型的统一首项](two-run/sums-budget.md)。对单一 I 或 III，充分大时只须比较等长与一条较长。Fibonacci 的分界为 $K=1.45381\ldots M+1.46196\ldots\sqrt M-0.51976\ldots+O(M^{-1/2})$ | 解析证明。[有理数区间](two-run/verify_sum_budget.py)与[符号展开](two-run/verify_budget_series.py)核对候选及三阶系数，未指定有效起点 |
| 至多 $M$ 条，可选 $10$ 配下降模式 | [含 IV 的精确降维](two-run/sums-budget-iv.md)。充分大时 $M\ge3$ 只须等长。$M=2$ 时[混用两种权重](two-run/sums-budget-pair.md)可严格胜过任何同类型组合 | 解析证明与[全长度比有理数检查](two-run/verify_budget_iv.py)。有限串问题未给出有效起点 |
| 独立计分，八组长度三模式任意混合 | [每条串独立选权](two-run/convolution-lean.md)，含零命中权重、不同倾斜、逐串截断和次数偏移。共同常数 $c\in[0,1]$ 不超过各分量的最佳常数 | [`Patterns.Conv.ScoredWord.gap_gt`](Lean/Patterns/WeightedMixtures.lean) |
| 两条等长串，同权、同额外长度，$01$ 配下降模式 | [奇数列临界点](two-run/sums-critical.md)。所有充分大的固定奇数列最终低于 1 当且仅当额外长度为三且 $z>3/4$ | [`Patterns.Conv.TwoDown.Match.length_three`](Lean/Patterns/ConvDownLimit.lean)。长度三、单位权重下，第 7、9 列的有限转折见 [`Patterns.Conv.TwoDown.seven`](Lean/Patterns/ConvDownWords.lean) 和 [`Patterns.Conv.TwoDown.nine`](Lean/Patterns/ConvDownWords.lean) |
| 两串各计 $01$ 或 $10$ | [全部最优常数和最坏长度比](two-run/parity.md)。截断 1 时分别为 $4/3,5/4,6/5$。任意截断都由首个保留列决定，常数严格增至 2 | 全部。[`Patterns.Parity.cutoff_sInf`](Lean/Patterns/ParityCutoff.lean)、[`Patterns.Parity.minimizing_iff`](Lean/Patterns/ParityRigidity.lean)、[`Patterns.Parity.bound_scaled`](Lean/Patterns/ParityRate.lean) 和 [`Patterns.Parity.short_scaled`](Lean/Patterns/ParityRate.lean) |
| 相邻两行的局部余量 | [双行估计](two-run/local-convolution.md)同时按总分 $k-1$ 与 $k+1$ 的拆分概率加权。两条长度 400 的 Fibonacci 串在 $k=3$ 得到下界 $0.9913597699\ldots$ | 两个输入的 [`Patterns.Conv.weighted_convolve`](Lean/Patterns/ConvLocal.lean)。文末任意条数的迭代为解析证明 |
| 参考序列能否合并 | [单参数判别](two-run/tilts.md)。[区间等比化简](two-run/PRIOR_ART.md#references)已有先例。两向相邻比凸时，任意截断的最坏比值只需检验全区间等比权重。若输出参考取 $F*G$，无需凸性即有条件均值和卷积幂限制 | 全部。[`Patterns.Relative.universal_iff_test`](Lean/Patterns/TiltCriterion.lean)、[`Patterns.Relative.compatible_iff`](Lean/Patterns/TiltOutput.lean)、[`Patterns.Relative.Closed.powers`](Lean/Patterns/TiltPowers.lean) |
| 无限参考和离散 Bessel 权重 | [有限延拓与完整分类](two-run/bessel.md)。对 $t^i/(i!(a)_i),s^i/(i!(b)_i)$，相对于参考卷积的保持性等价于 $a=b\ge3/2$ 且 $s=t$。Poisson 参考允许不同尺度。[Krasikov 递推与去截断的区别](two-run/PRIOR_ART.md#references) | 全部。[`Patterns.Relative.global_iff_test`](Lean/Patterns/TiltInfinite.lean)、[`Patterns.Relative.bessel_single`](Lean/Patterns/BesselThreshold.lean)、[`Patterns.Relative.bessel_pair_iff`](Lean/Patterns/BesselPair.lean)、[`Patterns.Relative.quadratic_iff`](Lean/Patterns/BesselMixed.lean) |

<a name="compositions"></a>

## 按段数计数的有序拆分

设总长为 $n$，段数为 $s$，正整数段长的非负权重对数凹且正支撑无空档。把有序拆分的权重和除以 $\binom{n-1}{s-1}$，得到平均权重。[定理与证明](two-run/compositions.md)也适用于无限支撑。

[同期稿的定理 1.1 与换元](two-run/PRIOR_ART.md#parts)覆盖方向充分性及相应等号。越界反例和尾序列逆向见[逐项比较](../../CONTRIBUTIONS.zh-CN.md#parts)。异质积的有限界也可由[离散 Efron 单调性](two-run/compositions.md#efron)推出。

| 问题 | 结论 | 验证范围 |
|---|---|---|
| 段数每次增加 $u\ge1$，总长改变整数 $v$，允许减少 | 三个位置均合法时，对全部支撑无空档的对数凹段长权重，平均权重保持对数凹当且仅当 $v\le u$。越界统一取 $m_i=i$ | 完整 Lean。[正向矩形比较](Lean/Patterns/LengthRectangle.lean)，非负步长 [`Patterns.Length.directions_iff`](Lean/Patterns/LengthDirection.lean) |
| 按段数的最佳参照数及等号 | 每段至少长 $d+1$，参照数为 $\binom{n-ds-1}{s-1}$。正中项取等号要求可见的权重成等比数列 | 完整 Lean。[`Patterns.Length.Kernel.minimum_ultra`](Lean/Patterns/LengthMinimum.lean) 和 [`Patterns.Length.Kernel.minimum_equality_iff`](Lean/Patterns/LengthSharp.lean) |
| 反向判别 | 每个尾序列均满足段数超对数凹性且支撑无空档，等价于原段长权重对数凹且支撑无空档 | 完整 Lean。[`Patterns.Length.kernel_iff_tails`](Lean/Patterns/LengthCharacter.lean) |

<a name="verify"></a>

## 复现与审计

在本目录运行。Python 部分只用标准库。[短行证书](two-run/fibonacci-integrals.md)还调用支持 128 位整数的 GNU C++17 编译器。Lean 与 Mathlib 均为 4.28.0。

~~~sh
python3 verify.py
python3 two-run/check_proof.py
python3 two-run/verify_review.py   # 单独复算第二轮对照，也包含在下一行
python3 two-run/check_extensions.py
cd Lean
lake build
lake env lean Audit.lean
~~~

[CI](../../.github/workflows/verify.yml) 还执行独立 Lean 测试，逐项核对[公理依赖](Lean/Audit.lean)。[索引检查](two-run/check_index.py)比较两版贡献表的编号、日期、公式、分类与引用目标，核对文档链接、[测试清单](Lean/README.md#tests)，并对照公理审计名单和源码验证本页与 Lean 导读中的定理名称。数值对照、有限证书与 Lean 证明各自独立。
