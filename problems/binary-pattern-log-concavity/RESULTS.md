# 研究结果与证明索引

[中文首页](../../README.zh-CN.md) · [English](../../README.md) · [中文导读](two-run/overview.zh-CN.md) · [English guide](two-run/README.md) · [Lean 定理与测试](Lean/README.md) · [文献对照](two-run/PRIOR_ART.md) · [多人拒绝](../refusal-screening/RESULTS.md)

[一般三元超图的精确式](../refusal-screening/proofs/split.pdf)　若最小横截数 $t\ge3$、余量 $s\ge1$，取 $b=\max(1,\lfloor(2s+7-t)/4\rfloor)$，则所有大小至多 $t+s$ 的极小横截集并集的最大值为 $t+b+(s+2-b)(tb+\binom t2)$。文稿确定了全部取等结构，对 $2s\ge t$ 给出两种证明。全参数结论使用计算机辅助证明，[多项式证书](../refusal-screening/checks/split_symbolic.py)覆盖无上界的整数区间。[Lean](../refusal-screening/formal/SplitCertified.lean) 已完整证明 $t=3$、$t\ge97,\ 2s\ge t$ 和 $t\ge4,\ 4(s+2)\ge7t$ 三个范围。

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

**直接查结论**　[双区间与临界根](#critical) · [恢复点与截断](#return-test) · [有限取等与切换](#finite-contacts) · [按参数找证明](#ranges) · [与 Lean 对照](#coverage) · [原题与其他模式](#按问题查找) · [复现与审计](#verify)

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

<a name="critical"></a>

### 双区间与临界根

[恢复点与有限表](#return-test) · [低得分](#low-scores) · [模式长度界](#pattern-bounds) · [大权重与六组例外](#permanent) · [最优串长与取等](#all-contacts) · [高得分与临界根](#high-scores)

[三位模式](#three-bit) · [系数符号](#signs) · [任意多根](#many-roots) · [固定中心的极限](#fixed-rate) · [无界得分](#unbounded-scores)

**[全参数双区间定理](two-run/critical-function/25-axis.md)**　对任意正整数 $P,K$，四方向全部合法整数参数和串长下，$\Gamma_{P,K}(z)=D_K(z/P^2)$ 的成立集至多由两个闭区间组成，计入孤立点和射线。两段可达。证明把较小起点的约束写成一个闭初段与实际 $p\ge55$ 子族成立集的交。最后的 $p=4$ 短串分别用[双格数递推](two-run/critical-function/25-edge.md)和[半圆积分](two-run/critical-function/25-four.md)处理。无穷次最优值切换恰在有限长串根 $W$ 属于成立集且没有有限中心在该处严格下穿时发生。全参数结论仍依赖解析证明和区间证书。见[Lean 已验证的范围](Lean/Axis.zh-CN.md)。

**[大截断覆盖所有正整数起点](Lean/Axis.zh-CN.md#uniform-cutoff)。** [Lean 证明稿](Lean/Patterns/AxisFlowHighCutoff.lean)在 $P\ge1$、$K\ge10^{18}$ 时直接给出原题的双区间上界。编译、示例和公理审计待核。

**[第二组参数的整条非负射线](Lean/Axis.zh-CN.md#second-ray)。** 取 $(P,K)=(2,1)$。对所有 $z\ge0$，下确界为 $(2-z)/3$，每个合法有限中心的间隙都严格大于它。验证待核。

**[两个截断的共同端点](Lean/Axis.zh-CN.md#third-interval)。** $E(1,2)=E(1,3)=[0,w]$，其中 $4.413436023<w<4.413436024$，$w$ 为方程 $3+16z+30z^2+10z^3-4z^4=0$ 的唯一正根。整个区间内，有限中心都取不到下确界。验证待核。[剩余的全称命题](Lean/Patterns/AxisFlowTipRemaining.lean)只需覆盖正整数 $P,K$ 中满足 $K<10^{18}$ 且 $P\ge3\ \lor\ (P=2\land K\ge2)\ \lor\ K\ge4$ 的情形。

**[最低得分为一时的宽度三估计](Lean/Axis.zh-CN.md#trio-ray)。** 当 $P=3,K=1$ 且 $0\le z\le5$ 时，下确界为 $2/3-4z/27$，任何有限中心都取不到。整条射线成立当且仅当所有 $p=5$、$k\ge4$、$z>5$ 的正支撑中心都满足 $G\ge 2/3-4z/27$。见 [Lean 下确界证明](Lean/Patterns/AxisFlowPathLineInitial.lean)和[单宽度判据](Lean/Patterns/AxisFlowSpareLine.lean)。

**从原始计数到双区间归约。** [`Patterns.Weighted.Axis.valid_iff`](Lean/Patterns/AxisWords.lean)与[`Patterns.Weighted.Axis.valid_closed`](Lean/Patterns/AxisClosed.lean)证明逐一比较有限中心的等价性和成立集的闭性。[`Patterns.Weighted.Axis.endpoint`](Lean/Patterns/AxisFailure.lean)证明当首个保留奇数列 $j>P$ 时，所有超过长串根的权重均失效。对剩余 $2\le P\le24$，[`Patterns.Weighted.Axis.Contacts.factor`](Lean/Patterns/AxisRecovery.lean)和[`Patterns.Weighted.Axis.Contacts.two_intervals`](Lean/Patterns/AxisRecovery.lean)在[三组明确的外部输入](Lean/Axis.zh-CN.md#reduction)下给出交集公式和区间数上界。

**[只截得分，保留所有模式长度和串长](Lean/Axis.zh-CN.md#band)。** 任意正整数 $P,K$ 下，若有第三段，则存在两个固定的全局有效权重 $b,d$，对每个足够大的 $J$ 都有 $u\le b\le v<w\le d$。在 $K\le k\le J$ 内，$u,w$ 从左恢复，$v$ 向右失效。每处都能选择一个在该点及紧邻失效侧最小化整段得分的有限中心，见 [`Patterns.Weighted.AxisBand.minimizing`](Lean/Patterns/AxisBandEdge.lean)。[`Patterns.Weighted.AxisBand.persist`](Lean/Patterns/AxisBandTriple.lean) 给出上述必要条件。[`Patterns.Weighted.AxisBand.criterion`](Lean/Patterns/AxisBandUniversal.lean) 表明只要有一个这样的 $J\ge j$ 就足以推翻区间数上界。这一等价式仍需配合排除三处接触的论证。

**[恢复与离开的斜率次序](Lean/Axis.zh-CN.md#slope)。** 记奇数支对数权重的下降速率为 $S=-z\,dO_j(z/P^2)/dz$。对任意正整数 $P,K$ 和 $z>0$，[`Patterns.Weighted.AxisBand.drop_strict`](Lean/Patterns/AxisBandOdd.lean) 给出 $S$ 严格递增，[`Patterns.Weighted.AxisBand.active`](Lean/Patterns/AxisBandSwitch.lean) 给出 $S\ge1/4$ 时奇数支严格生效。上述三处接触的前两处必须有 $-uG_i'(u)\le-vG_m'(v)$，见 [`Patterns.Weighted.AxisBand.necessary`](Lean/Patterns/AxisBandOrder.lean)。允许换支及单点。这是必要条件。

**[从原始串计数算导数](Lean/Axis.zh-CN.md#moments)。** 按额外模式命中次数求条件均值和方差，固定三个相邻得分。对每个权重 $z>0$ 和三列均正的中心，[`Patterns.Weighted.AxisBand.gap_deriv`](Lean/Patterns/AxisBandGap.lean) 与 [`Patterns.Weighted.AxisBand.tilt_deriv`](Lean/Patterns/AxisBandCurvature.lean) 给出间隙函数关于对数权重的前两阶导数。在上述两处接触还须有 $G_m'(v)\le G_i'(u)$。若 $K\ge2$、$u<v$、$G_i'(u)<0$，则严格，见 [`Patterns.Weighted.AxisBand.Edge.ordinary_strict`](Lean/Patterns/AxisBandOrdinary.lean)。

**[用较短串重算斜率](Lean/Axis.zh-CN.md#shorter)。** 四种方向均有 [`Patterns.Weighted.AxisFlow.difference`](Lean/Patterns/AxisFlowDifference.lean)。相隔 $p$ 的两长度上，得分 $i+1$ 的权重导数之差等于短串得分 $i$ 的普通单块总权重，已扣除边界项。对 $z>0$、$k\ge2$ 且三列均正的中心，[`Patterns.Weighted.AxisFlow.gap_derivative`](Lean/Patterns/AxisFlowShares.lean) 将间隙的导数写成按较短长度求和的表达式。每列归一化后非负，三列的二阶差分尚需控制。

**[中心得分必须允许一次额外命中](Lean/Axis.zh-CN.md#first-hit)。** 对正整数 $P,K$、$p\ge\max(P,8)$、$k\ge K$、$z\ge0$，若有限比较 $G\le D$，则 [`Patterns.Weighted.AxisFlow.first_hit`](Lean/Patterns/AxisFlowFirst.lean) 给出中心列一次项系数严格为正，因而 $n\ge2k+p-2$。边界和方向还能提高这个下界。证明比较了整条仿射直线与参照的两个分支，不要求 $j\le P$。当 $z>0$ 时，[`Patterns.Weighted.AxisFlow.shorter_witness`](Lean/Patterns/AxisFlowPositive.lean) 给出一个较短长度上的严格正贡献。

**[四位和五位模式的长度比较](Lean/Axis.zh-CN.md#length-minor)。** 对 $p=2,3$、任意 $z\ge0$、$k\ge0$ 和 $1\le n\le u$，[`Patterns.Weighted.AxisFlow.length_minor`](Lean/Patterns/AxisFlowLengthMinor.lean) 给出 $b_{u,k}b_{n,k+1}\le b_{n,k}b_{u,k+1}$。四种方向都允许，两边都不作除法。由此在相邻三列上递推，每一步移走一个双块，见 [`Patterns.Weighted.AxisFlow.descend_many`](Lean/Patterns/AxisFlowDescent.lean)。

**[首个截断的短模式](Lean/Axis.zh-CN.md#first-short)。** 对 $p=2,3$、$k\ge4$、$z\ge1$，[`Patterns.Weighted.AxisFlow.short_bound`](Lean/Patterns/AxisFlowShort.lean) 给出 $G\ge-2z/3$。结合单位区间、低得分及三位模式的证明，[`Patterns.Weighted.AxisBand.six_iff`](Lean/Patterns/AxisBandSix.lean) 将 $P=K=1$ 的全轴判据归约到 $p\ge4,\ k\ge4$、三列正支撑且 $2k+p\le n+4$ 的有限中心。此处 $n$ 和 $k$ 仍无上界。

**[双槽核的精确条件](Lean/Axis.zh-CN.md#first-window)。** 对 $p\ge4$、$z\ge0$，[`Patterns.Weighted.AxisFlow.regular_iff`](Lean/Patterns/AxisFlowThreshold.lean) 将整族核的对数凹性等价为 $8(p-3)z\le p(p-1)$。此时 $k^2(6p-14)G\ge-4(k+1)z$。由此 [`Patterns.Weighted.AxisBand.first_window`](Lean/Patterns/AxisBandFirstWindow.lean) 给出 $[0,5/4]\subseteq E(1,1)$，包括右端点的所有正支撑有限中心都严格超过参照。只有 $p+2<8z$ 的额外模式还可能违例。

**[一段失效固定一列](Lean/Axis.zh-CN.md#hole)。** 对所有正整数 $P,K$，[`Patterns.Weighted.AxisBand.pairs`](Lean/Patterns/AxisBandHole.lean) 将第三段等价地改写为两个固定的有效点和两个失效开区间。每个开区间都能固定同一个模式、方向和得分 $k\ge4$，两端的串长可以不同，但各自都取该列最小值。于是恢复时若 $p\ge55$，这段开始时也能选 $p\ge55$ 的离开点。[`Patterns.Weighted.AxisBand.obstruction`](Lean/Patterns/AxisBandObstruction.lean) 给出四种必要情形，仍须排除相应参数下的情形才能证明全部截断的区间数。

**[首个截断的三位模式](Lean/Axis.zh-CN.md#three)。** 对所有 $z>0$ 和 $p=1$ 的中心，在 $-G/z$ 上乘 $(1+\lfloor r/2\rfloor/(12z))^2$ 后仍严格低于[原上确界](Lean/ThreeBit.zh-CN.md#cap)，见 [`Patterns.Weighted.AxisBand.three_gain`](Lean/Patterns/AxisBandGain.lean)。取 $P=K=1$，由此和前三个得分的严格比较得到[任意 $z\ge0$ 都无三位模式取等或失效](Lean/Patterns/AxisBandThree.lean)。剩余比较仍需遍历 $p\ge2$。

<a name="return-test"></a>

#### 恢复点与有限检验

**[只数恢复点](Lean/LocalAxis.zh-CN.md)。** [`Patterns.Weighted.LocalAxis.returns_iff`](Lean/Patterns/LocalShape.lean)把双区间判据化为至多一个恢复点，孤立点计入。[`Patterns.Weighted.LocalAxis.compact_iff`](Lean/Patterns/LocalCompact.lean)证明每个紧集都有统一的串长检验表，当且仅当每个有效点两侧在一阶许可范围内的失效若任意靠近，就能由有界的模式参数与得分反复见证。此处没有假定二阶项非零。若 $j>P$，可取同一张表覆盖全轴。

**[两张表，无须预先知道截断](Lean/FiniteAxis.zh-CN.md)。** 把串长不超过 $M$ 的严格失效与串长不超过 $N$ 的全部通过交替排列。全参数双区间命题等价于对每个 $M$ 都有同一个 $N\ge M$，使所有参数在 $[0,M]$ 上都没有这样的四点。[`Patterns.Weighted.FiniteAxis.universal_counts`](Lean/Patterns/FiniteAxisUniversal.lean) 给出有限参数范围与计数检验。[`Patterns.Weighted.FiniteAxis.positions`](Lean/Patterns/FiniteAxisPositions.lean) 证明固定短串上界后，标记与有短串见证的真实恢复点最终按序一一对应，位置从左侧逼近。[独立程序](two-run/critical-function/universal_tables.py)已核对 $M=N=150$。无界量词仍须单独证明。

<a name="low-scores"></a>

#### 低得分与最短失效串

**[最低得分与下确界](Lean/LowScores.zh-CN.md)。** 任意 $P,K\ge1$ 和 $z\ge0$，四个方向的所有有限正中心若得分为 [1](Lean/Patterns/SingleScoreStrict.lean) 或 [2](Lean/Patterns/ScoreTwoStrict.lean)，都有 $G>D(P,z,K)$。因此保留原参照，搜索只需从 $L=\max\{3,K\}$ 开始。[`Patterns.Weighted.ScoreTwo.lower_iff`](Lean/Patterns/ScoreTwoBounds.lean) 无须假设下界。若下确界为实数，[`Patterns.Weighted.ScoreTwo.infimum`](Lean/Patterns/ScoreTwoBounds.lean) 给出 $\Gamma_{P,K}=\min(D(P,z,K),\Gamma_{P,L})$，特别地 $\Gamma_{P,2}=\min(3/4,\Gamma_{P,3})$。当 $P=1$ 时，[`Patterns.Weighted.ScoreTwo.shortest_equal`](Lean/Patterns/ScoreTwoCutoffs.lean) 与 [`Patterns.Weighted.ScoreTwo.shortest_optimizer`](Lean/Patterns/ScoreTwoOptimal.lean) 证明截断 2 和 3 的有效集与有限最优中心完全相同，连[最短失效见证](Lean/Patterns/ScoreTwoOptimal.lean)也相同。以上已在 Lean 内完成。

**[得分至 3 的完整分类](Lean/Third.zh-CN.md)。** 对 $1\le K\le3$，[受限下确界的成立集](Lean/Patterns/ScoreThreeWindow.lean)恰为一阶修正非负的区间。有限中心仅在 $K\in\{2,3\},\ p=P,\ k=3$ 时可能取等或失效，[充要条件](Lean/Patterns/ScoreThreeClassify.lean)还要求方向 III、$P=1,\ 10\le n\le12$，或方向 IV、$P=1,\ n\ge8$ 或 $P=2,\ n\ge18$。方向 IV 的[临界权重严格递减至长串端点](Lean/Patterns/ScoreThreeLimit.lean)。[两个相邻长度](Lean/Patterns/ScoreThreeSamples.lean)足以核实最短失效长度，例子包含超过 $10^{21}$ 的串长。对全部得分，[四点交替检验](Lean/Patterns/ScoreThreeReduced.lean)中两次较早的失效都必须由 $k\ge4,\ n\ge16$ 的中心见证。以上结论已在 Lean 中证明。[精确计算器](two-run/critical-function/third_score.py)供独立复算。

**[三个候选最优长度](Lean/ThirdOptimal.zh-CN.md)。** 只限制中心得分 $K\le k\le3$。在 $P\in\{1,2\},\ K\in\{2,3\},\ z>W$，Lean 证明[全部最优中心](Lean/Patterns/ThirdMinima.lean)都在方向 IV、$p=P,\ k=3$，长度唯一或相邻两项并列。若最短失效串长是 $n$，每个最优串长 $m$ 都满足 [精确界](Lean/Patterns/ThirdOffset.lean) $P+3\le 2n-m\le P+5$。另有 $P=1$ 时 $n\ge8,\ m\ge10$，$P=2$ 时 $n\ge18,\ m\ge30$。[反向构造](Lean/Patterns/ThirdSharp.lean)证明每对允许的整数都能在开区间内实现唯一最优。[精确实例](Lean/Patterns/ThirdExamples.lean)中，首个失效长度固定为 27，最优长度可为 48、49、50。

**[最短失效串](Lean/ShortWords.zh-CN.md)。** [`Patterns.Weighted.FiniteAxis.shortest_eight`](Lean/Patterns/FiniteAxisFirst.lean) 证明最短失效串长为八当且仅当 $P=1,\ K\in\{2,3\}$ 且权重超过 $24z^5-276z^4-502z^3-259z^2-52z-4$ 的唯一正根 $13.15352631758\ldots$。这只刻画串长八的起点。[`Patterns.Weighted.FiniteAxis.irreversible`](Lean/Patterns/FiniteAxisFifteen.lean) 证明串长不超过 15 的任何观测一旦失效就永远失效。故在任一有效权重之前，失效只能来自[串长至少 16](Lean/Patterns/FiniteAxisFifteen.lean) 的观测。

**[给定表的有限检验](Lean/LocalAxis.zh-CN.md#probe)。** 设串长界为 $N$。四个方向各自只取一种拆分，至多有 $8N^3$ 项比较。[`Patterns.Weighted.LocalAxis.cuts_count`](Lean/Patterns/LocalCount.lean)把候选接触权重限制在 $24N^3(2N+1)$ 个以内。[`Patterns.Weighted.LocalAxis.Table.full_test`](Lean/Patterns/LocalFinite.lean)仅检查每个候选权重和它左侧的一个有理数。[短模式的另一种归约](Lean/LocalAxis.zh-CN.md#transfer)在 $1\le P\le55$ 时只用有效点处的接触符号、局部高得分估计和长模式子族的形状。

<a name="pattern-bounds"></a>

#### 全轴上的模式长度界与有限表

**[模式有多长就够了](Lean/LongPattern.zh-CN.md)。** $p\ge5,\ 32(k+3)^2z\le p$ 时，四方向所有正支撑串长都满足 $G\ge D+1/(3n)$。证明比较加权行与零权重行，包含邻项为零的情形。[`Patterns.Weighted.LongPattern.third`](Lean/Patterns/LongPatternReference.lean) 与 [`Patterns.Weighted.LongPattern.below`](Lean/Patterns/LongPatternBound.lean) 给出 $k\le J,\ 0\le z\le U$ 时所有失效和取等位置都满足 $p<\max\{5,\lceil32(J+3)^2U\rceil\}$。

**[非负权重全轴共用的模式界](Lean/Uniform.zh-CN.md)。** 固定 $K\le k\le J$，写 $M=J+3$、$L=\lfloor K/2\rfloor$。当 $p\ge\max\{104M^3P,32M^2L(L+1)P^2\}$ 时，[`Patterns.Weighted.Uniform.third`](Lean/Patterns/UniformCutoff.lean) 给出对全部 $z\ge0$ 的有限串余量 $G\ge D+1/(3n)$。关键是[两端计数乘积的线性误差](Lean/Uniform.zh-CN.md#product)。若 $J$ 包含首个保留的奇数得分，[`Patterns.Weighted.Uniform.search`](Lean/Patterns/UniformSearch.lean) 给出同一批列上的有限选点，[并列数上界](Lean/Patterns/UniformCount.lean)也与权重无关。串长可随权重改变。[得分无界的配对证明](two-run/critical-function/07-search-transport.md)另用外部估计和证书。

**[得分有界的有限最小值](Lean/ScoreBands.zh-CN.md)。** $K\le k\le J$ 且 $j\le J$ 时，[`Patterns.Weighted.Ray.cap_table`](Lean/Patterns/RayCap.lean) 在一阶修正非负的整个区间给出一张有限表，和 $D$ 一起取最小即得下确界，包括所有并列最优中心。$j\le P$ 时覆盖整个非负轴。判定有效性则对所有 $P,K$ 都有[全轴有限表和有限代数分段](Lean/Patterns/RayCap.lean)。共用串长上界是存在性结论。

**[当权重趋于无穷](Lean/Ray.zh-CN.md)。** 在同一得分范围内，[`Patterns.Weighted.Ray.eventual_law`](Lean/Patterns/RayChoice.lean) 证明 $\Gamma_J$ 最终由同一个有理系数分式给出，分子和分母次数均至多 $J+1$。[`Patterns.Weighted.Ray.eventual_winners`](Lean/Patterns/RayWinners.lean) 还给出固定的有限最优中心集合，允许为空。证明同时处理 $1/z$ 和 $1/n$，包括[一次项为零时的二次项](Lean/Ray.zh-CN.md#corner)。全轴上用有限多个实系数有理函数表示最优值，等价于[一张固定表给出最优值](Lean/Patterns/RayGlobal.lean)。

**[所有权重和所有并列](Lean/Cover.zh-CN.md)。** 对每个固定的 $J\ge j$，[`Patterns.Weighted.Cover.band_continuous`](Lean/Patterns/CoverContinuous.lean) 给出下确界在整个非负轴上的连续性。[`Patterns.Weighted.Cover.band_entries`](Lean/Patterns/CoverColumn.lean) 用参照、一份有限表和方向 IV、$p=P,k=j$ 这一列同时覆盖最优值和所有并列。[`Patterns.Weighted.Cover.long_winners`](Lean/Patterns/CoverSequences.lean) 证明，若最优串长趋于无穷，则 $P<j$，一阶根在这个得分范围内有效，权重从右侧趋于该根。[`Patterns.Weighted.Cover.envelope`](Lean/Patterns/CoverAll.lean) 将结论中的有限表和单列表示推广到不限得分的情形，明确保留[两个解析假设](Lean/Cover.zh-CN.md#all)。

<a name="permanent"></a>

#### 大权重下的恢复与六组例外

**[全得分有效集无界的必要条件](Lean/Slope.zh-CN.md)。** [`Patterns.Weighted.Slope.necessary`](Lean/Patterns/SlopeExceptions.lean) 给出 $j\le P$，且 $(P,K)$ 须排除 $(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)$。否则[一个固定中心](Lean/Patterns/SlopeExceptions.lean)在所有充分大权重处都失效，得分至多为 $j$。六组例外有[宽度 $10^{-12}$ 的代数交点区间](Lean/Slope.zh-CN.md#six)，给出全局上界。[充分性和完整最终公式](two-run/critical-function/03-last.md)仍用解析归约和整数证书。

**[每个有界得分范围最终恢复的充要条件](Lean/Recovery.zh-CN.md)。** 保留 $K\le k\le J$ 且 $j\le J$ 时，上述必要条件同时充分，判据与 $J$ 无关。[`Patterns.Weighted.Recovery.recovery_iff`](Lean/Patterns/RecoveryClassification.lean) 和 [`Patterns.Weighted.Recovery.strict`](Lean/Patterns/RecoveryClassification.lean) 覆盖全部模式拆分和串长。条件满足时，所有有限正支撑中心最终同时严格高于参照。否则同一个固定中心足以永久压低参照。[`Patterns.Weighted.Recovery.closed_form`](Lean/Patterns/RecoveryDecision.lean) 将有限搜索化为两个参数的判断。

**[哪些固定中心能一直失效？](Lean/Permanent.zh-CN.md#list)** 若 $j\le P$，由 [`Patterns.Weighted.Permanent.frequent_iff`](Lean/Patterns/PermanentClassification.lean) 及 [`Patterns.Weighted.Permanent.crossing_iff`](Lean/Patterns/PermanentClassification.lean)，在任意大的权重处失效等价于入选表格，也等价于从唯一的代数交点之后一直失效。所有入选者都有 $p=P,\ n=2k+\rho+d+P-3$。每个方向与得分只剩一个串长，拆分不限。得分至多 $14$、串长至多 $30$，方向 III 的[同一个例子](Lean/Patterns/PermanentSharp.lean)同时达到两界。对每个固定的 $J\ge14$，全部失效中心最终恰好是同一张表。由 [`Patterns.Weighted.Permanent.fourteen`](Lean/Patterns/PermanentTransfer.lean)，若某一得分上界以上最终一致严格通过，则上界可取 $14$。

**[六组例外的最早交点与最终最优得分](Lean/Champion.zh-CN.md)。** 只看长期失效的固定中心，方向 III 最先过线。$P=5$ 时取第 5 分，$P=6,7$ 时取第 $K$ 分。[`Patterns.Weighted.Champion.Root.reduce`](Lean/Patterns/ChampionFirst.lean) 将这整批中心换成一个闭区间约束，仍要检查其他中心。对 $z\ge200$，名单内的[全部最优者](Lean/Patterns/ChampionMinimum.lean)都在方向 III。$P=5$ 时得分依次从 5 换到 6 再到 7，切换权重为 $239239/431$ 和 $355628/53$，在切换点并列。$P=6,7$ 时一直取 $K$。

对每个固定的 $J\ge j$，在 $K\le k\le J$ 的**全部**正支撑中心上，[`Patterns.Weighted.Champion.formula`](Lean/Patterns/ChampionBand.lean) 和 [`Patterns.Weighted.Champion.winners`](Lean/Patterns/ChampionBand.lean) 给出最终的直线和所有最优中心。均为方向 III、$p=P,\ n=2k+P-3$。$P=5$ 时 $k=\min(J,7)$，其余取 $k=K$。去掉得分上界所需的[附加假设](Lean/Patterns/ChampionGlobal.lean)只要求某个统一权重后 $k>14$ 时 $G\ge D$。

**[最短额外模式为三位](Lean/ThreeBit.zh-CN.md)。** 取 $P=1,K\ge2$ 及任意固定 $J\ge j$。[`Patterns.Weighted.ThreeBit.winners`](Lean/Patterns/ThreeBitBand.lean) 证明，在 $K\le k\le J$ 内，最终恰由方向 IV、$p=1,k=j$ 的两个拆分取得最小值。随 $j=3,5$ 或 $j\ge7$，串长依次为 $10,12$ 或 $(3j+7)/2$。[`Patterns.Weighted.ThreeBit.resolve`](Lean/Patterns/ThreeBitTies.lean) 在每个正权重下都能区分两组斜率并列的串长。[`Patterns.Weighted.ThreeBit.sharp`](Lean/Patterns/ThreeBitSharp.lean) 构造了得分和权重同时趋于无穷、$-G/z$ 从上方趋于 $2/3$ 的序列。三位模式的上界由[有限系数法](two-run/dimer-sign.zh-CN.md#score)给出。若还允许更长模式，见[取消得分上界所需的条件](Lean/ThreeBit.zh-CN.md#all)。

<a name="three-bit"></a>

#### 三位模式与边界项

实际模式长度为三位是 $p=1$。最短模式长度为三位是 $P=1$，还包括所有更长模式。按[两者的关系](Lean/Excess.zh-CN.md#scope)核对适用范围。

**[仅限三位模式的全得分结论](Lean/ThreeBit.zh-CN.md#cap)。** 保持 $p=1$，允许任意正权重和全部 $k\ge K$。损失 $-G/z$ 的上确界 $U_K$ 在 $K=1$ 时为 $4/3$，在 $j=3$ 时为 $24/25$，在 $j\ge5$ 时为 $2(j+4)/(3(j+2))$。由[`Patterns.Weighted.ThreeBit.cap_lub`](Lean/Patterns/ThreeBitCap.lean)和同文件的严格性，所有中心都达不到它。若 $K\ge2$，一个中心的损失达到或超过 $U_{j+1}$ 就能[排除全部更高得分](Lean/Patterns/ThreeBitTail.lean)。因此即使得分不限上界，[`Patterns.Weighted.ThreeBit.restricted`](Lean/Patterns/ThreeBitRestricted.lean)也给出同一对最终最优者。

**[Hermite 极限中的锐常数](Lean/HermiteRate.zh-CN.md)。** 对 $a>0,m\ge3$，[`Patterns.Weighted.HermiteRate.sharp`](Lean/Patterns/HermiteRateSharp.lean) 给出三步归一化损失的上确界。无边界修正时为 $2/3$，有边界修正时降为 $40/147$。[`Patterns.Weighted.HermiteRate.optimal_iff`](Lean/Patterns/HermiteRateSequences.lean) 允许余量逐项改变。趋于上确界当且仅当 $a\to0^+$ 且余量最终落在 $\{3,5\}$ 或 $\{10\}$。这给出[高分估计第 5 节](two-run/global-tail.md#hermite-rate)极限公式的锐界，有限串计数到极限的过渡另行处理。

**[三位模式的全部余量](Lean/Excess.zh-CN.md)。** 对 $p=1$ 的实际串计数，[`Patterns.Weighted.DimerSign.uniform`](Lean/Patterns/DimerSignHigh.lean) 给出对所有 $z>0$ 一致的渐近上界。方向 III、IV 对应 $2/3$，方向 I、II 对应 $40/147$。当 $k\to\infty$ 时，由 [`Patterns.Weighted.DimerSign.optimal_iff`](Lean/Patterns/DimerSignOptimal.lean)，$-G/z$ 趋于相应上界当且仅当 $k/z\to0$ 且余量最终只取上述指定值。[`Patterns.Weighted.Excess.sharp`](Lean/Patterns/ExcessSharp.lean) 用 $z=k^2$ 实现全部三个最优余量。给定 $p\ge2$ 的高分估计，[`Patterns.Weighted.Excess.transfer`](Lean/Patterns/ExcessUnbounded.lean) 可推出 $p\ge1$ 的高分估计。

<a name="signs"></a>

#### 有限权重下的系数符号

**[三位模式的有限变号定理](two-run/dimer-sign.zh-CN.md)。** 取 $p=1$，固定正支撑中心。令 $r=k+\rho$、$s=k+d$、$m=2n-2s-r-\epsilon$。行列式 $b_k^2-b_{k-1}b_{k+1}$ 在 $r$ 次以下的系数全非负。仅当 $r$ 为奇数且 $m\ge3$ 时存在正根，根唯一且为单根，此后 $-G/z$ 严格递增至[显式锐界](two-run/dimer-sign.zh-CN.md#limit)。若 $m\ge3$，所有 $z>0$ 下都有 $-G/z<4/(k+1)+8/(m+4)$。这直接排除了得分和余量同时趋于无穷时的正极限损失。这里比较的是 $G$ 与零，参照 $D$ 的比较另需论证。证明用有限求和与二项式系数，[自动机](two-run/verify_global_activity.py)独立核对小规模实例。Lean 稿由[系数符号](Lean/Patterns/DimerSignSigns.lean)接回[原始行列式](Lean/Patterns/DimerSignLiteral.lean)，得到[`Patterns.Weighted.DimerSign.bound`](Lean/Patterns/DimerSignBound.lean)。[变号判据与单根](Lean/Patterns/DimerSignCross.lean)和[极限](Lean/Patterns/DimerSignLimit.lean)另有 Lean 稿。正根下界见组合证明。

**[三位模式的显式得分门槛](two-run/dimer-sign.zh-CN.md#score)。** 对任意正权重和串长，$-G/z<C_\epsilon+4/(k+1)$，其中 $C_0=2/3$、$C_1=40/147$。若余量不在各自的最优集合 $\{3,5\}$、$\{10\}$ 中，常数可依次降至 $3/5$、$15/56$。所以 $(k+1)(u-C_\epsilon)\ge4$ 足以保证损失严格小于 $u$。见[有限修正](Lean/Patterns/DimerSignCorrection.lean)和[`Patterns.Weighted.DimerSign.threshold`](Lean/Patterns/DimerSignPeak.lean)。

**[四至六位模式的完整变号判据](two-run/small-pattern-sign.zh-CN.md)。** 设 $2\le p\le4$，中心有正支撑。记 $r=k+\rho$、$\sigma=\epsilon+d-\rho$。行列式只可能在 $r$ 次出现负系数，恰在 $r=2l+1$ 且 $n\ge\sigma+(p+2)(l+1)$ 时有唯一的正根，根为单根。所有 $z>0$ 均满足 $-G/z<4/(k+1)$，故这些模式的高分上界可直接由有限不等式推出。证明用[二元生成函数](two-run/small-pattern-sign.zh-CN.md#kernel)和[奇偶修正](two-run/small-pattern-sign.zh-CN.md#six)。Lean 稿覆盖[消元](Lean/Patterns/SmallSignSeries.lean)、[奇偶估计](Lean/Patterns/SmallSignParity.lean)与[偶数行边界比较](Lean/Patterns/SmallSignEven.lean)，尚未贯通完整的符号证明。

**[七位起每个正奇数次都有反例](two-run/small-pattern-sign.zh-CN.md#negative)。** 设 $p\ge5$、$m\ge0$、$r\ge2m+3$。取 $n=k+d+r+(p-2)m+(p-3)$，则行列式的次数恰为 $2m+1<r$ 且最高系数为负，方向和拆分不限。Lean 稿从 [`Patterns.Weighted.SmallSign.polynomial`](Lean/Patterns/SmallSignLiteral.lean) 的实际串计数出发，给出 [`Patterns.Weighted.SmallSign.negative`](Lean/Patterns/SmallSignFailure.lean) 和 [`Patterns.Weighted.SmallSign.every_split`](Lean/Patterns/SmallSignFailure.lean)。这排除了低次系数全非负的推广。双区间定理另有参照函数的比较。

[最高次系数的充要条件](Lean/Patterns/SmallSignHighest.lean)和[正根的存在性](Lean/Patterns/SmallSignRoot.lean)不需要低次系数的符号假设。对应的 Lean 定理为 [`Patterns.Weighted.SmallSign.high_iff`](Lean/Patterns/SmallSignHighest.lean) 与 [`Patterns.Weighted.SmallSign.lower_odd_root`](Lean/Patterns/SmallSignRoot.lean)。

<a name="many-roots"></a>

### 一个中心的普通对数凹性可以反复改变

**[任意次，全部是正单根](two-run/many-roots.zh-CN.md)。** 任给 $d_*\ge1$，同一组 $p,k,n$ 对所有方向和拆分都给出 $d_*$ 次行列式，恰有 $d_*$ 个正单根，普通对数凹成立集有 $\lfloor d_*/2\rfloor+1$ 个分支。还可让归一化间隙与给定有界区间内的每个常数都恰好相交 $d_*$ 次。这里固定一个中心，双区间定理还要和变化的参照函数比较并对中心取交。

[四根例子](two-run/many-roots.zh-CN.md#four)只需 $p=16,k=18,n=64$。另有[从八位起的二次族](two-run/many-roots.zh-CN.md#eight)，得分下限 $11$ 不能再降。一般构造是数学证明，[整数复核](two-run/verify_many_roots.py)只检验有限例子。

四次例子的 Lean 稿从 [`Patterns.Weighted.ManyRoots.compute`](Lean/Patterns/ManyRootsCount.lean) 的有限计数公式出发。由 [`Patterns.Weighted.ManyRoots.Match64.determinant`](Lean/Patterns/ManyRootsQuartic.lean) 得整系数四次式，再由 [`Patterns.Weighted.ManyRoots.four_roots`](Lean/Patterns/ManyRootsQuartic.lean) 得四个互不相交的开区间和全部非负权重上的线性因子分解。

**[统一的两根族](two-run/many-roots.zh-CN.md#eight)。** 令 $p\ge6,\ k\ge11,\ n=2k+\rho+d+p-2$。保留左常数项的贡献，得到不分小参数的严格比较 $99\cdot77/(100\cdot230)+760/207>4$。由 [`Patterns.Weighted.ManyRoots.FamilyAt.margin`](Lean/Patterns/ManyRootsComparison.lean) 和 [`Patterns.Weighted.ManyRoots.all_pairs`](Lean/Patterns/ManyRootsTwo.lean)，每种拆分、每个方向均有两个正单根。得分为十时，[`Patterns.Weighted.ManyRoots.ten_strict`](Lean/Patterns/ManyRootsTen.lean) 给出一个恒正例子。

<a name="fixed-rate"></a>

#### 固定中心的极限斜率

**[先让权重趋于无穷，再优化中心](two-run/fixed-rate.zh-CN.md)。** 对 $p\ge2$，令 $H(c)=(k+2)\lim_{z\to\infty}(-G_c(z)/z)$。若 $P=2,3$，上确界为文中的 $C_P$。若 $P=4,5$，上确界为 $1/2$。若 $P=6$ 且 $K\le11$，恰在方向 III、$p=6$、$k=\max(6,K)$、$n=2k+3$ 取到最大值，所有拆分均可。其余 $P\ge6$ 的上确界是 $C_P$。八位的这段范围是唯一可取到的情形。对 $p=2,3,4$，所有 $z>0$ 都有 [`-(k+2)G/z < C_p`](two-run/fixed-rate.zh-CN.md#full)。固定中心的极限与[同时变化的估计](two-run/global-tail.md)分开使用。

Lean 稿用 [`Patterns.Weighted.FixedRate.limit`](Lean/Patterns/FixedRateScore.lean) 从实际串计数定义极限。[`Patterns.Weighted.FixedRate.best_lub`](Lean/Patterns/FixedRateMaximum.lean) 统一给出最优常数，[`Patterns.Weighted.FixedRate.attained_iff`](Lean/Patterns/FixedRateMaximum.lean) 判定能否取到，[`Patterns.Weighted.FixedRate.best_iff`](Lean/Patterns/FixedRateMaximum.lean) 刻画所有等号位置。[`Patterns.Weighted.FixedRate.closed_max`](Lean/Patterns/FixedRateEquation.lean) 将 $C_P$ 写成闭区间上的唯一最大值。对 $P\ge3$，[`Patterns.Weighted.FixedRate.equation`](Lean/Patterns/FixedRateEquation.lean) 证明临界点方程在开区间上恰好有一个根。各情形和证明范围见[索引](two-run/fixed-rate.zh-CN.md#lean)。

[取整构造](Lean/Patterns/FixedRateApproximation.lean)逼近每个参数值。对于 $p\ge6$ 的短行，[`Patterns.Weighted.FixedRate.wide`](Lean/Patterns/FixedRateWide.lean) 把 $H\ge4/p^2$ 限制到 $p=6,m=0,v=1,k\ge4$。八位切换中，[`Patterns.Weighted.FixedRate.eight_best`](Lean/Patterns/FixedRateEight.lean) 找出有理式的最优分数，[`Patterns.Weighted.FixedRate.beats_shapes`](Lean/Patterns/FixedRateSix.lean) 与 [`Patterns.Weighted.FixedRate.beaten`](Lean/Patterns/FixedRateSix.lean) 证明两侧严格比较，[真实计数例子](Lean/Patterns/FixedRateCandidate.lean)取到所列有理值。另有[有理式和实际串计数核对](two-run/verify_fixed_rate.py)。

<a name="unbounded-scores"></a>

#### 从有界得分到全得分

**[怎样推广到无界得分？](Lean/Recovery.zh-CN.md#tail)** 起效权重仍可依赖 $J$。由 [`Patterns.Weighted.Recovery.strict_tail_iff`](Lean/Patterns/RecoveryEscape.lean)，若上述判据成立，只需且必须排除 $z,k$ 同时趋于无穷且 $G\le D$ 的序列。[`Patterns.Weighted.Recovery.valid_of_estimate`](Lean/Patterns/RecoveryTransfer.lean) 以[独立高分估计](two-run/global-tail.md)为假设得到全得分的最终恢复判据。

**[精确斜率与渐近线](Lean/Slope.zh-CN.md#rate)。** 令 $R=4/((j+2)P^2)$。对任意 $0\le x\le y$，[`Patterns.Weighted.Slope.optimal`](Lean/Patterns/SlopeOptimal.lean) 给出最优上界 $D(x)-D(y)\le R(y-x)$，且 $D(z)+Rz$ [非减趋于](Lean/Patterns/SlopeAsymptote.lean) $Q_j+(j-1)(j+3)/(3(j+2))$。[`Patterns.Weighted.Slope.classify`](Lean/Patterns/SlopeParallel.lean) 因而能判定所有始终有支撑、间隙为 $a-bz$ 且 $b\ge R$ 的中心是否唯一一次穿过参照。

<a name="all-contacts"></a>

#### 最优串长、全部取等与整数判定

**[任意权重下的全部最优串长](Lean/IntegerSearch.zh-CN.md)。** 对 $z\ge0$、$K\le k\le J$ 且 $j\le J$，Lean 证明[有限选点](Lean/Patterns/IntegerSearchMinimum.lean)同时给出下确界并保留所有有限取等中心，包括一阶根右侧。设 $\Gamma_J$ 为受限下确界。若 $\Gamma_J<D$ 则必在有限串达到。任一最终恒等于 $D$ 的列都在 $(k+1)p-1$ 处[严格失效](Lean/Patterns/LastShiftWitness.lean)。每列只需比较初始有限段和[次数至多 $4(k+d)-2$ 的多项式](Lean/Patterns/IntegerSearchDegree.lean)每个实根给出的两个整数。$\Gamma_J$ 在每个给定权重处是[次数至多 $J+1$ 的有理系数多项式之比](Lean/Patterns/IntegerSearchField.lean)。推广至全体得分的[充要条件和充分估计](Lean/Patterns/IntegerSearchAll.lean)另列。[独立程序](two-run/score_band.py)还找出最早违例。$P=1,K=4,J=8,z=120$ 时，首个违例在方向 III、串长 9，最小值在方向 IV、串长 12。

**全得分有效集上的接触。** [`Patterns.Weighted.Ray.finite_pairs`](Lean/Patterns/RayContacts.lean) 证明，在全轴上，有效权重与得分不超过 $J$ 的取等中心组成的二元组只有有限多个。一列两两不同的有效取等权重上，任取相应中心，其得分都趋于无穷，无需假设权重收敛。[`Patterns.Weighted.Ray.global_test`](Lean/Patterns/RayDetect.lean) 给出全得分有效性可用固定串长表和一阶符号判定的充要条件，包括[无穷远处所需的条件](Lean/Ray.zh-CN.md#scores)。

**[不限有效权重的所有违例与取等](Lean/Ratio.zh-CN.md)。** 取 $K\le k\le J$ 且 $j\le J$。遍历全部非负权重，曾经低于参照的中心集合有限，当且仅当 $j\le P$，见 [`Patterns.Weighted.Ratio.finite_iff`](Lean/Patterns/RatioDichotomy.lean)。所有与参照取等的权重和中心组成的二元组有限，[也与此等价](Lean/Patterns/RatioDichotomy.lean)。允许同一权重处有其他中心更低。若 $j>P$，在超过一阶根的任一权重处，每个充分大串长都能给出违例。

**[大权重段的显式串长截断](Lean/Ratio.zh-CN.md#length)。** 若 $j\le P$，对固定得分上界 $J$，一旦权重充分大，所有曾在该权重满足 $G\le D$ 的正支撑中心都满足 $3\le p<B$ 和 $n<\epsilon+\lfloor r/2\rfloor p+s+\mathbf1_{\{r\ \mathrm{odd},\ \epsilon=0\}}$。这里 $B$ 为[全轴模式截断](Lean/Uniform.zh-CN.md)，$r,s,\epsilon$ 为铺法下标、二项式下标和边界偏移。[`Patterns.Weighted.Ratio.table`](Lean/Patterns/RatioTable.lean) 不要求该中心全局最优。起效权重只证明存在。证明用[矩形配对](Lean/Ratio.zh-CN.md#product)直接处理取整和斜率，仍需单独处理更高得分。

**[怎样用整数计算逐列判定？](Lean/Space.zh-CN.md)** 取 $K\le k\le J$ 且 $j\le J$。[`Patterns.Weighted.Space.decides`](Lean/Patterns/SpaceDecision.lean) 和 [`Patterns.Weighted.Space.window_bounded`](Lean/Patterns/SpaceDecision.lean) 给出只用整数的充要判定。返回真等价于存在一个固定中心长期失效，也等价于这段得分的有效集有上界。返回假则所有充分大的权重都通过这段得分。要推广到全部得分，仍需一致控制高得分。

若 $j\le P$，连同全部拆分在内的[失效中心集合最终固定](Lean/Patterns/SpaceStable.lean)。写 $m$ 为中项次数，则只剩 $p\ge5,\ r\ge2m+3$ 及 $n=r+s+(p-2)m+p-4+v$，其中 $v=0,1$ 且 $p-4+v\ge2$。按[编号](Lean/Patterns/SpaceProbe.lean) $2m+v<k$，每列至多检验 $k$ 个位置。[三个二项式计数](Lean/Space.zh-CN.md#ties)就能处理斜率不等的情形。平手时再比较消去分母后的整数多项式，从最高非零项决定符号。当 $m\ge1$ 时，[`Patterns.Weighted.Recovery.positive_strip`](Lean/Patterns/RecoveryBracket.lean) 用四个单变量正系数多项式和两个递推不等式排除全部长期失效。在 $m=0$ 时，[进一步的比较](Lean/Permanent.zh-CN.md#proof)排除 $v=0$ 并逐项判定 $v=1$。

<a name="high-scores"></a>

#### 高得分、密度界与临界根

**[用有限行证明密度上界](Lean/Bulk.zh-CN.md#pressure)。** 对所有正整数 $P,K$、$z>0$，成立必有 $D\le h_P(z)$，见 [`Patterns.Weighted.AxisPressure.valid_bound`](Lean/Patterns/AxisPressureWitness.lean)。若 $h_P(z)<D$，对每个给定的 $J$，方向 III 均有 $k>J$ 的有限违例。证明从字面计数的正系数递推得到最优得分比例的极限，再对两个半径的最优得分比较取导数。无需高得分近似。等号处能否有严格的有限违例还需要额外论证。

**[大权重下的斜率检验](Lean/Bulk.zh-CN.md#share)。** 对 $P,K\ge1$ 和 $z\ge2000\max(P,55)^2$，若有效则 $D<23/25$ 且首个保留奇数支的对数下降量 $S>1/4$，见 [`Patterns.Weighted.AxisPressure.large_drop`](Lean/Patterns/AxisPressureLarge.lean)。构造精确的 $7/8$ 单体比例压低密度，另一侧用两步递推的导数抬高参照。若 $S\le1/4$，方向 III 有得分任意高的有限违例。此结论还不控制有限接触中心的导数。

**[分隔两个候选范围](Lean/Bulk.zh-CN.md#strip)。** 对 $P\ge55$、$K\ge278$，整个闭区间 $506P^2\le z\le756P^2$ 都有 $p=P$、方向 III、得分任意高的有限违例，见 [`Patterns.Weighted.AxisPressure.excluded_strip`](Lean/Patterns/AxisPressureSeparate.lean)。四个有理数检验给出密度上界，参照下界由特征根与递推的导数得到。每个正的有效点必在左边且 $S<3/100$，或者在右边且 $S>1/4$。若有第三段，则[两种接触检验](Lean/Patterns/AxisPressureCases.lean)中有一种对全部足够大的截断同时成立。仍需在 Lean 中排除这两种接触。

**[所有起点的高截断](Lean/Axis.zh-CN.md#high)。** 记 $M=\max(P,55)$。若 $K\ge278$ 且 $P\ge55$ 或 $PK\ge45000$（两种情形都要求 $K\ge278$），则 [`Patterns.Weighted.AxisPressure.full_strip`](Lean/Patterns/AxisPressureOffsetStrip.lean) 给出 $506M^2\le z\le756M^2$ 整段失效。额外模式用 $p=M$，参照保留 $P$。若有第三段，[`Patterns.Weighted.AxisPressure.high_obstruction`](Lean/Patterns/AxisPressureHigh.lean) 要求 $p<55$ 的恢复，或 $p\ge55$ 且 $G>0.966$ 的缓慢恢复，或 $p\ge55$ 且 $G<0.944$ 的快速离开。对 $k\ge124$，[负参照界](Lean/Patterns/AxisPressureNegative.lean) 再把 $G\ge0$ 的接触限制在 $z/p^2<k^2/36$。

**[长串的条件方差](Lean/Axis.zh-CN.md#reserve)。** 对含 $i$ 个槽、初始偏移 $a$ 的行，按每种铺法的权重和二项式阶数 $s$ 加权，考察选完 $s$ 个位置后的剩余长度。在 $p\ge4$、$1\le R$、$i,s\le R$、$a+(i+2R)p\le n$ 时，其方差不超过 $ip^2/4$。若偏移加一后仍在范围内，均值下降至少 $11/12$ 且至多 $1$。证明只用有限递推，容许任意非负标记权重和边界权重。

**[长串的三行比较](Lean/Axis.zh-CN.md#diagonal)。** 若 $1\le r,s\le R$、$p\ge4$ 且 $n\ge a+(r+1+2R)p$，上下相邻行改用中心阶数 $s$ 时，乘积上界除阶乘因子外还严格省下 $p/(8n)$ 的比例。若串长下界再增加 $p$，则可在同阶行列式上逐次移走两槽，直到奇行或偶行初值。这是有限长度比较，仍需控制末端项与参照值之差。

**[奇行误差](Lean/Axis.zh-CN.md#odd-margin)。** 若 $p\ge55$、奇槽数 $r\ge279$、阶数 $s\le r+1$、扣除方向偏移后 $n\ge(3r+4)p$ 且 $z/p^2\le506$，则同阶行列式的奇行余项相对于奇列损失的增量至多为 $6/n$，由三行比较的 $p/(8n)$ 吸收。

**[长串的严格比较](Lean/Axis.zh-CN.md#long-words)。** 回到四方向原计数，扣除偏移后 $N\ge(3r+4)p$。若 $p\ge49$，则 $r$ 偶数或 $p>P$ 时，任意非负权重下均严格高于参照值。若 $p\ge55$、$k\ge278$，则只要 $z/p^2\le506$ 也有严格比较。因此高截断的前侧接触只能发生在较短串上。长串后侧接触还须 $p=P$、$r$ 奇数、$z>506p^2$。

**[所有权重下的长串宽度界](Lean/Axis.zh-CN.md#long-cap)。** 对任意正整数 $P,K$，令 $j$ 为首个不低于 $K$ 的奇数。若 $N\ge(3r+4)p$ 且比较值不高于参照，则 $p<32(j+1)$。当 $p\ge49$ 时还须 $p=P$、$r$ 奇数、$3P(r-j)<4(r+2)$。若再有 $r>j$，则 $N<2s(r+2)$。这些界不依赖权重，仍有首个奇槽数以及较短串需要处理。

**[长串的长度下界](Lean/Axis.zh-CN.md#long-band)。** 在 $p\ge49$、$N\ge(3r+4)p$、$z\ge0$ 下，间隙不高于参照值还要求 $(s-1)(p-1)(p-3)<12N$ 及 $(r-j)(p-1)(p-3)<48(r+4)$。若 $24(j+6)\le(p-1)(p-3)$，槽数只能是 $j$。

**[同阶奇行误差](Lean/Axis.zh-CN.md#effective)。** 在 $p\ge4$、$r$ 为奇数、$2\le s\le r+1$ 且 $N\ge(3r+4)p$ 时，记 $B=(s-1)(p-1)(p-3)/(12N)$。对 $B\le1$，改用 $u=p(1-(1-B)s/(2(N-rp-s)))$ 给出同阶误差上界 $E_r(z/u^2)$。

**[一次项传到实际槽数](Lean/Axis.zh-CN.md#actual-cap)。** 若 $p\ge55$, $k\ge278$, $N\ge(3r+4)p$, $z\ge0$ 且 $G\le D$，则 $3(r-j)p^2<13(r+2)$。只有 $j\ge20(p+2)$ 才能有 $r>j$。方向 IV 在 $j$ 的一次项若非负，则在 $r$ 处至少一样大。

**[长串接触的均值检验](Lean/Axis.zh-CN.md#mean-test)。** 对 $P\ge1$, $K\ge278$ 的受限接触，当 $p\ge55$、$N\ge(3r+4)p$ 且一次项为正时，只须排除 $N(H_{r-1}^{s-1}-H_{r+1}^s)\le(C_{r+1}-C_{r-1}+1)(N-3ps/2)$。其中 $H$ 是自由长度的条件均值，$C$ 是原权重下的平均耗时。

**[长串排除与等价判据](Lean/Axis.zh-CN.md#long-exclusion)。** 任意 $P,K\ge1$，实际宽度 $p\ge55$、得分 $k\ge278$、可用长度 $N\ge(3r+4)p$ 时，有效权重处严格有 $G>D$。相邻两槽的均值误差至多 $4pt/5$，变阶误差至多 $3pt/8$，其中 $t=ps/N$。保留必要的权重限制后可删去这一族长串，得到完全相同的有效集。

**[一次几何倾斜的判据](Lean/Axis.zh-CN.md#tilt-length)。** 设 $s\ge256$, $9/10\le q<1$, $M=s/(1-q)$。在权重 $q^a$ 下，若剩余长度相对 $M-1/2$ 的二阶矩至多 $12M^2/(25s)$，则二项式加权后的方差至多 $M^2/(2s)$，并得到阶数 $s+2$ 的严格长度对数凹性。

**[中段长度比较](Lean/Axis.zh-CN.md#middle-length)。** 首边为零，$p\ge55$, $s\ge258$, $i\le s+2$，只要 $200n\ge100ip+47(s-2)p$，就有 $B_s(n)B_s(n+2)<B_s(n+1)^2$，对所有非负权重成立。这里 $i$ 是固定槽数。

**[中段相邻槽比较](Lean/Axis.zh-CN.md#middle-minor)。** 允许任意非负首边权重。若 $p\ge55$、$s\ge278$、$|r-s|\le1$、$3rp\le4n$ 且 $n\le(3r+4)p$，奇数槽 $r$ 在固定阶数下的相邻行乘积至多是中心平方的 $1+x^r/C_r(x)^2$ 倍，$x=z/p^2$。

**[中段换阶与奇数槽排除](Lean/Axis.zh-CN.md#middle-order)。** $p\ge55$、$k\ge278$、$3rp/4\le n\le(3r+4)p$ 时，两槽均值下降比换阶损失至少多出 $T/300$。结合固定阶数的乘积界，对任意非负权重排除这一段的全部奇数槽行。

**[短串归约](Lean/Axis.zh-CN.md#only-short)。** 保留权重本身的必要条件。当实际 $p\ge55$、$k\ge278$ 时，只需检验 $4n<3rp$ 且 $z/P^2<85(k+1)(j+2)$ 的行。$n$ 为可用长度，$r$ 为槽数，$j$ 是不小于 $K$ 的首个奇数。该等价归约还保留小宽度与低得分情形。

**[串长下界](Lean/Axis.zh-CN.md#short-floor)。** 对实际得分 $k\ge2$，取等或违反不等式的行必须对每个 $2\le t\le p$ 满足 $(p-t)(2k-2)<L\log(16(k+2)^2(1+z/\binom t2))$。这里 $L$ 是原始串长。上段保留的 $p\ge55$、$k\ge278$ 的短串还须满足 $p(2k-2)<8L\log(k+2)$。

**[接触点两侧的串长比较](Lean/Axis.zh-CN.md#dilation)。** 对任意起点和四个方向，正权重接触点的两个相邻串长分别给出关于 $-zG'$ 的一次不等式。精确恒等式保留了首边项。求数值斜率界还需控制两个修正项的得分差。

**[短串上的导数上下界](Lean/Axis.zh-CN.md#speed)。** 实际得分 $k\ge132$、槽数 $r$、可用长度 $4N<3rp$ 时，两个系数都至少为 $1/10$。结合接触点的两侧比较，得到斜率上下界。高截断的证明仍需控制修正项。

**[多一位时的额外命中数](Lean/Axis.zh-CN.md#pair-order)。** 当 $p\ge24$、自由阶数 $s\ge2$、$L+1\le(s-1)p$ 时，次数较高的系数与次数较低的系数满足交叉乘积比较。正权重且两行非空时，额外命中的平均次数不下降。

**[用相邻整数串长控制斜率](Lean/Axis.zh-CN.md#arc-slope)。** 对 $k\ge2$ 的正权重接触点，用同一圆周上的九个实数给出间隙与两侧斜率界。两侧可独立选取半径及长度标记。解析数值界仍待验证。

**[唯一半径与对数界](Lean/Axis.zh-CN.md#saddle)。** 若 $P\ge55$、$K\ge278$ 时出现第三段，则存在满足 $-p\log x<10\log(k+2)$ 的候选半径。在两种整数平移下，主项及其一阶导数同时抵消。仍需验证积分界。

**[圆周积分的外弧误差](Lean/Axis.zh-CN.md#wave-tail)。** 对高截断候选，九个积分在除以中心计数前都可截断到指定圆弧。以实半径上的计数上界除以标准差为单位，误差至多 $3\cdot10^{-12}$。中央圆弧仍须估计。

**[中央圆弧上的两根](Lean/Axis.zh-CN.md#centered-roots)。** 两种接触检验已化成九个归一化实数上的二次式与四次式。对高截断候选，在 $|\sigma\theta|\le10$ 且单格比例至少为四分之一时，舍去次根的逐点误差不超过 $10^{-16}$。得分没有上界，主根的幂可以用固定三十项的对数展开估计。完整积分与符号检验仍待完成。

**[两根的衰减](Lean/Axis.zh-CN.md#root-decay)。** $p|\theta|\le2\pi$ 时的根模估计同时使用单格、双格选择和自由长度的方差。在 $k\ge278$、$p|\theta|\le2$、$|\sigma\theta|\ge10$ 时，两根各自的 $r-1$ 次幂的模至多为 $5\cdot10^{-14}(10/|\sigma\theta|)^{46}$。这一步尚未估计振幅。

**[九个读数的一段积分误差](Lean/Axis.zh-CN.md#outer-track)。** 高截断鞍点候选满足 $e\ge1/4$、$p/\sqrt V\le10$ 时，省略保留弧中 $|\sigma\theta|\ge10$ 且 $p|\theta|\le2$ 的一段，连同原截断，九个归一化读数各自误差至多为 $1.1\cdot10^{-6}$。Lean 稿包括振幅与二阶余项，尚须完成其余两段及较小比例的估计。

**[大得分下的一段积分](Lean/Axis.zh-CN.md#large-circle)。** 在高截断鞍点候选中，$k\ge5\,000\,000$ 时九个读数都可截到 $2\sigma/p$，各自误差至多 $3\cdot10^{-12}$。若 $e\ge1/4$，保留 $[0,10]$ 的计数项给出只含中心与曲率的必要条件，误差按 $1+\mu^2/V$ 缩放。Lean 稿还需验证和积分下界。

**[大得分下的单格比例下界](Lean/Axis.zh-CN.md#negative-ratio)。** 对 $k\ge10^{18}$ 的高截断候选鞍点，Lean 稿从奇数列比较和两根的相对大小推出 $H<1.2$，排除 $e\le1/4$。结合[计数估计](Lean/Axis.zh-CN.md#profile-test)，得到 $e>0.41$ 与 $H=\mu^2/V<1.0073$。若 $G<0.944$，还有 $H<0.9514$。编译和公理审计待核。

**[大得分下的宽度和斜率主项](Lean/Axis.zh-CN.md#radial)。** 对 $p\ge55$、$k\ge10^{18}$ 的高截断候选鞍点，Lean 稿将 $a=1/[p(1-x)]$ 限制在 $0.09$ 以下，斜率主项 $T<0.165$。若 $z/p^2<506$，还有 $a>0.055$、$e>1/2$ 及 $T>0.0029$。编译和公理审计待核。

**[两种单侧误差](Lean/Axis.zh-CN.md#slope-errors)。** 对 $P\ge55$、$K\ge10^{18}$，若有效集有第三段，Lean 归约稿要求某个候选满足前段 $T-L>0.0028$ 或后段 $R-T>0.085$。首个保留奇数列的下降率界适用于更广的范围，详见链接。归一化保持斜率不变，积分参数 $p/\sigma\le1/4000000$，前段改进为 $1/100000000$。归约待编译。

**[九个积分量的容差](Lean/Axis.zh-CN.md#slope-tolerance)。** 对 $P\ge55$、$K\ge10^{18}$，若有效集有第三段，则一定有候选的某个归一化读数偏离目标，在前段超过 $1/2500$ 或后段超过 $1/100$。每项误差不超过 $E\in[10^{-10},1/100]$ 时斜率误差至多 $7E$。在乘以共同倍数之前，外圈截断误差至多 $1/5000000$。这些结论待编译。

**[长模式与大截断的双区间证明稿](Lean/Axis.zh-CN.md#large-cutoff)。** 对 $P\ge55$、$K\ge10^{18}$，[最终命题](Lean/Patterns/AxisFlowLargeCutoff.lean)只以上述两个下界为前提，结论是有效集至多两段。九个坐标共用一个高斯质量，中央误差多项式的加权积分至多 $5805$。该稿无需外部区间证书。分文件编译、测试与公理审计待核，尚未完成全参数形式化。

**[大截断下的反例条件](Lean/Axis.zh-CN.md#remote-weights)。** 对 $P\ge1$、$K\ge10^{18}$，[Lean 稿](Lean/Patterns/AxisFlowRemoteObstacle.lean)把可能反例限制到实际参数 $P\le p\le54$。低权重交点满足 $1<z<1530650$。高权重交点须同时满足 $P\ge18$、$K<\exp(129)$，且有限行间隙比该行鞍点处的密度比低超过 $1/60$。两类交点仍待排除，编译与公理审计待核。

**[长串的低权重比较](Lean/Axis.zh-CN.md#compact-long)。** 记槽数为 $r$、可用长度为 $N$。当 $p\ge4$、$k\ge10^{18}$、$N\ge(3r+4)p$、$1\le z\le1530650$ 时，[代码稿](Lean/Patterns/AxisFlowCompactLong.lean)给出有限行间隙严格大于参考值。高权重长串退出点另须满足 $p=P$、槽数为奇数、$25(r+2)<27(j+2)$，其中 $j$ 是不小于 $K$ 的最小奇数。分文件编译、测试与公理审计待核。

**[进入点的串长上界](Lean/Axis.zh-CN.md#all-widths)。** 对全部 $p\ge1$，把长串条件改为 $N\ge(3r+4)\max(p,4)$，则 $k\ge10^{18}$、$1\le z\le1530650$ 时仍有严格比较。因此大截断反例中的低权重进入点须满足 $n\le162k+378<163k$。该条件保留对实际得分 $k$ 的依赖。[代码稿](Lean/Patterns/AxisFlowCompactLength.lean)待编译与公理审计。

**[有效集之外的闭区间](Lean/Axis.zh-CN.md#forbidden)。** 若 $1\le P\le55$、$K\ge10^{18}$，则 $[1187800,10^{32}P^2]$ 与有效集不交。对 $1\le P\le54$，若又有 $P\le17$ 或 $K\ge\exp(129)$，则有效权重全部小于 $1187800$。[代码稿](Lean/Patterns/AxisFlowEntryRegions.lean)待编译和审计，剩余区域内的连通性尚未证明。

**[小宽度下的方差上界](Lean/Axis.zh-CN.md#packed)。** 对 $1\le p\le54$、$0<x<1$、$0<z\le1187800$，[证明稿](Lean/Patterns/AxisFlowCompactMargin.lean)给出 $\mu^2-V\ge(1+e)(1+g)/2048$。宽度 1 单独计算，另 53 个宽度由 119 段整数证书覆盖。编译和公理审计待核，有限串的误差仍需另证。

**[三个计数共用一个积分](Lean/Axis.zh-CN.md#single-test)。** 对正权重、宽度 $p\ge1$ 和相邻三行均有支撑的情形，[半径唯一](Lean/Patterns/AxisFlowFullRadius.lean)。当 $K\ge10^{18}$ 时，反例将要求某个三行积分为负。若 $P\le17$ 或 $K\ge\exp(129)$，积分必须来自 $1<z<1187800$，且该点的密度比大于 $1+3/5000000$。[证明稿](Lean/Patterns/AxisFlowScanAlternatives.lean)待核。

**[最短串附近的严格比较](Lean/Axis.zh-CN.md#edge-spacing)。** 取 $k\ge10^{18}$。若 $0\le z\le1187800$，[代码稿](Lean/Patterns/AxisFlowEdgeRule.lean)在 $p\ge4$、$n\le2k+4000$ 或 $p\ge5$、$n\le2k+10^7$ 时给出 $G>1$。对 $p\ge18$、$0\le z\le4k^2$、$n\le2k+10^{13}$，[同一结论](Lean/Patterns/AxisFlowEdgeRemote.lean)也已写成 Lean 稿。宽度 $p=3$ 允许所有 $z\ge0$，在 $n\le2k+10^5$ 时[同样得到严格比较](Lean/Patterns/AxisFlowTripleGap.lean)。在 $p=2$、$0\le z\le1187800$ 下，[递推比较](Lean/Patterns/AxisFlowDoubleGap.lean)也覆盖这一长度范围。若 $p=1$、$0\le z\le1187800$，[三步比较](Lean/Patterns/AxisFlowUnaryGap.lean)给出 $2n\le3k+6000$ 时的严格界。在紧区间剩余反例条件中，所有宽度都满足[总方差下界](Lean/Patterns/AxisFlowCompactTotal.lean) $rV>1199$。验证待核。

**[负积分的统一必要条件](Lean/Axis.zh-CN.md#scaled-test)。** 对 $K\ge10^{18}$，若有第三段，紧区间或高权重分支必有 $rV>1199$、$H>b+3/5000000$ 且归一化半圆积分为负。[多项式公式](Lean/Patterns/AxisFlowPulseValue.lean)允许重根，在标准化变量 $|u|\le100$ 时[两根间距](Lean/Patterns/AxisFlowPulseCentral.lean)至少为 $1/2$。积分下界未完成，验证待核。

**[两个根在半圆上的衰减](Lean/Axis.zh-CN.md#root-decay)。** 在紧区间的剩余候选中，若 $x\le10^{-9}$，则所有 $|t|\le\pi$ 上有 $|A|^{r-1}\le\exp(-u^2/13)$ 与 $|B|^{r-1}\le\exp(-\sigma^2/10)$，这里 $u=\sigma t$。[分开估计两个根](Lean/Patterns/AxisFlowAnglePowers.lean)之前先保留双格砖和两个最短单格砖之间的相位差。从 $16$ 至 $\pi\sigma$ 的[尾积分](Lean/Patterns/AxisFlowCircleBudget.lean)绝对值至多为 $H/50000$。验证待核。

**[小半径时的三阶余项](Lean/Axis.zh-CN.md#tiny-expansion)。** 紧区间候选满足 $x\le10^{-9}$ 时，令 $v=(1+q)t^2V$。在 $0\le t\le1$ 上，[中心化方程](Lean/Patterns/AxisFlowTinyAverage.lean)的余项至多为 $tv/2$，没有随宽度增长的因子。在 $0\le u\le8$ 上，[主根的幂](Lean/Patterns/AxisFlowTinyWindow.lean)与 $e^{-u^2/2}$ 的误差至多为 $(u/68+1/1000)u^2e^{-u^2/3}$。分离最后的相位后，[振幅](Lean/Patterns/AxisFlowTinyEnvelope.lean)与 $1$ 的距离至多为 $2.01t+10^{-4}$。验证待核。

**[紧区间候选的半径下界](Lean/Axis.zh-CN.md#tiny-exclusion)。** 对 $x\le10^{-9}$，实部积分在 $[0,16]$ 上的下界 $H/10$ 与反例所需的严格上界 $H/50000$ 矛盾。因此 [CompactScan.radius_floor](Lean/Patterns/AxisFlowTinyExclude.lean) 将紧区间分支缩至 $10^{-9}<x\le163/164$。验证待核。

**[剩余紧区间的圆弧](Lean/Axis.zh-CN.md#broad-arc)。** 依据半径选 $m=54$ 或 $164$。在 $mt\ge1/20$ 时舍去整段，在另一段仅舍去次根。两者共用的[绝对值上界](Lean/Patterns/AxisFlowBroadDecay.lean)在整段的积分至多为 $10^{-12}$。计入主根后，从 $u=10$ 起的[尾积分](Lean/Patterns/AxisFlowBroadBudget.lean)绝对值至多为 $H/10^9$。当 $0\le u\le10$ 时，主根幂乘振幅后的[实部误差](Lean/Patterns/AxisFlowBroadEnvelope.lean)至多为 $(40+31u^2+5u^4)(mt)^2e^{-u^2/3}$。验证待核。

**[截断的中间归约](Lean/Axis.zh-CN.md#cutoff-reduction)。** [紧区间估计](Lean/Patterns/AxisFlowCompactExclude.lean)直接覆盖任意正整数 $P$ 与 $K\ge2\cdot10^{56}$。在 $K\ge10^{18}$ 下，只有 $18\le P\le54$ 且 $K<e^{129}$ 时还要用[高权重论证](Lean/Axis.zh-CN.md#uniform-cutoff)。验证待核。

**[高权重候选](Lean/Axis.zh-CN.md#high-share)。** [短串排除稿](Lean/Patterns/AxisFlowFarExclude.lean)用有符号比较值消去两根估计中相同的损失项。对 $K\ge10^{18}$，潜在反例必须有宽度 $p=P$ 的长串。设 $j$ 是不小于 $K$ 的首个奇数，列数 $r$ 必为奇数且 $j\le r$、$25(r+2)<27(j+2)$。验证待核。

**[高权重长串](Lean/Axis.zh-CN.md#high-long)。** 若 $p\ge18$、$r,s\ge10^{18}$、$\lvert r-s\rvert\le1$、$n\ge(3r+4)p$ 且 $r$ 为奇数，高权重证明稿给出方差上界 $4\cdot10^{10}p^2$ 和同阶两步均值的单侧误差上界 $ps\cdot p/(50n)$。验证待核。

**[任意截断下的高实际得分](Lean/Axis.zh-CN.md#actual-score)。** 对所有 $P,K\ge1$，当 $0\le z<1187800$ 且 $k\ge10^{18}$，宽度 $p\le54$ 的每个正中心都严格高于原参照。较大的模式只剩短串。若 $K\le11990$ 且 $z\le1187190.2024$，所有宽度均可排除 $k\ge10^{18}$。验证待核。

**[全轴得分窗口](Lean/Axis.zh-CN.md#low-window)。** 对 $P\ge18$、$1\le K\le89$，以及 $18\le P\le54$、$1\le K\le123$，原有效集等于 $k<10^{18}$ 的窗口。对 $P\ge55$，还可用 $(j+1)P\le\max(11556,90(P+35))$，其中 $j$ 为首个保留奇数。若再有 $P<j$，全轴共用一张有限表。对任意 $P\ge1$、$1\le K\le11990$，在 $[0,1187190.2024]$ 上也有统一有限表。改用 $k<10^{40}$ 可把前两组全轴范围的起点都降到 $P=6$，在一次项允许范围的有界部分，可用有限表和原参照确定下确界。验证待核。

**[从宽度四开始的窗口](Lean/Axis.zh-CN.md#small-edge)。** 当 $p=4$、$k\ge10^{160}$、$n\le2k+10^{45}$ 时，间隙 $G>1$ 对所有 $z\ge0$ 成立。结合其他串长的估计，$4\le P\le54$、$1\le K\le123$ 的全轴窗口可以取 $k<10^{160}$。验证待核。

**[所有起始宽度的低截断](Lean/Axis.zh-CN.md#initial-range)。** 对所有 $P\ge1$、$1\le K\le89$，以及 $1\le P\le54$、$1\le K\le123$，同一得分窗口 $k<10^{160}$ 覆盖整个非负轴。若首个保留奇数 $j>P$，还能得到全轴有限判据和代数端点，段数上界仍需证明。验证待核。

**[命中次数配对](Lean/Axis.zh-CN.md#hit-pairs)。** 若中列满足有限阶超对数凹性，且三列满足系数配对不等式，则对所有 $z\ge0$ 的正支撑中心有 $G\ge-Az-B/4$。用于 $P=K=1$ 时要另证这两项前提。另由平方恒等式证明长度比值的单步和多步上界。验证待核。

**[两次长度平移](Lean/Axis.zh-CN.md#ulc-shift)。** 对 $p\ge2$，平移一次后与 $xF_s$ 比较，$s\ge4$ 时把二次平移的差缩减到交叉项。当 $s\ge7$ 时得到因子 $1+5/(3(s-2))$。验证待核。

**[首边项比较](Lean/Axis.zh-CN.md#ulc-boundary)。** 当 $p\ge1$、$q\le s+1$、$n\ge t$ 时，$g_q(n)\le4g_w(t)$，标记项占比的降幅至多为 $1/3$。当 $s\ge7$ 时，二项式因子的比较也覆盖右端没有标记项的情形。验证待核。

**[固定得分的超对数凹性](Lean/Axis.zh-CN.md#ulc-rows)。** 对 $p\ge1$、$s\ge0$、$r\le s+1$，首边合并后的整行满足 $r$ 阶超对数凹性。四个方向在所有 $k\ge1$ 下，间隙下界仍需证明跨得分配对。验证待核。

**[相邻三个得分](Lean/Axis.zh-CN.md#transport)。** 固定任意命中次数 $i$，三个得分下的计数满足 $a_i c_i\le b_i^2$，包括零项。当 $p\ge5$、$k\ge4$ 且（$A\ge1$ 或 $A(p-1)^2\ge32$）时，两个支撑边缘均已覆盖，内部两种方向待证。验证待核。

**[内部比值](Lean/Axis.zh-CN.md#transport-ratio)。** 对 $p\ge5$、$k\ge16$、$A,B\ge0$，反向判据在 $Ap^2\ge200$ 或同时满足 $A\ge1$、$B\ge2000$ 时成立。在边缘条件下只剩正向判据。验证待核。

**[命中数配对界](Lean/Axis.zh-CN.md#transport-gaps)。** 对 $p\ge15$、$k\ge16$、$z\ge0$，中心计数为正时有 $G\ge-200z/(p-1)^2$。当 $p\ge7$、$k\ge75$ 时还有 $G\ge-(z+10000)$。对 $P=K=1$，当 $p\ge15$ 时只剩 $k\le15$。验证待核。

**[长度间距判据](Lean/Axis.zh-CN.md#separated)。** 若任意自由部件数下相邻得分行在长度间距至少 2 时保序，则 $p\ge3$ 且中心计数为正时有 $k^2(6p-14)G\ge-4(k+1)z$。借助二元子式和稳定乘子，可归约到零个自由部件。验证待核。

**[宽度四的二元级数](Lean/Axis.zh-CN.md#bivariate)。** 当 $p=4$ 时，相邻得分行在长度间距至少二处保序，因此对所有非负权重和正中心计数有 $10k^2G\ge-4(k+1)z$。在 $P=K=1$ 时仅余 $p\ge5$。验证待核。

**[首个截断的宽度范围](Lean/Axis.zh-CN.md#first-widths)。** 当 $p\ge24$、$k\ge4$ 时有 $G\ge-512z/(p-1)^2$。在 $P=K=1$ 时仅需检查 $5\le p\le23$，其中 $p\ge15$ 时仅余 $k\le15$。当 $p\ge5$、$k\ge4$ 时，在边界条件下只需正向比较。当 $p\ge15$、$k\ge16$ 时有 $G\ge-200(p-2)^2z/(p-1)^4$。验证待核。

**[受限部件的贡献](Lean/Axis.zh-CN.md#bounded-parts)。** 当 $k\ge4$ 时，$G$ 的下界为 $-15z/16$（$p\ge11$）、$-11z/12$（$p=10$）和 $-8z/9$（$p=9$）。当 $P=K=1$ 时等价判据仅余 $5\le p\le8$。验证待核。

**[受限窗口末项的变化](Lean/Axis.zh-CN.md#window-change)。** 对 $5\le p\le8$、$k\ge4$ 有 $G\ge-4z/5$。验证待核。

**[首个截断的整条非负射线](Lean/Axis.zh-CN.md#first-ray)。** 对 $P=K=1$，成立集为 $[0,\infty)$。每个非负权重下，下确界都不能由有限串取到。对 $p=5$、$k\ge4$ 有 $G\ge-4z/5$。验证待核。

**[固定命中次数的加强比较](Lean/Axis.zh-CN.md#diagonal-gain)。** 对任意宽度、正得分及命中次数，令 $s=k+\delta$，则 $(s+1)b_{k-1,i}b_{k+1,i}\le s b_{k,i}^2$。缩放后的配对条件可推出 $G\ge(k+1)/(s+1)-Az-B/4$。验证待核。

**[实际宽度二的牛顿比较](Lean/Axis.zh-CN.md#width-two-newton)。** 在 $(P,K)=(2,1)$ 时，实际宽度 $p=2$ 的有限正中心对一切 $z\ge0$ 有 $G>(2-z)/3$。验证待核。

**[前缀和的阶乘加权不等式](Lean/Axis.zh-CN.md#row-newton)。** 前缀和判据给出 $p=3$ 的乘积界。对 $(P,K)=(2,1)$，宽度三的正中心在一切 $z\ge0$ 时满足 $G>(2-z)/3$。验证待核。

**[分组后的乘积比较](Lean/Axis.zh-CN.md#row-blocks)。** 在 $(P,K)=(2,1)$ 时，实际宽度 $p=4$ 的有限正中心对所有 $z\ge0$ 满足 $G>(2-z)/3$。验证待核。

**[第二组参数到权重四](Lean/Axis.zh-CN.md#adjacent-lengths)。** 在 $(P,K)=(2,1)$ 时，整个区间 $0\le z\le4$ 都有效。每个正的有限中心都严格高于下确界 $(2-z)/3$。验证待核。

**[宽度从十八起的矩估计](Lean/Axis.zh-CN.md#wide-moments)。** 矩估计适用于 $p\ge18$。反向比较和正向的两个边界长度在 $p\ge6$ 时已经成立。验证待核。

**[从宽度七起的统一估计](Lean/Axis.zh-CN.md#window-slope)。** 当 $p\ge7$ 且 $k\ge4$ 时，四项矩估计给出 $G\ge(k+1)/(k+2)-z/3$，对所有 $z\ge0$ 成立。验证待核。

**[宽度六及以上的比较](Lean/Axis.zh-CN.md#six-slots)。** 当 $p\ge6$ 且 $z\ge0$ 时，每个正有限中心都有 $G>(2-z)/3$。验证待核。

**[宽度五的比较](Lean/Axis.zh-CN.md#five-slots)。** 对 $p=5$、$k\ge4$，命中次数的配对比较给出所有 $z\ge0$ 上的 $G>(2-z)/3$。多项式证明用到十一个锥和三类边界。验证待核。

**[首个奇得分为三时的比较](Lean/Axis.zh-CN.md#third-cutoff)。** 对 $p=1$、$k\ge4$，在整个 $1\le z\le9/2$ 上有 $G>\tfrac45(1-4z^3/(1+2z)^2)$。验证待核。

**[固定双格数的逐项比较](Lean/Axis.zh-CN.md#pieces)。** 对任意 $p\ge1$，$s+1$ 个自由部件和 $q$ 个有界部件的相邻余量计数比介于 $1+s/(t+1)$ 和 $1+(s+q)/(t+1)$。当 $q\le s+2$ 且满足链接中的两组条件之一，按双格数分组后的相邻项乘积至多是对应中心项乘积的 $64$ 倍。尚须合并需要移动双格的项。

**[从右邻移走一个双格](Lean/Axis.zh-CN.md#to-left)。** 对 $p\ge55$ 和导读所列两组余量及普通格条件，移到左边的逐项代价至多为 $25$。两边都没有普通格时，若 $p\ge32$、$15(t+p)\le4p(s+2)$、$k\le2(i+1)$，移除一个双格后补回非负权重，逐项代价至多为 $9z/(5(kp)^2)$（$k\ge1$）。

**[从左邻移走一个双格](Lean/Axis.zh-CN.md#to-right)。** 在 $p\ge55$、$k\ge278$ 及导读各自的余量和铺法条件下，移到右边的逐项代价至多为 $85$。移除的逐项代价在补回非负权重后至多为 $z/(10(kp)^2)$。

**[短串的整行比较](Lean/Axis.zh-CN.md#short-words)。** 令 $N$ 为扣除方向偏移后的长度，$j$ 为首个不小于起始得分 $K$ 的奇数。对 $p\ge55$、$k\ge278$、$4N\le3(k+1)p$、$z\ge0$，四个方向都满足 $10(kp)^2 b_{k-1} b_{k+1}\le (1740(kp)^2+19z)b_k^2$。在起点 $1\le P\le p$、$1\le K\le k$ 下，若间隙不高于参照值，必有 $z/P^2<85(k+1)(j+2)$。

**[紧邻全局有效权重的失效](Lean/Axis.zh-CN.md#tight)。** 若有第三段，任意正整数起点和截断都有紧接在一次全局通过后的有限窗口离开点，距离可任意小。$P\ge55$, $K\ge278$ 时可选一次项严格为正的前侧或后侧接触。后侧满足 $z>756P^2$，且 $z/P^2\ge10^{28}$ 时必须有 $G<1/5$。

**[连续密度与全局最优](Lean/Bulk.zh-CN.md)。** 对 $p\ge1$、$z>0$、$0<x<1$，[`Patterns.Weighted.LocalAxis.weight_bound`](Lean/Patterns/LocalProfile.lean)和[短模式界](Lean/Patterns/DensityLength.lean)证明 $H_p(x,z)\le1$ 只可能发生于 $16\le p+2<4\sqrt z$。截在 1 的下确界[在紧集上取到](Lean/Patterns/LocalFloor.lean)，且[连续](Lean/Patterns/LocalTube.lean)。[`Patterns.Weighted.LocalAxis.Rectangles.uniform_minimum`](Lean/Patterns/LocalMinimum.lean)在[有限列条件](Lean/Bulk.zh-CN.md#columns)下给出有界权重区间上的矩形归约，并保留全部最优中心。[长模式条件已消去](Lean/Patterns/LongPatternApplications.lean)。[高得分尾界与低密度处的严格改进](two-run/envelope-effective.md)可由解析证明提供。在一阶许可范围的紧子集上，[全局值也可归约到有限个串长和参照](Lean/Patterns/LongPatternFull.lean)。

**[首次接触的权重](Lean/Barrier.zh-CN.md)。** 每个 $p\ge14$ 有唯一的 $Z_p$。在该点，$1$ 是真正取到的最小值。权重更大时密度有严格低于 $1$ 的点。[指数下界](Lean/Patterns/BulkBarrier.lean)给出 $Z_p>72p^2\exp(70/p+800/p^2)>10^6$。在 $p=55$ 时，[有理数检验](Lean/Patterns/BulkWitness.lean)给出 $Z_{55}<1187190.20276$。当 $p\ge300000$ 时有 $Z_p<73p^2$。

**[临界权重最小的两个长度](Lean/Peak.zh-CN.md)。** 额外模式长度 $57$ 和 $58$ 严格排在最前面。[上下界](Lean/Patterns/PeakOrder.lean)为 $1187190.2024<Z_{55}<1187190.20276$ 和 $1187224.0945<Z_{56}<1187224.09485$。其余 $p\ge14$ 均有 $Z_p>1187300$。Lean 中的[逐行证明](Lean/Peak.zh-CN.md#row)使用 38 组三个有理数和覆盖所有半径的同一不等式，独立于[区间验证程序](two-run/verify_density.py)。连续密度若低至 $1/(1+d)$、$d\ge0$，还需 $z>1187190.2024\exp(5.89d)$。

**[哪些参数可直接排除高得分？](Lean/Barrier.zh-CN.md#region)**　对任意 $P$ 和 $K\le89$，以及 $P\le55,K\le209$，都有 $D<0.9999h_P(z)$，其中 $z>0$，$h_P$ 为截在 1 的密度下确界。对任意 $K$，在 $0<z\le1187190.2024$ 时有相对余量 $1/\max(10000,K+3)$。在[这些范围](Lean/Patterns/BulkRegion.lean)内，从连续密度回到整数串只需[一个给定精度的高得分尾界](Lean/Barrier.zh-CN.md#tail)。在此假设下，[有限搜索](Lean/Patterns/BulkCases.lean)检验成立性并[保留全部最优者](Lean/Patterns/BulkTail.lean)。

**哪个奇数列的一阶项最先变号？** [离散证明](two-run/critical-function/04-discrete.zh-CN.md)给出统一曲率下界。[`Patterns.Weighted.Axis.first_exists`](Lean/Patterns/AxisMinimum.lean)和[`Patterns.Weighted.Axis.sole_iff`](Lean/Patterns/AxisMinimum.lean)证明最小正根存在及相邻两列的判据。[`Patterns.Weighted.Axis.IntegerTest.table_correct`](Lean/Patterns/AxisTable.lean)用整数递推核验[25 组区间与唯一最优列](two-run/critical-function/verification/critical.txt)，包括 $P=500,\ j=867$。一般无并列性另见[消元证明](two-run/critical-function/04-rigidity.md)。

**[一阶临界根处的二阶项](Lean/Second.zh-CN.md)**　[`Patterns.Weighted.Second.gap_error`](Lean/Patterns/SecondGap.lean)从四方向原始计数给出任意固定模式、分数 $k\ge1$ 与权重 $z\ge0$ 的二阶公式，余项为 $O(n^{-3})$。[`Patterns.Weighted.Second.Bounds.certify`](Lean/Patterns/SecondCertificate.lean)用整数矩递推核验[256 组符号](Lean/Second.zh-CN.md#signs)。对 $P=1,\ 10\le K\le31$，$P=2,\ K=58,59$ 和 $P=3,\ K=690,691$，[`Patterns.Weighted.Second.strict_endpoint`](Lean/Patterns/SecondEndpoints.lean)无条件证明 $1\le\max E<W$。正号只给出该列长串的严格性。全参数的[二阶唯一变号](two-run/critical-function/06-second.md)另用解析论证和区间证书。

<a name="finite-contacts"></a>

### 有限取等与最优串长

**[最短反例与最优值公式](Lean/Joint.zh-CN.md)**　对任意正整数 $P,K$，在 $z\ge1$ 时，[`Patterns.Weighted.Joint.active_iff`](Lean/Patterns/JointActive.lean)刻画所有极限等于参照的固定列。在任意有限一阶根 $W$ 的右侧，[`Patterns.Weighted.Joint.root_dichotomy`](Lean/Patterns/JointFirst.lean)证明最短反例可取固定中心，或所有反例长度趋于无穷。上述 26 组负号参数均属[第一种](Lean/Patterns/JointExamples.lean)。给定有限列覆盖和有限接触点的非零右导数，[`Patterns.Weighted.Joint.infinite_iff`](Lean/Patterns/JointSwitch.lean)把无穷多有理分支的必要性等价地化为 $W\in E$ 且没有严格下穿的有限取等。一般参数下这两项输入见[全轴归约](two-run/critical-function/03-all-axis.md)和[取等分类](two-run/critical-function/25-axis.md)。

**[从首次失效到最优串长](Lean/Turning.zh-CN.md)**　方向 IV、$p=P$、首个保留奇数列 $j>P$，设根处间隙的二阶项为正。[`Patterns.Weighted.Turning.certified_switches`](Lean/Patterns/TurningCertified.lean)覆盖 486 组确定正号的 $(P,K)$。从右边靠近一阶根时，在该列的长串中，[每个充分大整数都单独最优一段](Lean/Patterns/TurningMinima.lean)。[最优长度除以首次失效长度趋于 2](Lean/Patterns/TurningValue.lean)，[取整误差极限区间宽度为 1](Lean/Patterns/TurningSharp.lean)，两种[阈值的代数次数均至多 $2j$](Lean/Patterns/TurningAlgebraic.lean)。

**[即使短串与基准相切，什么时候仍会无穷切换？](Lean/CriticalOrder.zh-CN.md)**　Lean 证明，对任意 $K\le k\le J$ 且 $j\le J$，正权重的左侧总有有限多个有理公式。右侧若需要无穷多个公式，只可能在有效的一阶根处。在这里，[全部失效中心](Lean/Patterns/CriticalOrderEarly.lean)恰为一张固定有限表和方向 IV 的长串尾部。每个充分小的右邻域内，都能找到一个权重使长串最优值严格胜过整张表，当且仅当右侧需要无穷多个公式。若首次失效长度发散，首个非零修正项的阶数为 $r$，则任意最优长度与首次失效长度之比[趋于 $r^{1/(r-1)}$](Lean/Patterns/CriticalOrderCounts.lean)。这里允许二阶项为零，没有断言存在这样的参数。

给定有限列覆盖，[全得分判据](Lean/Patterns/CriticalOrderSwitching.lean)允许分别对每个固定取等中心选权重。只要右邻域内的最小值都能取到，[有限多个实系数有理公式等价于同一固定中心持续最优](Lean/Patterns/CriticalOrderFormula.lean)，这一步无需覆盖、导数或得分界。

**何时给出全局最优？** 若反例串长都趋于无穷，且有有限列覆盖，[`Patterns.Weighted.Turning.Ladder.global_rate`](Lean/Patterns/TurningGlobal.lean)给出全局最优值偏离参照的二阶极限，[`Patterns.Weighted.Turning.Ladder.global_count`](Lean/Patterns/TurningCount.lean)用整数最优长度之差精确计数局部折点。判定全部并列和全局最短反例所需的界见[假设表](Lean/Turning.zh-CN.md#global)。

**[有限取等的次数和位置](Lean/Contacts.zh-CN.md)**　任意正整数 $P,K$ 下，[每个得分 $k$ 的固定中心至多有 $3(k+1)$ 个非负取等权重](Lean/Patterns/ContactCount.lean)，均为大于 1 的代数数。若 $p\ge2$，[代数次数严格小于串长](Lean/Patterns/ContactMinimal.lean)。[`Patterns.Weighted.Joint.recurrent_boundary`](Lean/Patterns/ContactNearby.lean)只需某个有界的模式和分数范围能给出任意近的反例，就能推出有效边界点为代数数。给定有效性或有限最优性，[有理权重给出有理最优值](Lean/Patterns/ContactField.lean)。这些论证不依赖外部区间证书。

**取等中心的定位。** 对 $2\le P\le24$，[`Patterns.Weighted.Joint.contact.location`](Lean/Patterns/ContactLocation.lean)在接触与恢复假设下排除中等长度的额外模式取等。除可能的换支点外，实际 $p<55$ 的有效取等必在最右端。结合[长模式接触与覆盖假设](Lean/Contacts.zh-CN.md#location)，[`Patterns.Weighted.Joint.short_switch`](Lean/Patterns/ContactSwitch.lean)给出短模式的切换判据。

**四位额外模式的第 5 列。** [`Patterns.Weighted.Fifth.tail_iff`](Lean/Patterns/FifthEndpoint.lean)证明方向 IV 三种拆分在 $0\le z\le34.40365248857920037\ldots$ 直至七次根本身，每个有限正中心都严格高于该列极限。超过根后，所有充分长串都严格失效。[`Patterns.Weighted.Fifth.columns_iff`](Lean/Patterns/FifthOptimal.lean)给出每一固定奇数列最终严格成立的充要条件。其余列及方向的统一充分性仍需[四位起点证明](two-run/critical-function/01-zeta2.md)。

**[第 5 列怎样切换最优串长](Lean/Fifth.zh-CN.md)**　对上述三种拆分，超过正根后，[`Patterns.Weighted.Fifth.Steps.rounding`](Lean/Patterns/FifthReal.lean)从唯一正实根给出所有最优串长。每个 $n\ge24$ 都在开区间上独自最优。切换点恰有相邻两种长度并列，且[`Patterns.Weighted.Fifth.Steps.corner`](Lean/Patterns/FifthCorner.lean)证明列最优值不可微。[`Patterns.Weighted.Fifth.Steps.spacing`](Lean/Patterns/FifthSpacing.lean)证明 $n^2(z_n-z_{n+1})\to c$，其中 $531.37186119469<c<531.37186119470$。在 $z=35$ 时，[首次低于列极限](Lean/Patterns/FifthLengths.lean)在串长 461，[唯一最小值](Lean/Patterns/FifthExamples.lean)在 913。[跨模式最优性](two-run/critical-function/05-switches.md)还须排除其他列。

<a name="ranges"></a>

### 按参数查找双区间证明

**[一般临界函数](two-run/critical-function/README.zh-CN.md)** 令 $p=a+b-2\ge P\ge1$。最短额外模式长度为 $P+2$。四个方向中，全部截断同时符合固定列极限公式，当且仅当 $0\le z\le\zeta_{\rm env}(P)$。[完整分段及证明](two-run/critical-function/03-window-full.md)给出 $P=2$ 的端点 $34.40365248857920037\ldots$、$P=4$ 到 $5$ 的下降以及从 $P=381289$ 起永久决定端点的第 114 列。[计算器](two-run/critical-function/zeta_value.py)同时输出固定起点、所有更大起点和[逐列严格性](two-run/critical-function/03-column.md)三种端点。前两种都含端点。第三种在 $P=1,2$ 时含端点，在 $P\ge3$ 时不含。

| 需要核对的范围 | 阅读入口 |
|---|---|
| 对每个 $P,K$ 先确定适用分区 | [总证明第 2 节](two-run/critical-function/25-axis.md) · [分区总览](two-run/critical-function/07-overview.md) |
| $P=1$ 或小参数表中的例子 | [三位起点](two-run/critical-function/15-axis.md) · [711 对参数表](two-run/critical-function/07-small.md) |
| $2\le P\le24$ 的剩余情形 | [接触与恢复](two-run/critical-function/25-axis.md) · [Lean 条件归约](Lean/Axis.zh-CN.md#reduction) |
| $25\le P\le54$ 或 $P\ge55$ | [中间起点](two-run/critical-function/22-axis.md) · [较大起点](two-run/critical-function/16-axis.md) |
| $2\le P\le54$ 且 $K\ge10^{18}$ | [统一大截断证明](two-run/critical-function/13-axis.md) |

<details>
<summary>展开各分区的条件、先前归约与计算证书</summary>

**[所有 $P\ge55$ 的双区间定理](two-run/critical-function/16-axis.md)** 对 $88\le K\le277$，用[整数分界表](two-run/critical-function/two_curve_cuts.txt)的 $B(K)$ 分类。$55\le P<B(K)$ 时恰为 $[0,W]$，$P\ge B(K)$ 时恰为 $[0,U]\cup[V,W]$，两段都有正长度。后者只有 $U,V$ 有有限取等。无穷多次切换等价于 $W$ 有限。[较小起点](two-run/critical-function/16-offset.md)保留原参照，对 $p\ge55$ 的子族也给出分界。证明含[多项式逼近](two-run/critical-function/16-model.md)和[区间核验](two-run/critical-function/verification/two_saddle.txt)，未在 Lean 中形式化。

**[短串与支撑](two-run/critical-function/24-axis.md)**　$P\ge5$ 对任意 $K$ 已得双区间定理。对表外 $2\le P\le4,\ K<10^{18}$，公式成立集是含零的一段与较长模式子族、实际 $p=4$ 的短串条件之交。支撑近端用 3,872 组整系数检验，其余用[三行积分](two-run/critical-function/24-arc.md)、[次根与尾界](two-run/critical-function/24-error.md)和 [42 组区间覆盖](two-run/critical-function/verification/two_cone.txt)。未新增 Lean 形式化。

**[归约到短串](two-run/critical-function/23-belt.md)**　对表外 $2\le P\le24,\ K<10^{18}$，公式成立集是含零的一段与已分类的较长模式子族及一批短串条件之交。只须比较 $3\le p\le24,\ k\ge192,\ H>2$ 且 $.75p^2<z/p^2<\max(K,192)^2/4$。权重界用有理数，倾斜区间用两种区间积分。这些比较在[全参数证明](two-run/critical-function/25-axis.md)中合并。

**[起点 25 至 54 的全部截断](two-run/critical-function/22-axis.md)** 若 $25\le P\le54$，成立集恰为 $[0,W]\cap E_+$。当 $K<10^{18}$ 时，[分界表](two-run/critical-function/verification/two_saddle.txt)中相应奇偶分界以下为一段，从分界起恰有两段正长度区间。成立集内的有限取等必须在 $p\ge55$。无穷切换恰在 $W$ 有限且安全时发生。证明结合[有限中心同列比较](two-run/critical-function/21-compare.md)、[格点求积](two-run/critical-function/22-integral.md)和[无界段](two-run/critical-function/22-tail.md)，含[计算证书](two-run/critical-function/verification/two_outer.txt)，未在 Lean 中形式化。

**[固定权重和得分的比较](two-run/critical-function/21-compare.md)** 在 $34\le p\le54,\ k\ge192,\ 1\,150\,000\le z\le20\,000\,000,\ .81\le e\le.965$，同方向、同权重和同得分总有实际 $p'=55$ 的整数串长给出更小间隙。证明将[四方向多项式](two-run/critical-function/21-model.md)的极小值比较与整数取整分开，单独控制[积分与舍入误差](two-run/critical-function/21-error.md)。这是有限中心的比较，结论依赖[区间与网格证书](two-run/critical-function/verification/two_inner.txt)。

**[实际参数为二的全部串](two-run/critical-function/20-double.md)** 在 $P=2,\ 22\le K<10^{18}$，四方向实际 $p=2$ 子族的成立集恰为一段。首个保留奇数 $j\le57$ 时直到长串根 $W$ 都没有有限取等，$j\ge59$ 时右端点严格小于 $W$ 且有有限取等。支撑边缘分别用[低阶系数](two-run/critical-function/20-support.md)、[角度积分](two-run/critical-function/20-arc.md)及[复误差估计](two-run/critical-function/20-error.md)。仍需与更长的模式取交。

**[小倾斜全范围](two-run/critical-function/19-tilt.md)** 对 $2\le p\le24,\ k\ge192,\ K<10^{18}$，在 $t\le6,\ H\le2$ 的全部倾斜范围内，$z\le W$ 时的每个接触都严格下穿。未纳入前一版双根计算的情形全部严格，证明分别用下降幂、[平移积分](two-run/critical-function/two_tilt.cpp)及[第二根估计](two-run/critical-function/19-tiny.md)。

**[较小倾斜下的高列接触](two-run/critical-function/18-contact.md)** 对 $2\le p\le24,\ k\ge192$，在 $0<t\le6,\ H\le2,\ e\le.08,\ y\le40$ 范围内，$z\le W$ 处取等必有 $p=P$、$r$ 为奇数、$F<1$，且 $G-D$ 的左导数严格负。解析部分用不同奇列之间的斜率比较，[双根求积](two-run/critical-function/18-integrals.md)的余项由[矩形及实尾估计](two-run/critical-function/18-error.md)控制，[区间核](two-run/critical-function/two_shallow.hpp)核验四个方向。此处的倾斜依赖中心和权重，还需要处理其余倾斜范围的接触。

**[实际得分至 191 的全部小模式](two-run/critical-function/17-rows.md)** 在 $2\le P\le54$ 尚待判定的参数上，实际 $k\le191$ 的约束在 $[0,W]$ 上只给出含零的一段。仅 $p=P=2$ 可以取等或触发失效，且每项过零都严格下穿。用[系数核](two-run/critical-function/two_rows.cpp)逐项处理 58,349,609 个有限长度位置和 3,362,780 个长度幂，[整数程序](two-run/critical-function/two_rows.py)给出权重上界。这一结论仍允许得分更高的中心更早失效。

**[双区间猜想的显式有限归约](two-run/critical-function/13-axis.md)** 对任意 $P$ 和 $K\ge10^{18}$，成立集合至多两段。$P\le17$ 时只有一段。$21\le P\le54,\ K=10^{18}$ 时恰有两段有界闭区间，第二段不是单点。若 $P\ge55$，则[十二组密度区间](two-run/critical-function/10-axis.md)将起点降至 $K=278$，还判定了 804 对由长串根终止的参数。配合逐对判定法，得到保证终止的算法。[全参数证明](two-run/critical-function/25-axis.md)对小截断另用分区比较。

**[双向延续定理](two-run/critical-function/09-axis.md)** 对所有 $P\ge250,\ K\ge124$，成立集合至多由两个闭区间组成。首段终点在 $50P^2$ 与 $118P^2$ 之间。$[118P^2,185P^2]$ 全部失效。之后能否恢复由长串端点决定。分别利用左右相邻整数长度限定[取等点的穿越方向](two-run/critical-function/09-integral.md)，可排除两次恢复及额外的孤立点。

**[低截断全轴定理](two-run/critical-function/14-low.md)** 取 $P\ge55$。对所有 $K\le87$，以及 $88\le K\le123$ 中另外 2,538 对，成立集恰为 $[0,W]$。其中 $W$ 是方向 IV 的长串一阶修正根，首个保留奇列不超过 $P$ 时取无穷。成立区间内所有有限中心都严格高于下确界。若 $W$ 有限，则在其右侧失效，最优串长经过每个充分大整数，因而切换无穷多次。新增的[整数差分](two-run/critical-function/11-orthant.md)、[有限列斜率](two-run/critical-function/11-integral.md)和[多项式比较](two-run/critical-function/11-integral-low.md)用解析推导与计算证书，尚未在 Lean 中形式化。

**[最短额外模式为三位的全部截断](two-run/critical-function/15-axis.md)** 对所有 $K\ge1$，$E(1,K)$ 恰为一个含零的闭区间。只有 $K=1$ 全轴成立。$2\le K\le9$ 由长串根终止且有无穷多次最优长度切换。$K\ge10$ 由有限串终止且只有有限次切换。$K\le1\,140\,000$ 的有限触发位置已明确，$K\ge1\,212\,000$ 时触发位置必有实际 $p\ge55$。证明结合[中段积分](two-run/critical-function/15-body.md)、[支撑边缘](two-run/critical-function/15-edge.md)和[有理常数](two-run/critical-function/axis_tip.py)，这些估计尚未在 Lean 中形式化。

**[711 对小参数的全轴判定](two-run/critical-function/07-small.md)** 在 $1\le P\le19$ 内列出的参数中，19 对永久成立，369 对在有限串触发后永久失效，323 对在长串根后永久失效。覆盖所有 $K\le15,\ j>P$ 的 112 对。$P=5$ 时，$K=22,23,24,25$ 的触发依次是短串、长串、短串、长串。固定总得分后，额外命中次数的系数具有[有限阶超对数凹性](two-run/critical-function/07-search-ulc.md)和[反向阶乘界](two-run/critical-function/07-search-score.md)，可用于控制权重导数与高权重下的实际分数。

**[双区间定理，明确的最短模式起点](two-run/critical-function/08-axis.md)** 对 $P\ge381289$ 和所有正整数 $K$，全部非负权重上的成立集合至多有两个闭区间，且上界可达。$K\ge88$ 时一定先失效。若首个保留奇数 $j\le P$，最终永久恢复。若 $j>P$，在长串一次项的根 $W$ 处检验一次即可判定有无第二段。第二段存在时它终止于 $W$，且最优串长在右侧逐一切换。证明用[格点短串斜率](two-run/critical-function/08-integral.md)、[中长串](two-run/critical-function/08-long.md)及[长串严格余量](two-run/critical-function/08-tail.md)，允许孤立恢复点。

**[固定截断的渐近分类](two-run/critical-function/07-finite.md)** 固定 $K$ 后存在可计算的 $P_0(K)$，使 $P\ge P_0(K)$ 时，$K\le87$ 的公式始终成立，$K\ge88$ 时恰有两段成立区间。这是后续全参数定理之前的有限归约。[任意固定高截断的恢复点](two-run/critical-function/07-fixed-limit.md)给出代数极限和格距修正。解析与计算机辅助证明提供具体不等式，Lean 验证[穿越与区间拼接](Lean/Patterns/TwoIntervals.lean)以及有限例外和统一有界的条件推论。

**[双区间猜想与精确恢复点](two-run/critical-function/07-overview.md)** 对 $P\ge381289$，$K\le87$ 时公式永久成立，$88\le K\le123$ 时恰好失效一次并永久恢复。$K\ge124$ 的第二段若存在，起点严格大于 $231P^2$。[第 116 至 123 列的全轴定理](two-run/critical-function/07-window.md)给出各端点的最优模式、方向与串长。在 $P=381289,\ K=116$ 时，$200.77189711054362<V/P^2<200.77189711054363$，对应唯一串长 $8822756$。[恢复点的二阶展开](two-run/critical-function/07-limits.md)给出无理极限、取整误差分布和串长跳步频率。证明结合解析、整数多项式与区间证书，尚未形式化。全参数上界见[双区间定理](two-run/critical-function/25-axis.md)。

**[全权重下的单个截断](two-run/critical-function/03-phase.md)** 对任意 $P\ge1$ 和[充分大的 $K$](two-run/critical-function/03-return-fixed.md)，等式成立的权重集合至多有两段。当 $P,K$ 同时充分大时，若下确界能取到，有限位置只可能来自方向 I 第 $K$ 列，或方向 IV 最短模式的第一保留奇数列。允许无穷次最优串长切换的[最大截断](two-run/critical-function/03-return-integer.md)满足 $K_{\rm sw}(P)\sim\exp(2P+6)/4$。上述极值位置及切换渐近式尚无统一数值起点。另有[明确起点版](two-run/critical-function/03-effective.md)，研究对给定分数以后的所有截断同时有效的首端点。

以上两项为 AI 辅助研究稿，以解析推导和计算证书为依据，未作优先权认定，未纳入上方 77 项复核或 Lean 审计。[计算范围](two-run/critical-function/README.zh-CN.md#复核方式) · [切换复核](two-run/critical-function/03-phase-checks.md) · [常规检查](two-run/critical-function/check_quick.py)

</details>

<a name="coverage"></a>

### 全轴最优值、整行性质和 Lean 验证范围

**[跨模式长度的最佳常数与精确端点](two-run/envelope-endpoint.md)** 同时优化四种方向、模式长度、串长和保留列。令 $\zeta=4.413436023838113\ldots$ 为 $4z^4-10z^3-30z^2-16z-3$ 的唯一正根。所有截断都适用两项公式，当且仅当 $0\le z\le\zeta$。对 $z\le9/2$ 的所有例外，[第三列的有限串长规则](two-run/envelope-steps.md)给出最优值与取等位置。[第三列的一阶展开](two-run/PRIOR_ART.md#critical)直接给出端点必要性，主要的有限估计用于包括临界根在内的统一充分性。可用[精确计算器](two-run/sharp_bound.py)直接复算。

**[全权重有限性与唯一可能的聚点](two-run/global-activity.md)** 固定 $P,K$ 后，所有 $z\ge0$ 共用有限个模式长度和分数。至多一列可能需要无界串长。当 $P\ge j$ 时连串长也可用同一个有限列表。$P<j$ 时给出唯一候选权重和从右侧切换的判据。

**[任意权重，统一的充分大串长判据](two-run/envelope-eventual.md)** 对每个固定的最短额外长度和截断，一个正根决定整行的普通严格对数凹性。极限端点只切换一次，前三个奇数分界点为 **19、109、757**。对任意实数 $\eta$，[逐行判据](two-run/eventual-targets.md)决定 $G>\eta$。允许权重跑遍任意有界闭区间时，每个充分长的串长上[至多比较五个位置](two-run/eventual-minimum.md)就得到全部最坏情形。

[任意截断的有限归约](two-run/envelope-effective.md)覆盖给定代数权重下的负值。对充分大的截断，[所有非负最优值](two-run/envelope-phases.md)由列极限、长模式和最短模式三段给出。下表区分完整形式化、局部形式化与解析证明。

| 问题 | 数学结果与证明 | Lean 覆盖范围 |
|---|---|---|
| 所有 $z\ge0$ 同时取全局最优 | [全权重定理](two-run/global-activity.md)与[大权重估计](two-run/global-tail.md)。模式长度、分数的有限列表只依赖 $P,K$。切换点至多有一个聚点 | 分析与组合证明。[`Patterns.Weighted.Eventual.gap_first`](Lean/Patterns/EventualRate.lean) 给出一阶极限。[局部切换](Lean/Turning.zh-CN.md#global)列明全局假设。[整数复核](two-run/verify_global_activity.py)另查七类项对 |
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
