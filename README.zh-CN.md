<a name="数学问题与证明"></a>

# 已解决的数学问题

[English](README.md) · **简体中文** · [六角系统](problems/hexagonal-forcing/RESULTS.md) · [二进制模式与卷积](#二进制模式计数与卷积的最优对数凹界) · [多人拒绝与调剂](problems/refusal-screening/RESULTS.md)

## 正式邀请不能撤回时，最少要提前问多少人？

若拒绝名单固定、至多 $r$ 人拒绝，且正整数保底 $T$ 可行，把预问穿插在正式邀请之间，最坏最优费用恰为 $r(T-1)$。[Lean 极值定理](problems/refusal-screening/formal/Audit.lean)使用抽象的有序证书。[课题调剂的建图证明](problems/refusal-screening/proofs/assignment.zh-CN.md)说明两者的联系。至多两人拒绝、$T\ge2$ 时，单批费用相对穿插费用的最坏比值恰为 $T-1$，只比较分母为正的实例。

[全部证明索引](problems/refusal-screening/RESULTS.md) · [任意批数的精确界](problems/refusal-screening/proofs/rounds.pdf) · [地集与线性稳定性](problems/refusal-screening/proofs/setpairs.pdf) · [极小阻断名单](problems/refusal-screening/proofs/hitsets.pdf) · [有限证书](problems/refusal-screening/checks/README.md)

[一般三元超图的精确式](problems/refusal-screening/proofs/split.pdf)　若最小横截数 $t\ge3$、余量 $s\ge1$，取 $b=\max(1,\lfloor(2s+7-t)/4\rfloor)$，则所有大小至多 $t+s$ 的极小横截集并集的最大值为 $t+b+(s+2-b)(tb+\binom t2)$。文稿确定了全部取等结构，对 $2s\ge t$ 给出两种证明。全参数结论使用计算机辅助证明，[多项式证书](problems/refusal-screening/checks/split_symbolic.py)覆盖无上界的整数区间。[Lean](problems/refusal-screening/formal/SplitCertified.lean) 已完整证明 $t=3$、$t\ge97,\ 2s\ge t$ 和 $t\ge4,\ 4(s+2)\ge7t$ 三个范围。

本组文稿待同行评阅。[嵌套子空间下的加权集合对不等式](problems/refusal-screening/proofs/hitsets.pdf)允许任意域和有限多层嵌套，要求两侧维数满足第六节的排序条件。一般子空间不等式和改进后的地集门槛是书面证明。[二元集合的插值证明](problems/refusal-screening/formal/PlanePairs.lean)、[三人方案的有限误差界](problems/refusal-screening/formal/TripleError.lean)、[下界构造](problems/refusal-screening/formal/TripleSharp.lean)与[正余量覆盖引理](problems/refusal-screening/formal/PackSpan.lean)已有 Lean 证明。

[正余量下的精确阻断人数界](problems/refusal-screening/proofs/above.pdf)固定每套方案至多需要的合作人数 $k+1$，其中 $k\ge2$。若最少阻断人数 $t$ 充分大，$1\le s\le t/k$，则预算 $t+s$ 下可能影响判定的人数至多为 $t+k-1+(s+1)\binom{t+k-1}{k}$，且可以达到。三人方案在 $t\ge2s,\ s\ge1$ 时仅有 $(t,s)=(2,1)$ 一个例外，其最大值为十。若限定为[三层网络中的完整路径](problems/refusal-screening/proofs/layers.pdf)，则多允许一人拒绝时的精确上界为 $\max\{5t,4t+\lfloor t^2/4\rfloor\}$。若 $s\ge2,\ t\ge500s$，精确值为 $(s+3)t+s\lfloor t^2/4\rfloor$。第七节给出 $s\ge t(t+1)$ 时的分组公式，并在 $t\ge6$、$s+3\ge13t^2/72+5t$ 时给出精确值、取等分类、带标号计数及[线性识别算法](problems/refusal-screening/checks/recognize.py)。使其最终成立的门槛为二次量级，下界系数为 $0.053252\ldots$。定理 7.11 给出固定名单和两轮测试的[精确差距](problems/refusal-screening/checks/observations.py)。另有[树上两轮测试的精确费用](problems/refusal-screening/proofs/tree.zh-CN.md)和[分批公式的 Lean 证明](problems/refusal-screening/formal/TreeTrade.lean)。同一精确式适用于[均匀平均](problems/refusal-screening/proofs/mean.zh-CN.md)和[零误差随机化](problems/refusal-screening/formal/MeanCoins.lean)。[三层中文证明](problems/refusal-screening/proofs/layers.zh-CN.md) · [零余量和一人余量的 Lean 证明](problems/refusal-screening/formal/RoutePeak.lean) · [匹配复算](problems/refusal-screening/examples/三层调剂.md) · [按端点分组计算](problems/refusal-screening/checks/contacts.py) · [点弧混合失效的形式化判据](problems/refusal-screening/formal/ArcCost.lean)

[固定首尾人数](problems/refusal-screening/proofs/layers.pdf)为 $a,b$ 后，若 $K\le8$、$K\ge 2(a+b)-12$ 或 $\min(a,b)\le6$，预算 $K$ 下**中间层**关键学生的最大人数为 $\sum_{i=0}^{a-1}\sum_{j=0}^{b-1}(K-2i-2j)_+$。第九节使用书面证明和[有限证书](problems/refusal-screening/checks/fixed_ends.py)，其中[六行证明](problems/refusal-screening/checks/six_rows.py)允许任意列数。[Lean 证明](problems/refusal-screening/formal/CellUnconditional.lean)覆盖任意参数的取等构造和 $K\ge 2(a+b)-4$ 时的上界，另有适用于所有预算的[度数判据](problems/refusal-screening/formal/CellMaximum.lean)。

每套方案至多三人，最少需要 $t$ 人才能阻断全部方案时，预算 $K\ge t$ 下的极值与给定构造之差，至多为预算刚好等于 $t$ 时的差再加 $2t(K-t)$。见极小阻断名单稿第 3.1 节。第 7 节将集合写成多项式的根，另证应用所需的加权不等式。

## 六角系统中最大独立集强迫数的精确极值

在有完美匹配的无孔六角系统中，若唯一确定某个最大独立集最少需要指定 $k$ 个顶点，系统最少需要多少个六边形？

$$
H(1)=1,\qquad H(2)=13,\qquad H(k)=\left\lceil\frac{35k-17}{4}\right\rceil\quad(k\ge3).
$$

每个更大的整数规模都可实现。**首次小于 $9k-5$ 是 $k=7$ 时的 57 面图**。Lean 验证了精确阈值、极限 $35/4$ 以及附加源汇差条件的极值。[Lean 完整分类](problems/hexagonal-forcing/formal/SmallResult.lean)给出 $k=1,2,3,4$ 时分别有 **1、1、4、8 种最优形状**。[首对同谱形状](problems/hexagonal-forcing/notes/17-最优形状与强迫谱的形式化.md)出现在 $k=4$。$k=10,12$ 的全部面积最优目录依赖[有限计算](problems/hexagonal-forcing/notes/12-最优形状的树上分类.md)。

[Lean 还证明了树宽的精确分类](problems/hexagonal-forcing/formal/TightWidth.lean)。最优规模下，单格的树宽为 2，其余均为 3。多用一格且 $k\ge2$ 时，树宽 3 总能达到，树宽 4 当且仅当 $k\ge9$ 才能达到。[联合分类](problems/hexagonal-forcing/notes/18-外层取等与树宽的联合分类.md)覆盖所有外层格数最少的规模。

完整的 Lean 分类确定了[五阶的 232 类](problems/hexagonal-forcing/formal/Complete5.lean)与[七阶的 167 类](problems/hexagonal-forcing/formal/Complete7.lean)。用前两项辨识强迫谱[首次在六阶失效](problems/hexagonal-forcing/formal/FirstFailure.lean)。[一般计数下界](problems/hexagonal-forcing/formal/ShapeNumber.lean)推出 $k=26$ 的 224 格最优图至少有 **1,029,193,452** 类。 [直排谱在每个允许的规模都可实现](problems/hexagonal-forcing/formal/AllLengths.lean)。$k=46$ 时已证明[至少 1,693,052,928 类最优图有同一张完整强迫谱](problems/hexagonal-forcing/formal/Equispectral.lean)。

$n>0$ 时，Lean 已给出 [$J(4n+3)$ 的精确值](problems/hexagonal-forcing/formal/JointRegular.lean)和[联合取等的路径判据](problems/hexagonal-forcing/formal/MinimumPath.lean)。51 阶有至少 **4,353,556,544** 类同谱图同时达到两项最小值。这一余类的[全部联合最优图同谱](problems/hexagonal-forcing/formal/AllJoint.lean)已由 Lean 验证。 [四的倍数阶](problems/hexagonal-forcing/notes/26-一个余量的形状分类与次级极值.md)也已有 [Lean 充要判据](problems/hexagonal-forcing/formal/ExtraPath.lean)，$n>0$ 时 $J(4n+4)=2J(4n+3)$。 [一个系数恢复八端区的位置](problems/hexagonal-forcing/notes/27-位置分类与共同交点.md)，联合最优谱恰有 $1+\lfloor n/2\rfloor$ 种，异谱对还有同一个无理交点。 八阶[80 类联合最优形状的几何参数](problems/hexagonal-forcing/notes/28-八阶联合最优形状的完整分类.md)已由 [Lean 证明完备且唯一](problems/hexagonal-forcing/formal/CompleteJoint8.lean)。

八阶[全部 2,101 类最小格数图](problems/hexagonal-forcing/notes/29-八阶全部最优形状的分类.md)的 [Lean 分类](problems/hexagonal-forcing/formal/Complete8.lean)给出 1,188 类枢纽型与 913 类三六端型。细分的六个组不随完美匹配的选择而改变。

[六阶最优图](problems/hexagonal-forcing/notes/31-六阶的完整分类与多区域下界.md)的 [Lean 完整分类](problems/hexagonal-forcing/formal/twelve/Complete6.lean)给出 4,309 类，恰有 11 类达到最大独立集总数的最小值 512。限定多个区域后最小值为 2,080，恰有 125 类取等。至此一至九阶的最优图数、次级极值、联合最优图数与联合最优谱数均有形式化证明。

对 $k=4n+3+r\ge4$、$0\le r<4$，[Lean 证明](problems/hexagonal-forcing/formal/twelve/GeneralJoint.lean)最大独立集总数的最小值为 $J(k)=2^r a_n$，其中 $a_0=64$，$a_1=26880$，$a_{n+2}=416a_{n+1}-256a_n$。当 $k\ge7$ 时，[十九种截短图](problems/hexagonal-forcing/notes/tiles19.svg)、共享端类型与 13 格区数给出[联合取等判据](problems/hexagonal-forcing/notes/32-所有余类的次级极值与十九种截短格形.md)。

[两阶矩重构定理](problems/hexagonal-forcing/formal/twelve/MomentLaw.lean)适用于所有正整数阶的联合最优图。一个均值对应的不同谱数只能为 1、2、4。首次出现两种是在 $k=17$，首次出现四种是在 $k=26$。另有[各重数的精确计数和二阶矩最小间隔](problems/hexagonal-forcing/notes/33-联合最优谱的重构与二阶矩最小间隔.md)。

[联合最优形状的 Lean 分类](problems/hexagonal-forcing/formal/twelve/JointWings.lean)给出以下计数。九阶 364 类按两种频数表分为 234、130 类，十阶 1,428 类分为 732、696 类。见[几何证书和计数表](problems/hexagonal-forcing/notes/34-九阶与十阶的联合最优格形.md)。

[十一阶与十二阶的 Lean 完整联合分类](problems/hexagonal-forcing/formal/twelve/LongResult.lean)给出十一阶 651 类且同谱。十二阶 5,592 类中，额外费用在端部的有 3,694 类，在中央的有 1,898 类。两组的最低项系数分别为 38,112、37,888。见[拼接计数与逐图索引](problems/hexagonal-forcing/notes/37-十一阶与十二阶的联合最优格形.md)。

[十一阶的全部 35,561 类面积最优图](problems/hexagonal-forcing/notes/38-十一阶的全部最优形状与中央接口.md)分成 16 组。中央两处同为源或同为汇的有 13,881 类，异色的有 21,680 类。[Lean 交叉分类](problems/hexagonal-forcing/formal/twelve/SharedResult.lean)把联合最优图定位到异色中的两组，分别有 274、377 类。[区域、投影和有符号权重](problems/hexagonal-forcing/notes/39-匹配无关的区域与接口权重.md)在所有阶数上都与完美匹配的选择无关。

[所有阶数的三方共用端分类](problems/hexagonal-forcing/notes/40-最优形状中三方共用端的完整参数表.md)给出最优形状中三方共用端数、负权关联数和中心端数的[精确参数表](problems/hexagonal-forcing/formal/twelve/TrineResult.lean)。三方共用端最多两个，首次出现于九阶，首次成对出现于十四阶。负权只在 $k\ge10$ 且 $k\equiv2\pmod4$ 时可能出现，至多一处。参数表从十五阶起以 4 为最小周期。

在 $k=9$、75 格的面积最优图中，[含三方共用端的形状](problems/hexagonal-forcing/notes/41-九阶最优形状中三方共用端的全部全等类.md)恰有 [5,561 个全等类](problems/hexagonal-forcing/formal/twelve/NonaResult.lean)。Lean 证明四组代表的大小分别为 1,022、1,694、1,809、1,036，并证明任一合格图与其中唯一一个代表全等。

对任意 $k\ge1$，有负权关联的最优图[没有非恒等的六角格对称](problems/hexagonal-forcing/formal/twelve/DuoChiral.lean)。负权所在的枢纽及其一处接触格唯一确定。[十阶负权子类](problems/hexagonal-forcing/notes/42-负权最优图的不对称性与十阶完整分类.md)有 [1,950 个全等类](problems/hexagonal-forcing/formal/twelve/DuoResult.lean)，禁止镜像后有 [3,900 个定向类](problems/hexagonal-forcing/formal/twelve/SignedCount.lean)。两项计数均由 Lean 证明，另有[原始档案行号](problems/hexagonal-forcing/data/negative_join.csv)可逐图核对。

[九阶全部 75 格最优图](problems/hexagonal-forcing/notes/43-九阶最优形状的完整分类与三十二位判别.md)共有 [82,017 个全等类](problems/hexagonal-forcing/formal/twelve/NineResults.lean)。154 类有镜轴，156 类有半转，81,707 类只有恒等对称。只允许平移和旋转时有 163,880 类。[32 位判据](problems/hexagonal-forcing/code/nine_id.py)用格心矩区分这些定向全等类。

当 $k\ge 3$ 时，[具有三重旋转对称的最优图](problems/hexagonal-forcing/notes/44-三重旋转对称的精确参数谱.md)存在[当且仅当](problems/hexagonal-forcing/formal/twelve/SpinSpectrum.lean) $k\equiv 3,6\pmod {12}$。这些阶数的最优图都没有六重旋转对称。见[任意阶坐标生成器](problems/hexagonal-forcing/code/threefold.py)。

其中[有镜轴](problems/hexagonal-forcing/formal/twelve/DihedralSpectrum.lean)的三重旋转最优图恰在 $k=3$ 或 $k\equiv6\pmod{24}$ 存在。除 $k=3$ 外，其余允许三重旋转的阶数都能实现[无镜轴的例子](problems/hexagonal-forcing/formal/twelve/RotatingOnly.lean)。参见[证明](problems/hexagonal-forcing/notes/45-三重旋转最优图的镜轴与手性.md)与[两类构造](problems/hexagonal-forcing/code/dihedral.py)。

[双镜轴的模十六分类](problems/hexagonal-forcing/notes/46-双镜轴最优形状的模十六分类.md)补齐了[全部平面对称类型](problems/hexagonal-forcing/notes/47-最优形状的平面对称类型与最小周期.md)。可实现的类型集合[从四阶起以 48 为最小周期](problems/hexagonal-forcing/formal/twelve/TypePeriod.lean)。进一步区分[镜轴的颜色作用](problems/hexagonal-forcing/notes/48-保色镜轴和换色镜轴的精确分类.md)和半转中心后，得到[十种稳定子共轭类](problems/hexagonal-forcing/notes/49-格等距群中稳定子的十种共轭类.md)，至第六阶全部出现。

十二阶的[五种区域树](problems/hexagonal-forcing/notes/50-十二阶的五类有向区域树.md)中只有两种可能对称。Lean 证明全部最优形状中[恰有 820 类具有非恒等对称](problems/hexagonal-forcing/formal/twelve/TwelveReport.lean)，其中 489 类有半转，73 类有保色镜轴，258 类有换色镜轴。[四臂星形图册](problems/hexagonal-forcing/data/stars12.svg)列出该树型的全部 55 类。

[十二阶完整分类](problems/hexagonal-forcing/notes/56-十二阶最优形状的完整计数.md)给出[792,236 个全等类和 1,584,141 个保向类](problems/hexagonal-forcing/formal/twelve/FullTwelve.lean)。其中[叉形](problems/hexagonal-forcing/notes/54-十二阶叉形的三接口分类.md)有 32,110 类，两种[中点为普通区域的路径](problems/hexagonal-forcing/notes/55-十二阶两类路径与共同中心.md)合计 645,927 类。

十六阶的[十一种有向区域树](problems/hexagonal-forcing/notes/57-普通叶数恒等式与十六阶的十一种区域树.md)都能实现无对称图。其中两种还各有半转和换色反射的例子。[十五种组合](problems/hexagonal-forcing/notes/58-十六阶区域树与格点对称群的十五种组合.md)均已从[每张 136 格的坐标](problems/hexagonal-forcing/data/sixteen.json)给出 [Lean 证明](problems/hexagonal-forcing/formal/twelve/FifteenPairs.lean)。[图册](problems/hexagonal-forcing/data/sixteen.svg)每种列一例。

十阶有[32 种带权区域树](problems/hexagonal-forcing/notes/59-十阶最优图的三十二种带权区域树.md)。只看区域格数和共用端数得到 29 种记录，[增加一个邻接判据](problems/hexagonal-forcing/formal/twelve/ProfileTen.lean)恰好区分三对冲突。Lean 证明[树型与对称类型共有 39 种组合](problems/hexagonal-forcing/notes/60-十阶的三十九种树型与对称类型组合.md)，[图册](problems/hexagonal-forcing/data/books10.svg)逐种列出 84 格实例。十阶全部 2,210,800 个几何全等类的计数仍属计算结果。

把三方共用端参数与格点对称类型合并，全部阶数共有 [23 种联合标签](problems/hexagonal-forcing/notes/62-联合分类的二十三种标签和精确周期.md)。有三方共用端的对称图恰有[五族参数](problems/hexagonal-forcing/notes/61-三方共用端与对称性的五族例外.md)。单阶至多 17 类，最少选四阶就能覆盖全部类别。[每类各取一张最小图](problems/hexagonal-forcing/data/joint_gallery.svg)共需 [1,712 格](problems/hexagonal-forcing/notes/63-完整图册的最少阶数和最小总面积.md)。

二阶起，只看一圈邻格就能认出[七种端形](problems/hexagonal-forcing/notes/64-七种端形与一圈邻格识别.md)，并有[三类端数量的联合公式](problems/hexagonal-forcing/notes/65-正缺陷区域的端数与三类端的联合分布.md)。[九阶含三方端的 5,561 类](problems/hexagonal-forcing/notes/66-九阶三方端细分与坐标档复核.md)按端形分成 1,022、1,694、2,845 类。十阶预选[六个单侧格数](problems/hexagonal-forcing/notes/67-十阶带权树的单侧格数与最少测量.md)就能从计数恢复带权树，且六个最少。

固定阶数后，联合最优图的[最低项系数即可恢复整张频数表](problems/hexagonal-forcing/formal/twelve/BottomLaw.lean)。[解码方法与极值取等条件](problems/hexagonal-forcing/notes/35-最低项重构与两个极值.md)覆盖任意正整数阶。

[最低项最小间隔与取等对](problems/hexagonal-forcing/notes/36-最低项最小间隔与取等对.md)给出[带误差重构的准确阈值](problems/hexagonal-forcing/formal/twelve/StepLaw.lean)。例如十七阶的最小正差为 128，误差 63 内保证唯一，误差 64 时已有歧义。

[结论与反例](problems/hexagonal-forcing/RESULTS.md) · [论文 PDF](problems/hexagonal-forcing/output/pdf/六角系统中最大独立集强迫数的精确极值.pdf) · [Lean 主定理](problems/hexagonal-forcing/formal/Direct.lean) · [GitHub 验证](https://github.com/sunke251127-debug/solved-math-problems/actions/workflows/hexagonal-forcing.yml)

---

# 二进制模式计数与卷积的最优对数凹界

[English](README.md) · **简体中文** · [研究结果与证明索引](problems/binary-pattern-log-concavity/RESULTS.md) · [多模式导读](problems/binary-pattern-log-concavity/two-run/overview.zh-CN.md) · [Lean 定理与测试](problems/binary-pattern-log-concavity/Lean/README.md) · [贡献与文献](CONTRIBUTIONS.zh-CN.md)

**双区间定理**　[定理与量词](problems/binary-pattern-log-concavity/two-run/critical-function/25-axis.md) · [中文导读](problems/binary-pattern-log-concavity/two-run/critical-function/07-overview.md) · [Lean 已验证的范围](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md) · [复算与审计](#reproduce)

**从一个例子开始。** 串 `1011` 的前两位是 `10`，末三位是 `011`。两次命中共用一个位置，得分为 2。[用路径图和子集复算](problems/binary-pattern-log-concavity/matchings.zh-CN.md) · [原题的斐波那契界](#ronova) · [计算示例](#examples)

对末位为 1 的二进制串，把 $10$ 或 $01$ 与长度至少为 3 的 $0^a1^b$ 或 $1^a0^b$ 配对，$a,b\ge1$。每次命中计一分，允许重叠。较长的模式每出现一次，串的权重就乘以 $z\ge0$。记 $b_{n,k}$ 为串长 $n$、得分 $k$ 的总权重。保留 $k\ge K$ 后，下面这个量的**最优统一下界**是多少？

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)
\qquad (k\ge K\ge1,\ b_{n,k}>0).
$$

<a name="highlights"></a>

## 主要成果

令 $P+2$ 为额外模式的最短长度。对四种搭配、所有允许的长度和分数取 $G_{n,k}$ 的下确界，记为 $\Gamma_{P,K}(z)$。由首列和首个奇数列的长串极限得到[两项公式](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#model) $D_K(z/P^2)$。

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [固定截断的双区间定理](problems/binary-pattern-log-concavity/two-run/critical-function/25-axis.md) | 任意正整数 $P,K$ 下，$\Gamma_{P,K}(z)=D_K(z/P^2)$ 的成立集至多由两个闭区间组成。两段可达，允许单点和无界区间 | [解析与证书](problems/binary-pattern-log-concavity/two-run/critical-function/25-axis.md) · [Lean 条件归约](problems/binary-pattern-log-concavity/Lean/Patterns/AxisRecovery.lean) |
| [大截断的 Lean 证明](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#uniform-cutoff) | 证明稿在 $P\ge1$、$K\ge10^{18}$ 下直接给出双区间上界。验证待核。 | [定理与归约](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowHighCutoff.lean) · [均值界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowHighMeans.lean) |
| [第二组参数的整条非负射线](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#second-ray) | 取 $(P,K)=(2,1)$。对所有 $z\ge0$，下确界为 $(2-z)/3$，每个合法有限中心的间隙都严格大于它。验证待核。 | [全轴定理](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotSecondRay.lean) · [短段比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPackFiveShort.lean) |
| [两个截断的共同端点](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#third-interval) | $E(1,2)=E(1,3)=[0,w]$，其中 $4.413436023<w<4.413436024$，$w$ 为方程 $3+16z+30z^2+10z^3-4z^4=0$ 的唯一正根。整个区间内，有限中心都取不到下确界。验证待核。 | [四次方程](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTipQuartic.lean) · [剩余情形](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTipRemaining.lean) |
| [最低得分为一时的宽度三估计](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#trio-ray) | 当 $P=3,K=1$ 且 $0\le z\le5$ 时，下确界为 $2/3-4z/27$，任何有限中心都取不到。整条射线成立当且仅当所有 $p=5$、$k\ge4$、$z>5$ 的正支撑中心都满足 $G\ge 2/3-4z/27$。 | [下确界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPathLineInitial.lean) · [射线判据](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowSpareLine.lean) |
| [任意最短模式长度](problems/binary-pattern-log-concavity/two-run/critical-function/README.zh-CN.md) | 给定 $P\ge1$，最短额外模式长为 $P+2$。两项公式对全部截断同时成立的范围恰为 $[0,\zeta_{\rm env}(P)]$。$P=2$ 时端点为 $34.4036524885\ldots$。$P\ge381289$ 时由第 114 列决定 | [分段证明](problems/binary-pattern-log-concavity/two-run/critical-function/03-window-full.md) · [计算器](problems/binary-pattern-log-concavity/two-run/critical-function/zeta_value.py) · 解析与计算证书 |
| [有限中心何时与参照取等？](problems/binary-pattern-log-concavity/Lean/Contacts.zh-CN.md) | 任意 $P,K\ge1$，每个得分 $k$ 的固定中心至多在 $3(k+1)$ 个非负权重处取等，均为大于 1 的代数数。若 $p\ge2$，其代数次数严格小于串长 $n$ | [Lean 次数界](problems/binary-pattern-log-concavity/Lean/Patterns/ContactMinimal.lean) · [根数上界](problems/binary-pattern-log-concavity/Lean/Patterns/ContactCount.lean) |
| [原题 $10,011$](problems/binary-pattern-log-concavity/main-theorem.md#all-cutoffs) | 取满足 $j\ge K$ 的最小奇数，最佳常数为 **$1-j/F_{j+3}^2$**。有限串严格高于此值。前三个值为 $8/9,\ 61/64,\ 436/441$ | [Lean](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [极值序列](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffExtremizers.lean) |
| [卷积与独立计分](problems/binary-pattern-log-concavity/two-run/power-convolution.md) | 两端阶乘指数的可行范围恰为 **$[0,1]^2$**。独立分数求和保留 $[0,1]$ 内的共同下界 | [Lean 充要条件](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerSharp.lean) · [逐系数界](problems/binary-pattern-log-concavity/Lean/Patterns/ConvSum.lean) |

**验证范围**　临界权重系列为 AI 辅助研究稿，尚未经独立同行评审，未纳入此前的优先权复核。Lean 已从原始计数证明有限取等和长串上界。全参数双区间定理的[条件归约](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#reduction)还需要[解析估计与区间证书](problems/binary-pattern-log-concavity/two-run/critical-function/README.zh-CN.md#复核方式)。

**按问题查 Lean 证明**　[验证范围](problems/binary-pattern-log-concavity/Lean/README.md#proof-map) · [成立集](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md) · [两张表](problems/binary-pattern-log-concavity/Lean/FiniteAxis.zh-CN.md) · [恢复点检验](problems/binary-pattern-log-concavity/Lean/LocalAxis.zh-CN.md) · [密度与截断](problems/binary-pattern-log-concavity/Lean/Barrier.zh-CN.md) · [取等与代数次数](problems/binary-pattern-log-concavity/Lean/Contacts.zh-CN.md) · [二阶项](problems/binary-pattern-log-concavity/Lean/Second.zh-CN.md) · [最短反例](problems/binary-pattern-log-concavity/Lean/Joint.zh-CN.md) · [第 5 列](problems/binary-pattern-log-concavity/Lean/Fifth.zh-CN.md) · [串长切换](problems/binary-pattern-log-concavity/Lean/Turning.zh-CN.md)

<details>
<summary>有限检验、低得分与模式长度上界</summary>

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [若有第三段，必然出现什么？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#band) | 任意 $P,K\ge1$ 下，可固定两个有效权重 $b,d$，使每个足够大的得分上限 $J$ 都有三处接触 $u\le b\le v<w\le d$。每处接触在失效侧的近邻内都有同一个有限中心取到最小值。反向只要有一个这样的 $J$。 | [有限中心](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandEdge.lean) · [等价式](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandTriple.lean) |
| [两处接触斜率必须怎样排列？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#slope) | 任意 $P,K\ge1$ 下，$u$ 处恢复、$v\ge u$ 处离开，必有 $-uG_i'(u)\le-vG_m'(v)$ 和 $G_m'(v)\le G_i'(u)$。换支点两支都检验。由[字面命中次数的均值和方差](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#moments)可以计算关于对数权重的前两阶导数。 | [对数权重](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandOrder.lean) · [原权重](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandOrdinary.lean) |
| [哪些较短的串决定斜率？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#shorter) | 当 $k\ge2$、$z>0$ 且三列均正时，各均值都能由长度 $n-p,n-2p,\ldots$ 的非负贡献求和得到，求到最后一个正长度为止。 | [导数差](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowDifference.lean) · [有限和](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowShares.lean) |
| [中心得分必须容得下一次额外命中吗？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#first-hit) | 对 $p\ge8$，任何满足 $G\le D$ 的有限比较都要求得分 $k$ 的 $z$ 一次项系数为正。特别地 $n\ge2k+p-2$，按方向还有修正。 | [一次项与长度](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowFirst.lean) · [导数严格为正](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPositive.lean) |
| [相邻得分计数之比如何随串长变化？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#length-minor) | 对 $p=2,3$ 和任意 $z\ge0$，比值在有定义处单调不减。交叉乘积形式还覆盖零计数和全部边界。 | [原始串计数](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowLengthMinor.lean) · [行列式递推](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowDescent.lean) |
| [$P=K=1$ 时还需要检查哪些模式长度？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#first-short) | 对 $p=2,3$、$k\ge4$ 和 $z\ge1$，有 $G\ge-2z/3$。只剩 $p\ge4,\ k\ge4$ 且三列计数都为正的情形。 | [线性界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowShort.lean) · [首个截断](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandSix.lean) |
| [双槽核的比较能覆盖到哪里？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#first-window) | $[0,5/4]\subseteq E(1,1)$，每个有限正支撑中心都严格超过参照。违例要求 $p(p-1)<8(p-3)z$，从而 $p+2<8z$。 | [双槽核精确条件](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowThreshold.lean) · [初始区间](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandFirstWindow.lean) |
| [失效区间两端能否固定同一列？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#hole) | 任意 $P,K\ge1$ 下，若有第三段，就有两个不相交的失效开区间。每段都可固定同一个模式、方向与得分 $k\ge4$，只允许串长变化。两个端点的见证各自对所有串长取到最小值。 | [等价判据](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandHole.lean) · [局部检验](problems/binary-pattern-log-concavity/Lean/Patterns/AxisBandObstruction.lean) |
| [何时能用连续密度判定失效？](problems/binary-pattern-log-concavity/Lean/Bulk.zh-CN.md#pressure) | 对所有 $P,K\ge1$ 和 $z>0$，成立必有 $D\le h_P(z)$。当 $h_P(z)<D$ 时，任意得分上限之外均有方向 III 的有限违例。证明使用有限词计数的最优得分。 | [密度界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureWitness.lean) · [得分极限](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureConvergence.lean) |
| [大权重下需要多大斜率？](problems/binary-pattern-log-concavity/Lean/Bulk.zh-CN.md#share) | 对 $P,K\ge1$ 和 $z\ge2000\max(P,55)^2$，有效必有 $D<23/25$ 且奇数支的对数下降量 $S>1/4$。小于或等于该阈值时存在得分任意高的有限违例。 | [选取半径](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureChoose.lean) · [斜率检验](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureLarge.lean) |
| [哪一段权重一定失效？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#high) | 记 $M=\max(P,55)$。当 $K\ge278$，且 $P\ge55$ 或 $PK\ge45000$ 时，整个闭区间 $506M^2\le z\le756M^2$ 在 $p=M$ 下都有得分任意高的有限违例。 | [有限违例](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureOffsetStrip.lean) · [余下检验](problems/binary-pattern-log-concavity/Lean/Patterns/AxisPressureHigh.lean) |
| [平移时条件均值改变多少？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#reserve) | 若 $p\ge4$、$1\le R$、$i,s\le R$ 且 $n\ge a+(i+2R)p$，则每个非负权重下剩余长度的方差至多为 $ip^2/4$。在此范围内，单位平移带来的均值改变量介于 $11/12$ 与 $1$ 之间。 | [有限递推](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowInterlace.lean) · [三行比较因子 $1-p/(8n)$](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#diagonal) |
| [奇行误差有多大？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#odd-margin) | 若 $p\ge55$、奇槽数 $r\ge279$、$s\le r+1$、扣除偏移后 $n\ge(3r+4)p$ 且 $z/p^2\le506$，则奇列损失的增量至多为 $6/n$。 | [有限界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCapacity.lean) |
| [哪些长串还要检查？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#long-words) | 若 $N\ge(3r+4)p$、$p\ge55$、$k\ge278$，长串不高于参照值要求 $p=P$、$r$ 奇数且 $z>506p^2$。 | [四方向严格比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowRemaining.lean) |
| [长串能否对所有权重统一限制宽度？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#long-cap) | 当 $N\ge(3r+4)p$ 时，不高于参照值要求 $p<32(j+1)$，其中 $j$ 为首个不低于 $K$ 的奇数。当 $p\ge49$ 时，[长度下界](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#long-band)还要求 $(s-1)(p-1)(p-3)<12N$。 | [宽度与得分界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowLongCap.lean) · [同阶三行误差](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#effective) |
| [一次项能用在哪一列？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#actual-cap) | 当 $p\ge55$, $k\ge278$, $N\ge(3r+4)p$, $z\ge0$ 时，接触要求 $3(r-j)p^2<13(r+2)$。若 $j$ 处一次项非负，则 $r$ 处至少一样大。 | [指标界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowSeparateIndex.lean) · [一次项](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowActualCap.lean) · [剩余的均值比较](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#mean-test) |
| [哪些长串可以删去？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#long-exclusion) | 对任意 $P,K\ge1$，检验权重的必要条件后，可删去 $p\ge55$, $k\ge278$, $N\ge(3r+4)p$ 的行，保持有效集不变。 | [严格不等式](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowScreen.lean) · [等价判据](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowScreenRows.lean) · [更短行的几何倾斜检验](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#tilt-length) |
| [固定槽数时何处有严格长度对数凹性？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#middle-length) | 首边为零，取 $p\ge55$, $s\ge258$, $i\le s+2$, $200n\ge100ip+47(s-2)p$。覆盖所有非负权重。 | [长度比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowGeoRange.lean) |
| [改变槽数时能比较吗？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#middle-minor) | 取 $p\ge55$、$s\ge278$、$\lvert r-s\rvert\le1$ 和 $3rp/4\le n\le(3r+4)p$。奇数槽 $r$ 在固定阶数下的乘积满足参考界，允许任意首边权重。 | [奇数槽比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCentral.lean) |
| [改变阶数后还能保持比较吗？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#middle-order) | $p\ge55$、$k\ge278$、$3rp/4\le n\le(3r+4)p$ 时换阶有严格余量。所有奇数槽行在 $z\ge0$ 时都严格高于参考值。 | [得分比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCentralGap.lean) |
| [仍须检验的行有多短？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#only-short) | 通过权重筛选后，$p\ge55$、$k\ge278$ 时只保留 $4n<3rp$ 且 $z/P^2<85(k+1)(j+2)$ 的行。等价判据仍保留其余范围。 | [等价判据](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowOnlyShortRows.lean) |
| [最短还要检验多长的串？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#short-floor) | 串长下界从 $k\ge2$ 开始适用。当 $p\ge55$、$k\ge278$ 时，剩余行的原始串长 $L$ 满足 $p(2k-2)<8L\log(k+2)$。 | [长度界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowShortLog.lean) |
| [串长极小点怎样限制斜率？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#dilation) | 四个方向的正权重接触点处，两个相邻串长各给出关于 $-zG'$ 的一次不等式。仍需估计修正项。 | [精确等式](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowDilationLaws.lean) |
| [斜率系数会消失吗？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#speed) | 当 $k\ge132$ 且 $4N<3rp$ 时，两个系数都至少为 $1/10$。这里 $N$ 为可用长度。 | [斜率上下界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowSpeedSlope.lean) |
| [串长增加会让额外命中变多吗？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#pair-order) | 在 $p\ge24$、$s\ge2$、$L+1\le(s-1)p$ 时，正权重下若两行都非空，平均次数不下降。 | [串长比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowStairCounts.lean) |
| [斜率的圆周公式](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#arc-slope) | 对 $k\ge2$ 的正权重接触点，九个实数给出间隙与单侧斜率界。 | [精确公式](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowArcBounds.lean) |
| [斜率检验的唯一半径](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#saddle) | 在 $P\ge55$、$K\ge278$ 时，若有第三段，必有候选中心满足 $-p\log x<10\log(k+2)$。 | [半径界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowSaddleLimit.lean) |
| [舍去圆弧的误差](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#wave-tail) | 对高截断候选，除以中心计数前的每个圆周平均值误差不超过 $3\cdot10^{-12}M/\sigma$。 | [截断界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowWaveSpan.lean) |
| [中央区间上的根](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#centered-roots) | 对高截断候选，在 $\lvert\sigma\theta\rvert\le10$ 且 $e\ge1/4$ 时，按质量归一后舍去次根的逐点误差至多为 $10^{-16}$。 | [误差估计](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowFrameSlice.lean) |
| [首圈内的衰减](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#root-decay) | 当 $p\lvert\theta\rvert\le2\pi$ 时，两根的模都受完整方差控制，包括重根。 | [证明](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowEllipseWindow.lean) |
| [九个读数的积分误差](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#outer-track) | 高截断鞍点候选满足 $e\ge1/4$、$p/\sqrt V\le10$ 时，略去 $\lvert\sigma\theta\rvert\ge10$ 且 $p\lvert\theta\rvert\le2$ 的部分，连同原截断，每个读数误差至多为 $1.1\cdot10^{-6}$。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTrackCut.lean) |
| [大得分下的一段积分](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#large-circle) | 高截断鞍点候选在 $k\ge5\,000\,000$ 时截到 $2\sigma/p$，每个读数误差至多 $3\cdot10^{-12}$。当 $e\ge1/4$ 时还得到只用 $[0,10]$ 上计数项的必要条件。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowFocusSigned.lean) |
| [大得分时的单格比例下界](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#negative-ratio) | 高截断鞍点候选在 $k\ge10^{18}$ 时必须满足 $e>0.41$ 与 $\mu^2/V<1.0073$。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowThinProfile.lean) |
| [大得分时的宽度与斜率](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#radial) | $p\ge55$、$k\ge10^{18}$ 时，候选鞍点的宽度小于 $0.09$，斜率主项 $T<0.165$。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowRadialLower.lean) |
| [两种单侧误差](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#slope-errors) | 对 $P\ge55$、$K\ge10^{18}$，出现第三段须有 $T-L>0.0028$ 或 $R-T>0.085$。稿中有 $p/\sigma\le1/4000000$。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPreciseWitness.lean) |
| [九个积分量的容差](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#slope-tolerance) | 对 $P\ge55$、$K\ge10^{18}$，出现第三段须有至少一项误差在前段超过 $1/2500$ 或后段超过 $1/100$。乘以共同倍数前的外圈误差至多 $1/5000000$。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowSlopeObstruction.lean) |
| [长模式与大截断](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#large-cutoff) | 对 $P\ge55$、$K\ge10^{18}$，Lean 稿推出至多两段，无需另加积分假设。编译与公理审计待核。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowLargeCutoff.lean) |
| [反例范围](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#remote-weights) | 当 $K\ge10^{18}$ 时，反例须满足 $P\le p\le54$。高权重一侧还须满足 $P\ge18$ 且 $K<\exp(129)$。验证待核。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowRemoteObstacle.lean) |
| [长串的低权重比较](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#all-widths) | 当 $p\ge1$、$k\ge10^{18}$、$N\ge(3r+4)\max(p,4)$、$1\le z\le1530650$ 时，有限行间隙严格大于参考值。大截断的候选进入点须满足 $n<163k$。验证待核。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCompactLong.lean) |
| [排除的权重区间](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#forbidden) | 若 $1\le P\le55$、$K\ge10^{18}$，则整个区间 $[1187800,10^{32}P^2]$ 与有效集不交。验证待核。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowEntryForbidden.lean) |
| [小宽度下的方差](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#packed) | 对 $1\le p\le54$、$0<x<1$ 和 $0<z\le1187800$，密度函数满足 $\mu^2-V\ge(1+e)(1+g)/2048$。若 $K\ge10^{18}$，反例要求[一项积分为负](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#single-test)。验证待核。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCompactMargin.lean) |
| [最短串附近](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#edge-spacing) | 设 $k\ge10^{18}$，则 $G>1$ 成立的范围包括 $n\le2k+d$。当 $0\le z\le1187800$ 时，取 $d=10^5$（$p=2$）、$d=4000$（$p\ge4$）或 $d=10^7$（$p\ge5$）。当 $0\le z\le4k^2$ 时，取 $d=10^{13}$（$p\ge18$）。当 $p=3$ 时，取 $d=10^5$，适用于所有 $z\ge0$。验证待核。 | [Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowEdgeRule.lean) · [宽度 2](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowDoubleGap.lean) · [二次权重](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowEdgeRemote.lean) |
| [宽度 1 与总方差](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#edge-spacing) | 当 $k\ge10^{18}$、$p=1$、$0\le z\le1187800$、$2n\le3k+6000$ 时，三步比较给出 $G>1$。紧区间剩余候选都满足 $rV>1199$。验证待核。 | [宽度 1](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowUnaryGap.lean) · [所有小宽度](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCompactTotal.lean) |
| [统一的归一化积分](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#scaled-test) | 在 $K\ge10^{18}$ 时，第三段要求出现负积分，且 $rV>1199$、$H>b+3/5000000$。在 $|u|\le100$ 时两根分开。积分下界尚未完成，验证待核。 | [恒等式](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPulseIntegral.lean) · [两种情况](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPulseCases.lean) |
| [两个根的衰减](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#root-decay) | 对 $x\le10^{-9}$ 的紧区间候选，两个归一化根的幂在整个半圆上分别受指数 $-u^2/13$ 和 $-\sigma^2/10$ 控制。从 $u=16$ 起的尾积分绝对值至多为 $H/50000$。验证待核。 | [相位损失](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowAngleSuppression.lean) · [尾积分](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCircleBudget.lean) · [幂界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowAnglePowers.lean) |
| [小半径时的三阶余项](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#tiny-expansion) | 对 $x\le10^{-9}$ 的紧区间候选，在 $0\le t\le1$ 上中心化方程的误差至多为 $(1+q)t^3V/2$。在 $0\le u\le8$ 上还得到主根幂的高斯近似。去掉最后的相位，振幅与 $1$ 的距离至多为 $2.01t+10^{-4}$。验证待核。 | [三阶矩](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTinyMoment.lean) · [方程](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTinyAverage.lean) · [幂界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTinyWindow.lean) · [振幅](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTinyEnvelope.lean) |
| [紧区间候选的半径下界](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#tiny-exclusion) | 中心积分至少为 $H/10$，而反例要求它小于 $H/50000$。剩余的紧区间范围为 $10^{-9}<x\le163/164$。验证待核。 | [误差积分](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTinyPrimitive.lean) · [半径下界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTinyExclude.lean) |
| [剩余紧区间的圆弧](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#broad-arc) | 在 $10^{-9}<x\le163/164$ 的范围内，外弧与内弧次根共用的上界积分至多为 $10^{-12}$。计入主根后，$u=10$ 起的尾积分绝对值至多为 $H/10^9$。在 $0\le u\le10$ 上，主根幂乘振幅后的实部误差含 $(mt)^2$ 因子。验证待核。 | [尺度](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowBroadSize.lean) · [内弧](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowBroadResidual.lean) · [积分](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowBroadDecay.lean) · [尾积分](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowBroadBudget.lean) · [实部误差](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowBroadEnvelope.lean) |
| [截断的中间归约](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#cutoff-reduction) | 紧区间估计直接覆盖每个正整数 $P$ 与 $K\ge2\cdot10^{56}$。当 $K\ge10^{18}$ 时，只有 $18\le P\le54$ 且 $K<e^{129}$ 还需高权重论证。验证待核。 | [直接结论](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCompactExclude.lean) · [等价归约](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowCompactReduction.lean) |
| [高权重候选](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#high-share) | 当 $K\ge10^{18}$ 时，证明稿排除了短串。剩余长串的宽度为 $p=P$，奇数列数 $r$ 满足 $j\le r$、$25(r+2)<27(j+2)$，其中 $j$ 为首个奇数截断。验证待核。 | [两根估计](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowFarBranch.lean) · [归约](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowFarExclude.lean) |
| [高权重长串](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#high-long) | 若 $p\ge18$、$r,s\ge10^{18}$、$\lvert r-s\rvert\le1$、$n\ge(3r+4)p$ 且 $r$ 为奇数，高权重证明稿给出方差上界 $4\cdot10^{10}p^2$ 和同阶两步均值的单侧误差上界 $ps\cdot p/(50n)$。验证待核。 | [三次下界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowHighDifferences.lean) · [同阶比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowHighCassini.lean) |
| [高实际得分](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#actual-score) | 任取 $P,K\ge1$，当 $0\le z<1187800$ 且 $k\ge10^{18}$ 时，宽度 $p\le54$ 的所有正中心均有 $G>D$。更大宽度只剩短串。若 $K\le11990$ 且 $z\le1187190.2024$，所有宽度均可排除 $k\ge10^{18}$。验证待核。 | [小宽度](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTailCompact.lean) · [得分窗口](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTailWindow.lean) |
| [全轴得分窗口](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#low-window) | 对 $P\ge18$、$1\le K\le89$，得分窗口 $k<10^{18}$ 决定整个有效集。此结论也覆盖 $18\le P\le54$、$1\le K\le123$。对所有 $P\ge1$、$1\le K\le11990$，在 $[0,1187190.2024]$ 上可共用一张有限表。改用 $k<10^{40}$ 可把前两组全轴范围的起点都降到 $P=6$。验证待核。 | [全轴](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowLooseCut.lean) · [有界权重](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTailBounded.lean) |
| [从宽度四开始的窗口](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#small-edge) | 当 $p=4$、$k\ge10^{160}$、$n\le2k+10^{45}$ 时，间隙 $G>1$ 对所有 $z\ge0$ 成立。结合其他串长的估计，$4\le P\le54$、$1\le K\le123$ 的全轴窗口可以取 $k<10^{160}$。验证待核。 | [级数](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowEdgeMixed.lean) · [窗口](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowLooseFourAll.lean) |
| [所有起始宽度的低截断](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#initial-range) | 窗口 $k<10^{160}$ 覆盖所有 $P\ge1$、$1\le K\le89$，以及所有 $1\le P\le54$、$1\le K\le123$。若首个保留奇数 $j>P$，全轴可用一张有限表。Lean 中仍需证明段数上界。验证待核。 | [窗口](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTailAllWidths.lean) · [下确界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTailAllMinima.lean) |
| [命中次数配对](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#hit-pairs) | 有限阶超对数凹性与系数配对不等式推出 $G\ge-Az-B/4$，适用于所有 $z\ge0$ 的正支撑中心。对 $P=K=1$ 仍需证明两项前提。另由平方恒等式证明长度比值的上界。验证待核。 | [矩](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowHitVariance.lean) · [间隙](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowHitRows.lean) |
| [长度平移](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#ulc-shift) | 对 $p\ge2$，比较首次平移与 $xF_s$，当 $s\ge4$ 时用交叉项控制二次平移。当 $s\ge7$ 时得到因子 $1+5/(3(s-2))$。验证待核。 | [分解](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowUlcSplit.lean) · [比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowUlcTwice.lean) |
| [首边项](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#ulc-boundary) | 若 $p\ge1$、$q\le s+1$、$n\ge t$，则 $g_q(n)\le4g_w(t)$，标记项占比的降幅至多为 $1/3$。当 $s\ge7$ 时，二项式因子的比较也覆盖右端没有标记项的情形。验证待核。 | [比值](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowUlcOdds.lean) · [占比](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowUlcShare.lean) |
| [固定得分的超对数凹性](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#ulc-rows) | 对 $p\ge1$、$s\ge0$、$r\le s+1$，两种首边在任意长度和得分下均有 $r$ 阶超对数凹性。跨得分配对仍需另证。验证待核。 | [相邻比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowUlcNeighbor.lean) · [四方向](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowUlcAll.lean) |
| [相邻三个得分](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#transport) | 固定命中次数 $i$，三个计数满足 $a_i c_i\le b_i^2$。当 $p\ge5$、$k\ge4$ 且（$A\ge1$ 或 $A(p-1)^2\ge32$）时，两个支撑边缘均已覆盖，内部两种方向待证。验证待核。 | [对角项](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportDiagonal.lean) · [判据](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportInterior.lean) |
| [内部比值](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#transport-ratio) | 对 $p\ge5$、$k\ge16$、$A,B\ge0$，反向判据在 $Ap^2\ge200$ 或同时满足 $A\ge1$、$B\ge2000$ 时成立。在边缘条件下只剩正向判据。验证待核。 | [比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportIteration.lean) · [估计](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportDistortion.lean) |
| [命中数配对界](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#transport-gaps) | 对 $p\ge15$、$k\ge16$、$z\ge0$，中心计数为正时有 $G\ge-200z/(p-1)^2$。当 $p\ge7$、$k\ge75$ 时还有 $G\ge-(z+10000)$。对 $P=K=1$，当 $p\ge15$ 时只剩 $k\le15$。验证待核。 | [四项](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportFourRows.lean) · [间隙](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportLarge.lean) |
| [长度间距判据](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#separated) | 长度间隔至少两位时的保序性足以在 $p\ge3$、中心计数为正时推出 $k^2(6p-14)G\ge-4(k+1)z$。借助二元子式和稳定乘子，可归约到零个自由部件。验证待核。 | [保序](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowSepOrder.lean) · [推论](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowSepGap.lean) |
| [宽度四的二元级数](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#bivariate) | 当 $p=4$ 时，相邻得分行在长度间距至少二处保序，因此对所有非负权重和正中心计数有 $10k^2G\ge-4(k+1)z$。在 $P=K=1$ 时仅余 $p\ge5$。验证待核。 | [恒等式](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowBiCrossPoly.lean) |
| [首个截断的宽度范围](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#first-widths) | 对 $p\ge24$、$k\ge4$ 有 $G\ge-512z/(p-1)^2$。在 $P=K=1$ 时仅余 $5\le p\le23$，且 $k\le15$ 覆盖其中 $p\ge15$ 的部分。当 $p\ge5$、$k\ge4$ 时，在边界条件下只需正向比较。当 $p\ge15$、$k\ge16$ 时有 $G\ge-200(p-2)^2z/(p-1)^4$。验证待核。 | [宽度界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportSmallWide.lean) |
| [受限部件的贡献](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#bounded-parts) | 当 $k\ge4$ 时，$G$ 的下界为 $-15z/16$（$p\ge11$）、$-11z/12$（$p=10$）和 $-8z/9$（$p=9$）。当 $P=K=1$ 时等价判据仅余 $5\le p\le8$。验证待核。 | [一阶矩](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportMoment.lean) · [比率](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportMomentFloor.lean) |
| [受限窗口的变化](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#window-change) | 对 $5\le p\le8$、$k\ge4$ 有 $G\ge-4z/5$。验证待核。 | [比率](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportRatioSpan.lean) · [降幅](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportWindowPeel.lean) |
| [首个截断](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#first-ray) | 当 $P=K=1$ 时，成立集为 $[0,\infty)$。有限串的正中心均取不到下确界。验证待核。 | [宽度五](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportFiveBudget.lean) · [整条射线](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTransportFirstRay.lean) |
| [固定命中次数](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#diagonal-gain) | 对任意宽度、正得分及命中次数，$(s+1)b_{k-1,i}b_{k+1,i}\le s b_{k,i}^2$，其中 $s=k+\delta$。缩放后的配对条件可推出 $G\ge(k+1)/(s+1)-Az-B/4$。验证待核。 | [比值](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotRate.lean) · [乘积](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotDiagonal.lean) |
| [实际宽度二](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#width-two-newton) | 在 $(P,K)=(2,1)$ 时，实际宽度 $p=2$ 的有限正中心对一切 $z\ge0$ 有 $G>(2-z)/3$。验证待核。 | [次序](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowFibreMinor.lean) · [宽度归约](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowFibreSecond.lean) |
| [前缀和](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#row-newton) | 前缀和判据给出 $p=3$ 的乘积界。对 $(P,K)=(2,1)$，宽度三的正中心在一切 $z\ge0$ 时满足 $G>(2-z)/3$。验证待核。 | [卷积](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowRowProduct.lean) · [宽度归约](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowRowThreeSecond.lean) |
| [分组比较](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#row-blocks) | 在 $(P,K)=(2,1)$ 时，实际宽度 $p=4$ 的有限正中心对所有 $z\ge0$ 满足 $G>(2-z)/3$。验证待核。 | [路径判据](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowRowFourAssembly.lean) · [剩余宽度](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowRowFourSecond.lean) |
| [第二组参数到权重四](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#adjacent-lengths) | 在 $(P,K)=(2,1)$ 时，整个区间 $0\le z\le4$ 都有效。每个正的有限中心都严格高于下确界 $(2-z)/3$。验证待核。 | [分区](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowLagCover.lean) · [下确界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowRowSecondInitial.lean) |
| [宽度从十八起的矩估计](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#wide-moments) | 矩估计适用于 $p\ge18$。反向比较和正向的两个边界长度在 $p\ge6$ 时已经成立。验证待核。 | [多项式](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotMomentScalar.lean) · [边界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotEarly.lean) |
| [从宽度七起的统一估计](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#window-slope) | 当 $p\ge7$ 且 $k\ge4$ 时，四项矩估计给出 $G\ge(k+1)/(k+2)-z/3$，对所有 $z\ge0$ 成立。验证待核。 | [间隙](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotSevenPay.lean) · [归约](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotTwoWidths.lean) |
| [宽度六及以上的比较](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#six-slots) | 当 $p\ge6$ 且 $z\ge0$ 时，每个正有限中心都有 $G>(2-z)/3$。验证待核。 | [间隙](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotSixLift.lean) · [归约](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotFiveOnly.lean) |
| [宽度五的比较](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#five-slots) | 对 $p=5$、$k\ge4$，命中次数的配对比较给出所有 $z\ge0$ 上的 $G>(2-z)/3$。多项式证明用到十一个锥和三类边界。验证待核。 | [位移](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotSingleRate.lean) · [系数估计](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowPivotSingleBudget.lean) |
| [首个奇得分为三时的比较](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#third-cutoff) | 对 $p=1$、$k\ge4$，在整个 $1\le z\le9/2$ 上有 $G>\tfrac45(1-4z^3/(1+2z)^2)$。验证待核。 | [有限串](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowStemWords.lean) · [五组比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowStemSigns.lean) |
| [相邻得分的分项怎样比较？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#pieces) | 对 $p\ge1$，导读所列两组固定双格数的情形至多为对应中心项乘积的 $64$ 倍。当 $p\ge55$ 时，[两组向左移动的情形](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#to-left)至多为 $25$ 倍。当 $k\ge278$ 且满足[反向移动的条件](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#to-right)时，反向至多为 $85$ 倍。 | [逐项比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTwoPieces.lean) |
| [短串接触的权重有多大？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#short-words) | 对 $p\ge55$、$k\ge278$、$4N\le3(k+1)p$、$z\ge0$，间隙不高于参照值须有 $z/P^2<85(k+1)(j+2)$，其中 $j$ 为首个保留的奇数得分。 | [整行乘积](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowShortProduct.lean) · [权重界](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowShortGap.lean) |
| [离开点可以多近？](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#tight) | 当 $P\ge55$, $K\ge278$ 时，三段推出一次项为正的接触点。若在后侧，$z/P^2\ge10^{28}$ 推出 $G<1/5$。 | [紧邻有效点](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowNearExit.lean) · [合并限制](problems/binary-pattern-log-concavity/Lean/Patterns/AxisFlowTight.lean) |
| [所有参数怎样共用两张表？](problems/binary-pattern-log-concavity/Lean/FiniteAxis.zh-CN.md) | 全参数双区间命题等价于对每个 $M$ 找到共用的 $N\ge M$，排除 $[0,M]$ 上“失效、通过、失效、通过”的交替。失效查到串长 $M$，通过查到 $N$。 | [等价式](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisUniversal.lean) · [准确计数](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisExact.lean) · [位置收敛](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisPositions.lean) |
| [为什么从得分 3 开始查有限中心？](problems/binary-pattern-log-concavity/Lean/LowScores.zh-CN.md) | 对任意 $P,K\ge1$ 和 $z\ge0$，得分 1、2 均严格高于参照。$P=1$ 时截断 2 和 3 的失效、取等与最优中心完全相同。 | [严格比较](problems/binary-pattern-log-concavity/Lean/Patterns/ScoreTwoStrict.lean) · [下确界](problems/binary-pattern-log-concavity/Lean/Patterns/ScoreTwoBounds.lean) · [最优中心](problems/binary-pattern-log-concavity/Lean/Patterns/ScoreTwoOptimal.lean) |
| [得分至 3 时，哪些串长决定最优值？](problems/binary-pattern-log-concavity/Lean/Third.zh-CN.md) | 对 $1\le K\le3$，得分在 $K\le k\le3$ 内的成立集恰为 $[0,W]$。越过有限端点后，最短失效长度 $n$ 和最优长度 $m$ 满足 $P+3\le2n-m\le P+5$。 | [Lean 分类](problems/binary-pattern-log-concavity/Lean/Third.zh-CN.md#columns) · [精确范围与并列](problems/binary-pattern-log-concavity/Lean/ThirdOptimal.zh-CN.md) · [计算器](problems/binary-pattern-log-concavity/two-run/critical-function/third_score.py) |
| [最短失效串长何时为八？](problems/binary-pattern-log-concavity/Lean/ShortWords.zh-CN.md) | 恰在 $P=1$、$K\in\{2,3\}$ 且 $z>13.15352631758\ldots$ 时成立，准确阈值是五次多项式的唯一正根。串长至 15 的每个失效观测在更大权重仍失效。 | [最短串长](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisFirst.lean) · [根的包围](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisQuintic.lean) · [失效保持](problems/binary-pattern-log-concavity/Lean/Patterns/FiniteAxisFifteen.lean) |
| [怎样用有限表检验双区间？](problems/binary-pattern-log-concavity/Lean/LocalAxis.zh-CN.md#probe) | 对任意 $P,K\ge1$，给定正确的串长上界 $N$，只需逐个检验接触点及各自左侧的一个有理数。候选点至多 $24N^3(2N+1)$ 个 | [Lean 判据](problems/binary-pattern-log-concavity/Lean/Patterns/LocalFinite.lean) · [计数](problems/binary-pattern-log-concavity/Lean/Patterns/LocalCount.lean) · [表存在的条件](problems/binary-pattern-log-concavity/Lean/LocalAxis.zh-CN.md#table) |
| [模式多长时可以排除？](problems/binary-pattern-log-concavity/Lean/LongPattern.zh-CN.md) | 若 $p\ge5$ 且 $32(k+3)^2z\le p$，四个方向在所有正支撑串长处都有 $G\ge D+1/(3n)$。 | [Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/LongPatternReference.lean) · [显式截断](problems/binary-pattern-log-concavity/Lean/Patterns/LongPatternBound.lean) |
| [能否用与权重无关的模式界？](problems/binary-pattern-log-concavity/Lean/Uniform.zh-CN.md) | 对 $K\le k\le J$，令 $M=J+3$、$L=\lfloor K/2\rfloor$。若 $p\ge\max\{104M^3P,32M^2L(L+1)P^2\}$，则所有 $z\ge0$ 都有 $G\ge D+1/(3n)$。整条权重轴可共用一批候选列。 | [Lean 截断](problems/binary-pattern-log-concavity/Lean/Patterns/UniformCutoff.lean) · [范围内的全部最优中心](problems/binary-pattern-log-concavity/Lean/Uniform.zh-CN.md#finite) |

</details>

<details>
<summary>整个权重轴上的得分范围、恢复与六组例外</summary>

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [固定得分范围能否共用一张表？](problems/binary-pattern-log-concavity/Lean/ScoreBands.zh-CN.md) | 若 $K\le k\le J$ 包含首个奇数 $j\ge K$，一阶修正非负的整个区间共用一张表，加上 $D$ 得到下确界和全部并列最优中心。若 $j\le P$，可覆盖整个非负轴。判定这一得分范围内的有效性总有有限表。 | [共用表](problems/binary-pattern-log-concavity/Lean/Patterns/RayCap.lean) · [有界得分的全部接触](problems/binary-pattern-log-concavity/Lean/Patterns/RayContacts.lean) · [去掉得分上界的条件](problems/binary-pattern-log-concavity/Lean/Ray.zh-CN.md#scores) |
| [最优者会在大权重下不断切换吗？](problems/binary-pattern-log-concavity/Lean/Ray.zh-CN.md) | 若 $j\le J$，最终一个次数至多 $J+1$ 的有理公式就能给出 $\Gamma_J$，全部最优中心的集合也固定下来。全轴上可用一张有限表表示最优值，当且仅当有限多个实系数有理公式就够用。 | [两个极限同时处理](problems/binary-pattern-log-concavity/Lean/Ray.zh-CN.md#corner) · [最优中心](problems/binary-pattern-log-concavity/Lean/Patterns/RayWinners.lean) · [最优值判据](problems/binary-pattern-log-concavity/Lean/Patterns/RayGlobal.lean) |
| [最优串长何时能趋于无穷？](problems/binary-pattern-log-concavity/Lean/Cover.zh-CN.md) | 在 $K\le k\le J$、$J\ge j$ 下，下确界在 $[0,\infty)$ 上连续。若最优串长趋于无穷，则最终只剩方向 IV、$p=P,k=j$，且权重从右侧趋向该范围内有效的一阶根。 | [一份有限表和一列](problems/binary-pattern-log-concavity/Lean/Cover.zh-CN.md#column) · [全部并列](problems/binary-pattern-log-concavity/Lean/Cover.zh-CN.md#root) · [取消得分上界的假设](problems/binary-pattern-log-concavity/Lean/Cover.zh-CN.md#all) |
| [一条短串何时排除全部更大的权重？](problems/binary-pattern-log-concavity/Lean/Slope.zh-CN.md) | 若 $j>P$ 或 $(P,K)\in\{(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)\}$，则有一个 $k\le j$ 的固定中心在每个充分大的权重处都失效。六组例外的串长至多为 $16$，给出的代数上界已夹在宽度 $10^{-12}$ 的区间内。 | [最优下降界](problems/binary-pattern-log-concavity/Lean/Slope.zh-CN.md#rate) · [六组交点](problems/binary-pattern-log-concavity/Lean/Slope.zh-CN.md#six) · [有效集无界的必要条件](problems/binary-pattern-log-concavity/Lean/Patterns/SlopeExceptions.lean) |
| [曾经失效的中心有多少？](problems/binary-pattern-log-concavity/Lean/Ratio.zh-CN.md) | 取 $K\le k\le J$ 且 $j\le J$。在某个非负权重下出现 $G<D$ 的中心集合有限，当且仅当 $j\le P$。全部满足 $G_c(z)=D(z)$ 的二元组 $(z,c)$ 有限也等价于此，包括无效权重处的取等。 | [双向证明](problems/binary-pattern-log-concavity/Lean/Patterns/RatioDichotomy.lean) · [大权重处的显式串长上界](problems/binary-pattern-log-concavity/Lean/Ratio.zh-CN.md#length) |
| [固定得分范围最终恢复的充要条件](problems/binary-pattern-log-concavity/Lean/Recovery.zh-CN.md) | 任取 $J\ge j$，所有充分大的权重在 $K\le k\le J$ 均通过，当且仅当 $j\le P$ 且 $(P,K)\notin\{(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)\}$。此时全部有限比较最终同时严格成立。 | [证明](problems/binary-pattern-log-concavity/Lean/Patterns/RecoveryClassification.lean) · [全得分所需的额外输入](problems/binary-pattern-log-concavity/Lean/Recovery.zh-CN.md#tail) |
| [所有长期失效的固定中心](problems/binary-pattern-log-concavity/Lean/Permanent.zh-CN.md) | 若 $j\le P$，一个固定中心在任意大的权重处失效，当且仅当它在[名单](problems/binary-pattern-log-concavity/Lean/Permanent.zh-CN.md#list)内。必有 $p=P$，每列只有一个可能的串长，且 $k\le14$、$n\le30$。两个上界均达到。每个入选中心恰在超过某个代数权重时失效。 | [分类](problems/binary-pattern-log-concavity/Lean/Patterns/PermanentClassification.lean) · [达到上界的例子](problems/binary-pattern-log-concavity/Lean/Patterns/PermanentSharp.lean) · [得分的一致性](problems/binary-pattern-log-concavity/Lean/Permanent.zh-CN.md#tail) |
| [六组例外的最早交点和最终最小值](problems/binary-pattern-log-concavity/Lean/Champion.zh-CN.md) | 在长期失效者中，方向 III 最先过线。得分在 $P=5$ 时为 $5$，在 $P=6,7$ 时为 $K$。再看固定得分范围 $K\le k\le J$、$J\ge j$ 内的全部正支撑中心，最终最优者都有 $p=P$，得分分别为 $\min(J,7)$ 和 $K$。 | [名单内两个精确切换点](problems/binary-pattern-log-concavity/Lean/Champion.zh-CN.md#switches) · [最终全部取等者](problems/binary-pattern-log-concavity/Lean/Patterns/ChampionBand.lean) |
| [$P=1$ 时哪个串长最终最优？](problems/binary-pattern-log-concavity/Lean/ThreeBit.zh-CN.md) | 取 $K\ge2$、$J\ge j$。在 $K\le k\le J$ 内，最终只有方向 IV、$p=1,k=j$ 取到最小值。$j=3$ 时串长为 $10$，$j=5$ 时为 $12$，$j\ge7$ 时为 $(3j+7)/2$。两处斜率并列均由较长串在每个 $z>0$ 下胜出。 | [最优位置](problems/binary-pattern-log-concavity/Lean/ThreeBit.zh-CN.md#formula) · [两处并列](problems/binary-pattern-log-concavity/Lean/ThreeBit.zh-CN.md#ties) · [不限得分的前提](problems/binary-pattern-log-concavity/Lean/ThreeBit.zh-CN.md#all) |

</details>

<details>
<summary>有限权重的系数符号、固定中心的极限与锐常数</summary>

这里 $p+2$ 指实际模式长度。先固定中心取极限，和令得分与权重同时增大，所需的估计不同。可按[系数判据](problems/binary-pattern-log-concavity/Lean/README.md#signs)、[极限斜率](problems/binary-pattern-log-concavity/Lean/README.md#fixed-rate)或[无界得分](problems/binary-pattern-log-concavity/Lean/README.md#unbounded-scores)查 Lean 稿。

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [仅限三位模式的精确损失界](problems/binary-pattern-log-concavity/Lean/ThreeBit.zh-CN.md#cap) | 当 $p=1$ 时，遍历 $k\ge K$ 和 $z>0$，$-G/z$ 的上确界在 $K=1$ 时为 $4/3$，在 $j=3$ 时为 $24/25$，在 $j\ge5$ 时为 $2(j+4)/(3(j+2))$，均取不到。若 $K\ge2$，取消得分上界后，仍由上行所列位置的两个拆分最终取到最小值。$P=K=1$ 时，[三位模式的全部有限正中心都严格高于参照](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#three)。 | [上确界](problems/binary-pattern-log-concavity/Lean/Patterns/ThreeBitCap.lean) · [全部最优者](problems/binary-pattern-log-concavity/Lean/Patterns/ThreeBitRestricted.lean) |
| [边界修正使损失降低多少？](problems/binary-pattern-log-concavity/Lean/HermiteRate.zh-CN.md) | 三步 Hermite 极限的归一化损失，无边界修正时上确界为 $2/3$，有边界修正时为 $40/147$，分别只有余量 $m=3,5$ 或 $m=10$ 能逼近。 | [锐界](problems/binary-pattern-log-concavity/Lean/HermiteRate.zh-CN.md#peaks) · [逼近上界的充要条件](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteRateSequences.lean) · [极限范围](problems/binary-pattern-log-concavity/Lean/HermiteRate.zh-CN.md#scope) |
| [实际串计数能达到这两个极限吗？](problems/binary-pattern-log-concavity/Lean/Excess.zh-CN.md) | 当 $p=1$、余量任意且 $k\to\infty$ 时，两个渐近界对 $z>0$ 一致成立。损失 $-G/z$ 趋于相应锐界，当且仅当 $k/z\to0$ 且余量最终只取上行所列的值。 | [达到极限的例子](problems/binary-pattern-log-concavity/Lean/Excess.zh-CN.md#result) · [精确归一化](problems/binary-pattern-log-concavity/Lean/Excess.zh-CN.md#proof) · [不限余量](problems/binary-pattern-log-concavity/Lean/Excess.zh-CN.md#scope) |
| [三位模式的固定中心会两次变号吗？](problems/binary-pattern-log-concavity/two-run/dimer-sign.zh-CN.md) | 当 $p=1$ 时，行列式至多有一个负系数。恰在 $r$ 为奇数且 $m\ge3$ 时变号一次。若 $m\ge3$，则每个 $z>0$ 都满足 $-G/z<4/(k+1)+8/(m+4)$。 | [有限组合证明](problems/binary-pattern-log-concavity/two-run/dimer-sign.zh-CN.md#cassini) · [锐界](problems/binary-pattern-log-concavity/two-run/dimer-sign.zh-CN.md#limit) · [正根下界](problems/binary-pattern-log-concavity/two-run/dimer-sign.zh-CN.md#root) · [Lean 系数符号](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSignSigns.lean) · [Lean 原始计数界](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSignBound.lean) · [Lean 变号](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSignCross.lean) |
| [得分多大就能保证损失低于指定值？](problems/binary-pattern-log-concavity/two-run/dimer-sign.zh-CN.md#score) | 若 $p=1$ 且 $z>0$，所有串长的损失均小于 $C_\epsilon+4/(k+1)$。两个常数 $C_0=2/3$ 和 $C_1=40/147$ 在非最优余量处可依次换成 $3/5$ 和 $15/56$。 | [Lean 门槛](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSignPeak.lean) · [整数极值](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteRateMaximum.lean) |
| [系数判据适用于多长的模式？](problems/binary-pattern-log-concavity/two-run/small-pattern-sign.zh-CN.md) | 当 $2\le p\le4$ 时，普通行列式只可能在 $r=k+\rho$ 次出现负系数。正支撑上每个 $z>0$ 都有 $-G/z<4/(k+1)$。若 $p\ge5$，每个正奇数次都能成为最高次且系数为负，四种方向均可实现。 | [有限代数证明](problems/binary-pattern-log-concavity/two-run/small-pattern-sign.zh-CN.md#kernel) · [反例的 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/SmallSignFailure.lean) · [奇偶估计](problems/binary-pattern-log-concavity/Lean/Patterns/SmallSignParity.lean) |
| [一个中心能有多少个正根？](problems/binary-pattern-log-concavity/two-run/many-roots.zh-CN.md) | 每个次数 $d_*\ge1$ 都可以实现 $d_*$ 个正单根，同一组参数对所有方向和拆分有效。方向 III 在 $p=16,k=18,n=64$ 已有四根。 | [统一构造](problems/binary-pattern-log-concavity/two-run/many-roots.zh-CN.md#construction) · [四次例子](problems/binary-pattern-log-concavity/two-run/many-roots.zh-CN.md#four) · [整数复核](problems/binary-pattern-log-concavity/two-run/verify_many_roots.py) · [四次例子的 Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/ManyRootsQuartic.lean) |
| [从八位起，两根例子需要多高的得分？](problems/binary-pattern-log-concavity/two-run/many-roots.zh-CN.md#eight) | 取 $p\ge6$，字长为 $n=2k+\rho+d+p-2$。每个 $k\ge11$、每个方向和拆分都恰有两个正单根。得分 $10$ 有反例。 | [统一不等式](problems/binary-pattern-log-concavity/Lean/Patterns/ManyRootsMargin.lean) · [两根的 Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/ManyRootsTwo.lean) · [下限最优](problems/binary-pattern-log-concavity/Lean/Patterns/ManyRootsTen.lean) |
| [大权重的极限斜率有多大？](problems/binary-pattern-log-concavity/two-run/fixed-rate.zh-CN.md) | 固定中心后令 $z\to\infty$。当 $P\ge2$，$(k+2)\lim(-G/z)$ 的上确界恰在 $P=6,\ 1\le K\le11$ 能取到。若 $P=4,5$，上确界为 $1/2$。 | [全参数公式](problems/binary-pattern-log-concavity/two-run/fixed-rate.zh-CN.md#result) · [最优值和等号的 Lean 稿](problems/binary-pattern-log-concavity/Lean/Patterns/FixedRateMaximum.lean) · [证明索引](problems/binary-pattern-log-concavity/two-run/fixed-rate.zh-CN.md#lean) · [有理式核对](problems/binary-pattern-log-concavity/two-run/verify_fixed_rate.py) |

</details>

<details>
<summary>最优串长、密度界、临界根与切换点</summary>

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [给定权重时哪些串长最优？](problems/binary-pattern-log-concavity/Lean/IntegerSearch.zh-CN.md) | 对 $K\le k\le J$ 且 $j\le J$，在任意 $z\ge0$ 可用有限集合覆盖全部最优中心。权重有理时下确界有理，权重为代数数时下确界也是代数数。 | [Lean 选点公式](problems/binary-pattern-log-concavity/Lean/Patterns/IntegerSearchMinimum.lean) · [下确界的表达式](problems/binary-pattern-log-concavity/Lean/Patterns/IntegerSearchField.lean) · [独立有理数程序](problems/binary-pattern-log-concavity/two-run/score_band.py) |
| [哪个长度最先达到密度 1？](problems/binary-pattern-log-concavity/Lean/Peak.zh-CN.md) | 额外模式长度 $57$ 唯一最早，$58$ 唯一第二。最早的临界权重位于 $(1187190.2024,1187190.20276)$。当 $P\le55,K\le209$ 时，所有正权重下参照都比截在 1 的下确界低至少万分之一 | [有理数证书](problems/binary-pattern-log-concavity/Lean/Peak.zh-CN.md#row) · [得分范围](problems/binary-pattern-log-concavity/Lean/Barrier.zh-CN.md#region) · [整数串的剩余前提](problems/binary-pattern-log-concavity/Lean/Barrier.zh-CN.md#tail) |
| [首个变号的奇数列](problems/binary-pattern-log-concavity/two-run/critical-function/04-discrete.zh-CN.md) | 对每个 $P\ge1$，方向 IV 在 $p=P$ 的一阶修正中，只比较相邻两个奇数列就能验证候选根的全局最小性。25 组有理区间同时验证了最优列唯一 | [Lean 三点比较](problems/binary-pattern-log-concavity/Lean/Patterns/AxisSecant.lean) · [整数证书](problems/binary-pattern-log-concavity/Lean/Patterns/AxisTable.lean) |
| [一阶项消失后](problems/binary-pattern-log-concavity/Lean/Second.zh-CN.md) | 二阶项判定 256 组临界根处的长串逼近方向。对 $P=1,\ 10\le K\le31$ 或 $(P,K)=(2,58),(2,59),(3,690),(3,691)$，最大有效权重严格小于一阶根 | [Lean 展开式](problems/binary-pattern-log-concavity/Lean/Patterns/SecondGap.lean) · [严格上界](problems/binary-pattern-log-concavity/Lean/Patterns/SecondEndpoints.lean) · [整数复算](problems/binary-pattern-log-concavity/Lean/check_second.py) |
| [临界根附近哪些串长最优？](problems/binary-pattern-log-concavity/Lean/Turning.zh-CN.md) | 方向 IV、$p=P$ 的首个保留奇数列在二阶项为正时，每个充分大串长都在一段开区间内独自取得该列长串最小值。最优串长与首次失效串长之比趋于 **2**。Lean 已核实 486 组截断的正号 | [整数比较](problems/binary-pattern-log-concavity/Lean/Patterns/TurningMinima.lean) · [取整误差](problems/binary-pattern-log-concavity/Lean/Patterns/TurningSharp.lean) · [推广到全局的条件](problems/binary-pattern-log-concavity/Lean/Turning.zh-CN.md#global) |
| [相切的短串会阻止无穷切换吗？](problems/binary-pattern-log-concavity/Lean/CriticalOrder.zh-CN.md) | 对 $K\le k\le J$ 且 $j\le J$，只有在有效一阶根的右侧，才可能需要无穷多个公式。最小值由长串和一张有限取等表共同决定。无需检验接触处的导数 | [充要条件](problems/binary-pattern-log-concavity/Lean/CriticalOrder.zh-CN.md#switch) · [任意首项阶数](problems/binary-pattern-log-concavity/Lean/CriticalOrder.zh-CN.md#rates) · [有限列覆盖下的全得分结论](problems/binary-pattern-log-concavity/Lean/CriticalOrder.zh-CN.md#full) |
| [最短反例何时稳定？](problems/binary-pattern-log-concavity/Lean/Joint.zh-CN.md) | 在任意有限一阶根 $W$ 的右侧，最短反例要么固定，要么其串长趋于无穷。给定有限列覆盖和接触点非零右导数，后一种情形等价于最优值无法用有限组有理函数表示 | [无条件二分](problems/binary-pattern-log-concavity/Lean/Patterns/JointFirst.lean) · [切换判据与假设](problems/binary-pattern-log-concavity/Lean/Joint.zh-CN.md#switch) |
| [四位模式的第 5 列](problems/binary-pattern-log-concavity/Lean/Axis.zh-CN.md#fifth) | $p=2$ 的方向 IV 全部拆分，在七次方程的正根 $34.40365248\ldots$ 处，每个有限正中心仍严格高于列极限。超过根时，所有充分长串严格失效 | [Lean 端点](problems/binary-pattern-log-concavity/Lean/Patterns/FifthEndpoint.lean) · [最优列](problems/binary-pattern-log-concavity/Lean/Patterns/FifthOptimal.lean) |
| [第 5 列的最优串长](problems/binary-pattern-log-concavity/Lean/Fifth.zh-CN.md) | 上述三种拆分在超过正根后，每个 $n\ge24$ 都有一段开区间独自最优。$z=35$ 时，首次低于列极限的串长为 $461$，到 $913$ 才最小 | [Lean 取整规则](problems/binary-pattern-log-concavity/Lean/Patterns/FifthReal.lean) · [切换与并列](problems/binary-pattern-log-concavity/Lean/Patterns/FifthWinners.lean) · [精确算例](problems/binary-pattern-log-concavity/Lean/Patterns/FifthLengths.lean) |

</details>

<details>
<summary>按起点、截断和实际模式长度查找双区间证明</summary>

**各起点和截断**　[最后的双格数求和](problems/binary-pattern-log-concavity/two-run/critical-function/25-edge.md) · [半圆积分](problems/binary-pattern-log-concavity/two-run/critical-function/25-four.md) · [积分证书](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_four.txt) · [有限族的 Lean 判据](problems/binary-pattern-log-concavity/Lean/Patterns/TwoIntervals.lean)

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [三位起点的全部截断](problems/binary-pattern-log-concavity/two-run/critical-function/15-axis.md) | $P=1$ 时任意 $K$ 恰有一个成立区间。$10\le K\le1\,140\,000$ 的端点由指定有限串决定，$K\ge1\,212\,000$ 时由实际 $p\ge55$ 的有限串决定 | [中段](problems/binary-pattern-log-concavity/two-run/critical-function/15-body.md) · [支撑端](problems/binary-pattern-log-concavity/two-run/critical-function/15-edge.md) · 解析证明与计算证书 |
| [小参数的完整分类](problems/binary-pattern-log-concavity/two-run/critical-function/07-small.md) | $1\le P\le19$ 内指定的 711 对参数都只有一个成立区间。19 对全轴成立，369 对的端点由有限串决定，323 对由长串极限决定 | [端点表](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_inventory.txt) · [查询](problems/binary-pattern-log-concavity/two-run/critical-function/two_inventory.py) · [额外命中次数的对数凹性](problems/binary-pattern-log-concavity/two-run/critical-function/07-search-ulc.md) · 解析与计算证书 |
| [起点 25 至 54 的全部截断](problems/binary-pattern-log-concavity/two-run/critical-function/22-axis.md) | 对 $25\le P\le54$，任意截断至多两段。$K<10^{18}$ 时由奇偶分界准确判定一段或两段，后一情形两段均有正长度 | [分界表](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_saddle.txt) · [积分](problems/binary-pattern-log-concavity/two-run/critical-function/22-integral.md) · [尾部](problems/binary-pattern-log-concavity/two-run/critical-function/22-tail.md) |
| [$P\ge55$ 的全部截断](problems/binary-pattern-log-concavity/two-run/critical-function/16-axis.md) | 对 $88\le K\le277$ 给出精确分界 $B(K)$，下方一段，从分界起两段。对 $2\le P\le54$，实际 $p\ge55$ 的全部中心与原参照的比较由奇偶分界表判定 | [分界表](problems/binary-pattern-log-concavity/two-run/critical-function/two_curve_cuts.txt) · [较小起点](problems/binary-pattern-log-concavity/two-run/critical-function/16-offset.md) · [区间核验](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_saddle.txt) |
| [低截断全轴定理](problems/binary-pattern-log-concavity/two-run/critical-function/14-low.md) | $P\ge55,\ K\le87$ 及 $88\le K\le123$ 中另列的 2,538 对恰在 $[0,W]$ 成立，区间内没有有限串达到下确界。$W<\infty$ 时失效侧有无穷多个最优长度 | [整数差分](problems/binary-pattern-log-concavity/two-run/critical-function/11-orthant.md) · [接触斜率](problems/binary-pattern-log-concavity/two-run/critical-function/11-integral.md) · 解析证明与计算证书 |
| [公式何时恢复？](problems/binary-pattern-log-concavity/two-run/critical-function/07-overview.md) | 对 $P\ge381289$，$K\le87$ 时始终成立。对 $K\ge88$，令 $j$ 为不小于 $K$ 的最小奇数。$j\le P$ 时永久恢复，$j>P$ 时只需检验一个代数权重就能判定有无第二段 | [八列精确端点](problems/binary-pattern-log-concavity/two-run/critical-function/07-window.md) · [取整规律](problems/binary-pattern-log-concavity/two-run/critical-function/07-limits.md) · [长串比较](problems/binary-pattern-log-concavity/two-run/critical-function/08-tail.md) · 解析与区间证书 |
| [单个截断的全部权重](problems/binary-pattern-log-concavity/two-run/critical-function/03-phase.md) | $P,K$ 同时充分大时，有限最优位置只可能是方向 I 的 $k=K$，或方向 IV、$p=P$ 的首个奇数列 $j\ge K$。对任意 $P\ge1$ 和充分大的 $K$，公式成立的权重至多有两个区间 | [两段定理](problems/binary-pattern-log-concavity/two-run/critical-function/03-return-fixed.md) · [切换分界](problems/binary-pattern-log-concavity/two-run/critical-function/03-return-count.md) · 解析证明 |

**实际得分、权重与短串比较**

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [实际得分至 191](problems/binary-pattern-log-concavity/two-run/critical-function/17-rows.md) | 在 $2\le P\le54$ 的待判情形，实际得分 $k\le191$ 的中心到 $W$ 为止全部严格，唯一可能的例外是 $p=P=2$，该处每个接触都严格下穿 | [系数检验](problems/binary-pattern-log-concavity/two-run/critical-function/two_rows.cpp) · [记录](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_rows.txt) |
| [实际参数为二的全部串](problems/binary-pattern-log-concavity/two-run/critical-function/20-double.md) | 对 $P=2$、$22\le K<10^{18}$，实际 $p=2$ 子族的成立集只有一段。$j\le57$ 时止于 $W$，$j\ge59$ 时提前止于有限取等 | [支撑端](problems/binary-pattern-log-concavity/two-run/critical-function/20-support.md) · [记录](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_double.txt) |
| [固定权重和得分的比较](problems/binary-pattern-log-concavity/two-run/critical-function/21-compare.md) | 对 $34\le p\le54,\ k\ge192$，当 $1\,150\,000\le z\le20\,000\,000$ 且 $.81\le e\le.965$ 时，同方向存在 $p'=55$ 的整数长度给出严格更小的间隙 | [误差界](problems/binary-pattern-log-concavity/two-run/critical-function/21-model.md) · [记录](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_inner.txt) |
| [较小倾斜下的高列接触](problems/binary-pattern-log-concavity/two-run/critical-function/18-contact.md) | 对 $2\le p\le24$ 和 $k\ge192$，在式 (2) 的范围内到 $W$ 为止的每个接触都有严格负的左导数。证明用到了不同奇列的斜率比较 | [积分估计](problems/binary-pattern-log-concavity/two-run/critical-function/18-integrals.md) · [记录](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_shallow.txt) |
| [小倾斜全范围](problems/binary-pattern-log-concavity/two-run/critical-function/19-tilt.md) | 对 $2\le p\le24$、$k\ge192$ 和 $K<10^{18}$，在 $t\le6$、$H\le2$ 下到 $W$ 为止的所有接触都严格下穿。实际得分没有上界 | [第二根](problems/binary-pattern-log-concavity/two-run/critical-function/19-tiny.md) · [记录](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_tilt.txt) |
| [归约到短串](problems/binary-pattern-log-concavity/two-run/critical-function/23-belt.md) | 对表外 $2\le P\le24,\ K<10^{18}$，先得到至多两段的候选集，再用 $3\le p\le24,\ k\ge192,\ H>2$ 的短串与之比较 | [双根](problems/binary-pattern-log-concavity/two-run/critical-function/23-wide.md) · [权重界](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_belt_weight.txt) · [求积](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_belt.txt) |
| [短串与支撑](problems/binary-pattern-log-concavity/two-run/critical-function/24-axis.md) | 对 $P\ge5$ 和任意 $K$，至多两段。表外 $2\le P\le4,\ K<10^{18}$ 归约到 $p=4,\ k\ge192,\ H>2$，由[最后一步](problems/binary-pattern-log-concavity/two-run/critical-function/25-axis.md)完成比较 | [支撑](problems/binary-pattern-log-concavity/two-run/critical-function/24-support.md) · [积分](problems/binary-pattern-log-concavity/two-run/critical-function/24-arc.md) · [误差](problems/binary-pattern-log-concavity/two-run/critical-function/24-error.md) · [记录](problems/binary-pattern-log-concavity/two-run/critical-function/verification/two_cone.txt) |

</details>

<details>
<summary>查找其他模式、整行性质和相对对数凹卷积的定理</summary>

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [所有额外长度与方向](#joint-lengths) | 两项公式对任意截断都成立，直至 **$\zeta=4.413436\ldots$**，含端点。$0\le z\le9/2$ 时求出全部最优值和取等位置 | [端点证明](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) · [决定性一列的 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean) |
| [整个非负权重轴](#global-activity) | 固定最短模式长度和截断后，所有 $z\ge0$ 共用有限个模式长度和分数。串长切换至多有一个聚点 | [全局证明](problems/binary-pattern-log-concavity/two-run/global-activity.md) · [大权重估计](problems/binary-pattern-log-concavity/two-run/global-tail.md) |
| [充分长的每一行](#eventual) | **任意截断、任意权重**，一个正根决定严格对数凹性。极限端点只切换一次 | [解析证明](problems/binary-pattern-log-concavity/two-run/envelope-eventual.md) · [Lean 分界定理](problems/binary-pattern-log-concavity/Lean/Patterns/EventualSwitch.lean) |
| [相对对数凹卷积](problems/binary-pattern-log-concavity/two-run/tilts.md) | 对两个有限正参考，若含自然零端点的正反相邻比均离散凸，两个任意区间截断可化为一个正参数。正形状、正尺度的双 Bessel 参考恰在 $a=b\ge3/2,\ t=s$ 时保持到参考卷积 | [分类](problems/binary-pattern-log-concavity/two-run/bessel.md) · [Lean 范围](CONTRIBUTIONS.zh-CN.md#tilts) · [单侧比较](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r3) |

</details>

<details>
<summary>按问题查找另外 10 项结论与证明</summary>

**权重范围、串长约束和无穷次切换**

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [任意截断的严格界判据](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) | $0\le z\le9/2$ 时，检验 $G>\eta$ 只需比较两个量，适用于**所有非负目标**。普通严格对数凹性只需一个奇数列 | [整数证书](problems/binary-pattern-log-concavity/two-run/verify_envelope_endpoint.py) · [临界方程](problems/binary-pattern-log-concavity/Lean/Patterns/LowColumn.lean) · [原小目标证明](problems/binary-pattern-log-concavity/two-run/envelope-low.md) |
| [允许哪些串长](problems/binary-pattern-log-concavity/two-run/envelope-extremizers.md) | 对任意无界串长子集、任意 $[l,u]\subseteq[0,9/2]$，只需权重上端。有限取等的例外只须比较两个相邻的保留串长。 | 第 3 列的 [Lean 权重比较](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointWeight.lean)与[串长截断](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointTail.lean)。任意子集用解析证明。 |
| [任意截断与给定权重](problems/binary-pattern-log-concavity/two-run/envelope-effective.md) | 可化成有限比较，覆盖最优间隙为负的情况。**有理权重的最优值必为有理数**，实代数权重的最优值是可精确计算的代数数 | [证明](problems/binary-pattern-log-concavity/two-run/envelope-tail.md) · [单列求解器](problems/binary-pattern-log-concavity/two-run/verify_envelope_minimum.py) |
| [无穷次切换](problems/binary-pattern-log-concavity/two-run/envelope-steps.md) | 额外长度从 3 起，$K=2$ 或 $3$。**从 283 起的每个整数串长**，都在 $4.4<z<4.5$ 内的一段区间上独自取到最小值。这里最优间隙为负 | [分离证明](problems/binary-pattern-log-concavity/two-run/envelope-separation.md) · [第 3 列的 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdSwitches.lean) |
| [任意正权重](problems/binary-pattern-log-concavity/two-run/envelope.md) | 充分大截断下，最坏情形依次为**列极限、长模式、最短模式**。给出全部非负最优值及取等位置 | [解析证明](problems/binary-pattern-log-concavity/two-run/envelope-phases.md) · [区间证书](problems/binary-pattern-log-concavity/two-run/envelope-shape.md) |

**固定串长、多模式和最坏分数**

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [固定大串长的最坏位置](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md) | 所有方向、模式长度、保留列和任意有界闭权重区间内，至多五个候选给出精确最小值 | [全部取等位置](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md) · [任意实目标](problems/binary-pattern-log-concavity/two-run/eventual-targets.md) |
| [三个或更多模式](#多模式与带权计数) | 单位权重且 $K=1$ 时，原题再加 $0111$，仅在 $(29,2)$ 取到最小值。改加 $001$ 则下确界为 $-\infty$ | [全局比较](problems/binary-pattern-log-concavity/two-run/triple-sharp.md) · [下无界的 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/Multiple.lean) |
| [固定串长选列](problems/binary-pattern-log-concavity/two-run/length-profile.md) | 固定 $0\le z\le1$，截断充分大时，额外长度 4 至 26 只比前两列。从 27 起，最小列可以跳过与串长成正比的列数 | [解析证明](problems/binary-pattern-log-concavity/two-run/length-growing.md) · [Lean 实例](problems/binary-pattern-log-concavity/Lean/Patterns/LongJumps.lean) |

**独立计分与有序拆分**

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [独立和](problems/binary-pattern-log-concavity/two-run/sums.md) | 原题中串的条数不限，只截断总分。$K\to\infty$ 时，最优常数趋于 $0.97277777728\ldots$ | [渐近证明](problems/binary-pattern-log-concavity/two-run/sums.md) |
| [带权有序拆分](problems/binary-pattern-log-concavity/two-run/compositions.md) | 步长为整数，段数增加 $u>0$，总长改变 $v$，允许减少，三个位置均合法。对所有支撑无空档的对数凹段长权重，平均权重保持对数凹当且仅当 $v\le u$ | [非负步长](problems/binary-pattern-log-concavity/Lean/Patterns/LengthDirection.lean) · [覆盖所有步长的矩形比较](problems/binary-pattern-log-concavity/Lean/Patterns/LengthRectangle.lean) |

</details>

[**17 组贡献复核**](CONTRIBUTIONS.zh-CN.md#section-review)　从[临界权重处的统一充分性](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r1)、[所有权重共用的有限表](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r2)和[同时去掉两侧截断](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r3)看哪些步骤超出已知结果。

[**精确计算器**](problems/binary-pattern-log-concavity/two-run/sharp_bound.py) · [复算示例](problems/binary-pattern-log-concavity/two-run/envelope.md#checks) · [嵌套模式](problems/binary-pattern-log-concavity/RESULTS.md#multiple) · [任意模式集合](problems/binary-pattern-log-concavity/two-run/bulk-laws.md) · [临界权重](problems/binary-pattern-log-concavity/two-run/activity.md) · [完整索引及证明状态](problems/binary-pattern-log-concavity/RESULTS.md) · [复算与审计](problems/binary-pattern-log-concavity/RESULTS.md#verify)

<a name="comparisons"></a>

## 贡献与先行工作速览

[**77 项文献对照及证明范围**](CONTRIBUTIONS.zh-CN.md) · [English](CONTRIBUTIONS.md) · [逐式推导与检索限制](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#scope)

**2026 年 12 月 19 日复核。** 原表 48 条候选中，23 条保留核心判断，25 条拆分说明。计数单位是记录，多条可共用一项数学增量。例如 [Fibonacci 全长奇列界](CONTRIBUTIONS.zh-CN.md#fibonacci)结合偶数列界推出[截断下确界及全部逼近序列](CONTRIBUTIONS.zh-CN.md#cutoff)。另 29 条沿用 12 月 18 日的判断。

<details>
<summary>展开文献对照，区分已知结果、推导增量和形式化范围</summary>

| 成果 | 最接近的对照 | 本项目增加的步骤 | 验证范围 |
|---|---|---|---|
| [精确端点](CONTRIBUTIONS.zh-CN.md#endpoint) | [第三列](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#critical)展开就迫使四次式出现 | 对所有方向、模式长度、分数及有限串长的一致充分性，含 $\zeta$ | Lean 至 $z=1$ 及必要性反例。全范围另用分析与证书 |
| [全部权重](CONTRIBUTIONS.zh-CN.md#global) | [实量词消去](https://arxiv.org/pdf/1409.1534#page=5)适用于归约后的问题。[单列展开](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r2)可推出尾部切换 | 所有 $z\ge0$ 共用有限模式和分数表，至多一个聚点，$P=1,K=2,3$ 时从串长 283 起有[全局切换](problems/binary-pattern-log-concavity/two-run/envelope-steps.md) | 解析证明。关键列有 Lean 证明 |
| [Fibonacci 截断](CONTRIBUTIONS.zh-CN.md#fibonacci) | [普通严格性](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)及[固定列首项](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)早已公开 | 统一证明所有奇列、所有有限串长。另有[前 75 个奇列的逐列证书](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r9) | Lean 从字面串起证 |
| [卷积](CONTRIBUTIONS.zh-CN.md#powers) | [Liu 引理 A.1](https://arxiv.org/pdf/2610.06338v1#page=49)已证单指数充分性。双指数可调整符号得到 | 必要性反例、初等证明、[内部参数的逐系数界与双行拆分估计](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r5) | Lean 已证分类、逐系数及双输入界 |
| [Bessel 参考](CONTRIBUTIONS.zh-CN.md#bessel) | [区间局部化](https://arxiv.org/pdf/2004.12005v4#page=9)与 [Turán 递推](https://arxiv.org/pdf/math/0401299#page=4) | [单侧推论](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r3)之外，还同时去掉两侧截断，给出双参考分类与 Poisson 边界 | 这些参考族有 Lean 证明 |
| [任意有限模式集](CONTRIBUTIONS.zh-CN.md#bulk) | 验证相位条件后可用[已有高阶展开](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r4)处理中间列 | 单位权重下的[指定单行整除检验](problems/binary-pattern-log-concavity/two-run/bulk-laws.md)，只判定非退化内部 | 解析证明和[整数检验](problems/binary-pattern-log-concavity/two-run/verify_bulk.py) |
| [嵌套链](CONTRIBUTIONS.zh-CN.md#chains)与[独立计分](CONTRIBUTIONS.zh-CN.md#sums) | [游程计数](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)及[大幂估计](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) | 单位链的全长分类、独立串总分截断渐近式 | 分析与证书。Lean 覆盖指定特例和归约 |
| [异质拆分](CONTRIBUTIONS.zh-CN.md#heterogeneous)与[禁止命中](CONTRIBUTIONS.zh-CN.md#avoidance) | [Efron 单调性](problems/binary-pattern-log-concavity/two-run/compositions.md#efron)和 [Inoue–Aki 游程公式](problems/binary-pattern-log-concavity/two-run/avoidance.md#joint-runs)可推出这两项 | 合并两段，处理四种边界及 II 型首列修正 | 原定理有 Lean 证明。文献推导为解析证明 |
| [铺砖](CONTRIBUTIONS.zh-CN.md#tiles)与[阶乘失效数](CONTRIBUTIONS.zh-CN.md#edge-laws) | [同步序列定理](problems/binary-pattern-log-concavity/two-run/铺砖计数的对数凹性.md#synchronization)与[一致积分估计](problems/binary-pattern-log-concavity/two-run/edge-expansion.md#saddle-comparison) | 合并三格或四格后的局部界、加权临界长度和多模式符号判据 | 解析证明与独立算术检查 |
| [Johnson 界](problems/binary-pattern-log-concavity/two-run/johnson.md) | 全支撑情形可由 [Efron 单调性](https://arxiv.org/pdf/1404.5886#page=27)直接推出 | 另从局部双输入不等式推导 | 两种证明均有 Lean |

</details>

**核查范围（2026 年 12 月 19 日）。** 在已核查的公开资料中尚未发现与所有奇列的有限长度统一估计、跨模式端点充分性或双侧去截断定理同等的结论。检索范围有限，有[仅取得预览的论文](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#scope)及[无法取得的资料](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#rays)，有序拆分另有[同期重合结果](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#parts)。Lean 核验相应命题，不能证明优先权。

<a name="joint-lengths"></a>

## 跨模式长度的统一极值定理

**[精确端点与完整证明](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md)** · [插入估计](problems/binary-pattern-log-concavity/two-run/endpoint-insertion.md) · [精确计算器](problems/binary-pattern-log-concavity/two-run/sharp_bound.py) · [全权重定理](#global-activity) · [不限权重的逐行判据](#eventual)

设额外模式的最短长度为 $P+2\ge3$，$j$ 是不小于截断 $K\ge1$ 的最小奇数。令 $C_0=1,\ C_1=P,\ C_{i+2}=P C_{i+1}+zC_i$。对 $0\le z\le\zeta$，同时在四种方向、所有允许的模式长度、串长和分数上取下确界，得到

$$
\boxed{\displaystyle\inf G=\min\left\{\frac{K+1}{K+2},
\frac{j+1}{j+2}\left(1-\frac{(j+1)z^j}{C_j^2}\right)\right\}.}
$$

**这条公式能同时适用于所有截断的最大权重**是 $4z^4-10z^3-30z^2-16z-3$ 的唯一正根 $\zeta=4.413436023838113\ldots$。直到临界点，每个有限位置都严格高于本列极限。对**任意** $z>\zeta$，取 $P=1,\ K=2$ 或 $3$，$10$ 配 $100$ 或 $110$ 的第 3 列在所有充分大的串长上都会低于公式给出的值。

**直到 $z=9/2$，任意截断都有精确答案。** 仅当 $P=1,\ K\in\{2,3\},\ z>\zeta$ 时改用[有限串长的最优解](problems/binary-pattern-log-concavity/two-run/envelope-steps.md)，其余仍按上式计算且有限处严格。例如固定 $z=9/2,\ K=2$，额外长度从 3 起时最小值在串长 283 取得。把最短长度提高到 4，下确界变为正数 $623/1690$，只能在极限中逼近。

Lean 已从原计数证明[权重不超过 1 的有限串公式](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeUnit.lean)、[任意非负权重的列极限下确界](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeSharp.lean)和[越过临界点后的反例](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean)。扩展至 $9/2$ 的证明还用到解析估计、[整数证书](problems/binary-pattern-log-concavity/two-run/verify_envelope_endpoint.py)和[带明确前提的 Lean 插入定理](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointInsertion.lean)。

<a name="global-activity"></a>

## 所有非负权重共用有限个模式长度和分数

**[全局定理与证明](problems/binary-pattern-log-concavity/two-run/global-activity.md)** · [大权重尾界](problems/binary-pattern-log-concavity/two-run/global-tail.md) · [独立整数复核](problems/binary-pattern-log-concavity/two-run/verify_global_activity.py)

对任意固定的 $P,K$，**只需有限个模式长度和分数，就能同时覆盖所有 $z\ge0$ 的最优值**，包括负间隙。这里证明了有限列表的存在性。给定有界权重区间时，还有[可计算的有限归约](problems/binary-pattern-log-concavity/two-run/envelope-effective.md)。

只有 $10$ 配最短下降模式的第 $j$ 列可能需要无穷多个最优串长。若 $P\ge j$，整个权重轴只需有限个有理函数。若 $P<j$，最优值的切换点**至多有一个聚点**，只能从右侧逼近。[四次方程的例子](problems/binary-pattern-log-concavity/two-run/envelope-steps.md)确实出现了这种情形。以上结论采用解析证明，其中三位模式大分数尾界的精确常数为 $2/3$。

<a name="eventual"></a>

## 不限权重，何时每个充分大的串长都严格对数凹？

**[端点与证明](problems/binary-pattern-log-concavity/two-run/envelope-eventual.md)** · [任意目标间隙](problems/binary-pattern-log-concavity/two-run/eventual-targets.md) · [逐行最小值](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md) · [精确计算器](problems/binary-pattern-log-concavity/two-run/eventual_bound.py)

固定 $P,K$。用上面的递推定义 $C_j(P,z)$，令 $U$ 为 $(j+1)U^j=C_j(P,U)^2$ 的唯一正根。对于任意 $z\ge0$，**从某一串长起，四个方向、所有额外模式长度和所有保留列同时有 $G>0$** 的充要条件为

$$
 \boxed{z<U\quad\text{或}\quad (z=U\ \text{且}\ j<J(P)).}
$$

端点从包含变为排除，只切换一次。最短额外长度为 3、4、5 时，首个排除端点的奇数列依次为 **19、109、757**，对应首次排除端点的截断为 18、108、756。权重允许在任意非负闭区间内变化时，只需检查上端。若判据失败，取 $10$ 配最短下降模式，第 $j$ 列在每个充分大的串长上都有 $G<0$。

短串可能给出不同答案。例如 $P=1,\ K=17,\ z=17$ 通过上述判据，但 $10$ 配 $110$ 在串长 35 时已经反向。Lean 已验证[这个反例](problems/binary-pattern-log-concavity/Lean/Patterns/EventualReversal.lean)、[所有固定列的判据](problems/binary-pattern-log-concavity/Lean/Patterns/EventualSwitch.lean)和[前三个分界点](problems/binary-pattern-log-concavity/Lean/Patterns/EventualExamples.lean)。所有列共用一个起始串长的充分性由解析证明给出。对于任意有界闭权重区间，充分长的每一行**最多比较五个候选**就能找出全部最小点。

<a name="examples"></a>

## 如何使用两项公式

在公式成立的范围内，奇数截断直接取第二项。偶数截断取第一项当且仅当 $(j+1)^3z^j\le C_j^2$。例如 $P=2,\ K=2,\ z=1$ 时最佳常数为 $3/4$，逼近时额外模式长度也必须趋于无穷。

**什么时候全部有限位置都严格对数凹？** 对 $0\le z\le9/2$，只需检验 $(j+1)z^j\le C_j^2$。对一般非负目标 $\eta$，所有 $G>\eta$ 当且仅当

$$
 \eta\le\frac{K+1}{K+2},\qquad (j+1)z^j\le\left(1-\frac{j+2}{j+1}\eta\right) C_j^2.
$$

判据允许等号。例如额外长度从 3 起、$K=2$ 或 $3$ 时，$G>1/8$ 的精确临界权重为 $3/2$。在 two-run 目录运行 `python3 sharp_bound.py 1 2 --threshold 1/8` 可复算。

权重更大时，有限串可能低于所有列极限。对固定 $P$ 和充分大的 $K$，[统一定理](problems/binary-pattern-log-concavity/two-run/envelope.md)同时判定所有 $0\le\eta\le1$ 下的严格界 $G>\eta$，目标还可以随 $K$ 改变。$P=1$ 时，**连续密度**最早达到 $1,1/2,1/4$ 的额外模式长度分别是 **57、138、398**。对于普通严格对数凹性，最先失效的则是最短的下降模式配 $10$。

**为什么不能预先列出有限个候选串长？** 在[无穷次切换的例子](problems/binary-pattern-log-concavity/two-run/envelope-steps.md)中，最坏方向始终是 $10$ 配 $100$ 或 $110$、第 3 列。切换点累积到 $4z^4-10z^3-30z^2-16z-3=0$ 的唯一正根。$z=4.5$ 时最坏串长为 283，精确取 $z=4.41343602383812$ 时则为 **3,534,123,909,962,772**。[Lean 从原始串计数证明了这一列的全长比较](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdSwitches.lean)，[解析证明及整数证书](problems/binary-pattern-log-concavity/two-run/envelope-separation.md)排除了其他列、额外模式长度和方向。

在 [two-run 目录](problems/binary-pattern-log-concavity/two-run/README.md)运行 `python3 sharp_bound.py 1 3 4.41343602383812` 即可复算这个大整数，无需枚举串长。三个参数依次为最短额外模式长度减二、得分截断、精确权重。 只保留偶数串长时，`python3 sharp_bound.py 1 3 9/2 --min-word 2 --stride 2` 得到 282。即使只保留任意稀疏的无界串长集合，切换仍有无穷多次。临界点附近的二次渐近式保持不变，恰当且仅当相邻保留串长之比趋于 1。

[两个候选的证明](problems/binary-pattern-log-concavity/two-run/envelope-exact.md) · [$z\le9/2$ 的全部逼近序列](problems/binary-pattern-log-concavity/two-run/envelope-extremizers.md) · [有限串与大截断](problems/binary-pattern-log-concavity/two-run/envelope-finite.md) · [小间隙展开](problems/binary-pattern-log-concavity/two-run/envelope-series.md) · [独立复算](problems/binary-pattern-log-concavity/two-run/envelope.md#checks)

<a name="ronova"></a>

## 1. Ronova 定理给出任意截断的最优常数

[中文修订稿 PDF](problems/binary-pattern-log-concavity/paper/ronova.zh-CN.pdf) · [English PDF](problems/binary-pattern-log-concavity/paper/ronova.pdf) · [稿件源文件和生成说明](problems/binary-pattern-log-concavity/paper/README.md) · [先行工作与有限长度增量](CONTRIBUTIONS.zh-CN.md#section-fib)

长度为 $n$、末位为 $1$ 的二进制串中，连续模式 $10$ 和 $011$ 每出现一次就得一分，允许重叠。例如 $1011$ 得两分。记 $b_{n,k}$ 为得分恰为 $k$ 的串数，$d_n=\lfloor(2n-2)/3\rfloor$。给定正整数截断 $K$，令 $j$ 为不小于 $K$ 的最小奇数。

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)
>C_K=1-\frac{j}{F_{j+3}^2}.
$$

其中 $F_0=0,\ F_1=1,\ F_{m+2}=F_{m+1}+F_m$。**对每个有限串长和每个 $K\le k\le d_n$，不等式都严格成立。** 所有这些位置的下确界正是 $C_K$。沿合法参数序列 $(n_t,k_t)$ 逼近它，当且仅当 $n_t\to\infty$ 且从某项起恒有 $k_t=j$。每个正偶数下标还满足 $G_{n,k}>1$。

| 截断 $K$ | 最佳常数 $C_K$ | 逼近下确界的列 |
| --- | ---: | ---: |
| $1$ | $8/9$ | $1$ |
| $2$ 或 $3$ | $61/64$ | $3$ |
| $4$ 或 $5$ | $436/441$ | $5$ |

[任意截断的证明](problems/binary-pattern-log-concavity/main-theorem.md#all-cutoffs) · [从原始计数出发的 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [极值序列](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffExtremizers.lean) · [精确整数验证](problems/binary-pattern-log-concavity/verify.py)

<a name="推广到任意长度的两段模式"></a>

## 2. 四种带权模式组合，只需比较两列

基础模式取 $10$ 或 $01$，额外模式取 $0^a1^b$ 或 $1^a0^b$，其中 $a,b\ge1$ 且 $a+b\ge3$。每次命中都加一分。额外模式命中 $h$ 次的串权重为 $z^h$，其中 $0\le z\le1$，约定 $0^0=1$。此时 $b_{n,k}$ 表示总权重。

固定方向后，两个游程的长度只通过 $a+b$ 影响计数。写 $g_k=\lim_{n\to\infty}G_{n,k}$。对任意正截断 $K$，

$$
G_{n,k}>g_k,\qquad
\inf_{\substack{n\ge1,\ k\ge K\\b_{n,k}>0}}G_{n,k}=\min\{g_K,g_{K+1}\}.
$$

左边的严格界适用于每个有正权重的正分数。若额外模式长度至少为 4，**四种方向共同的最优界为 $G>1/3$**。例如 $10$ 配长度为 5 的 $0^a1^b$，取单位权重时，[前两个不同的截断常数](problems/binary-pattern-log-concavity/Lean/Patterns/StripOriginal.lean)为 $166/169$ 和 $20155/20164$。

[原方向的通式](problems/binary-pattern-log-concavity/two-run/任意长度的最优常数.md) · [四方向公式与证明](problems/binary-pattern-log-concavity/two-run/uniform.md) · [全长 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/StripFamily.lean) · [共同锐界](problems/binary-pattern-log-concavity/Lean/Patterns/StripFloor.lean) · [反转分类](problems/binary-pattern-log-concavity/Lean/Patterns/StripRows.lean)

<a name="convolution"></a>

## 3. 卷积保留对数凹性的充要条件

取两个非负数列，下标范围分别为 $0,\ldots,M$ 和 $0,\ldots,N$，各自的正支撑都是整数区间。把第一个数列的第 $i$ 项乘以 $(i!)^\alpha((M-i)!)^\beta$。第二个数列和普通卷积结果分别用 $N$ 和 $M+N$ 替换 $M$，指数不变。

**两组输入归一化后对数凹，能否保证卷积结果归一化后也对数凹？** 对所有容量和输入都成立的充要条件是

$$
(\alpha,\beta)\in[0,1]^2.
$$

当 $\alpha=\beta$ 时，这等价于把第 $i$ 项除以 $\binom{M}{i}^{\alpha}$。相关的卷积不等式还能保留 $[0,1]$ 内的共同下界。任意固定条数的串按第一条定理独立计分再求和，允许各串长度任意，总分截断为 1 时最佳常数仍为 $8/9$。

**归属。** [Liu（2026），引理 A.1](https://arxiv.org/pdf/2610.06338v3#page=48)已证等指数的充分性。同一 [Lorentzian 符号](problems/binary-pattern-log-concavity/two-run/convolution-prior.md)可以分别取幂。必要性反例、初等证明和 Lean 充要条件分别评价。[Wang–Yeh（2007）](https://arxiv.org/pdf/math/0504164v7#page=6)给出 $c=1$ 且偏移为非负整数时的单端逐系数情形。[局部不等式](problems/binary-pattern-log-concavity/two-run/local-convolution.md)保留两个拆分分布，其[调和平均加强式](problems/binary-pattern-log-concavity/two-run/local-comparison.md)为解析证明。[Johnson 猜想的全支撑情形](problems/binary-pattern-log-concavity/two-run/johnson.md)有两份 Lean 证明，其中一份使用条件单调性。

[局部不等式](problems/binary-pattern-log-concavity/two-run/local-convolution.md) · [双端幂次定理](problems/binary-pattern-log-concavity/two-run/power-convolution.md) · [Lean 充要条件](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerSharp.lean) · [二项式幂](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerRange.lean) · [独立串求和](problems/binary-pattern-log-concavity/Lean/Patterns/ConvFibonacci.lean)

<a name="多模式与带权计数"></a>

## 什么时候最坏情形出现在有限串长？

| 模式集合，单位权重，$K=1$ | $\inf G$ | 最坏情形 |
| --- | ---: | --- |
| $10,011$ | $8/9$ | [固定 $k=1$，令 $n\to\infty$](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) |
| $10,011,0111$ | $500025/528529$ | [仅在 $(n,k)=(29,2)$ 取到](problems/binary-pattern-log-concavity/two-run/triple-sharp.md) |
| $10,001,011$ | $-\infty$ | [第一列已经下无界](problems/binary-pattern-log-concavity/Lean/Patterns/Multiple.lean) |

第一行和第三行有完整 Lean 证明。第二行由 Lean [核实该处取值](problems/binary-pattern-log-concavity/Lean/Patterns/NestedEval.lean)，全局下界与唯一性用解析证明和精确检查。

**固定正权重。** 逐个固定额外模式长度，取充分大的截断。额外长度为 3 至 15 时，最优常数总由两列极限决定。从长度 16 起，权重足够大时，最小值出现在第 $K$ 列的某个有限串长。临界权重最低的是长度 57。[连续极限函数的长度分界](problems/binary-pattern-log-concavity/Lean/Patterns/DensitySharp.lean)已由 Lean 证明，[有限最小点和临界权重排序](problems/binary-pattern-log-concavity/two-run/density.md)使用解析估计和有理区间证书。

**给定目标间隙。** 取 $0\le\eta<1$，要求所有保留位置都满足 $G>\eta$。固定额外模式长度和方向后，当 $K$ 充分大，可行正权重组成开区间。上端点可能收敛到有限值、线性增长或按 $K^2/\log^2 K$ 增长。[临界权重定理](problems/binary-pattern-log-concavity/two-run/activity.md)使用解析证明。[三位模式](problems/binary-pattern-log-concavity/two-run/hermite.md)用到的[两条 Hermite 锐界](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteSharp.lean)已有 Lean 证明。

## 大权重、嵌套模式和独立和

[权重超过 1](problems/binary-pattern-log-concavity/two-run/positive-pairs.md) 后，最小的固定列极限可能要查到第 4 个保留列。例如 $10,011$ 每次命中 $011$ 乘 20，第 4 列极限比前三列都小。若权重恰取 2，任意正截断的下确界都是 1，所有有限正支撑位置都严格大于 1。

额外长度为 4、$K=256$、$z=5220$ 时，所有保留列的极限都大于 $0.18$。四种方向却都在串长 701 时出现 $G<-0.07$ 的位置。[精确整数复核](problems/binary-pattern-log-concavity/two-run/verify_activity.py)

单位权重下继续增加模式，$10,011,0111,01111,\ldots,01^q$ 在 $q\ge4$ 时每个有限串长的正支撑位置都满足 $G>1$，且每个正截断的下确界都为 1。[完整分类](problems/binary-pattern-log-concavity/two-run/chains-uniform.md)覆盖四个方向和任意长的逐级嵌套阈值。[Lean 已证明](problems/binary-pattern-log-concavity/two-run/nested-lean.md)联合计数、支撑、固定列极限和对更大常数的排除。全长严格不等式由解析证明、整数差分和区间证书给出。

[任意正权重的嵌套链](problems/binary-pattern-log-concavity/two-run/weighted-caps.md)中，四模式的[临界权重](problems/binary-pattern-log-concavity/two-run/cap-window.md)约为 1.3489683472。权重取临界值时，阶乘加权后有一段宽度为 $\Theta(\sqrt n)$ 的连续区间失效，失效列数减去主项后的极限服从三角分布。此处使用解析证明与精确证书。

[逐系数卷积定理](problems/binary-pattern-log-concavity/two-run/convolution.md)与[余量的 Lean 证明](problems/binary-pattern-log-concavity/two-run/convolution-lean.md)适用于独立计分。只在总分上做截断时，Fibonacci 模型有另一条[最优常数公式](problems/binary-pattern-log-concavity/two-run/sums.md)。当条数不限、截断 $K$ 趋于无穷，最优常数趋于 $0.97277777728\ldots$。所有充分大的 $K$ 只需比较两个有理数，尚无显式起点。

对 $01$ 配 $100$ 或 $110$，单串在所有正奇数列都有 $G>1$。两条等长串相加后，单位权重下第 7、9 列第一次低于 1 的长度分别为 246127、178726。[Lean 证明](problems/binary-pattern-log-concavity/two-run/sums-critical.md)还给出奇数列的临界权重 $3/4$。[固定组合](problems/binary-pattern-log-concavity/two-run/sums-fixed.md)与[此类模式条数不限](problems/binary-pattern-log-concavity/two-run/sums-even.md)分别有大截断公式。

另见适用于远离两端分数的[任意模式集合判据](problems/binary-pattern-log-concavity/two-run/bulk-laws.md)。

<a name="reproduce"></a>

## 证明与形式化

[复算说明](problems/binary-pattern-log-concavity/README.md#复算) · [Lean 总入口](problems/binary-pattern-log-concavity/Lean/Patterns.lean) · [公理审计](problems/binary-pattern-log-concavity/Lean/Audit.lean) · [持续集成](.github/workflows/verify.yml) · [原论文 PDF，v0.3.4](https://github.com/sunke251127-debug/solved-math-problems/releases/download/v0.3.4/binary-pattern-log-concavity.pdf)

Lean 4.28.0 已证第 1 至 3 节的主定理。[跨长度两项公式](#joint-lengths)对列极限已覆盖全部非负权重，对有限串已覆盖 $0\le z\le1$。大权重下的统一分类另用解析证明和有理区间证书。一般的有限归约是可计算性定理，附带的求解器实现了固定单列上的全部串长比较。原题的[独立程序](problems/binary-pattern-log-concavity/verify.py)还逐点核对了 $n\le1000$ 的 332,667 个正支撑下标。[引用信息](CITATION.cff)对应 v0.3.4 发布版。引用后续推广时，请注明所用提交。

## 与已有结果的关系

**普通严格性与定量界。** [xzwwwwww/math 在 2026 年 10 月 14 日的版本](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)已证明普通严格对数凹，给出支撑与游程和。在其证明中保留 Newton 归一化因子还可推出偶数列加强。[带权 Cassini 论证](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#binary)可由先行变号比较得到。额外估计控制每个有限奇数列与自身 Fibonacci 极限的关系，进而得到下确界和逼近序列刻画。

[先行固定列公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)给出了最佳常数的上限。第一条定理用牛顿不等式、带权 Cassini 估计和铺砖权重，证明匹配的严格下界对**每个有限长度**都成立。[铺砖附证](problems/binary-pattern-log-concavity/tiling-proof.md) · [推广结果的文献对照](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md)

[Scott Schubr 在 2026 年 12 月的预印本](https://research.luminaryoddities.org/big-descent-log-concavity-pattern-avoiding-permutations/v/1)也证明了普通严格对数凹性。其带权模型对首位为 1 的串多乘一次 $z$，两种计数之间有[精确换算公式](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#schubr)。

对 [Yu 问题 (2.9)](https://arxiv.org/pdf/1010.2043#page=8) 的回答限于[特定参考族](CONTRIBUTIONS.zh-CN.md#tilts)。[Bessel 分类](problems/binary-pattern-log-concavity/two-run/bessel.md)还要去掉截断区间并匹配两个参考。[归一化有序拆分的方向与等号条件](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#parts)与 Zhongjia Xie 于 2026 年 12 月 17 日提交、署名 OpenAI Codex 的公开稿有重合。已列明确换元，未判定发表优先权。

**命名与研究过程。** Ronova 是项目自定名称。数学推导、证明撰写、程序、形式化与文献对照均有 OpenAI Codex 参与。作者说明，最初提交 $8/9$ 和 $61/64$ 时依据的是 AI 报告的 Lean 检查结果。当前公理审计的对象是所链接的 Lean 命题，不能据此推断发表优先权或稿件经过独立人工审查。

<details>
<summary>早期文献、发布记录与作者原注</summary>

带权 Cassini 引理可由 Johnson、Kontoyiannis、Madiman 于 2008 年证明的系数变号性质与经典 Cassini 恒等式推出。本文用它控制奇数下标处的对数凹差。 [2008 年原文，式 (32) 与引理 4.3](https://arxiv.org/pdf/0805.4112v1#page=18)

Elizalde、Rivera Jr. 和 Zhuang 在 2024 年给出的生成函数已能推出 $k=1$ 的极限，从而排除 $r=1$ 时一切大于 $8/9$ 的常数。他们的双射还把本文的定量下界转移到同时避免 $123$ 和 $132$ 的排列的大下降数分布。2026 年 9 月，Xiaojian Zeng 对同一组事件研究了固定其余位置的条件计数，在两个自由位置的情形得到了锐因子 $2$。[原论文定理 3.5 与引理 3.6](https://arxiv.org/pdf/2408.15111v2#page=21) · [Zeng 的手稿](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex)

2026 年 12 月 1 日，FlareZ123/sniper 已给出正支撑、二项求和公式和支撑内部的严格对数凹性。由该项目的端点公式与一致渐近估计，还可推出所有充分大长度的 $8/9$ 界。对 $k\ge2$，结合第三列展开确定逼近方向，同样可推出充分大长度的 $61/64$ 界。本文证明这一锐界对每个长度都成立，排除了全部可能的有限例外。附证具体给出了从已有铺砖递推到全范围锐界所需的加强估计。[严格对数凹证明与铺砖递推](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [端点公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md) · [一致渐近估计式 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

[项目 v0.2.0 发布记录](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.2.0)保留了当时的 $8/9$ 界。发布日期可供查证，不证明优先权。

> 随便让AI做的，AI说 $8/9$ 和 $61/64$ 的证明通过Lean验证后就交了，如果有错误还请多多指正，定理的命名纯粹瞎命名的，不要骂我ヽ(*≧ω≦)ﾉ。

</details>
