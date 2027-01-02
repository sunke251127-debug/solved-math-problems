<a name="数学问题与证明"></a>

# 已解决的数学问题

[English](README.md) · **简体中文** · [六角系统](problems/hexagonal-forcing/RESULTS.md) · [二进制模式与卷积](#二进制模式计数与卷积的最优对数凹界) · [多人拒绝与调剂](problems/refusal-screening/RESULTS.md)

## 正式邀请不能撤回时，最少要提前问多少人？

若拒绝名单固定、至多 $r$ 人拒绝，且正整数保底 $T$ 可行，把预问穿插在正式邀请之间，最坏最优费用恰为 $r(T-1)$。[Lean 极值定理](problems/refusal-screening/formal/Audit.lean)使用抽象的有序证书。[课题调剂的建图证明](problems/refusal-screening/proofs/assignment.zh-CN.md)说明两者的联系。至多两人拒绝、$T\ge2$ 时，单批费用相对穿插费用的最坏比值恰为 $T-1$，只比较分母为正的实例。

[全部证明索引](problems/refusal-screening/RESULTS.md) · [任意批数的精确界](problems/refusal-screening/proofs/rounds.pdf) · [地集与线性稳定性](problems/refusal-screening/proofs/setpairs.pdf) · [极小阻断名单](problems/refusal-screening/proofs/hitsets.pdf) · [有限证书](problems/refusal-screening/checks/README.md)

[一般三元超图的精确式](problems/refusal-screening/proofs/split-cn.pdf) · [英文证明](problems/refusal-screening/proofs/split.pdf)　若最小横截数 $t\ge3$、余量 $s\ge1$，取 $b=\max(1,\lfloor(2s+7-t)/4\rfloor)$，则所有大小至多 $t+s$ 的极小横截集并集的最大值为 $t+b+(s+2-b)(tb+\binom t2)$。文稿确定了全部取等结构，对 $2s\ge t$ 给出两种证明。全参数结论使用计算机辅助证明，[多项式证书](problems/refusal-screening/checks/split_symbolic.py)覆盖无上界的整数区间。[Lean](problems/refusal-screening/formal/SplitMiddle.lean) 已在 $t=3$ 或 $2s\ge t$ 时完整证明上界、构造和取等分类，覆盖此前的整个缺口。数值步骤由内核复核。$t\ge4,\ t>2s$ 的证明另用计算证书。

本组文稿待同行评阅。[嵌套子空间下的加权集合对不等式](problems/refusal-screening/proofs/hitsets.pdf)允许任意域和有限多层嵌套，要求两侧维数满足第六节的排序条件。一般子空间不等式和改进后的地集门槛是书面证明。[二元集合的插值证明](problems/refusal-screening/formal/PlanePairs.lean)、[三人方案的有限误差界](problems/refusal-screening/formal/TripleError.lean)、[下界构造](problems/refusal-screening/formal/TripleSharp.lean)与[正余量覆盖引理](problems/refusal-screening/formal/PackSpan.lean)已有 Lean 证明。

[正余量下的精确阻断人数界](problems/refusal-screening/proofs/above.pdf)固定每套方案至多需要的合作人数 $k+1$，其中 $k\ge2$。若最少阻断人数 $t$ 充分大，$1\le s\le t/k$，则预算 $t+s$ 下可能影响判定的人数至多为 $t+k-1+(s+1)\binom{t+k-1}{k}$，且可以达到。三人方案在 $t\ge2s,\ s\ge1$ 时仅有 $(t,s)=(2,1)$ 一个例外，其最大值为十。若限定为[三层网络中的完整路径](problems/refusal-screening/proofs/layers.pdf)，则多允许一人拒绝时的精确上界为 $\max\{5t,4t+\lfloor t^2/4\rfloor\}$。若 $s\ge2,\ t\ge500s$，精确值为 $(s+3)t+s\lfloor t^2/4\rfloor$。第七节给出 $s\ge t(t+1)$ 时的分组公式，并在 $t\ge6$、$s+3\ge13t^2/72+5t$ 时给出精确值、取等分类、带标号计数及[线性识别算法](problems/refusal-screening/checks/recognize.py)。使其最终成立的门槛为二次量级，下界系数为 $0.053252\ldots$。定理 7.11 给出固定名单和两轮测试的[精确差距](problems/refusal-screening/checks/observations.py)。另有[树上两轮测试的精确费用](problems/refusal-screening/proofs/tree.zh-CN.md)和[分批公式的 Lean 证明](problems/refusal-screening/formal/TreeTrade.lean)。同一精确式适用于[均匀平均](problems/refusal-screening/proofs/mean.zh-CN.md)和[零误差随机化](problems/refusal-screening/formal/MeanCoins.lean)。[三层中文证明](problems/refusal-screening/proofs/layers.zh-CN.md) · [零余量和一人余量的 Lean 证明](problems/refusal-screening/formal/RoutePeak.lean) · [匹配复算](problems/refusal-screening/examples/三层调剂.md) · [按端点分组计算](problems/refusal-screening/checks/contacts.py) · [点弧混合失效的形式化判据](problems/refusal-screening/formal/ArcCost.lean)

[固定首尾人数](problems/refusal-screening/proofs/layers.pdf)为 $a,b$ 后，若 $K\le8$、$K\ge 2(a+b)-12$ 或 $\min(a,b)\le6$，预算 $K$ 下**中间层**关键学生的最大人数为 $\sum_{i=0}^{a-1}\sum_{j=0}^{b-1}(K-2i-2j)_+$。第九节使用书面证明和[有限证书](problems/refusal-screening/checks/fixed_ends.py)，其中[六行证明](problems/refusal-screening/checks/six_rows.py)允许任意列数。[Lean 证明](problems/refusal-screening/formal/CellUnconditional.lean)覆盖任意参数的取等构造和 $K\ge 2(a+b)-4$ 时的上界，另有适用于所有预算的[度数判据](problems/refusal-screening/formal/CellMaximum.lean)。

每套方案至多三人，最少需要 $t$ 人才能阻断全部方案时，预算 $K\ge t$ 下的极值与给定构造之差，至多为预算刚好等于 $t$ 时的差再加 $2t(K-t)$。见极小阻断名单稿第 3.1 节。第 7 节将集合写成多项式的根，另证应用所需的加权不等式。

## 六角系统中最大独立集强迫数的精确极值

在有完美匹配的无孔六角系统中，若唯一确定某个最大独立集最少需要指定 $k$ 个顶点，系统最少需要多少个六边形？

$$
H(1)=1,\qquad H(2)=13,\qquad H(k)=\left\lceil\frac{35k-17}{4}\right\rceil\quad(k\ge3).
$$

每个更大的整数规模都可实现。**首次小于 $9k-5$ 是 $k=7$ 时的 57 面图**。Lean 验证了精确阈值、极限 $35/4$ 以及附加源汇差条件的极值。[Lean 完整分类](problems/hexagonal-forcing/formal/SmallResult.lean)给出 $k=1,2,3,4$ 时分别有 **1、1、4、8 种最优形状**。[首对同谱形状](problems/hexagonal-forcing/notes/17-最优形状与强迫谱的形式化.md)出现在 $k=4$。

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

十阶有[32 种带权区域树](problems/hexagonal-forcing/notes/59-十阶最优图的三十二种带权区域树.md)。只看区域格数和共用端数得到 29 种记录，[增加一个邻接判据](problems/hexagonal-forcing/formal/twelve/ProfileTen.lean)恰好区分三对冲突。Lean 证明[树型与对称类型共有 39 种组合](problems/hexagonal-forcing/notes/60-十阶的三十九种树型与对称类型组合.md)，[图册](problems/hexagonal-forcing/data/books10.svg)逐种列出 84 格实例。

十阶的[全部 32 种树型](problems/hexagonal-forcing/notes/102-十阶最优形状的完整计数.md)共 **2,210,800** 个全等类。仅按平移和旋转合并时有 **4,421,076** 类。[计数定理](problems/hexagonal-forcing/formal/twelve/GableEnd.lean)给出 2,209,288 个不对称类，其余 1,512 个中半转 988 类、保色反射 47 类、换色反射 477 类。[一至十二阶合计](problems/hexagonal-forcing/formal/twelve/AtlasWorld.lean)为 **3,127,437** 类。

十阶三方端有[五类分组](problems/hexagonal-forcing/notes/103-十阶三方端的五类读数与全部最短容错方案.md)。原始读数的[全部极小方案](problems/hexagonal-forcing/notes/104-原始读数的全部极小分组方案.md)和[允许重复时的八个容错公式](problems/hexagonal-forcing/notes/105-重复读数的奇偶下界与精确容错代价.md)已列出。按全等类等概率抽取，识别分组最省的首问是 37，恢复完整树型则是 64。见[每个深度预算下的最优策略](problems/hexagonal-forcing/notes/106-按最优形状均匀抽取时的最短识别树.md)。

从完整单侧格数表恢复分组，[有歧义的阶数](problems/hexagonal-forcing/notes/93-五臂构造与分组歧义的全部阶数.md)恰为 38 及 $46+4n$（$n\ge0$）。分组数与差额表数的[最小拟周期](problems/hexagonal-forcing/notes/100-全部三方端分组与差额表的最小拟周期.md)分别为 16、240。Lean 覆盖实图必要条件和算术模型，任意长度的坐标实现另用数学证明和有限计算。

把同一三方端的三个单侧格数归为一组。给定完整分布，首次不能唯一恢复这些分组的阶数是 [38](problems/hexagonal-forcing/notes/90-三方端读数分组的首次歧义.md)。两张 [329 格的实图](problems/hexagonal-forcing/data/split38.json)有相同的 94 次读数，但分组不同，最大独立集总数也不同。见[最小性与两图证明](problems/hexagonal-forcing/formal/twelve/SplitCollision.lean)和[互补差额的精确参数谱](problems/hexagonal-forcing/notes/87-互补差额的精确参数谱.md)。

把三方共用端参数与格点对称类型合并，全部阶数共有 [23 种联合标签](problems/hexagonal-forcing/notes/62-联合分类的二十三种标签和精确周期.md)。有三方共用端的对称图恰有[五族参数](problems/hexagonal-forcing/notes/61-三方共用端与对称性的五族例外.md)。单阶至多 17 类，最少选四阶就能覆盖全部类别。[每类各取一张最小图](problems/hexagonal-forcing/data/joint_gallery.svg)共需 [1,712 格](problems/hexagonal-forcing/notes/63-完整图册的最少阶数和最小总面积.md)。

二阶起，只看一圈邻格就能认出[七种端形](problems/hexagonal-forcing/notes/64-七种端形与一圈邻格识别.md)，并有[三类端数量的联合公式](problems/hexagonal-forcing/notes/65-正缺陷区域的端数与三类端的联合分布.md)。[九阶含三方端的 5,561 类](problems/hexagonal-forcing/notes/66-九阶三方端细分与坐标档复核.md)按端形分成 1,022、1,694、2,845 类。十阶预选[六个单侧格数](problems/hexagonal-forcing/notes/67-十阶带权树的单侧格数与最少测量.md)就能从计数恢复带权树，且六个最少。

三阶起可[从格子恢复带权树](problems/hexagonal-forcing/notes/68-从格子恢复单侧格数和有符号区域树.md)，也可[仅从单侧格数分布反演六个参数](problems/hexagonal-forcing/notes/69-单侧格数的六个参数与最小权重.md)。十阶[自适应识别](problems/hexagonal-forcing/notes/70-十阶区域树的最优自适应识别.md)最坏只需五问，首问 $T_{64}$ 能同时使最坏次数和均匀平均次数最优。[固定测量有 574 种极小方案](problems/hexagonal-forcing/notes/73-十阶固定测量的全部极小方案与容错界.md)，允许缺失一项至少测十项，要纠正一项未知错误至少测十七项。每个 $k=14+4n$、$n\ge0$ 都有[两对不同树型](problems/hexagonal-forcing/notes/71-相同单侧格数分布的无穷多对最优图.md)，每对内部的单侧分布完全相同。

三阶起，[只保留区域格数和普通邻接](problems/hexagonal-forcing/notes/74-从带格数的普通区域图恢复全部边权.md)便能恢复全部关联权重。单侧格数分布对同阶所有最优图都能恢复带权树的[全部阶数](problems/hexagonal-forcing/notes/76-单侧格数能唯一恢复区域树的全部阶数.md)为 $3,\ldots,13,15,16,19,20,23$，合计[134 种实际带权树](problems/hexagonal-forcing/notes/75-可重构各阶的带权区域树完整分类.md)。用[八项固定读数](problems/hexagonal-forcing/notes/77-一百三十四种区域树的最少固定测量.md)就能同时识别阶数和树型，最短方案有 11 种。[任意阶数子集](problems/hexagonal-forcing/notes/78-任意阶数组合的固定测量和最小障碍.md)恰在同时含十阶和十三阶时需要八项。

固定阶数后，联合最优图的[最低项系数即可恢复整张频数表](problems/hexagonal-forcing/formal/twelve/BottomLaw.lean)。[解码方法与极值取等条件](problems/hexagonal-forcing/notes/35-最低项重构与两个极值.md)覆盖任意正整数阶。

[最低项最小间隔与取等对](problems/hexagonal-forcing/notes/36-最低项最小间隔与取等对.md)给出[带误差重构的准确阈值](problems/hexagonal-forcing/formal/twelve/StepLaw.lean)。例如十七阶的最小正差为 128，误差 63 内保证唯一，误差 64 时已有歧义。

[结论与反例](problems/hexagonal-forcing/RESULTS.md) · [论文 PDF](problems/hexagonal-forcing/output/pdf/六角系统中最大独立集强迫数的精确极值.pdf) · [Lean 主定理](problems/hexagonal-forcing/formal/Direct.lean) · [GitHub 验证](https://github.com/sunke251127-debug/solved-math-problems/actions/workflows/hexagonal-forcing.yml)

---

# 二进制模式计数与卷积的最优对数凹界

[English](README.md) · **简体中文** · [研究结果与证明索引](problems/binary-pattern-log-concavity/RESULTS.md) · [多模式导读](problems/binary-pattern-log-concavity/two-run/overview.zh-CN.md) · [Lean 定理与测试](problems/binary-pattern-log-concavity/Lean/README.md) · [贡献与文献](CONTRIBUTIONS.zh-CN.md)

**从一个例子开始。** 串 `1011` 的前两位是 `10`，末三位是 `011`。两次命中共用一个位置，得分为 2。[用路径图和子集复算](problems/binary-pattern-log-concavity/matchings.zh-CN.md) · [原题的斐波那契界](#ronova) · [计算示例](#examples) · [复现实验](#reproduce)

对末位为 1 的二进制串，把 $10$ 或 $01$ 与长度至少为 3 的 $0^a1^b$ 或 $1^a0^b$ 配对，$a,b\ge1$。每次命中计一分，允许重叠。较长的模式每出现一次，串的权重就乘以 $z\ge0$。记 $b_{n,k}$ 为串长 $n$、得分 $k$ 的总权重。保留 $k\ge K$ 后，下面这个量的**最优统一下界**是多少？

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)
\qquad (k\ge K\ge1,\ b_{n,k}>0).
$$

<a name="highlights"></a>

## 主要成果

| 研究范围 | 核心结论 | 证明 |
|---|---|---|
| [所有额外长度与方向](#joint-lengths) | 两项公式对任意截断都成立，直至 **$\zeta=4.413436\ldots$**，含端点。$0\le z\le9/2$ 时求出全部最优值和取等位置 | [端点证明](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) · [决定性一列的 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean) |
| [原题 $10,011$](problems/binary-pattern-log-concavity/main-theorem.md#all-cutoffs) | 取满足 $j\ge K$ 的最小奇数，最佳常数为 **$1-j/F_{j+3}^2$**。有限串严格高于此值。前三个值为 $8/9,\ 61/64,\ 436/441$ | [Lean](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [极值序列](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffExtremizers.lean) |
| [整个非负权重轴](#global-activity) | 固定最短模式长度和截断后，所有 $z\ge0$ 共用有限个模式长度和分数。串长切换至多有一个聚点 | [全局证明](problems/binary-pattern-log-concavity/two-run/global-activity.md) · [大权重估计](problems/binary-pattern-log-concavity/two-run/global-tail.md) |
| [充分长的每一行](#eventual) | **任意截断、任意权重**，一个正根决定严格对数凹性。极限端点只切换一次 | [解析证明](problems/binary-pattern-log-concavity/two-run/envelope-eventual.md) · [Lean 分界定理](problems/binary-pattern-log-concavity/Lean/Patterns/EventualSwitch.lean) |
| [相对对数凹卷积](problems/binary-pattern-log-concavity/two-run/tilts.md) | 对两个有限正参考，若含自然零端点的正反相邻比均离散凸，两个任意区间截断可化为一个正参数。正形状、正尺度的双 Bessel 参考恰在 $a=b\ge3/2,\ t=s$ 时保持到参考卷积 | [分类](problems/binary-pattern-log-concavity/two-run/bessel.md) · [Lean 范围](CONTRIBUTIONS.zh-CN.md#tilts) · [单侧比较](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r3) |
| [卷积与独立计分](problems/binary-pattern-log-concavity/two-run/power-convolution.md) | 两端阶乘指数的可行范围恰为 **$[0,1]^2$**。独立分数求和保留 $[0,1]$ 内的共同下界 | [Lean 充要条件](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerSharp.lean) · [逐系数界](problems/binary-pattern-log-concavity/Lean/Patterns/ConvSum.lean) |

[**17 组贡献复核**](CONTRIBUTIONS.zh-CN.md#section-review)　从[临界权重处的统一充分性](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r1)、[所有权重共用的有限表](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r2)和[同时去掉两侧截断](problems/binary-pattern-log-concavity/two-run/review.zh-CN.md#r3)看哪些步骤超出已知结果。

[**精确计算器**](problems/binary-pattern-log-concavity/two-run/sharp_bound.py) · [复算示例](problems/binary-pattern-log-concavity/two-run/envelope.md#checks) · [嵌套模式](problems/binary-pattern-log-concavity/RESULTS.md#multiple) · [任意模式集合](problems/binary-pattern-log-concavity/two-run/bulk-laws.md) · [临界权重](problems/binary-pattern-log-concavity/two-run/activity.md) · [完整索引及证明状态](problems/binary-pattern-log-concavity/RESULTS.md) · [复算与审计](problems/binary-pattern-log-concavity/RESULTS.md#verify)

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
