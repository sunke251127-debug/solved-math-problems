# 多人拒绝下的调剂费用与集合对极值

[返回仓库](../../README.zh-CN.md) · [English](README.md) · [形式化入口](formal/Audit.lean) · [有限证书](checks/README.md)

一位导师增加一个名额之后，如何在学生可以拒绝、已确认调剂不能撤回的情形下作决定？正式邀请一经接受就执行。提前问意愿要付一次费用。拒绝者至多 $r$ 人，名单事先固定，各人答复一致。要求任一允许情形总改善至少为 $T$。下文的“双目标”另要求没人拒绝时达到全局最优。取最坏值之前先在每个实例中优化确定性策略。

## 最接近课程问题的证明

| 固定什么 | 能得到什么 | 证明 |
|---|---|---|
| 增容前的有效分配，至多一人拒绝 | 图的无环性、路与调剂的互相转换、必问集合、最少总人数与最小同时等待人数 | [中文补证](proofs/assignment.zh-CN.md) |
| 拒绝上限 $r$ 和可行的正整数保底 $T$ | 边问边执行，或执行前允许不限批次，最坏最优费用均为 $r(T-1)$。两人拒绝且费用分母为正时，单批相对边问边执行的最坏比值为 $T-1$，这里 $T\ge2$ | [证明](proofs/probes.pdf) · [底稿](proofs/probes.tex) |
| 至多两人拒绝，双目标，严格志愿 | 单批精确最坏值为 $\max\{2(T-1),\lfloor(5T-9)/2\rfloor\}$。一般有向无环图改为减七 | [证明](proofs/onebatch.pdf) · [底稿](proofs/onebatch.tex) |
| 拒绝上限 $r$ 和最优的事前逐人费用 $b$ | 对任意批数给出精确递推。只有一批时为 $\sum_{j=1}^{r}\binom bj$。同一组严格志愿可以同时取到所有批数的界 | [证明](proofs/rounds.pdf) · [底稿](proofs/rounds.tex) |
| 只保底三，令 $r$ 增长 | 一批的最坏费用为 $(1/2+o(1))r^2$，两批在 $2r$ 和 $3r$ 之间。另有一个 97 人合成实例，$r=13$ 时最优名单为 53 人与 15 人 | [证明](proofs/hamming.pdf) · [底稿](proofs/hamming.tex) · [实例](examples/先读案例.md) |
| 固定更高的保底 | $T\ge5$ 时一批至少可能要 $r^{3-o(1)}$ 人，$T\ge8$ 时至少可能要 $r^{4-o(1)}$ 人。这里只证明下界 | [证明](proofs/ports.pdf) · [底稿](proofs/ports.tex) |

## 三层调剂中，谁的拒绝能改变结果

三个学生层互不相交，须保留相邻层弧能组成的全部路线。令 $t$ 为阻断全部路线所需的最少人数。至多 $t$ 人拒绝时，可能影响判定的人数最多为 $3t$。多允许一人拒绝时，最大值恰为

$$
\max\{5t,\ 4t+\lfloor t^2/4\rfloor\}.
$$

若多允许 $1\le s=o(t)$ 人拒绝，最大值的首项为 $st^2/4$。若 $s\ge2,\ t\ge500s$，精确值为 $(s+3)t+s\lfloor t^2/4\rfloor$。这是充分条件。式（9）还给出了人数接近上界时缺边、弧权缺额与被删下标的数量估计。两种构造均能用每名学生两个严格志愿的课题分配实现。逐人计算时只需做一系列最小割。合成例子中 91 名学生有 83 人能在预算 13 内影响判定，这一数字不能直接用作最少付费征询次数。

第七节证明另一端的精确值。$t\ge3,\ s\ge t(t+1)$ 时，令 $C=s+3$，$\phi(z)=\lfloor z^2/4\rfloor$，则最大值为

$$
\max_{p+q=t}\{t+(s+2)pq+p\phi(C-q)+q\phi(C-p)\}.
$$

例如 $t=4,s=20$ 时为 533 人，超过四棵分离的树。$24\le t\le s\le t^2/24$ 时，邻居依次嵌套的构造严格超过此式，故使该式最终成立的充分门槛至少需要二次量级。$t=1,2$ 时任意余量下树形构造最优。[构造和计数复核](checks/large_excess.py)

定理 7.4 证明，在 $t\ge6$ 且 $s+3\ge13t^2/72+5t$ 时，分组公式也精确。令 $s_*(t)$ 表示从此以后该公式一直成立的最小余量。$s_*(t)/t^2$ 的下极限至少为 $0.05325275597\ldots$，上极限至多为 $13/72$。在 $t=24,s=38$ 时，[混合构造](checks/transition.py)能达到 10,848 人，较分组公式多 23 人。详细的[中文推导](proofs/layers.zh-CN.md)包括余量门槛的定义、有限参数范围及取整误差。

定理 7.6 和推论 7.7 给出上述范围内全部取等网络的分类、带标号计数和[线性时间识别法](checks/recognize.py)。在 $t=6,K=40$ 时最多 2,064 人。[生成与核验程序](checks/forest.py)给出一个有 1,956 条必需路线、600 条独立可选路线的例子。全部标签和必需路线固定，仍有 $2^{600}$ 种取等路线族。

[按端点分组的程序](checks/contacts.py)适用于每名有路线的中间学生只对应一对首尾学生的情形。英文第 8.1 节把逐人预算写成二分图匹配数。91 人算例共做 49 次匹配。把一组扩充到 10001 人后仍只需 49 次。匹配调用次数与各组人数无关，读入和输出仍需相应时间。[和逐条最大流的比较](checks/contacts_check.py)

[第 9 节](proofs/layers.pdf)固定首尾人数 $a,b$，预算为 $K$，只统计中间层。若 $K\le8$、$K\ge 2(a+b)-12$ 或 $\min(a,b)\le6$ 中任一条件成立，最大人数是 $\sum_{i=0}^{a-1}\sum_{j=0}^{b-1}(K-2i-2j)_+$。允许一名中间学生接续多条路线。首尾各 5 人，最小割也是 5，拒绝预算 8 人时，[51 人例](examples/三层调剂.md)中恰有 40 名中间学生、共 50 人是关键学生。另有首层 6 人、尾层 8 人、预算 14 时合计 180 人取等的例子。推论 9.5 给出适用于两端人数都大的分块判据。此处有额外的端层或结构条件。[中文证明与排序反例](proofs/layers.zh-CN.md) · [预算证书](checks/fixed_ends.py) · [六行、列数任意](checks/six_rows.py) · [生成器](checks/staircase.py)

[Lean 证明](formal/CellUnconditional.lean)覆盖任意参数的取等构造和 $K\ge 2(a+b)-4$ 时的上界，另有适用于所有预算的[度数判据](formal/CellMaximum.lean)。

第六节还给出有向多重图的推论。允许至多 $f\ge1$ 次点或弧失效，要求保留每一对存活顶点间的可达性。若 $n\ge500(f+1)$，每个按包含关系极小的保留子图至多有 $(f+1)\lfloor n^2/4\rfloor$ 条弧，平行弧例子达到此界。未声称简单图也能达到。文中区分了[蔡茂诚 1987 年的局部连通度结果](https://sysmath.cjoe.ac.cn/jweb_xtkxysx/CN/Y1987/V7/I2)与上述带重数条件。[zbMATH 书评](https://zbmath.org/4019097)中对所有不同的有序点对取最大局部连通度，本文的无替代路径条件只检查已有弧。菱形图的四条弧都不能替代，首尾之间却有两条内部点不交的路。

若给定保留子图已能满足混合失效要求，则按包含关系极小当且仅当对每组重数为 $m$ 的弧，能用至多 $f+1-m$ 个内部点阻断同方向、避开整组的全部替代路径。这个[充要条件](formal/ArcCost.lean)、[平行复制下界](formal/ArcParallel.lean)和[无替代路径的弧数极值](formal/ArcLimit.lean)已经形式化。正失效预算的大规模弧数上界仍是书面证明。

[中文证明](proofs/layers.zh-CN.md) · [Lean 主定理](formal/RoutePeak.lean) · [逐人判定](formal/RouteSupport.lean) · [英文证明](proofs/layers.pdf) · [底稿](proofs/layers.tex) · [91 人验算](examples/三层调剂.md) · [计算程序](checks/layers.py) · [独立复核](checks/layers_check.py) · [带权匹配](checks/ranked_flow.py) · [对照程序](checks/ranked_check.py) · [失效检验](checks/reach_faults.py) · [线性门槛复核](checks/linear_charge.py)

### 每次只知道一份模拟名单是否阻断全部路线

[英文第 7.10 节](proofs/layers.pdf)和[中文推导](proofs/layers.zh-CN.md)的定理 7.8 至 7.11 给出小割逐项计数、可选路线的可见门槛和两组标记归属的识别费用。每次模拟后重置，答案只给一位。这里算整份名单的测试次数，不能作为实际要联系的学生人数。

2,064 人例中有 124 个大小至多 40 的极小割。给定全部必需路线，最多模拟 57 人拒绝不能区分任何可选路线，上限 58 时固定 600 份名单足够且最优。若再隐藏两组各 19 人的归属，同一上限下两轮恰需 637 次，预先固定所有名单则恰需 706,905,276,617 次。固定名单上限提高到 76 和 77 时分别需要 1,017 和 637 次。[复算并生成名单](checks/observations.py)

一般情况下，两种费用之差为 $g(\mathrm C(2m,c,m)-1)$，其中 $g$ 为涉及相关邻居的可选路线数，$c$ 是可用于两组的容量，$\mathrm C$ 是覆盖数。存在两轮最优次数为 $4m-3$ 且固定名单最优次数为 $2m-1+2(m-1)\binom{2m}m$ 的无穷族。

### 只有两个点就能覆盖所有边的树

[独立短稿及图示](proofs/tree.pdf) · [中文四页 PDF](proofs/tree-cn.pdf) · [中文证明](proofs/tree.zh-CN.md) · [Lean 主定理](formal/TreeTrade.lean) · [穷举与排程](checks/tree_tests.py)

已知树的形状及标签分组，每次模拟至多 $2m+2+w$ 个点拒绝，回答剩余边是否为空。每次测试都重置。构造一族 $3m+4$ 个点的同构树，若第一轮至多测 $j$ 次，反馈后再排一轮，保证还原全部带标号边的最少最坏总数恰为

$$m+2^{\max\{m-w-j,0\}}\qquad (w\ge0,\quad 0\le j\le m).$$

上限低于 $2m+2$ 无法识别。取 $w=0$，开头固定整张表要 $m+2^m$ 次，两轮只需 $m+1$ 次，达到给定两轮费用时一般二元识别问题的最大差距。34 人的例子中，上限 22，固定名单要 1,034 次，先测 5 次则总共 42 次，先测 10 次则总共 11 次。树的形状和标签分组是明确的先验条件。

### 随机选名单是否省钱

[中文六页 PDF](proofs/mean-cn.pdf) · [逐步证明](proofs/mean.zh-CN.md) · [英文证明](proofs/mean.pdf) · [均匀平均的 Lean 定理](formal/MeanExact.lean) · [零误差混合策略](formal/MeanCoins.lean) · [独立搜索](checks/tree_mean.py)

上式也给出所有状态等可能时的最小平均值，以及允许随机化时的最小最坏期望。每次都须遵守两项上限，每个输入都要以概率 1 正确。当 $w+j<m$ 时，均匀平均最优策略必须用满首轮额度，且每份只读一个不同的地址位。

再加一条条件。取 $w=0$，$1\le j\le m$，要求首轮至少一份测试能因连接位改变而改变。记 $n=m-j+1$，$M=2^n$。最优均匀平均与零误差随机最坏期望同为

$$
 m+1+M-\frac{3M+n-1}{2^{m+1}}.
$$

确定性最坏费用为 $m+1+M$，仅当 $j=1$ 时减一。34 点、单份上限 22、首轮至多 5 份的例子中，无附加条件用 42 次。强制首轮试探后，最优的确定性最坏费用变成 75 次，随机最坏期望为 $75-197/2048$ 次。此项附加条件下的结论见书面证明第 5、6 节。

## 与多人失效相连的组合问题

**极小阻断名单。** 每个可行方案由一组必须配合的人组成。令 $t$ 为阻断所有方案至少要拒绝的人数，$K$ 为研究的拒绝预算。一个人属于某个大小不超过 $K$ 的包含极小阻断集，当且仅当在允许的名单内，改变他的答复有时会改变“全部方案被阻断”的真假。只要收集所有这样的人，就能做这个布尔判断。即使能判断可行性，也未必知道应该先向谁发出不可撤回的邀请。

### 一般三元超图，全部正余量

[中文证明](proofs/split.zh-CN.md) · [中文 PDF](proofs/split-cn.pdf) · [中文源文件](proofs/split-cn.tex) · [完整英文证明](proofs/split.pdf) · [源文件](proofs/split.tex) · [计算证书](checks/README.md) · [形式化范围](formal/README.md)

对任意秩至多三、最小横截数为 $t\ge3$ 的有限超图，固定整数 $s\ge1$。记大小不超过 $t+s$ 的所有包含极小横截集的并集为 $U_{t+s}$。它的最大值是

$$
 M_3(t+s,t)=t+b+(s+2-b)\left(tb+\binom{t}{2}\right),\qquad
 b=\max\left(1,\left\lfloor\frac{2s+7-t}{4}\right\rfloor\right).
$$

取两个不交集合 $T,S$，大小分别为 $t,b$。每个与 $T$ 相交的核心二元组配 $s+2-b$ 个专属点，每个专属点与二元组组成一条边。此外可任选若干与 $T$ 相交的核心三元组。忽略孤立点，这给出了全部取等超图。英文稿推论 2.2 列出所有符合预算的极小横截集，推论 2.3 确定有标号的取等超图个数。$t=3$ 时有不依赖枚举的证明，答案为 $5s+10+\lceil3s^2/4\rceil$。

**总定理采用计算机辅助证明。** 新稿补齐 $t/2<s<9t/4+1$，并处理 $t=2s$ 的取等结构。第 4 至 7 节使用随机排序和有限有理数比较，第 8 节用缺边计数另作一次归纳，配有两种对无界参数的整数多项式检验。第 10 节通过共同度有上限的覆盖子族、叶边删除估计和均匀随机排列，自足地证明 $t>2s$ 的结论。

[Lean 主定理](formal/SplitAll.lean)证明了全部 $t\ge3,\ s\ge1$ 下的精确公式、最优整数的唯一性、原超图的可达性和取等充要条件。此前的未决区间由 [SplitMiddle](formal/SplitMiddle.lean) 处理，内核检验[十二棵树](formal/SplitReplays.lean)的覆盖性和数值比较。高横截数部分见 [SplitHighLift](formal/SplitHighLift.lean) 和[有限区域核验](formal/SplitHighFinite.lean)。两段均不依赖外部程序的结论。$t=3$ 的 705,934 个图配置和非均匀权重的实验另列复核。

### 前稿与相关结论

**正余量下的精确式。** 写 $s=K-t$，每个方案至多需要 $k+1$ 人，$k\ge2$ 固定。对一切充分大的 $t$ 和整个整数区间 $1\le s\le t/k$，极值为

$$
 M_{k+1}(t+s,t)=t+k-1+(s+1)\binom{t+k-1}{k}.
$$

当 $t>ks$ 时还确定了全部取等结构。三人情形在 $s\ge1,\ t\ge2s$ 时只有 $(t,s)=(2,1)$ 一个例外，此时最大值为十。第七节的有限部分有[有理数](checks/capped_profit.py)和[向外取整的整数](checks/capped_integer.py)两份证书。严格区间使用有容量的覆盖子族和不同长度见证的稳定性估计。边界另用不固定 $t$ 时的刚性。证明借鉴了 Bai 关于临界超图的交换与计数，文中逐节标注出处。这部分为书面证明。[完整论证](proofs/above.pdf) · [源文件](proofs/above.tex) · [有限复核](checks/capped_check.py)

**三人方案的另一端。** 对 $t=1,2$，全部 $s\ge0$ 的精确值为 $t(1+\lfloor(s+3)^2/4\rfloor)$。对 $t\ge3,\ s\ge9t/4+1$，精确值为 $t+b+(s+2-b)(tb+\binom t2)$ 在 $1\le b\le s+1$ 的整数最大值。第八节给出证明和取等结构，另有[指定覆盖的图复核](checks/cover_graph.py)。第九节证明每个固定秩在 $t<K$ 全范围的相对误差为 $O(1/K)$。中间区间的精确值见上面的新稿。

当每个方案至多依赖三人时，这些人员的最大可能并集大小 $M_3(K,t)$ 满足下式。相对误差对 $1\le t\le K$ 一致，最大值在整数上取。

$$
 M_3(K,t)=(1+O(K^{-1/3}))
  \max_{1\le m\le K-t+1}tm\left(K+2-\frac{t+1}2-m\right).
$$

若 $K-t=o(t)$，首项为 $(K-t+1)t^2/2$。当 $t/K$ 趋向区间 $(0,1)$ 中的数时，首项系数在 $2/3$ 处换公式。单一构造不能给出每组有限参数的等号。$K=3,t=2$ 就能得到十人，单一核心最多九人。参看[完整证明](proofs/hitsets.pdf)及[源文件](proofs/hitsets.tex)。第二节对图情形给出另外一份证明。第六节推广到嵌套的子空间，并给出多个嵌套参与人数下限下的统一渐近公式。该节不固定最小阻断人数。第 7 节给出不同的证明。把每个集合编码为以其成员为根的首一多项式，检查多项式取值构成的矩阵。只看第 7.1 节就足以证明三人方案所需的不等式。[多项式复核程序](checks/interpolation_check.py)

**有限误差。** 令 $R_3$ 等于在上面取最大值的式子内部加上 $K+2-m$ 之后的最大值。第 3.1 节的上界不需要假定三元临界猜想的精确值。

$$
 0\le M_3(K,t)-R_3(K,t)\le M_3(t,t)-\binom{t+2}2+2t(K-t).
$$

仅在采用 [Bai 的三元临界超图预印本](https://doi.org/10.5281/zenodo.25513378)定理 1.2 后，右端可直接写成 $2t(K-t)$，相对误差至多 $8/K$。

**普通相交集合对。** 小侧大小为 $k\ge2$，大侧大小为 $B$。文稿给出 $B\ge128k^2$ 时的地集精确公式与唯一性，另一条显式条件在 $k=3$ 时只要求 $B\ge219$。这两个数是充分条件。对几乎达到 Bollobás 上界的系统，给出相对缺额的线性估计，不带独立加项。[地集与稳定性证明](proofs/setpairs.pdf) · [源文件](proofs/setpairs.tex) · [小侧为二的有限分类资料](checks/certificates)

**购买问题。** 购买才有贡献的模型与正式邀请免费的调剂有不同的费用。[层叠覆盖与两次失败](proofs/laminar.pdf)给出两批的界和有限结构的精确算法。[成功路径与一般单调条件](proofs/positive.pdf)讨论必须买齐完整成功证书时的费用。另见[层叠底稿](proofs/laminar.tex)、[路径底稿](proofs/positive.tex)和[允许失败仍有贡献的证明](proofs/rounds.pdf)。

## 机器证明覆盖到哪一步

核验程序逐一重编 330 个 Lean 文件，并检查 1,559 个声明的公理依赖。所列命题以源文件中的定义和量词为准。

| 入口 | 核对范围 | 需要另读书面证明的部分 |
|---|---|---|
| [Audit](formal/Audit.lean)、[Sharp](formal/Sharp.lean)、[Front](formal/Front.lean) | 抽象询问游戏中的上界、下界、合并命题及事前策略 | 真实名额如何转成图，现实可接受性 |
| [SuffixUpper](formal/SuffixUpper.lean)、[RectTree](formal/RectTree.lean) | 后缀任务、树、矩形递推和相关极值 | 对应的具体志愿实现，未列入审计的化简 |
| [PairExact](formal/PairExact.lean)、[PairStability](formal/PairStability.lean) | 第一版有限计数所用的充分大门槛及线性稳定性 | 改进到二次门槛的加权证明、更小系数、等号结构与有限分类 |
| [BatchLimit](formal/BatchLimit.lean)、[CubeGame](formal/CubeGame.lean)、[PortScale](formal/PortScale.lean) | 两批估计、立方体计数、乘积及规模推导等 | 完整图到志愿表的构造及有限案例的枚举证书 |
| [HitDual](formal/HitDual.lean)、[HitGap](formal/HitGap.lean) | 小击中集与第一侧并集的等价、临界支撑集外的排列重数界 | 有固定子空间的加权不等式、分组压缩后的统一渐近式 |
| [PlanePairs](formal/PlanePairs.lean) | 用二元插值得到每个二元组与指定点集相交、见证上限可变时的加权不等式 | 任意秩、嵌套子空间的相应结论 |
| [SplitAll](formal/SplitAll.lean)、[SplitIntrinsic](formal/SplitIntrinsic.lean) | 秩至多三，$t\ge3,\ s\ge1$ 的精确最大值、唯一最优整数、取等分类，以及最小横截集与核心恢复 | 英文稿推论 2.3 的有标号计数公式 |
| [TripleError](formal/TripleError.lean)、[TripleSharp](formal/TripleSharp.lean) | 三人以内方案的构造值及与临界子族比较的有限误差界 | 外部临界问题的精确解 |
| [PackSpan](formal/PackSpan.lean) | 正余量下一致超图中覆盖全部顶点且每个少一元子集至多出现 $s+1$ 次的子族 | 更高秩的精确区间与全部取等构造 |
| [RoutePeak](formal/RoutePeak.lean)、[RouteSharp](formal/RouteSharp.lean) | 三层网络在 $s=0,1$ 时的精确最大值和全参数下的两种下界。从 [Hall 定理](formal/RouteHall.lean) 推出路线打包 | $s\ge2$ 的一般上界及带权志愿实现 |
| [RouteSupport](formal/RouteSupport.lean) | 极小割之并、最小决定集合、逐人保护路线判据 | 最大流代码和费用流实现 |
| [TransitionPayers](formal/TransitionPayers.lean)、[TransitionParity](formal/TransitionParity.lean)、[TransitionMix](formal/TransitionMix.lean) 等 | 定理 7.2 中分摊新邻居、局部界、平方和、奇偶损失和给定人数公式后的取整 | 网络到带重数图的转化、具体见证、上下界各步的整体组合 |
| [ForestEnergy](formal/ForestEnergy.lean)、[ForestOrdered](formal/ForestOrdered.lean)、[ForestLift](formal/ForestLift.lean) 等 | 排序求和、生成树、局部界、最后的系数比较、原图见证的恢复和外部路线的分类步骤 | 完整的图论归约、取等网络的充要性、带标号计数、算法实现 |
| [ObserveScan](formal/ObserveScan.lean)、[ObserveGuess](formal/ObserveGuess.lean)、[ObserveJoint](formal/ObserveJoint.lean)、[ObserveFixed](formal/ObserveFixed.lean) 等 | 两色自适应决策树的两个精确端点、稀疏分支下界、联合询问下界、隔离和覆盖引理 | 从网络到测试模型、全部小割与阻断数、贪心上界、一般覆盖数公式 |
| [TreeTight](formal/TreeTight.lean)、[TreeTrade](formal/TreeTrade.lean)、[TreeReach](formal/TreeReach.lean) 等 | 直接用邻接表定义阻断测试，证明人数门槛、任意反馈的精确费用、固定名单、两轮及第一轮限额下的精确费用 | 图形解释、最优固定名单的完整分类、程序正确性 |
| [MeanExact](formal/MeanExact.lean)、[MeanCoins](formal/MeanCoins.lean) 等 | 均匀平均精确式、首轮额度不足时用满且无敏感测试、实数权重有限混合的下界 | 全部最优策略分类、零测例外、强制提前试探的精确式 |

## 优先权与引用

- [Tuza 1985](https://doi.org/10.1016/0095-8956(85)90043-7) 已给出经典构造和单侧并集的对称性。[Bai 的公开项目](https://github.com/Gtorens/tuza-set-pair-lean/tree/a18b8cc2a4fca632410e3b5d38baa046d12ca637)已包含小侧为二的全部数值和固定小侧时充分大的精确结论。本文沿用其一步换元。不能把这些已有结论写成新发现。线性误差可对照 [Bai 的问题 10.4](https://doi.org/10.5281/zenodo.25522003)。
- [Damaschke 与 Molokov](https://doi.org/10.1016/j.jda.2009.01.003) 已给出无约束情形的下界构造，并询问接近最小阻断人数时的预算差。加权不等式要同 [Scott 与 Wilmer](https://doi.org/10.1112/jlms.12484)、[Yue 等](https://arxiv.org/abs/2408.05630)及 [Wu 等](https://arxiv.org/abs/2603.02698) 比较。
- [Razgon 定理 1](https://arxiv.org/pdf/1104.5361)讨论重要分离集的并，[Anand 等](https://doi.org/10.4230/LIPIcs.ICALP.2025.12)研究有向图重要分离集的数量。本文保留全部符合预算的极小割。只有一条三人路线时就有三个单人割，其中仅一个最有利于扩大可达侧。
- [Haxell、Narins 与 Szabó](https://arxiv.org/abs/1401.0171)刻画的是三部超图满足 $\tau=2\nu$ 的结构。本文的完整三层路线满足 $\tau=\nu$，切入点是规定预算内极小割的并集最大。[孙艳蕊、张祥德](https://xuebao.neu.edu.cn/natural/CN/abstract/abstract4122.shtml)利用极小割和容斥计算有向无圈网络可靠度。
- [Du 与 Hwang](https://doi.org/10.1137/0603053) 已证明普通群测试在高密度下逐个检测的最优性。[Abasi 等](https://doi.org/10.1016/j.tcs.2017.11.019)研究非自适应隐超图学习。本文另限制每次最多模拟的拒绝人数，并给出指定取等族上的精确测试次数。覆盖数和贪心覆盖都是已有工具。
- [Damaschke](https://doi.org/10.1016/j.tcs.2019.02.004)研究允许测试组成的超图上的多轮搜索。[Li 等人](https://arxiv.org/abs/2607.22799)使用地址技巧研究语义正则表达式的两轮计算。树稿考察有拒绝人数上限时识别同构树的完整标号连接，展开两轮决策树和按地址选择测试均为已有方法。
- [Yoo 的覆盖预印本](https://doi.org/10.5281/zenodo.24983454) 已有失败历史计数、适应性差距和层叠构造。引用数值时须说明具体费用、是否只考虑保底及允许几批。

这里的文稿使用人工智能辅助整理和核验，均待同行评阅。公开源文件提供可检查的版本记录，不代表期刊审稿结论。公开志愿数据的回放只作为反事实分析，仓库中的学生案例为人工构造。
