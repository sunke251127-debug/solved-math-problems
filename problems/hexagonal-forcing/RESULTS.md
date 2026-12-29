# 六角系统中最大独立集强迫数的精确极值

[论文 PDF，40 页](output/pdf/六角系统中最大独立集强迫数的精确极值.pdf) · [正文源码](论文.md) · [Lean 证明入口](formal/Direct.lean) · [形式化范围](notes/06-形式化验证说明.md) · [文献查新](notes/03-文献查新.md) · [English overview](README.md)

令 $G$ 为有完美匹配的有限无孔六角系统。一个最大独立集 $I$ 的强迫数，是能唯一确定 $I$ 的子集的最小大小。再对所有最大独立集取最小，得到 $f(G)$。我们求 $f(G)=k$ 的六角系统最少需要多少个六边形。

## 主定理

$$
H(1)=1,\qquad H(2)=13,\qquad
H(k)=\left\lceil\frac{35k-17}{4}\right\rceil
=9k-5-\left\lfloor\frac{k-3}{4}\right\rfloor\quad(k\ge3).
$$

规模 $h$ 可以实现强迫数 $k$ 当且仅当 $k\ge1$ 且 $h\ge H(k)$。从 $k=3$ 开始，每提升四阶恰好增加 35 格，极限 $H(k)/k\to35/4$。原猜想在 $2\le k\le6$ 时成立，从 $k=7$ 开始每个参数都严格改进。

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $H(k)$ | 1 | 13 | 22 | 31 | 40 | 49 | **57** | 66 | 75 | 84 | 92 | 101 |

![57 面见证，左右各 22 面，中间 13 面。](figures/chain57.svg)

**如何排除 29 和 30 面。** 主下界为 $4h\ge35k-17$，代入 4 得 $4h\ge123$。格数为整数，所以至少需要 31 格，且直排构造已经给出 31 格的例子。5 阶和 6 阶同样得到 40 和 49 格。

**57 面为什么只需七点。** 两侧分别至少需要三点。中间单元即使已知两个接合处的状态，仍需另指定一点。反向在七个源分量各取一个黑点即可。该图有 208 个顶点、264 条边和 104 条匹配边。[Lean 逐格复核](formal/SpecLine7.lean)得到 26880 个最大独立集，其中 504 个的强迫数恰为 7。

## 哪些结果已用 Lean 验证

- [主定理](formal/Direct.lean)直接量化有限格集，使用原图上的最大独立集及其子集。完美匹配、连通、无孔都进入定义。形式化同时覆盖 [通项与首个反例](formal/Exact.lean)、[极限](formal/Asymptotic.lean)、[固定格数时的所有取值](formal/Inverse.lean)。
- 任意最优图没有内层格，源、汇分量各恰有 $k$ 个。$k\ge3$ 时，剩余区域只有[九组可能的局部参数](formal/Rare.lean)。每区至多 25 格。由[权重判据](formal/WeightedLocal.lean)和[例外数限制](formal/WeightedRare.lean)，除至多 $(k-3)\bmod4$ 个区域外都具有两类标准结构。
- 写 $s,t$ 为源、汇数。对 $0\le d\le k-2$，在强迫数至少为 $k$ 的条件下，若要求 $s+t\ge2k+d$，或要求 $|s-t|\ge d$，最少总格数和最少外层格数均为 $H(k-d)+13d$。有同一个构造同时满足 $s=f(G)=k,t=k+d$。见[定理 7](formal/Offset.lean)与[证明细节](notes/15-源汇约束与稳定性.md)。
- [完整形状分类](formal/SmallResult.lean)给出 $k=1,2,3,4$ 时的 1、1、4、8 种最优形状。[双重极值](formal/JointTables.lean)证明 $J(1),\ldots,J(4)$ 分别为 2、12、44、128，取到这两个极值的形状数为 1、1、1、3。[首次同谱](formal/Collision.lean)出现在 $k=4$，该阶恰好一对。
- [一般结构与完整分布](notes/17-最优形状与强迫谱的形式化.md)涵盖六格定理、22 项区域参数限制、外层取等时的内部格数上界、强迫谱递推和从原图到每个系数的验证。另有[直排实例](formal/LineStats.lean)证明 $5\le k\le12$ 的 $J(k)$ 上界。
- [外层取等与树宽的联合分类](notes/18-外层取等与树宽的联合分类.md)证明外层恰有 $H(k)$ 格时，内层格数可取遍 $0$ 到 $\max(0,\lfloor(k-5)/4\rfloor)+\mathbf{1}_{\{10,12\}}(k)$。有内层格时树宽恰为 4。最优规模时，$k=1$ 的树宽为 2，其余均为 3。总规模多一格且 $k\ge2$ 时，树宽 3 总能达到，树宽 4 从 $k=9$ 起才能达到。[联合定理](formal/TightWidth.lean)和[一格余量定理](formal/ExactWidth.lean)均从原图出发。
- [五阶](formal/Complete5.lean)与[七阶](formal/Complete7.lean)的最优图恰有 232 和 167 类，$J(5)=256$、$J(7)=26880$，联合最优图分别有 4 和 17 类。[不同强迫谱](formal/SharpFibre.lean)分别有 36 和 10 种，同一谱最多对应 42 和 28 类图。用前两项辨识全谱[首次在六阶失效](formal/FirstFailure.lean)，七阶重新成立。[分类证明与复核](notes/20-五阶和七阶的完整分类.md)给出了完整归约。
- [形状数的一般上下界](formal/ShapeNumber.lean)适用于任意大的参数。对于 $n\ge1$、$0\le r\le3$，有 $N(4n+3+r)\ge\lceil 9\cdot21^n\binom{n+r}{n}/2\rceil$。当 $k=26$ 时，恰有 224 格的最优图[至少有 1,029,193,452 类](formal/WordPower.lean)。[计数证明](notes/21-最优形状数的统一上下界.md)还给出 $k\ge3$ 时的二项式上界。
- [任意长度的直排谱](formal/AllLengths.lean)给出了 $J(k)$ 的统一上界，且每个 $h\ge H(k)$ 都可实现完整频数表。[同谱构造的精确全等分类](formal/Equispectral.lean)推出每个 $k\ge7$ 都有至少 $6^{\lfloor(k-3)/4\rfloor}$ 类同谱最优图。$k=46$ 时已得 1,693,052,928 类，每个图都有 399 格。[证明与核对](notes/22-最优链的完整强迫谱与同谱形状.md)
- [次级极值与取等判据](notes/23-联合最优图的整数递推与路径判据.md)给出 $n\ge1$ 时 [$J(4n+3)=a_n$ 的 Lean 证明](formal/JointRegular.lean)，其中 $a_0=64$、$a_1=26880$、$a_{n+2}=416a_{n+1}-256a_n$。联合取等当且仅当符合[两种截短格形与路径判据](formal/MinimumPath.lean)。$k=51$ 时至少 4,353,556,544 类联合最优图同谱。
- [所有 $4n+3$ 阶联合最优图同谱](formal/AllJoint.lean)已经形式化，适用 $n>0$。[逐图数据](notes/24-联合最优图的强迫谱刚性.md)覆盖三至十二阶。[两阶矩分类](notes/25-联合最优谱的两阶矩分类.md)现有[全余类的 Lean 证明](formal/twelve/MomentLaw.lean)。联合最优图的第一阶矩和第二阶阶乘矩可重构完整谱。对 $k\ge7$，任一完美匹配得到的序列按反向合并就是谱的标签。[不同谱数、均值重数及二阶矩最小间隔](notes/33-联合最优谱的重构与二阶矩最小间隔.md)都有精确公式。[十七阶两图](formal/Pair17.lean)达到间隔 262144。

- [九阶与十阶的联合最优格形](notes/34-九阶与十阶的联合最优格形.md)分别有 364、1,428 个全等类。两种谱对应的类数分别是 234、130 和 732、696。[Lean 分类](formal/twelve/JointWings.lean)同时证明存在、唯一及重数与代表选取无关。见[坐标档案对应表](data/wing_join.csv)。十和十二阶完整的面积最优目录还依赖有限计算。

- [十一阶与十二阶的联合最优格形](notes/37-十一阶与十二阶的联合最优格形.md)分别有 651 和 5,592 类。十一阶只有一张频数表。十二阶 3,694 类的额外费用在端部，1,898 类在中央。[Lean 完整分类](formal/twelve/LongResult.lean)同时证明对任意完美匹配均能从最低项系数恢复这两种位置。见[格形编号表](data/long_join.csv)。
- [十一阶的全部面积最优图](notes/38-十一阶的全部最优形状与中央接口.md)有 35,561 类，[完整分类](formal/twelve/WideResult.lean)给出 16 个中央构型及各自的重数。[同色 13,881 类、异色 21,680 类](formal/twelve/SharedResult.lean)，两组联合最优图分别有 274、377 类。见[逐图索引](data/wide_join.csv)与[独立核对](code/wide_crosscheck.py)。
- 对同一格图更换完美匹配，[区域几何和接口](formal/ContactEquiv.lean)、[各分量的投影、各接口的有符号权重](formal/RouteEquiv.lean)及[区域参数和费用](formal/StaticNumbers.lean)逐个不变。见[证明](notes/39-匹配无关的区域与接口权重.md)。
- [所有阶数的三方共用端分类](notes/40-最优形状中三方共用端的完整参数表.md)给出最优形状中三方共用端数、负权关联数和中心端数的[精确参数表](formal/twelve/TrineResult.lean)。三方共用端最多两个，首次出现于九阶，首次成对出现于十四阶。负权只在 $k\ge10$ 且 $k\equiv2\pmod4$ 时可能出现，至多一处。参数表从十五阶起以 4 为最小周期。[起始图与复算结果](data/junctions/results.json)列出十二组坐标对应的完整频数表。

- 在 $k=9$、75 格的面积最优图中，[含三方共用端的形状](notes/41-九阶最优形状中三方共用端的全部全等类.md)恰有 [5,561 个全等类](formal/twelve/NonaResult.lean)。Lean 证明四组代表的大小分别为 1,022、1,694、1,809、1,036，并证明任一合格图与其中唯一一个代表全等。见[逐图索引](data/pivot_join.csv)。独立的[对称性复算](data/pivot_symmetry.json)找到 37 个有镜轴的形状。
- 对任意 $k\ge1$，有负权关联的最优图[没有非恒等的六角格对称](formal/twelve/DuoChiral.lean)。负权所在的枢纽及其一处接触格唯一确定。[十阶负权子类](notes/42-负权最优图的不对称性与十阶完整分类.md)有 [1,950 个全等类](formal/twelve/DuoResult.lean)，禁止镜像后有 [3,900 个定向类](formal/twelve/SignedCount.lean)。两项计数均由 Lean 证明，另有[原始档案行号](data/negative_join.csv)可逐图核对。
- [九阶全部 75 格最优图](notes/43-九阶最优形状的完整分类与三十二位判别.md)共有 [82,017 个全等类](formal/twelve/NineResults.lean)。154 类有镜轴，156 类有半转，81,707 类只有恒等对称。只允许平移和旋转时有 163,880 类。[32 位判据](code/nine_id.py)用格心矩区分这些定向全等类。
- 当 $k\ge 3$ 时，[具有三重旋转对称的最优图](notes/44-三重旋转对称的精确参数谱.md)存在[当且仅当](formal/twelve/SpinSpectrum.lean) $k\equiv 3,6\pmod {12}$。这些阶数的最优图都没有六重旋转对称。见[任意阶坐标生成器](code/threefold.py)。
- 其中[有镜轴](formal/twelve/DihedralSpectrum.lean)的三重旋转最优图恰在 $k=3$ 或 $k\equiv6\pmod{24}$ 存在。除 $k=3$ 外，其余允许三重旋转的阶数都能实现[无镜轴的例子](formal/twelve/RotatingOnly.lean)。参见[证明](notes/45-三重旋转最优图的镜轴与手性.md)与[两类构造](code/dihedral.py)。
- [双镜轴的模十六分类](notes/46-双镜轴最优形状的模十六分类.md)补齐了[全部平面对称类型](notes/47-最优形状的平面对称类型与最小周期.md)。可实现的类型集合[从四阶起以 48 为最小周期](formal/twelve/TypePeriod.lean)。进一步区分[镜轴的颜色作用](notes/48-保色镜轴和换色镜轴的精确分类.md)和半转中心后，得到[十种稳定子共轭类](notes/49-格等距群中稳定子的十种共轭类.md)，至第六阶全部出现。
- [完整格等距分类](formal/twelve/GridEquivalence.lean)给出跨阶判据。按完整稳定子比较，类型集从五阶起以 48 为最小周期。见[十类图示](data/stabilizers.svg)和[坐标生成器](code/lattice_types.py)。[独立复算](data/grid_types.json)在 3,127,437 个全等类中找到 3,340 个有非恒等对称的类。逐项频数按计算结果报告。
- 十二阶的[五种区域树](notes/50-十二阶的五类有向区域树.md)中只有两种可能对称。Lean 证明全部最优形状中[恰有 820 类具有非恒等对称](formal/twelve/TwelveReport.lean)，其中 489 类有半转，73 类有保色镜轴，258 类有换色镜轴。[四臂星形图册](data/stars12.svg)列出该树型的全部 55 类。
- [四臂星形](notes/51-四臂星形的五十五个全等类.md)和[八端居中](notes/52-十二阶的全部对称形状.md)两种树型分别有 55、114,144 类，限制为保向等距时合计 228,067 类。[截短图识别定理与复现步骤](notes/53-截短图的识别与断点核查.md)另给出[断点检验](data/cuts12.json)，与原始坐标逐图比较。
- [十二阶完整分类](notes/56-十二阶最优形状的完整计数.md)给出[792,236 个全等类和 1,584,141 个保向类](formal/twelve/FullTwelve.lean)。其中[叉形](notes/54-十二阶叉形的三接口分类.md)有 32,110 类，两种[中点为普通区域的路径](notes/55-十二阶两类路径与共同中心.md)合计 645,927 类。
- 十六阶的[十一种有向区域树](notes/57-普通叶数恒等式与十六阶的十一种区域树.md)都能实现无对称图。其中两种还各有半转和换色反射的例子。[十五种组合](notes/58-十六阶区域树与格点对称群的十五种组合.md)均已从[每张 136 格的坐标](data/sixteen.json)给出 [Lean 证明](formal/twelve/FifteenPairs.lean)。[图册](data/sixteen.svg)每种列一例。
- 十阶有[32 种带权区域树](notes/59-十阶最优图的三十二种带权区域树.md)。只看区域格数和共用端数得到 29 种记录，[增加一个邻接判据](formal/twelve/ProfileTen.lean)恰好区分三对冲突。Lean 证明[树型与对称类型共有 39 种组合](notes/60-十阶的三十九种树型与对称类型组合.md)，[图册](data/books10.svg)逐种列出 84 格实例。十阶全部 2,210,800 个几何全等类的计数仍属计算结果。
- 把三方共用端参数与格点对称类型合并，全部阶数共有 [23 种联合标签](notes/62-联合分类的二十三种标签和精确周期.md)。有三方共用端的对称图恰有[五族参数](notes/61-三方共用端与对称性的五族例外.md)。单阶至多 17 类，最少选四阶就能覆盖全部类别。[每类各取一张最小图](data/joint_gallery.svg)共需 [1,712 格](notes/63-完整图册的最少阶数和最小总面积.md)。
- 二阶起，只看一圈邻格就能认出[七种端形](notes/64-七种端形与一圈邻格识别.md)，并有[三类端数量的联合公式](notes/65-正缺陷区域的端数与三类端的联合分布.md)。[九阶含三方端的 5,561 类](notes/66-九阶三方端细分与坐标档复核.md)按端形分成 1,022、1,694、2,845 类。十阶预选[六个单侧格数](notes/67-十阶带权树的单侧格数与最少测量.md)就能从计数恢复带权树，且六个最少。

- [单项重构](formal/twelve/BottomLaw.lean)将联合最优图所需的信息降为一个整数。固定 $k$ 后，强迫数恰为 $k$ 的最大独立集数量完全决定整张频数表。[最低项的两个极值](notes/35-最低项重构与两个极值.md)和全部取等序列有明确公式。[整数解码器](code/bottom_counts.py)能直接给出完整系数。

- [最低项最小间隔与取等对](notes/36-最低项最小间隔与取等对.md)覆盖所有正整数阶。正差存在时，恰在 $k\ge18$ 且 $k\equiv2\pmod8$ 时有两对取等，其他情形只有一对。[Lean](formal/twelve/StepLaw.lean)还证明保证唯一解码的整数误差必须严格小于最小正差的一半。
- [一个余量的分类](notes/26-一个余量的形状分类与次级极值.md)给出 $4n+4$ 阶最小格数图的三种区域配比，证明 [$J(4n+4)=2a_n$](formal/JointExtra.lean) 和正 $n$ 时[联合取等的充要条件](formal/ExtraPath.lean)。48 阶至少 1,451,188,224 类联合最优图同谱。
- [位置分类和共同交点](notes/27-位置分类与共同交点.md)证明 $T(4n+4)=1+\lfloor n/2\rfloor$，其中 $n>0$。最低项系数、一阶矩、任一不等于 1 的正有理数处的值都能单独恢复整张联合最优谱。所有异谱对在正半轴只交于 1 和同一个五次方程的正根。
- [八阶联合最优形状](notes/28-八阶联合最优形状的完整分类.md)有 48 和 32 两组，合计 80 类。[Lean](formal/CompleteJoint8.lean) 从任意联合最优图与 80 个独立见证双向证明了存在性、唯一性和强迫谱。
- [八阶全部 2,101 类最优形状](notes/29-八阶全部最优形状的分类.md)有 1,188 类含枢纽，913 类由三个六端区组成。[Lean 的双向分类](formal/Complete8.lean)还证明六个组的划分与所选完美匹配无关。[索引](data/assembly8.csv)将每个拼接参数对应到原坐标表。
- [六阶最优图](notes/31-六阶的完整分类与多区域下界.md)的 [Lean 完整分类](formal/twelve/Complete6.lean)给出 4,309 类，其中 128 类为单区域、1,048 类为双区域、3,133 类为三区域。$J(6)=512$，恰有 11 类取等且同谱。多区域的最小值 2,080 有 125 类取等。另有[任意区域数的严格乘积界](formal/TreeMass.lean)。至此已形式化一至九阶全部最优图、联合最优图及联合最优谱的计数。
- [所有余类的次级极值](notes/32-所有余类的次级极值与十九种截短格形.md)给出 $k=4n+3+r\ge4$，$0\le r\le3$ 时的 $J(k)=2^r a_n$。[Lean](formal/twelve/GeneralJoint.lean) 证明 $k\ge7$ 时用[十九种截短图](notes/tiles19.svg)、共享端类型和 13 格区数即可判定联合取等。对于 $k\ge3$ 的最优图，任一分解中出现正几何缺陷都会使 $I(G)>649J(k)/362$。
- [形式化验证说明](notes/06-形式化验证说明.md)按模块列出范围。[运行方法](formal/README.md)涵盖 10,660 个模块的空目录重建、10,930 条声明的公理核对及同一 Lean 内核的重放。

## 补充研究与计算证据

| 内容 | 阅读入口 |
|---|---|
| 旧证明逐节审查及发现过程 | [01](notes/01-旧稿审查与发现路径.md) · [03 文献比对](notes/03-文献查新.md) |
| 用有限集计数代替连续边界 | [04](notes/04-不用连续边界的离散证明.md) · [05](notes/05-外扩估计的欧拉短证.md) |
| 最优图的有限归约与共享端 | [02](notes/02-最优形状分类的完备性.md) · [07](notes/07-最优图的单区域判据.md) · [08](notes/08-共享端分量至多六格.md) |
| 最优形状数的指数下界与详细目录 | [09](notes/09-指数多个最优形状.md) · [12](notes/12-最优形状的树上分类.md) |
| 每个解的强迫数分布与最优规模下最少解数 | [10](notes/10-最优链的强迫多项式.md) · [11](notes/11-最优规模下的最大独立集最少数.md) |
| 外层格、树宽和外层取等的全部规模 | [13](notes/13-外层格下界与树宽.md) · [14](notes/14-外层取等的全部规模.md) |
| 指定源汇约束和强化的稳定性估计 | [15](notes/15-源汇约束与稳定性.md) · [61 组构造检查](data/offset.csv) |

[笔记 16](notes/16-强迫谱的状态压缩算法.md) 给出从坐标直接计算全部强迫数分布的动态规划。以 117 格、强迫数 10 的例子来说，140 个缓存状态即可统计 543992832 个最大独立集。[61 份完整分布](data/offset-spectra.json)已与独立的 C++ 逐个枚举核对。另有 39 对不同摆法的比较，其中 25 对不全等，所有分布均一致。这一项只报告测试范围。

十、十二阶的完整形状计数仍依赖结构归约及有限计算。这部分不参与主公式或次级极值的证明。

**离线图册。** 下载 [图册.html](图册.html) 后在现代浏览器打开，可按 $k$ 和序号查看 3,127,437 种最优形状以及 13 个补充实例。浏览器读取本地数据，可以自行指定顶点并检验唯一性。坐标以平移、旋转、镜像等价。原始数据见 [3 至 8 阶](data/optimal/) 与 [9 至 12 阶](data/trees/)，二进制格式见笔记 12。

**小规模复算。** [全体统计](data/summary14.csv)中，13、14 面强迫数为 2 的形状分别有 17、336 种，限制完美匹配后分别为 1、9 种。[九种图的坐标与强迫谱](data/nine14.json)中，只有编号 1、2、4 可删去一格得到最小的十三面系统。[原直排构造的 21 组复算](data/old21.json)单列。

## 复现

在此目录执行。建议 Python 3.11 或更高。快速例子只用标准库，完整实验使用 NetworkX、C++17 编译器和启用断言的 Python。NumPy 可加快图册核查。不要使用 Python 的优化开关或为 C++ 定义 NDEBUG。

~~~sh
python3 code/chain.py 7 --spectrum
python3 code/frontier.py --chain 100
python3 code/frontier.py --offset 10 8
python3 code/offset.py --shape 4 2
python3 code/lean57.py
python3 code/tiles.py
~~~

~~~sh
python3 -m pip install networkx numpy
python3 -B -X utf8 reproduce.py
python3 -B -X utf8 reproduce.py --full
python3 -B -X utf8 reproduce.py --slow
python3 -B -X utf8 research.py --all
node tools/check-atlas.cjs --full
~~~

- `reproduce.py` 检查数值、原图证书、旧构造、图册和区域谱。`--full` 另编译 C++ 并重跑小规模枚举。`--slow` 包含前两者，另从头生成两套局部目录，可能需要数小时。
- `research.py --all` 核算扩展结论、拼接计数以及大规模坐标目录。`--graphs` 可仅做图结构复核，`--trees` 可单独复核按树生成的目录。
- Node.js 20 及以上可运行图册逻辑测试。`tools/atlas.py --write` 可从目录重新生成离线图册。PDF 的生成脚本和字体说明见 [tools](tools/README.md)。
- [复核日志](logs/)与原始数据一并保存。Lean 主定理可单独检查，不需要安装上述图形或枚举依赖。

## 文献边界

[Larson 与 Van Cleemput 的论文](https://hrcak.srce.hr/file/166555#page=6)第 474 页提出有完美匹配是否保证一点强迫的问题，第 475 页列出了全体六角系统的已有枚举。[Bo 与 Chen](https://match.pmf.kg.ac.rs/electronic_versions/Match64/n2/match64n2_497-511.pdf#page=5)研究了正规分量的有向结构。本次检索没有发现同一最小规模通项。检索范围和可访问性有限，不能据此认定绝对优先权。
