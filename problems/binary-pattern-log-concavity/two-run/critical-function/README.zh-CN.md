# 一般临界函数与整条权重轴上的最优值

[English](README.md) · [上级导读](../overview.zh-CN.md) · [分段定理与证明](03-window-full.md) · [端点计算器](zeta_value.py) · [切换判据](03-return-fixed.md)

这一组研究稿把[原来最短三位的结论](../envelope-endpoint.md)推广到任意最短长度。Ronova 是项目内部名称。推导、编程和核查有 AI 参与。证据包括数学论证、整数计算和向外舍入的区间证书。尚未经独立同行评审，未纳入此前 77 项文献复核，也未作优先权认定。Lean 已证明[有效集闭性、长串上界、25 组最优列和第 5 列端点](../../Lean/Axis.zh-CN.md)。[双区间条件归约](../../Lean/Axis.zh-CN.md#reduction)所需的解析估计和区间证书另行证明。

| 要核对的问题 | 证明入口 |
|---|---|
| 双区间如何判定？ | [恢复点与有限检验](../../Lean/LocalAxis.zh-CN.md) · [连续密度与得分截断](../../Lean/Bulk.zh-CN.md) |
| 连续密度何时降到 1？ | [临界权重与检验点](../../Lean/Barrier.zh-CN.md) · [为什么长度 57 最早？](../../Lean/Peak.zh-CN.md) · [回到有限串的尾界](../../Lean/Barrier.zh-CN.md#tail) |
| 还不知道串长截断，如何检验双区间？ | [两张表与准确极限](../../Lean/FiniteAxis.zh-CN.md) · [独立复算](universal_tables.py) |
| 为什么能略去得分 1 和 2？ | [严格比较、下确界和最优串长](../../Lean/LowScores.zh-CN.md) |
| 得分 3 的首次失效可以有多晚？ | [精确区间与最短长度](../../Lean/Third.zh-CN.md) · [计算器](third_score.py) |
| 知道首次失效长度后怎样找最优串长？ | [三个候选长度与反向计算](../../Lean/ThirdOptimal.zh-CN.md) |
| 最短失效串长何时为八？ | [五次方程与长度至十五的失效保持](../../Lean/ShortWords.zh-CN.md) |
| 得分有界时，模式长度与串长怎样截断？ | [固定权重界](../../Lean/LongPattern.zh-CN.md) · [全轴共用的候选列](../../Lean/Uniform.zh-CN.md) · [共用串长表与最终最优者](../../Lean/Ray.zh-CN.md) |
| 一阶修正没有给出截断时，哪些参数仍会永久失效？ | [六条短串与精确交点区间](../../Lean/Slope.zh-CN.md#six) · [最优下降界](../../Lean/Slope.zh-CN.md#rate) · [研究稿的完整分类](03-last.md) |
| 曾经失效的中心集合何时有限？ | [固定得分范围的充要条件](../../Lean/Ratio.zh-CN.md#axis) · [二项式因子配对](../../Lean/Ratio.zh-CN.md#product) |
| 固定得分范围最终恢复吗？ | [两个截断的充要条件](../../Lean/Recovery.zh-CN.md#rule) · [排除正次数](../../Lean/Recovery.zh-CN.md#positive) · [有限搜索](../../Lean/Space.zh-CN.md#test) |
| 哪些固定中心越过交点就一直失效？ | [六组例外的完整名单与最优上界](../../Lean/Permanent.zh-CN.md#list) · [得分一致性](../../Lean/Permanent.zh-CN.md#tail) |
| 名单上谁先失效？ | [闭初段约束](../../Lean/Champion.zh-CN.md#first) · [两个切换点](../../Lean/Champion.zh-CN.md#switches) · [最终最优者](../../Lean/Champion.zh-CN.md#last) |
| $P=1$ 时最终最优串长如何随截断改变？ | [长度公式](../../Lean/ThreeBit.zh-CN.md#formula) · [两组并列的比较](../../Lean/ThreeBit.zh-CN.md#ties) · [高分条件](../../Lean/ThreeBit.zh-CN.md#all) |
| 高分时边界项如何影响上界？ | [三步损失的锐常数](../../Lean/HermiteRate.zh-CN.md#peaks) · [从有限串到极限](../global-tail.md#hermite-rate) |
| 实际串计数何时趋于这两个锐常数？ | [余量有界时的所有权重](../../Lean/Excess.zh-CN.md#result) · [余下的高分估计](../../Lean/Excess.zh-CN.md#scope) |
| 三位模式的固定中心能两次失去普通对数凹性吗？ | [系数符号与唯一可能的变号](../dimer-sign.zh-CN.md#result) · [全部增长余量](../dimer-sign.zh-CN.md#limit) |
| 哪些最优串可以任意长？ | [唯一可能的列](../../Lean/Cover.zh-CN.md#column) · [从右侧趋近](../../Lean/Cover.zh-CN.md#root) · [连续性](../../Lean/Cover.zh-CN.md#continuity) |
| 给定权重，怎样找全最优串长？ | [得分有界时的选点与证明](../../Lean/IntegerSearch.zh-CN.md) · [有理数程序](../score_band.py) |
| 短串会阻止无穷切换吗？ | [根处的有限表](../../Lean/CriticalOrder.zh-CN.md#list) · [允许相切的充要条件](../../Lean/CriticalOrder.zh-CN.md#switch) |
| 哪些根和权重可能取等？ | [相邻列判据的离散证明](04-discrete.zh-CN.md) · [二阶符号与严格上界](../../Lean/Second.zh-CN.md) · [有限取等与代数次数](../../Lean/Contacts.zh-CN.md) |
| 串长什么时候切换？ | [最短反例与有理函数切换](../../Lean/Joint.zh-CN.md) · [第 5 列的精确实例](../../Lean/Fifth.zh-CN.md) · [首次失效和最优串长](../../Lean/Turning.zh-CN.md) |
| 怎样核对形式化范围？ | [Lean 复算](../../Lean/Axis.zh-CN.md#check) · [全部测试](../../Lean/README.md#independent-tests) · [English formalization guide](../../Lean/Axis.md) |

## 哪个权重开始需要考虑有限串？

取末位为 1 的二进制串，把 $10$ 或 $01$ 与 $0^a1^b$ 或 $1^a0^b$ 配对，$a,b\ge1$，$p=a+b-2\ge P\ge1$。两种模式每次命中都计一分，允许重叠。额外模式每次命中还乘以权重 $z\ge0$，约定 $0^0=1$。记 $b_{n,k}$ 为串长 $n$、得分 $k$ 的总权重。令

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),\qquad
\Gamma_{P,K}(z)=\inf_{\substack{p\ge P,\ k\ge K,\ n\ge1\\ b_{n,k}>0}}G_{n,k}.
$$

下确界包括[全部四个方向](03-window-full.md)。记 $j$ 为不小于 $K$ 的最小奇数，$C_0=1,\ C_1=P,\ C_{i+2}=PC_{i+1}+zC_i$，$Q_i=(i+1)/(i+2)$。固定列极限给出

$$
D(P,z,K)=\min\left\{Q_K,\ Q_j\left(1-\frac{(j+1)z^j}{C_j^2}\right)\right\}.
$$

给定 $P$ 和 $z$，所有整数 $K\ge1$ 同时满足 $\Gamma_{P,K}(z)=D(P,z,K)$ 的充要条件是 $0\le z\le\zeta_{\rm env}(P)$。超过端点时至少有一个截断失效，单个截断仍可能保持等式或在更高权重处恢复等式。

## 核心结论

**全部截断同时成立。** [完整分段公式及证明](03-window-full.md)给出了保持全部截断下确界的最大权重 $\zeta_{\rm env}(P)$。安全集合恰为闭区间 $[0,\zeta_{\rm env}(P)]$。若还要求所有更长的起点同时安全，只在 $P=4$ 和 $34\le P\le55$ 改用更小的端点。若每个有限中心都要严格超过自身列极限，$P=1,2$ 的端点相同且仍然包含，$P\ge3$ 的端点更小且不包含。

| 参数范围 | 谁先打破全局等式 | 证明与数据 |
|---|---|---|
| $1\le P\le4$ 及 $8\le P\le34$ | 方向 IV，最短允许模式的一个奇数列，串长趋于无穷 | [一阶临界根](04-critical.md) · [触发列](verification/window_upper.txt) |
| $5\le P\le7$ | 方向 III，固定短串 | [第五个起点](02-fourth.md) · [第六、七个起点](02-sixth.md) |
| $35\le P\le2622$ | 方向 I，$p=\max(P,55)$，一个偶数列与唯一整数长度 | [2588 组触发位置](window_contacts.txt) · [覆盖复核](verification/check_window_records.txt) |
| $P=2623$ | 方向 I，$k=118,\ n=65960$ | [过渡点](03-next.md) |
| $2624\le P\le381288$ | 方向 I，第 116 列 | [精确取整](03-rounding.md) |
| $P\ge381289$ | 方向 I，第 114 列 | [最小永久起点](03-threshold.md) · [精细渐近](03-sharp.md) |

**[全参数双区间定理](25-axis.md)。** 固定任意正整数 $P,K$，使 $\Gamma_{P,K}(z)=D_K(z/P^2)$ 的非负权重至多组成两个闭区间，计入单点与射线。$P=25,\ K=558$ 给出两段均有界且有正长度的例子。最后的 $p=4$ 短串通过[双格数求和](25-edge.md)和[半圆积分](25-four.md)处理。用 `python -B -E -S -X utf8 verify.py --flint-dir PATH --processes 4 two-cone two-four` 复算最后七项检验。定理另给出最优串长无穷切换的判据。

**一个截断的全权重最优值。** [两个截断同时充分大](03-phase.md)时，能取到下确界的有限位置只可能是方向 I、第 $K$ 列，或方向 IV、最短模式的首个保留奇数列。后者胜出时，最优串长随权重增大逐个下降。[任意 $P$ 且 $K$ 充分大](03-return-fixed.md)时，固定列公式成立的权重集合至多有两个区间。最大的无穷切换截断满足 $K_{\rm sw}(P)\sim\exp(2P+6)/4$，见[切换分界](03-return-count.md)和[两次取整](03-return-integer.md)。上述极值位置及切换渐近式尚无统一数值起点。[独立核算及范围](03-phase-checks.md)

**增加分数截断 $K$。** [统一公式](03-effective.md)同时处理 $P\ge381289$ 和所有 $K$，给出主导列及所有相邻列次序。[临界权重计算器](cutoff_value.py)和[三种端点计算器](zeta_value.py)均只需 Python 标准库。

**[显式的有限归约](13-axis.md)。** 对任意 $P$ 及 $K\ge10^{18}$，成立区间至多两段。若 $P\le17$，恰有一段。若 $21\le P\le54,\ K=10^{18}$，恰有两段正长度的有界区间。证明给出[无恢复的充分条件](13-uniform.md)和[双根系数估计](13-high-small.md)。若 $P\ge55$，[十二组密度区间](10-axis.md)从 $K=278$ 起保证至多两段，还判定了 804 对由长串根终止的参数。剩余规模仍无法直接穷举。复算命令为 `python -B -E -S verify.py --processes 4 two-scale two-ceiling`。

**[双向延续定理](09-axis.md)。** 对 $P\ge250,\ K\ge124$，至多有两个闭区间安全。首段终点严格介于 $50P^2$ 与 $118P^2$ 之间。$[118P^2,185P^2]$ 整段失效。之后若恢复，则向右安全直至长串端点。证明将每个有限取等中心与左右两个相邻整数长度比较。用 `python -B -E -S verify.py --processes 4 two-bridge` 复算[密度证书](axis_bridge.py)和[区间证书](09-integral.md)。

**[低截断全轴定理](14-low.md)。** 取 $P\ge55$。对 $K\le87$ 和 $88\le K\le123$ 中另列的 2,538 对，成立集为 $[0,W]$，每个有限串都严格高于该段上的下确界。$W$ 有限时恰有无穷次最优串长切换，都在失效侧。证明采用[整数差分](11-orthant.md)、[多项式比较](11-integral-low.md)与[相邻长度斜率](11-integral.md)。用 C++17 编译器及 python-flint 复核 two-middle 和 two-orthant 两组。

**[$P\ge55$ 的全部截断](16-axis.md)。** 对中间段 $88\le K\le277$，[分界表](two_curve_cuts.txt)给出 $P<B(K)$ 时一段、$P\ge B(K)$ 时两段。有限取等只发生在有界失效区间的两端。对 $2\le P\le54$，[实际 $p\ge55$ 的子族](16-offset.md)与原参照的比较也有精确的奇偶分界。证明使用[一致逼近](16-model.md)和[曲率界](16-curve.md)。用 C++17 编译器复核 two-curve 组。

**[短串与支撑](24-axis.md)**　$P\ge5$ 和任意 $K$ 已得双区间定理。其余起点归约到[实际参数四的短串](25-axis.md)。用 two-cone 组复算[整系数](verification/two_support.txt)及 [42 组实积分](verification/two_cone.txt)。

**[归约到短串](23-belt.md)**　除小参数表外，可归约到实际 $3\le p\le24,\ k\ge192,\ H>2$ 且满足显式权重界的短串比较。其他条件的交集至多两段。[双根积分](23-wide.md) · [覆盖记录](verification/two_belt.txt)。

**[起点 25 至 54 的全部截断](22-axis.md)。** 对 $25\le P\le54$，成立集为 $[0,W]\cap E_+$。若 $K<10^{18}$，[奇偶分界](verification/two_saddle.txt)以下恰有一段，从分界起恰有两段正长度区间。用 two-inner 和 two-outer 复核[同列比较](21-compare.md)、[格点求积](22-integral.md)和[无界段](22-tail.md)。

**[固定权重和得分的比较](21-compare.md)。** 在 $34\le p\le54,\ k\ge192,\ 1\,150\,000\le z\le20\,000\,000,\ .81\le e\le.965$，同方向总有 $p'=55$ 的整数串长给出更小间隙。用 two-inner 组复核[多项式和网格](verification/two_inner.txt)。

**[实际参数为二的全部串](20-double.md)。** 在 $P=2,\ 22\le K<10^{18}$，实际 $p=2$ 子族单独给出一段，恰在 $j\ge59$ 时端点有有限取等。用 two-double 组复核[支撑与积分计算](verification/two_double.txt)。

**[小倾斜全范围](19-tilt.md)。** 对 $2\le p\le24,\ k\ge192,\ K<10^{18}$，接触定理覆盖 $t\le6,\ H\le2$ 全范围。用 two-tilt 组复核[平移积分](verification/two_tilt.txt)。

**[较小倾斜下的高列接触](18-contact.md)。** 在 $2\le p\le24,\ k\ge192$ 且满足式 (2) 时，到 $W$ 为止的每个接触都有严格负的左导数。证明比较不同奇列的斜率。用 two-shallow 组复核[积分包围](verification/two_shallow.txt)。

**[实际得分至 191](17-rows.md)。** 去掉小参数表后，实际得分不超过 191 的中心只有在 $p=P=2$ 时才可能在 $[0,W]$ 达到参照值，每个这样的接触都严格下穿。用 two-rows 组复核[系数检验](verification/two_rows.txt)。

**[三位起点的全部截断](15-axis.md)。** $P=1$ 时任意 $K$ 恰有一个成立区间。只有 $K=1$ 全轴成立。$2\le K\le9$ 的端点为长串根，最优长度切换无穷多次。$K\ge10$ 由有限串触发且只有有限次切换。[积分](15-body.md)和[支撑端](15-edge.md)使用解析估计和区间证书。用 python-flint 和 C++17 编译器复核 two-tip 组。

**[711 对小参数的全轴分类](07-small.md)。** 对 $1\le P\le19$ 中列出的各对，19 对永久安全，369 对超过有限串接触点后失效，323 对超过长串根后失效。覆盖所有 $K\le15,\ j>P$ 的 112 对。[查询端点](two_inventory.py) · [额外命中次数的对数凹性](07-search-ulc.md) · [高权重参数归约](07-search-score.md)

**[任意截断的双区间定理](08-axis.md)。** 对 $P\ge381289$ 和每个 $K\ge1$，至多有两个闭区间安全，且两段可达。若 $K\ge88$ 且首个保留奇数 $j\le P$，就会永久恢复。若 $j>P$，第二段存在恰当且仅当[长串端点](08-tail.md) $W$ 安全。此时第二段终止于 $W$，最优串长在其右侧无穷次切换。判据也允许单点。

**[早期有限归约](07-finite.md)。** 固定 $K$，充分大的 $P$ 下，$K\le87$ 时始终成立，$K\ge88$ 时恰有两段。与对所有 $P$ 一致的大截断定理合用，得到分支数有统一有限上界。余下参数见[全参数证明](25-axis.md)。[任意固定高截断的恢复点展开](07-fixed-limit.md)允许多列竞争。[Lean](../../Lean/Patterns/TwoIntervals.lean)验证穿越及量词合并的条件推论，所需的模型估计与计算证书另行证明。

**[双区间猜想](07-overview.md)。** 对 $P\ge381289$，[原全轴证明](03-recovery.md)与[八列推广](07-window.md)给出 $K\le87$ 永久安全，$88\le K\le123$ 恰有一个有界失效开区间。对 $K\ge124$，若有恢复，其起点必大于 $231P^2$。在 $[0,231P^2]$ 内，固定权重后失效的整数截断按奇偶各成一段，[合起来最多七段，且能达到](03-single-order.md)。在密度端点上失效的是 $92$ 和所有 $K\ge94$。[端点计算器](single_value.py)返回原始权重和取等长度。

在 $P=381289,\ K=116$ 时，$200.77189711054362<V/P^2<200.77189711054363$，唯一恢复串长为 $8822756$，对应方向 I、$p=P,\ k=116$。[三串整数证书](07-audit.md)、[跨列比较](07-band.md)与[无界尾部](07-tail.md)共同确定全局恢复点。[恢复点渐近式](07-limits.md)给出取整项及其分布。任意正整数 $P,K$ 的两段上界见[全参数证明](25-axis.md)。[文献核查](07-literature.md)

**任意起点和截断的全轴算法。** [全轴有效归约](03-all-axis.md)适用于所有 $P,K$。它判定完整安全集合与是否发生无穷切换。[大权重完整分类](03-last.md)给出最终胜者和恢复公式的充要条件。[切换规律](03-all-cells.md)把可能的无穷切换压缩为重复的相邻串长比较。全轴算法的通用上界很大，不能把理论上可计算和已经逐项运行混同。

**独立可读的组合不等式。** 固定三、四、五、六位模式，在全部正权重上都能算出使 $G>-cz$ 成立的最小 $c$。见[三位](03-last-three.md)、[四位与五位](03-all-short.md)、[六位及间隔子式](03-all-six.md)。对所有 $p\ge2$，有[逐系数比较](03-all-pair.md)和[统一量级 $G\ge-Cz/(p^2k)$](03-all-scale.md)。

**数值与代数性质。** [凸性与最优二次界](03-shape.md) · [取整误差](03-ties.md) · [第三列无并列](03-unique.md) · [临界值的精确最高次数](03-degree.md) · [典型参数](03-specialization.md) · [平移值的联合分布](03-slope-law.md) · [越界后哪些截断失效](03-departure.md) · [反例数量](03-layer-law.md)

~~~sh
python -B -S zeta_value.py --digits 12 1 2 4 8 34 35 56 2623 2624 381288 381289
python -B -S single_value.py 381289 87 88 92 114 115 116 --digits 8
python -B -S last_value.py 7 4 5 6 7 8
python -B -S verify.py --jobs 2 axis last flat
~~~

## 结果详读

**逐列严格性的完整答案。** [所有正整数的触发列、串长及最小正根](03-column.md)。从 $P=9$ 起，首次失效固定在最短允许模式、方向 I、第 3 列。每次至多比较两个次数不超过六的多项式。临界串长每次增加 1 或 2，约 $6/7$ 的参数由一条取整公式直接确定。[逐列端点计算器](column_value.py)

**2026-12-20 · 全局临界函数。** [全部 $P\ge2623$ 的三段精确解](03-next.md)。$P=2623$ 时由第 118 列触发，$2624\le P\le381288$ 时由第 116 列触发。 [第 114 列永久控制的最小起点是 381289](03-threshold.md)。在 $P=381288$ 时，端点由第 116 列触发。从下一个整数开始，第 114 列对所有后续 $P$ 永久控制。证明覆盖四个方向、任意更长模式、全部列号和全部串长，给出精确安全区间及至多两个串长的计算规则。[任意阶格点平滑余项](03-spline-remainder.md)给出另一个可单独使用的代数结论。

**原问题。** 额外模式长度至少四位时，精确闭端点是
$$
 \zeta(2)=34.40365248857920037\ldots .
$$
[定理和证明](01-zeta2.md)包括根以上的反例与整个闭区间的充分性。对于 $P=3,4,5$，逐列严格界在 $94.40392682316985836\ldots$ 处先被一个十位串打破，而全局公式可以继续保持。下表写的是第一失效边界，逐列比较要求有限串严格高于自身极限，全局比较要求有限串下确界等于所有列极限的下确界。

| $P$ | 逐列 $\zeta_{\rm col}$ | 对所有更大起点 $\zeta_{\rm all}$ | 固定起点 $\zeta_{\rm env}$ | 触发固定起点失效的列 |
|---:|---:|---:|---:|---|
| 2 | 34.40365249 | 34.40365249 | 34.40365249 | IV，第 5 列，长串 |
| 3 | 94.40392682 | 130.46067251 | 130.46067251 | IV，第 7 列，长串 |
| 4 | 94.40392682 | 280.42755659 | 353.34374615 | IV，第 9 列，长串 |
| 5 | 94.40392682 | 280.42755659 | 280.42755659 | III，第 6 列，14 位 |
| 6 | 107.57568742 | 434.84453368 | 434.84453368 | III，第 4 列，11 位 |
| 7 | 141.08990296 | 840.33048101 | 840.33048101 | III，第 4 列，12 位 |
| 8 | 165.09464980 | 4329.50490961 | 4329.50490961 | IV，第 15 列，长串 |

**有限短串的作用范围。** [两个五次方程](02-sixth.md)给出 $P=6,7$ 的精确端点和 $P=14,\ldots,23$ 的逐列结果。[缩短反射与标记的相依性](02-seventh.md)给出权重至 841 的高列估计。若只看中心计数 $b_{n,k}(z)$ 不随权重变化的有限位置，则所有 $P,K,z$ 都有[完整分类](02-flat.md)。这一类在 $P\ge8$ 时永远无法降低基准，$P=3$ 时其临界权重却会随 $K$ [无穷次下降](02-flat-limit.md)。完整模型中仍须考虑其余位置。

**两个非单调现象。** 从 $P=4$ 到 $P=5$，固定起点的端点下降。再固定 $P=5$，提高最小分数 $K$，临界权重在 $K=6,7,8$ 时依次为 $280.42756,337.46775,315.10698$ 左右。取 $z=320$，$K=6,8$ 时失效，$K=7$ 时却仍成立。[六位与七位起点的精确证明](02-fourth.md) · [直接枚举短串](literal354.py) · [逐列端点至 13](02-fourth.md)

**临界时最优长度如何变化。** 对 $P=2,3,4$ 的临界列，权重刚越过端点，最优长度从无穷依次经过每个充分大的整数。最优值与原公式的差出现于二阶，取整影响出现于四阶。$P=5$ 则由固定短串直接引起一阶变化。见[串长切换与临界阶](05-branches.md)。任意固定 $P,K$ 下是否发生无穷次最优值切换，也有[有限判据](05-universal.md)。[21 对截断](05-flat-switch.md)可由一种短串完全排除无穷切换。

**奇数列不会并列。** 每个 $P$ 下，最先改变一阶修正符号的奇数列唯一。任意一列的一阶项在正权重归零时，二阶项都不为零。见[两个四次消元式与次数下界](04-rigidity.md)和[不同列的代数分离](04-separation.md)。

**逐列端点的渐近式。** 对每个 $P\ge9$，最早打破逐列严格性的是最短允许模式、方向 I、第 3 列。首项为 $1.13945274573505\ldots P^2$，下一项为 $9.27054017167\ldots P$，还有一个由整数串长引起的有界振荡。两个主常数的代数次数均为 100，伽罗瓦群均为 $S_{100}$。详见[精细渐近](03-leading.md)。

**大参数的全局下确界。** 对所有 $P\ge381289$，两个全局端点相等，原公式成立的完整权重区间是 $[0,W(P)]$。端点只有方向 I、$p=P$、$K=k=114$ 能由有限串达到，临界串长约为 $24.291972855P+17.290775781$。主项与修正如下
$$
 W(P)=70.136152373570288\ldots P^2+5502.595167109608\ldots P+O(1).
$$
[全局定理及完整取整项](03-sharp.md) · [有限列证明](03-grid.md) · [高列证明](03-envelope-high.md) · [114 和 116 的有限长度比较](03-contacts.md)

**首端点何时能用有限串长见证。** 对 $P\ge35$ 和每个 $K$，要求从 $K$ 起的所有截断同时成立时，第一次失效由有限串长触发。其余参数仅有有限个例外候选。[完整安全权重集合与定量分界](03-onset.md)也证明，对每个固定 $P,K$，安全权重集合是有限个闭区间的并。

**同一参数下的取整规律。** 两种端点的临界串长分别跳 1 或 2、24 或 25。最早变号的奇数列跳 0 或 2。三种跳步的联合频率为各自频率之积，两个端点的小数部分在单位正方形上均匀分布。见[数域分离和联合分布](03-arithmetic.md)。

**两种截断一起增大。** 对任意同时趋于无穷的 $P,K$，[双参数定理](03-corner.md)证明最先失效的一定是 $p=P$、方向 I、第 $K$ 列。令 $z=\Lambda P^2$，$\Lambda=72.86858424092458\ldots$，最后一个严格反例的列号在 $0.0591474036\ldots P+4.52283053\ldots$ 附近，精确误差写在取整符号内。

## 几个量不要混用

原模型统计末位为 1 的二进制串。$p=a+b-2$，所以 $P$ 表示允许的最小 $p$，额外模式最短长度是 $P+2$。$k$ 是分数，$K$ 是最小保留分数，$n$ 是串长，$z$ 是每次额外命中的权重。原间隙为
$$
 G_{n,k}=(k+1)(1-b_{n,k-1} b_{n,k+1}/b_{n,k}^2).
$$
只在 $k\ge1,\ b_{n,k}>0$ 比较。普通严格对数凹指 $G>0$，阶乘加权严格对数凹指 $G>1$。在需要偏移的方向 IV 还使用 $\widehat G=(k+2)G/(k+1)$。固定列极限记为 $g_k$，跨模式列极限下确界为 $D(P,z,K)$，有限串的下确界为 $\Gamma_{P,K}(z)$。

| 阈值 | 触发事件 |
|---|---|
| $\zeta_{\rm col}(P)$ | 对某个允许的 $p,n,k$，$G\le g_k$ |
| $\zeta_{\rm all}(P)$ | 对某个 $P'\ge P$、某个截断，$\Gamma_{P',K}<D(P',z,K)$ |
| $\zeta_{\rm env}(P)$ | 只固定 $P$，对某个截断，$\Gamma_{P,K}<D(P,z,K)$ |
| $Z_{\rm odd}(P)$ | 只看方向 IV、$p=P$、固定奇数列的 $1/n$ 修正项何时最早变号 |

前三者取事件权重的下确界，按表中顺序非降。$P=2$ 时四者相等。$Z_{\rm odd}(3)$ 约为 130.461，已不同于约 94.404 的逐列端点。大 $P$ 时，最早变号奇列 $j$ 满足 $j+1=1.7335835166\ldots(P+1)+O(1)$，其权重首项约为 $0.8194988168 P^2(P+1)^2$。这并非逐列函数的增长阶。

## 复核方式

快速复核可在本目录执行下式。

~~~sh
python -B -E -S check_quick.py
~~~

### 证书与代码

各验证程序指定证明所用的参数范围。具体计算见 [Newton 系数](newton_checks.py)、[低列 Bernstein 界](bernstein_low.py)、[长短区间估计](strip_bounds.py)、[四项尾部损失](tail_bounds.py)和[区间网格](grid_checks.py)。两组有限接触采用[同一套输出检查](check_window_peak.py)，分别覆盖不同的列范围。[求积节点程序](window_gauss.py)默认只核对已有表，加 --write-header 时仅重建对应的头文件。

### 全量重算

在本目录用 Python 3.11 或更新版本运行，整数计算可用标准库，长多项式建议安装 python-flint 0.9.0 加速。分组 leading、sharp、lattice、middle、window 的网格组、frontier 和 effective 还需要可从命令行调用的 g++，使用 C++17 和 IEEE 754 双精度。sharp、middle、single-grid 和 recovery-grid 的有限列部分另需 long double 具有至少 64 位有效数字及 16384 的最大指数。每个验证程序使用独立进程，不要关闭断言。

~~~sh
python -B -E -S verify.py --jobs 2 --processes 3 --flint
~~~

可单独运行某一组。完整验证含较长的整数差分检查，需要预留时间。--jobs 控制脚本并发数，--processes 控制个别脚本内部的进程数。--flint 允许从 Python 安装位置加载多项式加速库，另可用 --flint-dir 指向含 flint 包的目录。完整验证中的 slope 和 unique 需要 python-flint。其余分组可省略二者，改用隔离的标准库路径，速度可能慢很多。

~~~sh
python -B -E -S verify.py --jobs 2 return phase
python -B -E -S verify.py endpoint
python -B -E -S verify.py --flint --processes 4 third fourth
python -B -E -S verify.py flat
python -B -E -S verify.py --flint --processes 3 sixth seventh
python -B -E -S verify.py --jobs 2 leading envelope sharp
python -B -E -S verify.py --jobs 2 --processes 8 switch lattice middle
python -B -E -S verify.py --jobs 2 --processes 4 frontier effective
python -B -E -S verify.py --jobs 2 --processes 4 single single-grid recovery recovery-grid
python -B -E -S verify.py --jobs 2 function degree axis last
python -B -E -S verify.py critical
~~~

[统一入口](verify.py)列出各组程序。全量重算后再运行下式，按任务逐一核对[区间覆盖记录](verification/check_window_records.txt)。

~~~sh
python -B -E -S check_window_records.py
~~~

[常规 CI 检查](check_quick.py)只需要标准库。它核对 $P=1,\ldots,5$ 的端点归属，逐行复现七份有理数估计记录，重建覆盖清单并与已提交的十组记录核对，独立计算 112 个起点的端点样本，再运行六项[返回与最优位置检查](03-phase-checks.md)。它不会重新执行数千亿次区间比较。全量命令会重写本目录下相应的验证记录，建议在单独的检出目录中执行。大规模有限域计算还需 OpenMP 和 AVX2，详见[环境与计算步骤](03-slope-degree.md)。无穷范围的结论依赖文稿里的数学归约。
