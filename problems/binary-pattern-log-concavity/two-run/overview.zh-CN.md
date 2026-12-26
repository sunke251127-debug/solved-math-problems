# 多模式计数的定量对数凹性

这里研究一个具体问题。把末位为 1 的二进制串按若干连续模式的**总命中数**分组，组的大小记作 $b_{n,k}$。命中可以重叠。例如 $0111$ 同时命中 $011$ 和 $0111$，两次都计分。对 $n\ge1,\ k\ge1,\ b_{n,k}>0$ 比较
$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right).
$$
$G>0$ 表示普通严格对数凹，$G>1$ 表示 $k!\,b_{n,k}$ 严格对数凹。截断 $K$ 表示只比较 $k\ge K$ 的位置。这里关心精确的统一常数、最坏列以及最坏串长。

[中文首页](../../../README.zh-CN.md) · [研究结果与证明索引](../RESULTS.md) · [Lean 定理与测试](../Lean/README.md) · [文献与贡献边界](PRIOR_ART.md)

[**逐项贡献对照**](../../../CONTRIBUTIONS.zh-CN.md) · [检索范围](PRIOR_ART.md#scope) · [更正记录](PRIOR_ART.md#correction)

**[任意最短模式长度](critical-function/README.zh-CN.md)** 给出[每个起点的临界权重](critical-function/03-window-full.md)、[单个大截断的全轴结果](critical-function/03-return-fixed.md)和[复核方法](critical-function/README.zh-CN.md#复核方式)。这些研究稿采用解析证明和计算证书，尚未纳入此前的查新与 Lean 审计。

本页按问题查找证明。[原模式的固定列首项](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)给出 Fibonacci 候选值。额外估计是每个有限长度的奇数列严格界。跨模式问题中，[第三列展开](PRIOR_ART.md#critical)迫使四次式出现。主要充分性论证还控制其他列、全部方向和无上限的模式长度。[跨长度结果逐项对照](../../../CONTRIBUTIONS.zh-CN.md#section-joint)

[**按主题复核**](../../../CONTRIBUTIONS.zh-CN.md#section-review) · [完整推导](review.zh-CN.md) · [检索式](review-queries.tsv) · [精确核算](verify_review.py)

补充对照区分[全局切换与单列尾部行为](review.zh-CN.md#r2)、[双侧去截断与单侧凸序比较](review.zh-CN.md#r3)、[单行整除检验与中间列渐近展开](review.zh-CN.md#r4)。[前 75 个奇数列](review.zh-CN.md#r9)另有独立的有限差分证书，覆盖无穷多列仍须一般证明。

## 核心定理

| 问题 | 答案 | 证明 |
| --- | --- | --- |
| 固定 $P,K$ 后，所有权重需要多少模式和分数 | [一个有限列表](global-activity.md)覆盖全部 $z\ge0$。只有最短下降模式的首个保留奇数列可能需要无界串长。切换点至多有一个聚点 | [组合与解析证明](global-tail.md) · [复核](verify_global_activity.py) |
| 任意权重和截断，何时每个充分长的串长都严格对数凹 | [一条奇数列决定答案](envelope-eventual.md)。临界权重是否包含只切换一次，前三个奇数分界为 19、109、757 | [逐列 Lean](../Lean/Patterns/EventualSwitch.lean) · [分界点](../Lean/Patterns/EventualExamples.lean) · 解析一致性 |
| 每个充分大串长的最坏位置 | 任意有界闭权重区间，[至多五个候选](eventual-minimum.md)给出全部最小点。[任意实目标的权重判据](eventual-targets.md)也至多比较五个根 | 解析证明与密度证书 · [整数计算器](eventual_bound.py) · [复核](verify_eventual.py) |
| 两项公式能同时适用于全部截断的最大权重 | [精确临界点](envelope-endpoint.md)为四次方程的唯一正根 $\zeta=4.413436023838113\ldots$。直到临界点，每个有限位置严格高于本列极限 | [单位区间的 Lean 证明](../Lean/Patterns/EnvelopeUnit.lean) · [任意超临界权重的 Lean 反例](../Lean/Patterns/EndpointQuartic.lean) |
| 任意截断的最优值及严格界 | $0\le z\le9/2$ 时给出[全部最优值与取等条件](envelope-endpoint.md)。仅当 $P=1,\ K=2,3,\ z>\zeta$ 时有限取等 | [插入引理](endpoint-insertion.md) · [整数证书](verify_envelope_endpoint.py) · [精确计算器](sharp_bound.py) · [小目标的独立证明](envelope-low.md) |
| 任意无界串长子集与权重区间 | $0\le l\le u\le9/2$ 时的[最小值、所有逼近序列及稀疏切换](envelope-extremizers.md)。只需取上端 $u$，例外中至多比较两个保留串长 | [第 3 列的权重单调性](../Lean/Patterns/EndpointWeight.lean)和[截断最小值](../Lean/Patterns/EndpointTail.lean)有 Lean 证明 |
| 给定实代数权重的任意截断 | [有限归约](envelope-effective.md)给出包括负下确界的精确算法，有理权重的最优值必为有理数 | [有效尾部估计](envelope-tail.md) · [单列求解器](verify_envelope_minimum.py) |
| 紧权重区间内需要多少个串长 | [无穷次切换](envelope-steps.md)。截断 2 或 3，权重从 4.5 下降到临界值时，最坏串长从 283 起逐个增加 | [分离证明](envelope-separation.md) · [有理证书](verify_envelope_steps.py) · [第 3 列的 Lean 证明](../Lean/Patterns/ThresholdSwitches.lean) |
| 任意正权重，哪种长度最先失效 | [统一极值定理](envelope.md)在充分大截断下给出所有非负最优常数。最坏情形依次为列极限、长模式、最短模式 | [解析证明](envelope-finite.md) · [有理区间证书](verify_envelope_shape.py) |
| 原题在任意截断下的最优常数 | 首个保留奇数为 $j$ 时，答案为 $1-j/F_{j+3}^2$ | [解析证明](../main-theorem.md#all-cutoffs) · [Lean](../Lean/Patterns/CutoffOptimal.lean) |
| 额外模式长至少三、$0\le z\le1$ | 四种方向的跨串长最优常数都只需比较第 $K,K+1$ 列的极限 | [四方向公式](uniform.md) · [Lean](../Lean/Patterns/StripFamily.lean) |
| 卷积何时保留幂次归一化后的对数凹性 | 两端阶乘幂的可行范围恰为 $[0,1]^2$ | [证明](power-convolution.md) · [Lean](../Lean/Patterns/ConvPowerSharp.lean) |
| Johnson 后向比猜想，全支撑 | [局部卷积与离散单调性的两种证明](johnson.md)。后向比一阶差的下界按 $(1/c+1/d)^{-1}$ 合并 | [两份 Lean 证明](../Lean/Patterns/ConvJohnson.lean) |
| 何时有限位置能低于所有列极限 | 固定正权重、截断充分大时，允许这种情形的最短额外模式长为 16 | [极限函数的 Lean 分界](../Lean/Patterns/DensitySharp.lean) · [有限位置的解析证明](density.md) |
| 目标 $0\le\eta<1$ 时允许哪些正权重 | 方向和额外长度固定、截断充分大时，可行权重恰为一个开区间 | [解析证明](activity.md) · [独立核对](verify_activity.py) |

### 当模式长度也参与优化

固定 $P\ge1$，允许所有 $p=a+b-2\ge P$ 及四方向。令 $j$ 为首个不小于 $K$ 的奇数，$C_0=1,C_1=P,C_{i+2}=PC_{i+1}+zC_i$。取 $0\le z\le\zeta$，其中 $4\zeta^4-10\zeta^3-30\zeta^2-16\zeta-3=0$，则

$$
 \inf G=\min\left\{\frac{K+1}{K+2},\ \frac{j+1}{j+2}
       \left(1-\frac{(j+1)z^j}{C_j^2}\right)\right\}.
$$

任意 $z\ge0$ 时此式仍是固定列极限的下确界。对大权重，有限串可先达到目标。给定充分大的 $K$，可用[三个约束](envelope-finite.md)判定 $G>\eta$ 对全部位置是否成立。对连续密度，$P=1$ 时首先达到 $1,1/2,1/4$ 的额外长度分别为 $57,138,398$。对于普通严格对数凹性，最先失效的是最短的下降模式配 $10$。[全部极值与两次转换](envelope-phases.md) · [所有逼近序列，$z\le1$](envelope-extremizers.md)

## 1. 三种截然不同的最坏情形

| 模式集合 | $\inf G$，$K=1$ | 在哪里得到 |
|---|---:|---|
| $10,011$ | $8/9$ | 固定 $k=1$，令 $n\to\infty$ |
| $10,011,0111$ | $500025/528529$ | 仅在 $n=29,k=2$ 取到 |
| $10,001,011$ | $-\infty$ | 固定 $k=1$，已经没有有限下界 |

这三行说明了为什么需要不同的证明。第一行的主项是 Fibonacci 数，第二行每个固定正列的极限都是 1，却有有限位置比 1 小。第三行里 $001$ 和 $011$ 各自都能与 $10$ 组成第一行的模型，同时计数却从 $n=5$ 起就在第一列失去普通对数凹性。

一个边界上的细节也很重要。对末位为 1 的串，
$$
N_{10}+N_{00}=N_0-\mathbf1_{\{\text{首位为 }0\}}.
$$
左边数的是第二位到末位之间的零。例如 $01$ 的左边为 0。故 $n\ge2$ 时该模型的计数是 $2\binom{n-2}{k}$。若改用 $01,00$，则等于全部零的个数，才得到 $\binom{n-1}{k}$。下文始终保留首尾条件。

## 2. 一个额外模式下的统一公式

基础模式取 $10$ 或 $01$，额外模式取 $0^a1^b$ 或 $1^a0^b$，其中 $a,b\ge1$，$p=a+b-2\ge1$。每个额外命中还可以乘权 $z\in[0,1]$。置
$$
f_0=0,\quad f_1=1,\quad f_{i+2}=p f_{i+1}+z f_i,\qquad
C_r=f_{r+1}+\epsilon f_r,\quad d_r=(-z)^{r-1}[\epsilon(p+\epsilon)-z].
$$
由下表选择参数，令 $s=k+e$，$\widehat G=(s+1)G/(k+1)$。

| 基础 | 额外方向 | $r$ | $e$ | $\epsilon$ | 额外长度 3、$z=1$ 时的 $\inf G$ |
|---|---|---:|---:|---:|---:|
| $10$ | 上升 | $k+1$ | 0 | 1 | $8/9$ |
| $01$ | 下降 | $k$ | 0 | 1 | $7/9$ |
| $01$ | 上升 | $k$ | 0 | 0 | $0$ |
| $10$ | 下降 | $k$ | 1 | 0 | $-2/3$ |

[四方向定理](pattern-families.md)及其[加权铺砖证明](weighted-kernel.md)给出
$$
G_{n,k}>g_k=\frac{k+1}{s+1}\left(1+\frac{s\,d_r}{C_r^2}\right),
\qquad \boxed{\displaystyle \inf_{n,\ k\ge K}G_{n,k}=\min(g_K,g_{K+1}).}
$$
有限位置不取等。原始的 $10,011$ 对应 $p=z=1$，从而在第一个不小于 $K$ 的奇数 $j$ 得到 $1-j/F_{j+3}^2$。在第三行，下确界为零仍允许所有有限位置都严格对数凹。

**两个模式的全长定理。** [统一证明](uniform.md)将任意模式长度、四种方向、区间 $0\le z\le1$ 内的实权重与任意正截断合在一起。[Lean 定理](../Lean/Patterns/StripFamily.lean)直接从逐字匹配开始，证明每个正计数位置都有
$$
C_r^2(s+1)b_{n,k-1}b_{n,k+1}<sC_{r-1}C_{r+1}b_{n,k}^2.
$$
这等价于 $s!\,b_{n,k}/C_r$ 严格对数凹。取 $p=1,z=1$ 的第一类，$C_{k+1}=F_{k+3}$，前三个不同的常数是 $8/9,61/64,436/441$。改取 $p=3$，即 $10$ 配 $00111$ 等四种切分，前两项变成 $166/169,20155/20164$。

**模式本身也允许变化时。** 令 $x=z(p+1-z)/(p(p+1)+z)^2$。截断 $K=1$ 时四类的最佳常数依次为
$$
1-x,\qquad 1-2x,\qquad 1-\frac{z}{p^2},\qquad \frac23\left(1-\frac{2z}{p^2}\right).
$$
若只知道 $p\ge P\ge1$、$0\le z\le u\le1$，允许四个方向和任意切分，则
$$
\boxed{\inf G_{n,k}=\frac23\left(1-\frac{2u}{P^2}\right).}
$$
[极小模型](../Lean/Patterns/StripFloor.lean)恰为第四类、$z=u$，且 $p=P$ 或 $u=0$。删去任意有限个串长不改变下确界。例如额外模式至少四位时，所有正计数位置都有 $G>1/3$，此常数最优。

**何时失去普通对数凹性。** [反转分类](../Lean/Patterns/StripRows.lean)与[取等分类](../Lean/Patterns/StripEquality.lean)表明，在正计数位置只有 $10$ 配 $100$ 或 $110$、$k=1$、$n\ge9$ 时才可能发生。临界权重为
$$
z_n=\frac12+\frac{3(n^2-2n-1)}{n(n-1)(n-3)}.
$$
$z=z_n$ 时取等，$z>z_n$ 时反转。比如 $n=9$ 时 $z_9=67/72$。

- [单次变号](weighted-transition.md)说明每个固定列与阈值 1 的比较。原始模型的首个失效串长在奇数列依次为 $25,158,1076,7390,50720,\ldots$，见[精确取整](exact-transition.md)。$n=25,k=1$ 恰好取等。
- 多个额外模式也可能与一个模式有相同的联合计数。例如 $01$ 配 $11101,1001,11000$ 的最优常数仍为 $7/9$。见[等价判据](equivalence.md)和[按游程数检查的算法](run-criterion.md)。

**固定两列，改变串长。** 额外模式长度至少为 5 时，按上表的四个方向依次取 $D_n=2n-1,2n-1,2n+1,2n$。在任意两列和任意长度尾部，矩阵 $b_{n,k}/\binom{D_n}{k}^{\alpha}$ 的二阶子式全非负，当且仅当 $\alpha\le1$。临界值时有精确的比值上确界。三阶子式可能为负，例如 $10,00001111$ 的第 $6,7,8$ 行、第 $0,1,2$ 列在 $z>28/87$ 时即为负。见[二阶子式与插入余量](dimer.md)。

### 权重大于 1 后怎样选列

固定 $p,z>0$。对每个正截断 $K$，[双模式正权重定理](positive-pairs.md)给出**先取固定列极限再取最小值**的严格范围。对原缩放和次数缩放，都只须比较 $K,K+1,K+2,K+3$。若 $K\ge3$、$p\ge3$ 或两模式起始位相同，前两列就够了。例取 $10,011,\ z=20,\ K=1$，第 4 列极限为 $-2121359/758641$，比前三列都小。

**如果权重随截断一起增长呢？** 对[三位额外模式](hermite.md)，要求 $G>\eta$，其中 $0\le\eta<1$ 固定。两模式起始位相同时，临界权重约为 $1.01164517K$，起始位不同时约为 $1.71860318K$。原题 $10,011$ 对应后一种，取最早保留偶数 $k_*$，第一个取等的串长为 $3k_*/2+11$。这个结论用于充分大的 $K$。

[任意长度的权重定理](activity.md)给出全部正权重的范围。额外长度从 4 起，临界权重通常按 $K^2/\log^2 K$ 增长。长度至少为 16 且要求的间隙超过该长度的临界值时，临界权重收敛到有限数。两种情形都只要检查一列的至多两个串长。这里的列与串长由连续方程和取整规则给出，仍要求截断充分大。

一个不用渐近估计的例子是额外长度 4、$K=256$、$z=5220$。每个保留分数的列极限都大于 $0.18$，而四种方向在串长 701 时各有一个位置 $G<-0.07$。[精确复核](verify_activity.py)只用整数判定这些符号。

**什么时候有限串反而更差？** [大截断的完整分类](density.md)给出一个反例。额外模式长 57，$z=1\,200\,000$，四种方向都有 $G_{3552,301}<0.9962$，但每列 $k\ge301$ 的固定列极限都大于 0.9963。固定权重后，额外长度不超过 15 时最终仍由固定列决定。从长度 16 起，超过临界权重后，最差位置是第一列 $K$ 的一个或两个有限串长。跨全部长度的最小临界权重在 1,187,190.198 和 1,187,190.207 之间，唯一出现在长度 57。Lean 从重叠命中的字面计数证明了密度函数的长度分界，最优串长和临界权重排序用解析证明及有理区间证书。

普通严格对数凹性的分界可以完整写出。令 $Z_s(p)$ 为大于 $p+1$ 的唯一实根，
$$
 [p^2(p+1)+(2p+1)z]^2=s z^2(z-p-1).
$$

| 方向 | 每一充分长的行都严格对数凹的充要条件 | 临界列 |
|---|---|---:|
| I | $z\le Z_2(p)$ | 2 |
| II，$p=1$ | $z\le Z_3(1)$ | 3 |
| II，$p\ge2$ | $z\le(p+1)(p+2)$ | 1 |
| III | $z\le p^2$ | 1 |
| IV | $z\le p^2/2$ | 1 |

其中 $10,00111$ 的临界权重恰为 36。临界列的极限为零，有限长度的一阶修正为正。超出表中范围后，每一充分长的行都有严格反例。

阶乘加权的条件更强。要使 $\widehat G>1$ 从某一行、某一列起处处成立，正权重只能是 $z=p+1$，且方向为 I 或 II。$p=1$ 时，这个条件已经足够。从第一行起，每个正支撑位置都严格大于 1，任意正截断的最佳常数都是 1。

## 3. 多重命中改变了结论

对于 $10,011,0111$ 等 [16 组嵌套三模式](triple-sharp.md)，单位权重下的最优常数都在**有限串长**取到。四种首尾条件下，未截断的最坏列都是 2。[任意截断](triple-cutoffs.md)还给出了全部例外和选择串长的算法。当 $K\to\infty$，
$$
\min_{n,\ k\ge K}G_{n,k}\to0.991819019\ldots,\qquad
n_{\min}=55.220276\ldots\,K+O(1).
$$

如果只问一行里有多少个正列满足 $G\le1$，沿嵌套链增加一个模式就可能改变增长阶。下表取单位权重。

| 模式 | 失效列数 |
|---|---|
| $10,011$ | $\log n/(4\log\varphi)+O(1)$，$\varphi=(1+\sqrt5)/2$ |
| $10,011,0111$ | $0.0397125903820069\ldots\,n+O(1)$ |
| $10,011,0111,01111,\ldots,01^q$，$q\ge4$ | 每个串长均为 0 |

第一行见[低列展开和变号规律](edge-laws.md)。第二行有[带权分界](triple-phase.md)，临界权重为 $(\sqrt7-1)/2$。第三行见[全长分类和全部截断公式](chains-uniform.md)。可让 $q$ 随 $n$ 改变。对每个固定 $q\ge4$ 和固定额外命中权重 $0<z\le1$，另有[充分长时的结论](chains.md)。

**命中权重超过 1 会怎样？** 每个额外命中乘 $z>0$，模式数 $q$ 固定。[加权分类](weighted-caps.md)给出的下表判定是否存在截断 $K_0$，使每个串长、全部 $k\ge K_0$ 都有 $\widehat G>1$。

| 模式数 | 充要条件 | 阈值如何出现 |
|---|---|---|
| $q=3$ | $z\le(\sqrt7-1)/2$ | 低分数端 |
| $q=4$ | $z<1.34896834719741984\ldots$ | 在密度 $0.053188905405215\ldots$ 处相切，临界值本身失效 |
| $q\ge5$ | $z\le3/2$ | 低分数端，等号处的二阶项为正 |

在[四模式的临界权重](cap-window.md)，除了至多一个固定低列，失效位置形成一段宽度为 $\Theta(\sqrt n)$ 的连续区间。比如 $10,011,0111,01111$ 的失效列数为 $2d_{\mathrm I}\sqrt n+O(1)$，其中 $2d_{\mathrm I}\approx0.281841949$，有界余项的极限分布是三角分布。临界权重和临界密度都是 36 次代数数。对充分大的截断 $K$，全体串长上的最小值在第 $K$ 列取得，最坏串长唯一。结论附解析证明与精确计算。

**完整分类。** 从 $(1,1)$ 起，每一步任选一个坐标加 1，直到得到 $q-1$ 个额外模式的游程长度对。取单位权重和第 2 节的四个方向及 $e$。那么 $(k+e)!\,b_{n,k}$ 在每一行的支撑内部都严格对数凹，当且仅当 $q=1$ 或 $q\ge4$。对 $q\ge4$，任意正截断 $K$ 的最优常数为
$$
\inf\widehat G=1,\qquad\inf G=(K+1)/(K+1+e).
$$
例如第三个方向等价于抛公平硬币 $n-1$ 次，每个连续零段最多计 $q$ 个零。其分数就是 $N_0-N_{0^{q+1}}$。两个例外 $q=2,3$ 分别在 4 次和 6 次抛币时就有反例。

## 4. 多条串分别计分再相加

**卷积及参考。** [Liu 引理 A.1](https://arxiv.org/pdf/2610.06338v1#page=49)已含等指数充分性。分开取幂可调整两个坐标因子得到。注意区分 [Wang–Yeh 端点、实偏移、标量与逐系数结论](convolution-prior.md)的假设。[局部不等式](local-convolution.md)给出 [Johnson 在全支撑下的调和界](johnson.md)，也可由离散 Efron 单调性直接推出。两种推导均已形式化。[局部式的调和平均加强](local-comparison.md)有两份解析证明。[区间局部化及 Turán 递推](PRIOR_ART.md#references)为已有工具。去掉区间端点并匹配 Bessel 参数，回答了 Yu 问题的特定情形。

只在每条串内部计分，各自长度、类型都可以不同。写 $R_k=b_{k-1}b_{k+1}/b_k^2$。[逐系数卷积定理](convolution.md)及其 [Lean 证明](convolution-lean.md)给出一条合并法则。若各分量在正支撑上满足 $(k+s_i+1)(1-R_k)\ge c$，其中 $s_i\ge0$，$0\le c\le1$，那么独立和仍满足同一不等式，偏移变为 $\sum s_i$。把每项不等式的差除以中项平方前的系数，则独立和的余量至少为各分量余量的卷积。例如先删掉每条 Fibonacci 串的零分，再把 $m$ 条串相加，总分 $k\ge m+1$ 时有 $G>61/64$。

如果知道每条串各列的相邻比值，[局部卷积定理](local-convolution.md)还能使用上下两列各自的拆分概率。比如两条长度都是 400 的 Fibonacci 串，在总分 3 处可保证 $G>0.99135976$，实际为 $0.9914494500\ldots$。这个证明也给出一条适用于任意有限非负行的[双端定理](power-convolution.md)。对区间支撑，乘以 $(i!)^\alpha((M-i)!)^\beta$ 后的对数凹性对所有输入都能在卷积下保留，恰好要求 $(\alpha,\beta)\in[0,1]^2$。这里 $M$ 为容量，等幂时相当于除以 $\binom Mi^\alpha$。

也可以指定参考序列来控制相邻比。若两个正的有限参考 $F,G$ 的正反向相邻比都凸，所有相对于它们对数凹的输入在卷积后的逐列最佳界，只需让 $F_i$ 乘 $t^i$ 并保持 $G$ 不变，对所有 $t>0$ 作[单参数检验](tilts.md)。输入原本允许截断到任意区间。若要求输出相对于 $F*G$ 对数凹，还有一条无需凸性的必要条件。把常数项归一到 1 后，容量为 $m,n$ 的生成多项式必须满足 $F(X)^n=G(X)^m$。

[无限参考的判别与分类](bessel.md)进一步覆盖 $F_i=t^i/(i!(a)_i)$、$G_i=s^i/(i!(b)_i)$，其中 $(a)_i$ 为上升阶乘。对任意相对对数凹的输入，卷积相对于 $F*G$ 对数凹，当且仅当 $a=b\ge3/2$ 且 $t=s$。同一参考在阈值以下时，只需第二列就能构造反例。临界参考与奇数阶乘的倒数只相差一个等比因子。

[两条串的最优结果](parity.md)给出一个能确定全部逼近方式的例子。每条串任选 $01$ 或 $10$ 计分。截断为 1 时，按 $01+01,01+10,10+10$ 的顺序，最佳常数分别为 $4/3,5/4,6/5$。混合时计 $01$ 与计 $10$ 的最坏长度比为 $1/\sqrt5$。任意截断 $K$ 都由第 $K$ 列决定，常数严格增至 2。除两条都计 $10$ 外，最坏短长比随 $K$ 增大渐近于 $0.59983932\ldots/K$。

若只对**总分**设下限，单串的低分仍会影响答案。对 $10,011$，三条长 400 的串在总分 4 处已有 $G<436/441$。允许条数、长度都自由选择时，
$$
\inf_{k\ge K}G=0.97277777728\ldots-\frac{0.01340374631\ldots}{K}+O(K^{-2}).
$$
[总分截断定理](sums.md)还给出所有充分大 $K$ 的精确公式。最坏总分是 $K$，用约 $1.40382K$ 条等长串、令共同长度趋于无穷即可逼近。该定理覆盖四方向的有限类型混合，并分别处理是否允许各串独立调权。尚无使取整公式成立的显式起点。

**最多 $M$ 条，长度仍可自由选择。** 对 Fibonacci 串，固定 $M\ge2$ 时最优常数为 $1-0.02972448535\ldots(M-1)/K+O_M(K^{-2})$。这时一条串与其余每条的最佳长度比约为 $0.68094K$。当 $M,K$ 一起增大，等长与一条较长的分界在 $K=1.45381\ldots M+1.46196\ldots\sqrt M-0.51976\ldots+O(M^{-1/2})$。[条数受限定理](sums-budget.md)还给出四方向混合的统一首项及固定条数的高阶展开。

**允许 $10$ 配下降模式时。** [含第四类的定理](sums-budget-iv.md)证明，充分大 $K$、至多 $M\ge3$ 条时，最坏组合只需选一种类型的等长串。只有两条时会出现[混合更差的例子](sums-budget-pair.md)。同样计 $10,100$，允许两种额外权重 $44/49,161/256$。奇数总分最终选两条第一种，偶数总分最终两种各用一次，最佳长度比趋于 $7/8$。

**总分出现新的奇偶分界。** 对 $01$ 配 $100$ 或 $110$，单串所有正奇数列都严格高于 1。改为两条等长串相加后，单位权重下，第 7、9 列第一次低于 1 的长度分别为 246127、178726。第一条不利的奇数列反而转折更晚。[两条串定理](sums-critical.md)及其 Lean 证明给出精确权重条件。额外模式为任意下降两段时，所有充分大的固定奇数列最终低于 1，当且仅当 $p=1,\ z>3/4$。

* [条数、类型、长度比例固定](sums-fixed.md)时，合并相等指数后可决定哪些奇偶类最终低于 1，求出转折长度的渐近式，以及充分大截断的精确答案。允许四个方向混合。
* [条数与长度不限，只有第二类](sums-even.md)时，充分大的截断由最小保留偶数列决定。一条串就能逼近。只看充分大的奇数列，临界点及以下的下确界为 1，超过临界点时两条等长串可以逼近最优值。

## 5. 拿到一组新模式怎样检查

1. 能否等价替换为已知模型？[联合分布算法](equivalence.md)允许两组任意有限模式，能给出不等价的具体见证。
2. 哪些固定列会失效？当零分图的每个有环强连通分量都是单圈时，[固定列算法](fixed-column.md)可求一列在所有串长上的最优常数，并检测变号。
3. 当 $k/n$ 与支撑两端保持正距离时会怎样？[中间列判据](bulk-laws.md)用一次多项式整除检验决定单位权重下最终是否无空列且严格对数凹。对长度 2、3 的全部 4,095 个非空集合，有 3,850 组通过，178 组有中间列使 $G\to-\infty$，12 组缺失余数类，55 组得分宽度有界。
4. 中间列通过后，仍需补两端和所有较短的行。不能用有限样本代替这一步。

### 把总长度也当作变量

**文献对照。** [Zhongjia Xie 提交的同期公开稿](PRIOR_ART.md#parts)在平移每一段后给出充分方向及相应等号条件。[越界反例与尾序列逆向](../../../CONTRIBUTIONS.zh-CN.md#parts)另列。异质有限界可由 [Efron 单调性](compositions.md#efron)推出，结合[边界公式](avoidance.md#joint-runs)给出禁止命中的有限修正。另见[同步定理的适用范围](铺砖计数的对数凹性.md#synchronization)和[低列估计的鞍点推导](edge-expansion.md#saddle-comparison)。未判定发表优先权。

[加权有序拆分](compositions.md)给出一个适用于多种边界条件的工具。把 $n$ 拆成 $s$ 个正整数，分别赋权再相乘。每段的长度权重对数凹且支撑无空档时，全部拆分的平均权重 $A_s(n)$ 满足

$$
 A_s(n) A_{s+2u}(n+2v) \le A_{s+u}(n+v)^2\qquad (u\ge1,\ v\le u).
$$

三个位置都要能拆成正整数。若 $v>u$，同一个权重 $m_i=i$ 就在 $(s,n)=(u,v)$ 给出严格反例。固定总长还可精确刻画等号，任意最短段长下都成立。

## 6. 哪些结论已经通过 Lean

| 范围 | 已完成的证明 |
|---|---|
| 原问题 $10,011$ | [Lean 全部截断和最优性](../Lean/Patterns/CutoffOptimal.lean)，含 [偶数列加强界](../Lean/Patterns/EvenLimitBound.lean)及[第一列的完整变号](../Lean/Patterns/SharpWitness.lean) |
| 四个方向，任意两段长度，$0\le z\le1$ | [全部有限下界与截断最优性](../Lean/Patterns/StripFamily.lean)，含[原整数形式](../Lean/Patterns/StripOriginal.lean)、[跨类锐界](../Lean/Patterns/StripFloor.lean)、[全部反转](../Lean/Patterns/StripRows.lean)和[正计数取等](../Lean/Patterns/StripEquality.lean)。[长串范围](long-walk.md)还有[有限修正和一阶收敛速度](../Lean/Patterns/RunRate.lean) |
| 一般非负行 | [上下两列的余量界](../Lean/Patterns/ConvLocal.lean)、[两端可变参数](../Lean/Patterns/ConvProfilePair.lean)、[双指数分类](../Lean/Patterns/ConvPowerSharp.lean)和[二项式幂的充要条件](../Lean/Patterns/ConvPowerRange.lean) |
| 独立计分 | [逐系数卷积与余量下界](convolution-lean.md)，[逐串截断的最优值与固定条数的 $8/9$](../Lean/Patterns/ConvFibonacci.lean)，[总分 4 的反例](../Lean/Patterns/ConvWitness.lean)，[八组模式独立选权混合](../Lean/Patterns/WeightedMixtures.lean) |
| $z=0$，禁止额外命中 | [任意长度、四个方向](avoidance.md)的正支撑、有限余量、全部截断和下确界。原缩放下 IV 型为 $(K+1)/(K+2)$，另三型为 1 |
| 双模式，任意正权重 | [前四列的精确固定列最小值](../Lean/Patterns/WideCutoff.lean)、[换列公式](../Lean/Patterns/WideSelector.lean)、[所有固定列的符号](../Lean/Patterns/WideSigns.lean)。临界列下一项和移动列仍用解析证明 |
| 密度与临界权重 | [长度 16 的连续分界](../Lean/Patterns/DensitySharp.lean)、[步长 3 的两个精确阈值](../Lean/Patterns/HermiteSharp.lean)。从极限得到有限串的临界权重和取等位置仍用解析证明 |
| 三位额外模式的特殊正权重，及任意嵌套链的零权重 | [全长严格界与下确界](../Lean/Patterns/ResSharp.lean)、[双模式分类及任意嵌套链的零权重定理](../Lean/Patterns/ResAvoid.lean) |
| 加权有序拆分 | [斜率的充要条件](../Lean/Patterns/LengthDirection.lean)、[最短段长的等号条件](../Lean/Patterns/LengthSharp.lean)、[尾序列判别](../Lean/Patterns/LengthCharacter.lean)均已完成 |
| IV 型允许无限多种额外长度 | [十个归一化临界值与最坏长度的取整](open-length.md)。单位权重、最短额外长度为 4、截断 2 时最坏长度的主项为 $(4n)^{1/5}$。Lean 验证[单位区间阈值](../Lean/Patterns/OpenThreshold.lean)和[取整反例](../Lean/Patterns/OpenExample.lean)等，逐行最优长度渐近为解析证明 |
| 模式长度和权重都允许变化 | [区间最优常数](parameter-window.md)只查一至两个参数点。Lean 证明[选择规则](../Lean/Patterns/WindowMinimum.lean)与[字面串逼近](../Lean/Patterns/WindowWords.lean)，以及[全部有限下界与精确下确界](../Lean/Patterns/StripBox.lean) |
| 额外模式长度会改变选列吗 | [分界恰为长度 27](length-profile.md)。对充分大的截断，长度 4 至 26 只比前两列。从长度 27 起，普通计数也能跳过线性多个分数。[至多三个候选](length-growing.md)适用于长度和权重一起变化的情形，统一起点至少为 11，尚无有效上界。Lean 给出[计数](../Lean/Patterns/LongLayers.lean)、[支撑](../Lean/Patterns/LongSupport.lean)和[四个单位权重整行例子](../Lean/Patterns/LongJumps.lean) |
| 原 Fibonacci 模型每行的唯一最小列 | [逐行定理与整数公式](fibonacci-rows.md)覆盖任意截断和任意有支撑长度。奇数截断永不换列，偶数截断只换一次，[短行比较](fibonacci-middle.md)排除了提前换列。[Lean 逐行定理](../Lean/Patterns/FibTrace.lean)覆盖前 11 个截断，[舍入准则](../Lean/Patterns/FibRound.lean)适用于任意正分母 |
| 最小列能离截断多远 | [固定行四候选定理](row-profile.md)。八组长度三模式共用一个 14 次临界权重，低于它可跳过线性多个分数，恰在临界处可跳过平方根多个分数。一般结论是解析渐近，另有 [Lean 整行见证](../Lean/Patterns/TiltJumps.lean) |
| 临界值随长度如何变化 | [有限行的二阶漂移](row-critical.md)。给出取整波动的极限分布、阈值上升的自然密度和所有可能反复上升的间隔 |
| 固定串长何时换列 | [五种有限行换列](switches-finite.md)，单位权重首次换列在 9、18、62、2308 和 68，临界权重的二阶展开及有理数精确算法 |
| 最坏列会随权重变化吗 | [四个无理临界值](switches.md)，任意模式长度的严格选列规则，额外长度三的极小序列充要条件和零权重移动列 |
| 四个方向，额外长度三，$0\le z\le1$ | [Lean 全部八组的严格逐列界和任意截断下确界](../Lean/Patterns/WeightedThreeAll.lean)，[首个普通对数凹反例的精确取整](weighted-three.md) |
| 四个方向，额外长度至少五，比较不同串长 | [临界指数和任意长度尾部](../Lean/Patterns/DimerSharp.lean)，[上确界](../Lean/Patterns/DimerLimits.lean)，[三阶反例](../Lean/Patterns/DimerThird.lean)，[正列插入余量](../Lean/Patterns/DimerLiteral.lean) |
| 四个方向，额外长度四，$0\le z\le1$ | [12 组的有限严格界与任意截断](weighted-four.md)，[两种缩放的下确界](../Lean/Patterns/FourFamily.lean)，[固定权重下的共同最佳常数与 20 组反转判据](../Lean/Patterns/FourClass.lean) |
| $10,001,011$ | [Lean 证明第一列失效当且仅当 $n\ge5$，并且下无界](../Lean/Patterns/Multiple.lean) |
| [任意嵌套阈值](nested-lean.md) | [联合等分布](../Lean/Patterns/NestedTransfer.lean)。至少两个额外模式时，允许长度跳级，[固定列极限及排除更大的常数](../Lean/Patterns/NestedLimit.lean) |
| 逐级链 | [精确支撑](../Lean/Patterns/NestedSupport.lean)、[截断零游程等价](../Lean/Patterns/CappedRuns.lean)、[单模式全部截断](../Lean/Patterns/NestedBase.lean)、[两、三模式的八个反例和三模式的最小位置取值](../Lean/Patterns/NestedEval.lean) |
| 逐级链，$q\ge3$，固定任意正权重 | [精确分类](weighted-caps.md)、[四模式临界点与取整](cap-window.md)。解析推导配合[区间证书](triple/weighted_cap.py)、[代数次数](triple/cap_degree.py)和[逐字测试](triple/cap_checks.py)，尚未在 Lean 中形式化 |
| 两串转移 | [任意截断](../Lean/Patterns/ParityCutoff.lean)、[逼近判别](../Lean/Patterns/ParityRigidity.lean)与[大截断](../Lean/Patterns/ParityRate.lean) |
| 无限参考 | [有限延拓](../Lean/Patterns/TiltTail.lean)、[Bessel 分界点](../Lean/Patterns/BesselThreshold.lean)和[双参数分类](../Lean/Patterns/BesselPair.lean) |
| 相对对数凹 | [单参数判别](tilts.md)、[区间反例](../Lean/Patterns/TiltNecessity.lean)、[条件均值](../Lean/Patterns/TiltMean.lean)及[卷积幂限制](../Lean/Patterns/TiltPowers.lean) |
| 两条等长串，基础 $01$ 与下降两段 | [固定列卷积首项](../Lean/Patterns/ConvLeading.lean)、[临界权重](../Lean/Patterns/ConvDownLimit.lean)、[单位权重有限转折](../Lean/Patterns/ConvDownWords.lean)、[第 7 列的极限和奇数列分类](../Lean/Patterns/ConvDownUnit.lean) |
| 其他多模式替换、三模式的全局下界与截断、$q\ge4$ 的全长严格不等式、一般判据、独立和的大截断渐近最优性 | 解析证明和可重建的整数或有理数计算，未在 Lean 中形式化 |

[文献及贡献边界](PRIOR_ART.md) · [英文导读](README.md) · [公理清单](../Lean/Audit.lean)

## 7. 复现

[按主题查找 Lean 测试](../Lean/README.md#tests) · [统一入口](../Lean/Patterns.lean)

在本目录运行。Python 3.10 或更新版本，Python 部分只用标准库。[积分核验器](fibonacci-integrals.md)另需支持 128 位整数的 GNU C++17 编译器。Lean 和 Mathlib 固定为 4.28.0。

~~~sh
set -e
python3 ../verify.py
python3 check_proof.py
python3 check_extensions.py
python3 verify_sums.py --cutoff 100
python3 verify_sum_even.py
python3 verify_sum_fixed.py
python3 verify_sum_budget.py --score 105 --budget 64
python3 verify_budget_series.py
python3 verify_budget_iv.py
python3 triple/columns.py --model 2 --cutoff 5
python3 bulk_test.py 01 001 101
cd ../Lean
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Patterns/*.lean | sort -u)
lake build
for test in *Test.lean
do
  lake env lean "$test"
done
lake env lean Audit.lean
~~~

[持续集成](../../../.github/workflows/verify.yml)逐项核对[清单中每条 Lean 声明的公理依赖](../Lean/Audit.lean)。整数验证和 Lean 公理审计分别执行。
