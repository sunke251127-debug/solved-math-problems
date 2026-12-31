# 双区间定理中哪些步骤已经过 Lean 验证？

[English](Axis.md) · [全参数证明](../two-run/critical-function/25-axis.md) · [离散差分证明](../two-run/critical-function/04-discrete.zh-CN.md) · [全部 Lean 结果](README.md) · [复算](#check)

**已经证明。** 有效集闭、包含 $[0,1]$。若首个保留奇数列 $j>P$，则长串给出唯一的临界根 $W$，所有 $z>W$ 都严格失效。对每个 $P$，判断哪一奇数列的一阶修正最先变号，只需比较相邻列。在 $P=2$ 的方向 IV，第 5 列可一直验证到根本身，覆盖全部有限串长与三种拆分。

**仍需外部证明。** [双区间定理](../two-run/critical-function/25-axis.md)的全参数结论还要用短串估计、长模式子族分类和严格区间计算。Lean 已从这些局部假设推出第 2 节的交集公式和区间数上界。下文把假设与无条件定理分列。

**Lean 证明稿，验证待核。** 证明覆盖 $K\ge10^{18}$ 的[所有起点](#uniform-cutoff)，以及 [$(1,1)$](#first-ray) 和 [$(2,1)$](#second-ray) 的整条非负射线。剩余范围为 $1\le K<10^{18}$、$P\ge1$、$P\ge3\ \lor\ K\ge2$。

**怎样核验新稿。** [大截断证明稿](#large-cutoff)用到[两根的衰减](#root-decay)、[积分误差](#outer-track)和[单格比例下界](#negative-ratio)。请在 [PR #10](https://github.com/sunke251127-debug/solved-math-problems/pull/10/checks) 核对同一提交的编译、示例与公理审计结果。

**只想核对区间数？** [恢复点判据](LocalAxis.zh-CN.md)给出另一条条件归约。给定正确的串长检验表后，每个候选权重只需查该点和左侧的一个有理数。[连续密度与有限列](Bulk.zh-CN.md)解释哪些尾部估计保证存在这样的表。

<a name="model"></a>

## 从二进制串到有效集

串长 $n\ge1$，末位为 1。基本模式为 $10$ 或 $01$，额外模式为 $1^a0^b$ 或 $0^a1^b$，$a,b\ge1$。所有出现均计分，允许重叠。额外模式出现 $h$ 次的串权重为 $z^h$。记按得分 $k$ 汇总的权重为 $b_{n,k}$，令 $p=a+b-2\ge P,\ k\ge K$。只要求中心 $b_{n,k}>0$，邻列沿用原始计数。

$$
G=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right).
$$

令 $j$ 是不小于 $K$ 的首个奇数，$x=z/P^2$，$Q_i=(i+1)/(i+2)$。参照由两项取小，

$$
C_0=C_1=1,\quad C_{i+2}=C_{i+1}+x C_i,\qquad
D=\min\left\{Q_K,Q_j\left(1-\frac{(j+1)x^j}{C_j^2}\right)\right\}.
$$

[AxisCenter](Patterns/AxisCenter.lean) 中 `Center.a`、`Center.b` 各比文中的指数小 1。`base = start = true` 表示方向 IV，即 $10$ 与 $1^a0^b$。`reference P K z` 表示 $D$，`valid P K` 表示有效集 $E$。定义用 `IsGLB` 写明 $D$ 是所有合法有限中心的最大下界。用实数 `sInf` 改写时须保留有下界这一条件。

| 问题 | 已证结论 | 入口 |
|---|---|---|
| 为什么逐一验证有限中心就够了？ | 任意大于 $D$ 的数，都会被某个固定列的所有充分长串严格突破。故有效当且仅当每个中心都满足 $G\ge D$ | [`Patterns.Weighted.Axis.sharp_tail`](Patterns/AxisWords.lean) · [`Patterns.Weighted.Axis.valid_iff`](Patterns/AxisWords.lean) |
| 零权重会改变支撑吗？ | 对 $p\ge2$，三列均正等价于一个与权重无关的整数不等式。对全部 $P,K$，严格反例在邻域内仍有效 | [`Patterns.Weighted.Axis.Center.three_iff`](Patterns/AxisFamilies.lean) · [`Patterns.Weighted.Axis.witness_open`](Patterns/AxisClosed.lean) |
| 区间的端点需要补入吗？ | $[0,1]\subseteq E$ 且 $E$ 闭。要出现第三段，必须出现失效、成立、失效、成立四个递增权重 | [`Patterns.Weighted.Axis.unit_valid`](Patterns/AxisWords.lean) · [`Patterns.Weighted.Axis.valid_closed`](Patterns/AxisClosed.lean) · [`Patterns.Weighted.Axis.valid_shape_iff`](Patterns/AxisShape.lean) |

## 一阶根与整数计算

固定方向 IV、$p=P$ 和奇数列 $j$。令列极限为 $g$，一阶项为 $d_j$。

$$
n(G_{n,j}-g)\longrightarrow(j+1-g)d_j(P,z).
$$

| 已证结论 | 入口 |
|---|---|
| 从加权串计数得到极限。$d_j$ 随原权重严格递减，有唯一正根当且仅当 $j>P$ | [`Patterns.Weighted.Axis.first_limit`](Patterns/AxisRatio.lean) · [`Patterns.Weighted.Axis.root_iff`](Patterns/AxisRoot.lean) |
| 对首个保留奇数列，若 $j>P$，每种最短拆分在 $z>W$ 时都在所有充分大串长上给出严格反例。$j\le P$ 时这一项不给有限上界 | [`Patterns.Weighted.Axis.endpoint`](Patterns/AxisFailure.lean) · [`Patterns.Weighted.Axis.cap_unbounded`](Patterns/AxisFailure.lean) |
| 最小根存在。其余列只需检查左右相邻奇数列。严格比较保证最优列唯一 | [`Patterns.Weighted.Axis.first_exists`](Patterns/AxisMinimum.lean) · [`Patterns.Weighted.Axis.sole_iff`](Patterns/AxisMinimum.lean) |
| 用 4 个整数符号证明根区间和唯一最优列。[25 组数据](../two-run/critical-function/verification/critical.txt)已由内核重算 | [`Patterns.Weighted.Axis.IntegerTest.correct`](Patterns/AxisInteger.lean) · [`Patterns.Weighted.Axis.IntegerTest.certify`](Patterns/AxisBracket.lean) · [`Patterns.Weighted.Axis.IntegerTest.table_correct`](Patterns/AxisTable.lean) |

这里的最小根只比较方向 IV 的长串一阶修正。对一般 $P$，它不能直接给出[全体有限中心的共同端点](../two-run/critical-function/03-window-full.md)。[无并列的通用证明](../two-run/critical-function/04-rigidity.md)另用消元和有限区间计算。

<a name="fifth"></a>

## 端点实例，$P=2$ 的第 5 列

对 $10$ 配 $1000$、$1100$ 或 $1110$，第 5 列的一阶项在下式唯一正根 $t$ 处消失，

$$
9t^7-120t^6-5328t^5-37376t^4-123392t^3-215040t^2-188416t-65536=0.
$$

[根的有理包围](Patterns/FifthRoot.lean)是 $34.40365248857920037<t<34.40365248857920038$。在 $n\ge12$ 时，[三列计数](Patterns/FifthWords.lean)代入 $G$，清分母并取 $x=n-12$。最高次项相消，$x^{11}$ 项在根处消失，余项在 $x,z,35-z$ 中系数非负且常数项严格正。[多项式证书](Patterns/FifthCertificate.lean)证明严格性。更短的正中心右邻为零。

* [`Patterns.Weighted.Fifth.tail_iff`](Patterns/FifthEndpoint.lean) 给出任意串长下限 $N$ 的精确结论。在 $0\le z\le t$ 时，该列的最大下界为列极限，没有有限串长取等。$z>t$ 时，所有充分长串都严格低于该极限。
* [`Patterns.Weighted.Fifth.columns_iff`](Patterns/FifthOptimal.lean) 判定每个固定奇数列最终严格高于各自极限的范围。长度下限可以依赖列号。
* [`Patterns.Weighted.Fifth.failure`](Patterns/FifthRoot.lean) 排除 $K=4,5$ 时 $t$ 以上的权重。要证明全体模式在 $t$ 及以下同时成立，仍需[其他列和方向的比较](../two-run/critical-function/01-zeta2.md)。

下一步见[第 5 列的最优串长与切换速度](Fifth.zh-CN.md)。

<a name="band"></a>

## 如果有第三段，就有三处接触

固定 $P,K\ge1$，记不小于 $K$ 的第一个奇数为 $j$。只检查 $K\le k\le J$ 的全部正中心，成立集记为 $E_J$。模式长度和串长均无上限。取 $J\ge j$，则 $E$ 的每个有效权重也在 $E_J$ 内。

**等价判据。** 若 $E$ 超过两段，则可固定两个权重 $b,d\in E$，使每个足够大的 $J$ 都有
$$
                  1<u\le b\le v<w\le d.
$$
这三处标记 $u,v,w$ 都属于 $E_J$。在 $u,w$ 紧左侧以及 $v$ 紧右侧，得分范围内有比较失效。每处都能选出一个有限中心，在该点及紧邻的失效侧始终取到整段得分的最小值。中心允许随位置和 $J$ 改变。三处权重均为代数数，所选得分[至少为四](Patterns/AxisBandScores.lean)。允许 $u=v$，从而覆盖单点。

**为什么能固定两个权重？** 在原问题中取依次失效、通过、失效、通过的 $a<b<x<d$。两个有限违例在增大上限后仍在。[得分范围的成立集闭](Patterns/AxisBandClosed.lean)，于是可取 $a$ 后的首次通过、$x$ 前的末次通过以及 $x$ 后的首次通过。后面还有通过点，保证所需失效侧仍在一阶许可范围内。由其[有限表](Ray.zh-CN.md)及有理函数比较的单侧稳定性得到 [`Patterns.Weighted.AxisBand.minimizing`](Patterns/AxisBandEdge.lean)，进而得到 [`Patterns.Weighted.AxisBand.persist`](Patterns/AxisBandTriple.lean)。

反向只需有一个这样的 $J$。在 $u$ 紧左侧和 $v$ 到 $d$ 之间各取一次失效，与两个**不限得分**的通过点合在一起即违反四点判据，见 [`Patterns.Weighted.AxisBand.criterion`](Patterns/AxisBandUniversal.lean)。要完成双区间猜想，还需排除这种构型。两个权重仅在当前得分范围内通过不足以推出原问题的反例。

<a name="slope"></a>

### 前两处接触的导数次序

记 $T_c(z)=-zG_c'(z)$，$S(z)=-z\,dO_j(z/P^2)/dz$。在恢复点 $u$，所选中心与参照相等，在紧左侧更低。离开点 $v$ 的同一比较在右侧成立。只要一条光滑分支在接触点等于参照，就可用它做比较，得到以下[单侧约束](Patterns/AxisBandContact.lean)。换支处两行都适用。

| 生效分支 | $u$ 处恢复 | $v$ 处离开 |
|---|---|---|
| 常数支 | $T_i(u)\le0$ | $T_m(v)\ge0$ |
| 奇数支 | $T_i(u)\le S(u)$ | $T_m(v)\ge S(v)$ |

**下降速率为什么递增？** 令 $j=2r+1$，$x=z/P^2>0$，$y=1/x$，$A_r(y)=y^r C_{2r+1}(1/y)$。[相邻项比值](Patterns/AxisBandFactor.lean)满足 $F_0=2+y$ 和 $F_{r+1}=2+y-1/F_r$。各项为正且递增，导数非增。因此 $L_r=A_r'/A_r$ 为非负非增函数之和。对[倒数变量下的损失](Patterns/AxisBandResponse.lean)求导得到
$$
 S(z)=Q_j(j+1)\frac{x+2L_r(y)}{A_r(y)^2}.
$$
随 $z$ 增大，分子严格增大，分母非增，得到 [`Patterns.Weighted.AxisBand.drop_strict`](Patterns/AxisBandOdd.lean)。由 $yL_r(y)\le r$ 还有 $S\le j(Q_j-O_j)$。常数支生效时必有 $S\le j(Q_j-Q_K)<1/4$，见 [`Patterns.Weighted.AxisBand.switch_bound`](Patterns/AxisBandSwitch.lean)。

若 $u\le v$，便有 $T_i(u)\le T_m(v)$。若 $u<v$ 且 $T_i(u)>0$，则恢复时奇数支已严格生效，此后两中心的斜率不等式严格成立。[`Patterns.Weighted.AxisBand.necessary`](Patterns/AxisBandOrder.lean) 同时保留两处固定的全局有效权重和这些限制。还须对实际串计数排除这种次序。

<a name="moments"></a>

### 用串计数复查斜率

固定中心及三列均正的权重 $z>0$。在每个得分列中，让额外模式命中 $h$ 次的串按正比于 $z^h$ 的概率出现。得分 $i$ 时命中次数的均值和方差记为 $a_i,V_i$。写 $\delta^2 a=a_{k-1}+a_{k+1}-2a_k$，方差同理。[逐项微分](Patterns/AxisBandMoment.lean)给出 $z b_i'=a_i b_i$，[均值的导数](Patterns/AxisBandMean.lean)给出 $z a_i'=V_i$，所以
$$
 T=(k+1-G)\delta^2 a,\qquad
 zT'=(k+1-G)\big((\delta^2 a)^2+\delta^2 V\big).
$$
见 [`Patterns.Weighted.AxisBand.gap_deriv`](Patterns/AxisBandGap.lean) 与 [`Patterns.Weighted.AxisBand.tilt_deriv`](Patterns/AxisBandCurvature.lean)。接触时必然三列均正且 $G=D$。离开点要求 $\delta^2 a\ge0$，常数支上的恢复点要求 $\delta^2 a\le0$。[合并检验](Patterns/AxisBandSlopes.lean)允许两处得分不同。

**普通导数的次序。** 令 $E=x^j/C_j(x)^2$、$\mu=xE'/E$。由[倒数变量的计算](Patterns/AxisBandGrowth.lean)，除了 $1\le\mu\le j$，还有 $x\mu'\ge1-\mu$ 和 $x(xE')'\ge E(\mu^2-\mu+1)$。因此 $j\ge3$ 时 $E'$ 严格递增。将各支的接触比较分别除以对应权重得 $G_m'(v)\le G_i'(u)$。若 $K\ge2$、$u<v$ 且 $G_i'(u)<0$，则严格，见 [`Patterns.Weighted.AxisBand.Edge.ordinary_strict`](Patterns/AxisBandOrdinary.lean)。

<a name="shorter"></a>

### 用较短的串计算导数

记 $b_{n,i}$ 为长度 $n$、得分 $i$ 的计数，方向和两段长度固定。[计数递推](Patterns/AxisFlowBoundary.lean)里少一个槽位的边界项记为 $F_{n,i}$。方向 I 取 $\rho=1$，其余取 $\rho=0$。扣除边界项后，普通单块的加权总数为
$$
 U_{n,i}=(i+\rho)b_{n,i}-2zb'_{n,i}-F_{n,i}.
$$
当 $z\ge0$ 时它非负。标记一个双块，再将[相隔一个块长的导数相减](Patterns/AxisFlowDifference.lean)，得到 $b'_{n+p,i+1}-b'_{n,i+1}=U_{n,i}$。从长度 $1$ 到 $p$，这个导数为零。正权重下若相应计数为正，逐次相加即得
$$
 a_{i+1}=\frac{z}{b_{n,i+1}}\sum_{1\le l\le (n-1)/p}U_{n-lp,i}.
$$
[`Patterns.Weighted.AxisFlow.mean_sum`](Patterns/AxisFlowShares.lean) 按长度递增次序求和。对 $k\ge2$ 且三列均正的中心，将公式代入 $T$ 中的三个均值即可。各均值都是非负项之和，二阶差分的符号仍需另证。

<a name="first-hit"></a>

### 中心列必须允许一次额外命中

记 $d$ 为次数偏移，$\rho$ 为行偏移，$e$ 为边界指示量。本小节另记 $T=2k+d+\rho$。若 $p\ge8$、$z\ge0$ 且 $G\le D$，[`Patterns.Weighted.AxisFlow.first_hit`](Patterns/AxisFlowFirst.lean) 给出 $[z]b_{n,k}>0$。这个系数为正的精确长度条件为
$$
 2\le k+\rho,\qquad
 n\ge T+p-2+e\,\mathbf1_{k+\rho=2}.
$$
无论取等还是严格违反下界都适用，无需预设长度最优。若 $z>0$，[`Patterns.Weighted.AxisFlow.shorter_witness`](Patterns/AxisFlowPositive.lean) 还给出较低得分的普通单块和中的一个严格正项。

**为何能排除常数中心列？** 只有一个槽时，参照和间隙都是仿射函数，检验零点和充分大的权重就够了。槽数更多时，要么三列都为常数，要么只有较低得分列可变。后一情形的剩余长度 $b=n-T\in\{p-4,p-3\}$，且 $G(z)=G(0)-sz$。[二项式比较](Patterns/AxisFlowSpeed.lean)和[截距估计](Patterns/AxisFlowHeight.lean)给出
$$
 s(k+3)p^2<4,\qquad s(k+3)p^2(b+3)<48,\qquad
 G(0)>1+\frac{4k(k+4)}{(k+3)(b+3)}.
$$
第一式控制[奇数支上界直线](Patterns/SlopeReference.lean)平移量之后的斜率。后两式保证平移量以内间隙大于一。[`Patterns.Weighted.AxisFlow.no_flat`](Patterns/AxisFlowNoFlat.lean) 将其合并，适用于所有 $P,K\ge1$。

<a name="length-minor"></a>

### 四位和五位模式的全权重长度比较

固定 $p=2,3$、拆分和两种模式各自的方向。对 $z\ge0$，[`Patterns.Weighted.AxisFlow.length_minor`](Patterns/AxisFlowLengthMinor.lean) 给出
$$
 b_{u,k}b_{n,k+1}\le b_{n,k}b_{u,k+1}\qquad(1\le n\le u,\quad k\ge0).
$$
所以分母为正时，$b_{n,k+1}/b_{n,k}$ 随串长单调不减。第一步证明[一对槽的长度对数凹性](Patterns/AxisFlowPairKernels.lean)，再用[路径多项式的分解](Patterns/AxisFlowRegular.lean)处理任意多个槽，最后加入[首槽的边界修正](Patterns/AxisFlowTileOrder.lean)。

为比较同一长度的三个得分，记 $Y_i$ 为有 $c$ 个自由部件的 $i$ 槽计数，令 $T_i(c,N)=Y_i(N)^2-Y_{i-1}(N)Y_{i+1}(N)$。把二重和中两个平移的次序配对，得到 [`Patterns.Weighted.AxisFlow.descend_many`](Patterns/AxisFlowDescent.lean)，
$$
 T_i(c,N)\ge z^{2m} T_{i-2m}(c+2m,N-mp),\qquad 0\le2m<i.
$$
移位后若长度为负，对应计数取零。这样可以将行列式下界归约到一槽或两槽的情形。

<a name="first-short"></a>

### 为什么首个截断只需考虑至少六位的额外模式

固定 $p=2,3$、$k\ge4$ 和 $z\ge1$。对任意串长和方向，[`Patterns.Weighted.AxisFlow.short_bound`](Patterns/AxisFlowShort.lean) 给出
$$
 G\ge-\frac{2z}{3}.
$$
移走 $m$ 对槽后，[计算双块的位置数](Patterns/AxisFlowSurvive.lean)，得到剩余计数加上 $m$ 份以普通块结尾的项。[剩一槽时](Patterns/AxisFlowOddSlots.lean)用平方界即可。[剩两槽时](Patterns/AxisFlowEvenSlots.lean)，首槽标记可能产生额外损失。当 $m=1,2$ 时，在首个需要检验的长度作[八次整数比较](Patterns/AxisFlowPrefix.lean)，再用[长度顺序](Patterns/AxisFlowPropagate.lean)把估计推广到任意更大长度。当 $m\ge3$ 时，平方界已经足够。

在 $P=K=1$ 时，参照 $2/3-4z/3$ 在 $z>1$ 上严格更低。单位区间、前三个得分和 $p=1$ 分别已有证明。因此 [`Patterns.Weighted.AxisBand.six_iff`](Patterns/AxisBandSix.lean) 将有效性判据缩小到 $p\ge4,\ k\ge4$、三列正支撑、$2k+p\le n+4$。

<a name="first-window"></a>

### 有效权重区间和有限的模式长度范围

取 $P=K=1$。[`Patterns.Weighted.AxisBand.first_window`](Patterns/AxisBandFirstWindow.lean) 给出 $[0,5/4]\subseteq E(1,1)$。即使在右端点，每个正支撑的有限中心也都严格超过参照。

对 $p\ge4$，记普通块、双块的生成函数分别为 $A$、$B$，令 $H=A^2+tB$，其中 $t\ge0$。任取 $t$，[除一处以外的相邻子式](Patterns/AxisFlowCrest.lean)都非负。剩余一个恰为
$$
 H_{p+1}^2-H_pH_{p+2}=\frac{(p-1)(p-2)}{12}\big(p(p-1)-2(p-3)t\big).
$$
路径分解所用的参数在 $0\le t\le4z$ 内。因此 [`Patterns.Weighted.AxisFlow.regular_iff`](Patterns/AxisFlowThreshold.lean) 给出整族双槽核的精确判据。在 $8(p-3)z\le p(p-1)$ 时，[双块替换](Patterns/AxisFlowReplacement.lean)给出 [`Patterns.Weighted.AxisFlow.regular_gap`](Patterns/AxisFlowRegularFloor.lean)，即
$$
 k^2(6p-14)G\ge-4(k+1)z.
$$
在 $k\ge4$ 时得到 $G\ge-z/8$。对整数 $p\ge4$，由 $(p-5)(p-6)\ge0$ 得到上述区间。更大权重下，[`Patterns.Weighted.AxisBand.first_window_iff`](Patterns/AxisBandFirstWindow.lean) 只保留 $p(p-1)<8(p-3)z$，从而 $p+2<8z$。得分和串长仍无上界。$p=5,6$ 时的锐性仅指双槽核的判据。

<a name="hole"></a>

## 一段失效固定一列

固定方向、拆分和得分。[列接触](Patterns/AxisBandColumn.lean)指在一阶许可范围内取等，这一列所有有支撑的串长都通过，但有一个固定串长在紧邻的某一侧失效。每个接触都满足[得分 $k\ge4$](Patterns/AxisBandScores.lean)，并在这一列的所有有支撑串长中取到最小间隙。[相邻两个串长](Patterns/AxisBandNeighbors.lean)的中间行都为正，含 $p=1$。

[`Patterns.Weighted.AxisBand.pairs`](Patterns/AxisBandHole.lean) 给出第三段的等价判据。存在两个固定权重 $b,d\in E(P,K)$，对每个足够大的 $J$ 都有
$$
  1<a<u\le b\le v<w\le d .
$$
分别固定一列在 $(a,u)$ 和 $(v,w)$ 上失效。每个内点都有该列中的某个串长失效，串长可随权重变化。每段的两端都是列接触。恢复点 $u,w$ 还通过整个得分范围的比较，并在紧左侧取到该范围的最小值。两列允许相同。

取 $v$ 时固定在 $w$ 恢复的那一列。从 $b$ 起直到 $w$ 前的最后一段失效，找该列[最后一次通过](Patterns/AxisBandResize.lean)的位置。用统一缩短结论得到在 $v$ 离开的一个有限串长。反过来，两个内部失效点和有效点 $b,d$ 就违反四点判据。这也包括 $u=b=v$。

**还须排除什么？** 现在可在 $v,w$ 固定同一模式，做[经由 $b$ 的斜率比较](Patterns/AxisBandPivot.lean)。令 $j$ 为首个奇数得分，沿用上文的 $S,T$。由 [`Patterns.Weighted.AxisBand.obstruction`](Patterns/AxisBandObstruction.lean)，反例必须满足下表末行，或者对所有足够大的 $J$ 都满足前三行中的至少一行。

| 情形 | 必要条件 |
|---|---|
| 短模式 | 在 $d$ 或之前有 $p<55$ 的恢复点。 |
| 下降慢 | 在恢复点 $u\le b$ 有 $p\ge55$、$u\le2000P^2$、$S(u)<3/100$ 和 $T_i(u)<3/100$。 |
| 下降快 | 取在 $w$ 恢复的列，在离开点 $v\ge b$ 有 $p\ge55$、$S(v)>1/4$ 和 $T_m(v)>1/4$。 |
| 中间区域有效 | $S(b)\le1/4$，并且 $S(b)\ge3/100$ 或 $b>2000P^2$。 |

末行涉及全部得分，在某些截断下确实可能成立。

**当 $P\ge55$、$K\ge278$ 时**，[整段失效](Bulk.zh-CN.md#strip)排除了末行。首行由模式长度下限直接排除。由 [`Patterns.Weighted.AxisPressure.remaining`](Patterns/AxisPressureCases.lean)，其余两种检验中必有同一种对所有足够大的 $J$ 成立。由同一个有效点 $b$ 决定是哪一种。下降慢对应 $b<506P^2$，下降快对应 $b>756P^2$。[解析证明](../two-run/critical-function/10-axis.md)排除了这两类接触。Lean 中仍需无条件排除它们。

<a name="high"></a>

### 任意起点在高截断下的分隔区间

记 $M=\max(P,55)$，假设 $K\ge278$ 且 $(P\ge55\ \text{or}\ PK\ge45000)$。对下列区间中的每个 $z$，
$$
 [506M^2,756M^2]
$$
[`Patterns.Weighted.AxisPressure.full_strip`](Patterns/AxisPressureOffsetStrip.lean) 给出 $p=M$、得分任意高的有限违例。因此整个闭区间都失效。在 $P<55$ 时，违例使用 $p=55$，参照仍使用 $z/P^2$。这两个参数不能互换。

对较小起点，取 $a=1513/P$、$m=j+1$。[幂次估计](Patterns/AxisPressureOffsetPower.lean)
$$
 \frac{a}{a+1}\le(1599/1600)^P,\qquad m^2(1599/1600)^{Pm}<1/500
$$
和[奇数列损失公式](Patterns/AxisPressureOffsetLoss.lean)给出 $S<1/100$ 和 $D\ge0.98$，覆盖直至右端点的所有正权重。因此从左端点开始，第一组检验就能覆盖整段。

[`Patterns.Weighted.AxisPressure.high_separation`](Patterns/AxisPressureOffsetSeparate.lean) 表明每个正的有效权重要么在左侧且 $S<3/100$，要么在右侧且 $S>1/4$。若有三段，由 [`Patterns.Weighted.AxisPressure.high_obstruction`](Patterns/AxisPressureHigh.lean)，必有一次 $p<55$ 的恢复，或在 $p\ge55$ 出现以下两种接触之一。

| 方向 | 函数值和斜率 | 同一权重的串长比较 |
|---|---|---|
| 恢复 | $G>0.966$、$T<3/100$、$z/p^2<506$ | $G(n)\le G(n-1)$ |
| 离开 | $G<0.944$、$T>1/4$ | $G(n)\le G(n+1)$ |

两者都要求 $2k+p\le n+2$，且中心行的一次项系数为正。对任意截断，[`Patterns.Weighted.AxisPressure.negative_reference`](Patterns/AxisPressureNegative.lean) 给出 $D<0$，条件为 $k\ge124$ 和 $z/p^2\ge k^2/36$。因此非负接触必须在这个权重界以下。剩余的接触情形尚未在 Lean 中排除。

<a name="reserve"></a>

## 长串的条件方差

固定槽数 $i$、串长 $n$ 和偏移 $a$，令 $F_s$ 表示二项式阶数为 $s$ 的[加权行](Patterns/AxisFlowZone.lean)。代价为 $c$ 的铺法按自身权重乘 $\binom{n-a-c}{s}$ 加权。剩余长度 $n-a-c-s$ 的[均值和方差](Patterns/AxisFlowSpread.lean)为
$$
 H_s=(s+1)F_{s+1}/F_s,\qquad V_s=H_s(H_{s+1}+1-H_s).
$$

取共同的指标上界 $R$，要求
$$
 p\ge4,\qquad R\ge1,\qquad i,s\le R,\qquad a+(i+2R)p\le n.
$$
[`Patterns.Weighted.AxisFlow.variance_bound`](Patterns/AxisFlowInterlace.lean) 给出 $0\le V_s\le ip^2/4$，允许任意非负标记权重和边界权重。若偏移 $a+d$ 仍满足长度条件，[`Patterns.Weighted.AxisFlow.offset_bounds`](Patterns/AxisFlowInterlace.lean) 给出 $11d/12\le H_s(a)-H_s(a+d)\le d$。

归纳在以下两步间交替进行。

1. 零阶时平移一位使均值恰好下降一。更高阶用[帕斯卡恒等式](Patterns/AxisFlowDefect.lean)得到
$$
 (1-H_{s+1}(a)+H_{s+1}(a+1)) H_s(a+1)(H_s(a+1)+s+1)=(s+1)V_s(a+1).
$$
当 $s+1\le R$ 且两处偏移都满足长度条件时，用方差界及 $H_s\ge R(2p-1)$ 得下降量与一的偏差至多为 $1/12$。
2. 增加一槽时，各分支均值介于前一步偏移为 $a+p$ 和 $a$ 时的均值之间。双槽跳跃由前一步的[交错界](Patterns/AxisFlowBranches.lean)落在同一区间。在[共同中点](Patterns/AxisFlowMixing.lean)处估计二阶矩，每一步至多增加 $p^2/4$。

<a name="diagonal"></a>

## 三个相邻行化到同一二项式阶数

把槽数 $i$ 时的行写作 $B_i^s=F_s$，暂略偏移参数。取 $1\le r,s\le R$ 且 $p\ge4$。若 $n\ge a+(r+1+2R)p$，[`Patterns.Weighted.AxisFlow.diagonal`](Patterns/AxisFlowDiagonal.lean) 给出
$$
 (s+1)B_{r-1}^{s-1} B_{r+1}^{s+1}
 <s\left(1-\frac{p}{8n}\right)B_{r-1}^s B_{r+1}^s.
$$

每个普通分支的质量至少是任一其他普通分支的[七分之三](Patterns/AxisFlowRetention.lean)。把两端的平移两两配对，[平均位移](Patterns/AxisFlowReflected.lean)至少为 $3p/10$。扣除帕斯卡修正后，跨两行的均值下降至少为 $11p/40$。改变阶数时，除去一位的变化，最多再损失 $p/7$，还剩[超过](Patterns/AxisFlowCharge.lean) $p/8$ 的下降量。

若 $n\ge a+(r+2+2R)p$，用相邻行的[比值顺序](Patterns/AxisFlowLikelihood.lean)可以得到 $r\ge3$ 时的 [Cassini 不等式](Patterns/AxisFlowCassini.lean)
$$
 D_r(a)\ge z^2 D_{r-2}(a+p),\qquad
 D_r(a)=(B_r^s)^2-B_{r-1}^s B_{r+1}^s.
$$
`deltaRow` 的指标为 $r-1$。[奇偶行的末端界](Patterns/AxisFlowDescentLong.lean)在偶行情形保留了边界权重。还需把这些末端项与参照值比较。

<a name="odd-margin"></a>

## 三行比较的余量足以抵消奇行误差

设 $p\ge55$，$r\ge279$ 为奇数，$0\le s\le r+1$，$n\ge(3r+4)p$，$x=z/p^2\le506$。此处 $n$ 已扣除方向偏移，行的初始偏移为零。[`Patterns.Weighted.AxisFlow.pay_odd`](Patterns/AxisFlowCapacity.lean) 证明
$$
 (1-p/(8n)) B_{r-1}^s B_{r+1}^s
 \le (1+E_r(x))(B_r^s)^2,\qquad E_r(x)=x^r/C_r(x)^2.
$$

取 $\alpha=1-2s/n$。普通步两两反射配对后的[平均代价](Patterns/AxisFlowHalfSum.lean)至多超过向下取整的目标一位。双槽跳跃恰好落在目标处。[逐槽归纳](Patterns/AxisFlowRounded.lean)给出
$$
 B_r^s\ge(p\alpha)^r C_r(x/\alpha^2)
 \binom{n-\lfloor rp/2\rfloor}{s}.
$$
由[整数中点对数凹性](Patterns/AxisFlowMidpoints.lean)，奇行误差中的乘积不超过同一个二项式系数的平方。同阶误差因此至多为 $E_r(x/\alpha^2)$。由于 $\alpha\ge163/165$，改变后的参数至多为 $22.3\cdot23.3$。[带平方因子的尾界](Patterns/AxisFlowExpense.lean)给出 $(r+1)^2 E_r(x/\alpha^2)\le3/2$。再用[分母单调性](Patterns/AxisFlowContraction.lean)，误差的变化量至多为 $6/n$，小于 $p/(8n)$。这里使用实际奇槽数，尚未切换到参照指标。

<a name="long-words"></a>

## 哪些长串还可能取等？

固定正整数起点 $P,K$，实际模式宽度 $p\ge P$、得分 $k\ge K$、权重 $z\ge0$。按[四方向偏移](Patterns/AxisCenter.lean)记
$$
 N=n-\epsilon,\qquad r=k+\rho,\qquad N\ge(3r+4)p.
$$
在上述长度条件下，以下各项都对四方向原始词计数给出严格比较 $G_{n,k}>D_K(z/P^2)$。

* [`Patterns.Weighted.AxisFlow.long_even`](Patterns/AxisFlowLongWords.lean) 覆盖 $r$ 为偶数且 $p\ge49$ 的情形。可能的[边界误差](Patterns/AxisFlowEvenFactor.lean)至多为 $1/(r(r+2))$，由得分归一化吸收。若阶数大于得分，则边界项为零。
* [`Patterns.Weighted.AxisFlow.wider_strict`](Patterns/AxisFlowRemaining.lean) 覆盖 $p\ge49$ 且 $p>P$ 的全部权重。只看奇数 $r$ 时，[`Patterns.Weighted.AxisFlow.wider_odd`](Patterns/AxisFlowWider.lean) 在 $p\ge4$ 就成立，因为缩小后的宽度 $p(1-2s/N)$ 仍至少为 $P$。
* [`Patterns.Weighted.AxisFlow.long_strict`](Patterns/AxisFlowLongWords.lean) 覆盖 $p\ge55$、$k\ge278$ 且 $z\le506p^2$，允许 $p=P$。

因此若 $p\ge55$、$k\ge278$ 且长串不高于参照值，则必有
$$
 p=P,\qquad r\text{ odd},\qquad z>506p^2.
$$
[`Patterns.Weighted.AxisFlow.remaining`](Patterns/AxisFlowRemaining.lean) 把这一结论用于[高截断的必要条件](#high)，排除全部长串前侧接触。较短的串、满足上述限制的长串后侧接触及小参数仍待处理。

<a name="long-cap"></a>

## 与权重无关的宽度和得分界

记 $j$ 为首个不低于 $K$ 的奇数得分。沿用上节记号，取 $N\ge(3r+4)p$，假设 $G_{n,k}\le D_K(z/P^2)$，允许任意正整数 $P,K$ 和任意 $z\ge0$。[`Patterns.Weighted.AxisFlow.long_width`](Patterns/AxisFlowLongCap.lean) 给出 $p<32(j+1)$。在 $p\ge49$ 时，[`Patterns.Weighted.AxisFlow.long_remainder`](Patterns/AxisFlowLongCap.lean) 还给出
$$
 p=P,\qquad r\text{ odd},\qquad 3P(r-j)<4(r+2),\qquad
 (r-j)N<4s(r+2).
$$
特别地，若 $r>j$，则 $N<2s(r+2)$。此范围内只有 $r=j$ 仍可能保留无界串长。

关键比较也可以单独使用。若 $j\le r$ 都为奇数且 $0\le x\le y$，[`Patterns.Weighted.AxisFlow.odd_index`](Patterns/AxisFlowOddIndex.lean) 给出
$$
 (j+2)y\le(r+2)x \quad\Longrightarrow\quad O_j(x)\le O_r(y).
$$
取[倒序奇数多项式](Patterns/AxisFlowInverseSum.lean)，在指标 $2l+1$ 时它的 $i$ 次系数为 $\binom{l+i+1}{2i+1}$。[相邻项的比值](Patterns/AxisFlowInverseStep.lean)含有 $(l+1)^2-(i+1)^2$，除以 $l+1$ 归一化后即可逐项比较。取 $y=x/(1-2s/N)^2$ 得串长上界。余下的首个奇数指标可在 $p\ge32s$ 时应用[相对损失界](Patterns/AxisFlowRelativeLoss.lean)，得到上述宽度限制。

本节只约束长串。较短的串仍需处理无界的实际得分。

<a name="long-band"></a>

## 长串接触的长度下界

沿用[长串记号](#long-cap)。设 $p\ge49$, $N\ge(3r+4)p$, $z\ge0$。对任意允许的起点和截断，若间隙不高于参照值，必有
$$
 (s-1)(p-1)(p-3)<12N,\qquad
 (r-j)(p-1)(p-3)<48(r+4).
$$
第一式见 [`Patterns.Weighted.AxisFlow.long_lower`](Patterns/AxisFlowCompensated.lean)。结合 $r>j$ 时的长度上界，得到[第二式](Patterns/AxisFlowQuadraticCap.lean)。特别地，若 $24(j+6)\le(p-1)(p-3)$，则 $r=j$。这个等式只确定槽数，仍可能有不同方向。

**单格比较为何能加强。** 对空行 $F_s(a)=\binom{N-a}{s}$，取 $u=\lfloor p/2\rfloor$, $v=p-u$。将内部偏移 $t,p-t$ 配对。由[两次帕斯卡差分](Patterns/AxisFlowBendCost.lean)，两项和比中间位置 $u,v$ 的两项和至少多
$$
 (u-t)(v-t) F_{s-2}(a+u+2).
$$
把[二次因子](Patterns/AxisFlowDisplacements.lean)对 $1\le t<p$ 求和，至少得到 $p(p-1)(p-3)/12$。当 $12N\le(s-1)(p-1)(p-3)$ 时，这足以抵消未配对的端点 $p$ 的损失。保留[中点两侧的整数位置](Patterns/AxisFlowTwinRows.lean)可保住每个单格的全部权重，[奇数行比较](Patterns/AxisFlowTwinBoost.lean)便可直接使用 $z/p^2$。

<a name="effective"></a>

## 内部偏移只抵消部分损失时

设 $p\ge4$，$r$ 为奇数，$2\le s\le r+1$ 且 $N\ge(3r+4)p$，取
$$
 B=\frac{(s-1)(p-1)(p-3)}{12N},\qquad
 u=p\left(1-\frac{(1-B)s}{2(N-rp-s)}\right).
$$
当 $B\le1$ 时有 $u>0$。记偏移为零、**同阶** $s$ 的三行计数为 $F_i$。[`Patterns.Weighted.AxisFlow.effective_odd`](Patterns/AxisFlowEffective.lean) 证明
$$
 F_{r-1}F_{r+1}\le\bigl(1+E_r(z/u^2)\bigr)F_r^2.
$$
只有比较多项式使用单格权重 $u$。实际三行仍取原权重。[均值下界](Patterns/AxisFlowFreeFloor.lean)用到最大总位移 $rp$。由[两次帕斯卡差分](Patterns/AxisFlowPascalPrice.lean)，每个[单格](Patterns/AxisFlowPartialCredit.lean)都能抵消端点估计的 $B$ 倍。回到原串计数还需要另做变阶比较。

<a name="actual-cap"></a>

## 在实际槽数处使用一次项

对任意允许的 $P,K$，设 $p\ge55$, $k\ge278$, $N\ge(3r+4)p$, $z\ge0$ 且 $G\le D$。记 $j$ 为首个不小于 $K$ 的奇得分。[`Patterns.Weighted.AxisFlow.sharp_index`](Patterns/AxisFlowSeparateIndex.lean) 给出
$$
 3(r-j)p^2<13(r+2),\qquad 200(r+1)\le201(j+1).
$$
因此 $r=j$ 或 $j\ge20(p+2)$。证明中，[单步剩余代价](Patterns/AxisFlowDebitBound.lean)满足 $2(1-u/p)p^2\le13/3$。两个指标再远一些，指标差就足以补偿[奇列极限](Patterns/AxisFlowOddIndex.lean)中自变量的变化。

记 $d_i(p,z)$ 为方向 IV 在奇得分 $i$ 的一次项。在同样条件下，[`Patterns.Weighted.AxisFlow.actual_cap`](Patterns/AxisFlowActualCap.lean) 给出
$$
 d_j(P,z)\ge0\quad\Longrightarrow\quad d_r(p,z)\ge d_j(P,z).
$$
这里已有 $p=P$。当 $j\ge50$ 且 $j\ge10(p+2)$ 时，对每个 $z\ge0$，任一更大的奇指标都能[保留非负性与下界](Patterns/AxisFlowProfileRise.lean)。证明先在[有理递推](Patterns/AxisFlowProfileFloor.lean)的下分支得到 $j\,\mathrm{lower}_j\ge11/10$，再[比较相邻指标的两侧差分](Patterns/AxisFlowProfileContract.lean)。一次项控制极限展开，仍须证明有限长度的比较。

<a name="mean-test"></a>

## 归结到一个条件均值比较

考虑 $P\ge1$, $K\ge278$ 且一次项为正的[受限接触](#tight)。取长串 $p\ge55$, $N\ge(3r+4)p$。记 $F_i^s$ 为零偏移、实际首边、二项式阶数 $s$ 的计数，取 $H_i^s=(s+1)F_i^{s+1}/F_i^s$。记 $A_i$ 为未按长度倾斜时的总质量，$C_i$ 为对应的平均耗时。[`Patterns.Weighted.AxisFlow.Tight.misses_mean`](Patterns/AxisFlowTightMean.lean) 表明长串接触要求
$$
 N(H_{r-1}^{s-1}-H_{r+1}^s)\le (C_{r+1}-C_{r-1}+1)(N-3ps/2).
$$
因此只要证明**严格反向不等式**就能排除这种情形。归约分四步。

1. 首边为零时，$\mu_i=2C_i-ip$ 是单格数的均值。对奇数 $r$，在原缩放权重处取 $T_r=\mu_r E_r/(1+E_r)$。[单格计数的卡西尼恒等式](Patterns/AxisFlowPremium.lean)给出 $T_r=2C_r-C_{r-1}-C_{r+1}$。[一次项](Patterns/AxisFlowCorrection.lean)恰为 $C_{r+1}-C_{r-1}+1-(r+1)T_r$。
2. 实际首边可能改变两端的均值。因为首边为正时必有 $s\le r$，[分离首边贡献](Patterns/AxisFlowEdgeCorrection.lean)后仍得到实际首边下的 $sT_r\le C_{r+1}-C_{r-1}+1$。
3. [低参照值检验](Patterns/AxisFlowMeanTest.lean)与[指标界](#actual-cap)给出无标记模型的 $\mu_r\le8p/5$。缩放权重超过 $10^{28}$ 时使用密度比较，低于此值时用[幂估计](Patterns/AxisFlowRootPower.lean)。
4. 在 $u=p(1-\delta)$ 处，无标记模型的[比较质量](Patterns/AxisFlowTangent.lean)至少为 $(1-\delta\mu_r)A_r$。[位移代价中的二次项](Patterns/AxisFlowQuadraticDebit.lean)给出因子 $N-3ps/2$。最后[恢复相邻两阶](Patterns/AxisFlowMeanRows.lean)，得到所述[必要不等式](Patterns/AxisFlowMeanContact.lean)。

<a name="long-exclusion"></a>

## 排除全部大宽度、高得分的长串

对**任意** $P,K\ge1$，若实际参数满足 $p\ge55$, $k\ge278$, $N\ge(3r+4)p$，则在每个有效权重处都有 $G>D$。事实上 [`Patterns.Weighted.AxisFlow.long_screen`](Patterns/AxisFlowScreen.lean) 只要求一次项非负、$z\ge0$，以及当 $P\ge55$ 且 $K\ge278$ 时，$x=z/P^2$ 满足下列检验
$$
 x<506 \quad\text{or}\quad (x>756,\ D<944/1000,\ x\ge10^{28}\Rightarrow D<1/5).
$$
若 $K<278$，仅凭[指标界](#actual-cap)就能排除这样的行。其余情形中，假设有接触就会推出 $p=P$ 与 $x>506$，所以只有第二支需要[均值比较](#mean-test)。

下面说明严格反向不等式为何成立。令 $t=ps/N\le1/4$, $d_i=C_{i+1}-C_i$, $e_i=H_i^s-H_{i+1}^s-d_i$。[单格条件比例](Patterns/AxisFlowFractionDistance.lean)控制了[均值递推](Patterns/AxisFlowChanges.lean)中的误差。每一步中，前一项误差的符号都会翻转。取 $(1+xv)v=1$, $v>0$, $L=3pt+pt^2/v$，[归纳](Patterns/AxisFlowAlternating.lean)得到偶数 $i$ 有 $e_i\ge-L$，奇数 $i$ 有 $e_i\le L$。最后一步中，较小的单格比例抵消分母 $v$。[最后两槽](Patterns/AxisFlowOddAdvance.lean)的代价至多 $4pt/5$，[变阶](Patterns/AxisFlowTightVariance.lean)的代价至多 $3pt/8$，由 $47/40<3/2$ 得到[严格余量](Patterns/AxisFlowEnough.lean)。

[`Patterns.Weighted.AxisFlow.valid_restricted`](Patterns/AxisFlowScreenRows.lean) 给出上述检验与[短串检验](#short-words)合用前后有效权重集的等式。[`Patterns.Weighted.AxisFlow.universal_restricted`](Patterns/AxisFlowScreenRows.lean) 将猜想等价地归结到缩小后的行族。实际得分仍然无上界。

<a name="tilt-length"></a>

## 一次几何倾斜给出长度比较

记 $F$ 为偏移 $a$ 上的非负线性组合，$B_s(n)$ 为 $\binom{n-a}{s}$ 的同一组合，支撑外取零。[耗时分布](Patterns/AxisFlowTiltRows.lean)可以表示四种方向。取 $s\ge256$, $9/10\le q<1$, $M=s/(1-q)$ 且 $F(q^a)>0$。只在一个长度上检验
$$
  s F\big(q^a(n-a+1/2-M)^2\big)\le(12/25)M^2 F(q^a).
$$
[`Patterns.Weighted.AxisFlow.Concentrated.length`](Patterns/AxisFlowTiltLength.lean) 给出
$$
 B_{s+2}(n) B_{s+2}(n+2)<B_{s+2}(n+1)^2.
$$
为看清倾斜的作用，令 $H(j)=q^j\binom js$, $J=\lfloor M\rfloor$, $L=s(j+1/2-M)^2/M^2$。[相邻差分](Patterns/AxisFlowTiltBoth.lean)给出 $H(j)\ge(1-5L/8)H(J)$，且 $L\ge29/50$ 时 $H(j)\le4H(J)/5$。因此 [$(L-1/2)H(j)\le(4/5)(L-12/25)H(J)$](Patterns/AxisFlowTiltTail.lean)。求和后得到[条件方差](Patterns/AxisFlowTiltConditional.lean)至多 $M^2/(2s)$。阶数 $s+1$ 的[自由均值增量](Patterns/AxisFlowTiltRise.lean)介于 $3/8$ 与 $1$ 之间。再用帕斯卡恒等式即得严格比较。对具体行族还须验证前提。

<a name="middle-length"></a>

## 每槽只预留一半宽度

首边为零，宽度 $p\ge55$，槽数 $i\le s+2$，二项式阶数 $s\ge258$ 时，[`Patterns.Weighted.AxisFlow.middle_length`](Patterns/AxisFlowGeoRange.lean) 对任意非负权重给出
$$
   100ip+47(s-2)p\le200n
   \quad\Longrightarrow\quad B_s(n)B_s(n+2)<B_s(n+1)^2 .
$$
这里槽数固定。要从长度比较推出得分比较还需要另一步论证。

在阶数 $h=s-2$ 上使用[几何检验](#tilt-length)。由[连续性](Patterns/AxisFlowGeoSolution.lean)取 $M$，使 $q=1-h/M$ 处的倾斜平均耗时加 $M$ 等于 $n+1/2$。此时 $M\ge47ph/200$。记半个宽度减去倾斜单格平均耗时为 $d$，单格耗时方差为 $w$。[路径分解](Patterns/AxisFlowGeoPath.lean)给出总方差上界
$$
   2ix^2+\ell(w+2d^2-4xd)
$$
其中 $x$ 可取任意实数，$\ell$ 是平均单格数。总平均耗时为 $ip/2-\ell d$。在 $(1+q)/(2p(1-q))\le17/40$ 时，[有理界](Patterns/AxisFlowGeoMiddle.lean)给出 $w+2d^2\le732pd/1000$，取 $x=p/10$。超过此范围时取 $x=d$，用 $w,2d^2\le p^2/12$。[合并后的上界](Patterns/AxisFlowGeoMargin.lean)为 $12M^2/(25h)$。

<a name="middle-minor"></a>

## 固定阶数时改变槽数

记 $B_i(a)$ 为槽数 $i$、偏移 $a$、固定阶数 $s$ 的行。允许首边有任意非负权重。取 $p\ge55$、$s\ge258$、$i+1\le s+2$、$a\le b$ 和 $200b+100(i+2)p+47sp\le200n$，[`Patterns.Weighted.AxisFlow.Inside.minor`](Patterns/AxisFlowInsideMinor.lean) 给出
$$
 B_i(a)B_{i+1}(b)\le B_{i+1}(a)B_i(b).
$$
首边为零时，只要两侧都有足够余量，[多一槽的均值](Patterns/AxisFlowInsideOrder.lean)就在原来偏移 $a$ 与 $a+p$ 的两个均值之间。相邻槽数的两侧比较交替推出下一步，两步只消耗 $p$。[带首边的行](Patterns/AxisFlowInsideMark.lean)是相邻两个无首边行的非负组合。

再取 $s\ge278$、$|r-s|\le1$、$3rp\le4n$、$n\le(3r+4)p$。当 $r$ 为奇数且 $x=z/p^2$ 时，[`Patterns.Weighted.AxisFlow.Central.odd`](Patterns/AxisFlowCentral.lean) 给出
$$
 B_{r-1}(0) B_{r+1}(0)\le(1+x^r/C_r(x)^2) B_r(0)^2.
$$
[逐对消去](Patterns/AxisFlowInsideDescent.lean)把可能的亏损归到两个二项式系数的乘积。[中点下界](Patterns/AxisFlowKernelRows.lean)在二项式支撑外仍然成立。要得到得分不等式还须处理阶数的变化。

<a name="middle-order"></a>

## 中段换阶时的严格余量

令 $p\ge55$、$k\ge278$、$3rp/4\le n\le(3r+4)p$，其中实际槽数为 $r$，阶数为 $s$，可用长度为 $n$。[`Patterns.Weighted.AxisFlow.Central.diagonal`](Patterns/AxisFlowCentralDiagonal.lean) 给出
$$
 (s+1)B_{r-1}^{s-1}B_{r+1}^{s+1}<sB_{r-1}^s B_{r+1}^s .
$$
上标表示二项式阶数。结合[奇数槽比较](#middle-minor)，得到 [`Patterns.Weighted.AxisFlow.central_odd`](Patterns/AxisFlowCentralGap.lean)。在此区间内，所有奇数槽行对任意非负权重和允许的起点都严格高于参考值。

记 $H,V$ 为 $r-1$ 槽、$s-1$ 阶的自由均值和方差，记 $T=\min((H+s)/s,23p/50)$。[两个方差界](Patterns/AxisFlowCentralBounds.lean)分别为 $sV\le(57/100)H(H+s)$ 与 $V\le(114/1000)sp^2$。所以[换阶损失](Patterns/AxisFlowCentralLimit.lean)至多为 $(57/100)T$。在 $s$ 阶上，可用长度每增加一个单位，均值[至少增加 $43/100$](Patterns/AxisFlowCentralRise.lean)。两步之内，[单步平均距离](Patterns/AxisFlowCentralMass.lean)均至少为 $2T/3$。

连续两个单步提供 $(43/75)T$ 的下降。一个双步能提供至少三个单步的下降量。先单后双的分支总权重[不超过](Patterns/AxisFlowCentralAdvance.lean)首步为双的分支总权重。因此双步的多余部分可以补上缺的一步，且 $43/75-57/100=1/300$。

<a name="only-short"></a>

## 任意起点下的短串归约

记实际宽度和得分为 $p$、$k$，槽数为 $r$，可用长度为 $n$。当 $p\ge55$ 且 $k\ge278$ 时，[`Patterns.Weighted.AxisFlow.central_strict`](Patterns/AxisFlowCentralStrict.lean) 对每个非负权重排除
$$
    3rp/4\le n\le(3r+4)p
$$
这一段。偶数槽留下一个首边项。平移 $p$ 个单位的代价至多为 [$(1+5/p)^p\le243$](Patterns/AxisFlowCentralBinomial.lean)。若 $z\ge5p^2$ 或首边为零，端点符号已满足要求。其余情形有 $6z/5\le p^2+z$，由[成对增长](Patterns/AxisFlowCentralPowers.lean)把误差压到 $1/(r(r+2))$ 以内。首边非零的两个方向都有这份余量。

再结合长串判据，[`Patterns.Weighted.AxisFlow.above_valid`](Patterns/AxisFlowOnlyShort.lean) 给出任意有效权重下 $4n\ge3rp$ 时的严格比较。具体地，在保留对权重本身的必要条件后，[`Patterns.Weighted.AxisFlow.valid_reduced`](Patterns/AxisFlowOnlyShortRows.lean) 在上述宽度和得分范围内只保留
$$
    4n<3rp,\qquad z/P^2<85(k+1)(j+2)
$$
的行，$j$ 是不小于 $K$ 的首个奇数。若 $P\ge55$ 且 $K\ge278$，这适用于全部行。[`Patterns.Weighted.AxisFlow.universal_reduced`](Patterns/AxisFlowOnlyShortRows.lean) 给出等价归约。短串、较小宽度与较低得分仍需处理。

<a name="short-floor"></a>

## 剩余行的串长下界

用 $L$ 表示含偏移量的原始串长。设 $z\ge0$、$k\ge2$，且某行满足 $G\le D$。对**每个**整数 $2\le t\le p$，[`Patterns.Weighted.AxisFlow.floor_of_le`](Patterns/AxisFlowShortFloor.lean) 给出
$$
    (p-t)(2k-2)<L\log\!\left(16(k+2)^2(1+z/\binom t2)\right).
$$
当 $p\ge55$、$k\ge278$ 时，取 $t=\lfloor p/4\rfloor$ 并结合上节的短串权重界。[`Patterns.Weighted.AxisFlow.above_floor`](Patterns/AxisFlowShortLog.lean) 因而得到与权重无关的必要条件
$$
    p(2k-2)<8L\log(k+2).
$$
这两条都已纳入[等价判据](Patterns/AxisFlowOnlyShortRows.lean)。

令 $x=(2k-2)/L$。两侧计数均为正时有 $0\le x\le1$。若 $px<2$，对数中的常数已够用。否则先放开单步长度上限，用[望远镜求和](Patterns/AxisFlowShortWalk.lean)控制单步过长引起的误差。每增加一个双步，就[从前 $t$ 个位置中选两个](Patterns/AxisFlowShortPair.lean)，其余位移用于几何衰减。将[有限和](Patterns/AxisFlowShortSeries.lean)与相应的普通二项式比较。若 $16(k+2)^2(1+z/\binom t2)(1-x)^{p-t}\le1$，则[二项式的两步乘积差](Patterns/AxisFlowShortMargin.lean)留下的余量足以使 [`Patterns.Weighted.AxisFlow.unit_gap`](Patterns/AxisFlowShortUnit.lean) 得到 $G>1$。

<a name="dilation"></a>

## 串长极小点怎样限制权重导数？

在正权重接触点，用 $b_i$ 表示原串长的计数，$N$ 表示扣除首边偏移后的串长，$d_i$ 表示槽数和自由阶数之和，记 $\mu_i=zb_i'/b_i$。考察 $i=k-1,k,k+1$。令
$$
    R_i=N-p\mu_i,\qquad S_i=N+1-d_i-(p-2)\mu_i.
$$
[两者都非负](Patterns/AxisFlowDilationMean.lean)。用 $q_i,v_i$ 分别表示前一串长、后一串长的计数与 $b_i$ 的比值。在首边项上加上 $p$ 倍的计数导数，导数中多一槽且初始偏移多一位，记所得量为 $J_i$。令 $E_i=pzq_i'+J_i/b_i$、$F_i=(p-2)zv_i'-J_i^+/b_i$，上标指后一串长。[`Patterns.Weighted.AxisFlow.dilate_counts`](Patterns/AxisFlowDilationWord.lean) 给出[两个精确等式](Patterns/AxisFlowDilationLaws.lean)
$$
    R_iq_i=S_i-1+E_i,\qquad S_iv_i=R_i+1+F_i.
$$

串长极小点满足 $q_{k-1}q_{k+1}\le q_k^2$，$v$ 也一样。乘上相应非负量，可得 [`Patterns.Weighted.AxisFlow.back_bound`](Patterns/AxisFlowDilationBack.lean) 和 [`Patterns.Weighted.AxisFlow.ahead_bound`](Patterns/AxisFlowDilationAhead.lean)。它们对 $B=\mu_{k-1}+\mu_{k+1}-2\mu_k$ 都是一次式，且 $-zG'=(k+1-G)B$。其中仍有 $E_i,F_i$ 的一阶与二阶得分差，得到具体斜率界还要估计这些项。

<a name="speed"></a>

## 两个斜率系数为何能除？

用 $L$ 表示原始串长，$\epsilon$ 表示首边偏移。对任意非负权重和实际得分 $k\ge132$，[`Patterns.Weighted.AxisFlow.speed_counts`](Patterns/AxisFlowSpeedCount.lean) 给出
$$
    4(L-\epsilon)\le3rp
    \quad\Longrightarrow\quad
    p\big(b_k(L+1)-b_k(L)\big)\ge(21/10)b_k(L+1).
$$
这里 $L\ge1$，$r$ 为槽数。普通步的[两次有限求和](Patterns/AxisFlowSpeedPrefix.lean)用到计数的二阶差分非负。自由部分直接[配方](Patterns/AxisFlowSpeedBase.lean)。

因此在 $4N<3rp$ 时，两个系数 $p(1-q_k)-2$、$(p-2)v_k-p$ 都[至少为 $1/10$](Patterns/AxisFlowSpeedSign.lean)。当 $p\ge2$ 时，[`Patterns.Weighted.AxisFlow.slope_range`](Patterns/AxisFlowSpeedSlope.lean) 把正权重接触点的 $-zG'$ 夹在 `lowerFall` 和 `upperFall` 之间。若 $P\ge55$、$K\ge278$ 且出现第三段，则前侧接触处的下界小于 $3/100$，或后侧接触处的上界大于 $1/4$。[`Patterns.Weighted.AxisFlow.length_witness`](Patterns/AxisFlowSpeedWitness.lean) 保留原始截断及两侧串长限制。还需分别排除这两种可能。

<a name="pair-order"></a>

## 额外命中的次数怎样随串长变化？

固定得分和朝向，以 $U_h(L)$ 表示权重次数为 $h$ 的系数，$s$ 表示自由阶数。当 $p\ge24$、$s\ge2$ 且 $L+1\le(s-1)p$ 时，[`Patterns.Weighted.AxisFlow.term_length`](Patterns/AxisFlowStairLength.lean) 给出
$$
    U_i(L+1)U_j(L)\le U_i(L)U_j(L+1)\qquad(i\le j).
$$
即使部分系数为零，乘积比较仍然成立。取正权重，若两个串长下总计数都为正，则[额外命中的平均次数](Patterns/AxisFlowStairCounts.lean)不会减少。

把两个普通步换成一个双步时，先[提出铺法数](Patterns/AxisFlowStairTerm.lean)。剩下的比较用到偏移计数及其一阶差分。两者的相邻比都递减，每步都至少损失当前值的 $1/(p+1)$。在[二次下界](Patterns/AxisFlowStairQuad.lean)中取 $y=p-u-v$，其中 $u,v\in\{1,\ldots,p\}$ 独立均匀。[二次式的均值](Patterns/AxisFlowStairAverage.lean)为
$$
    \mathbb E[y(4p-1+y)]=(p^2-24p+11)/6\ge0.
$$

特别地，假设 $k\ge12$、$4N<3rp$、$L\ge2$ 且 $p\ge24$。在正权重下，对当前计数为正的每个得分 $i\ge k-1$，[`Patterns.Weighted.AxisFlow.Below.rate_signs`](Patterns/AxisFlowStairShort.lean) 给出 $zq_i'\le0\le zv_i'$。斜率估计还需要二阶得分差的大小。

<a name="arc-slope"></a>

## 斜率能否只用整数串长来比较？

可以。在正权重且 $k\ge2$ 的接触点，取当前串长两侧的整数邻居。[`Patterns.Weighted.AxisFlow.ArcSeries.scan`](Patterns/AxisFlowArcExtract.lean) 对任意半径 $0<x<1$ 从生成函数提取实系数，
$$
  \frac1{2\pi}\int_{-\pi}^{\pi} F(xe^{it})e^{-int}\,dt = f_n x^n .
$$
[计数和标记计数](Patterns/AxisFlowArcWords.lean)使用同一圆周。乘以 $X/x$ 或 $x/X$ 就得到[前一或后一串长](Patterns/AxisFlowArcShift.lean)。后一种平移需要常数项为零，正得分保证此条件。

任取 $a>0$，令 $f_i=a^{k-i}b_i/b_k$。以 $Q_i$ 表示前一串长的计数除以 $xb_i$，或后一串长的计数乘以 $x/b_i$。记
$$
  g_i=A f_i(Q_i-1),\qquad h_i=f_i(\mu_i-u-vi)+w g_i,\qquad A>0 .
$$
提取系数时还可加入减去当前串长后的长度标记。对 $f,g,h$ 分别算中心值、缩放后的对称差与反对称差。[两种线性组合](Patterns/AxisFlowArcCollect.lean)都在积分前完成。对应的[双线性式](Patterns/AxisFlowArcCoordinates.lean)为
$$
  D(f,g)=s^2\big(f_kg_k-(f_{k-1}g_{k+1}+g_{k-1}f_{k+1})/2\big),\qquad s>0 .
$$
[`Patterns.Weighted.AxisFlow.ArcPanel.gap`](Patterns/AxisFlowArcBounds.lean) 给出 $G=(k+1)D(f,f)/s^2$。将 $-zG'$ 与下式比较，
$$
  \frac{k+1}{s^2}\left(2(h_kD(f,f)-D(f,h))
       -\frac wA(D(g,g)-g_k^2D(f,f))\right).
$$
在 $w\ge0$ 时它是[下界](Patterns/AxisFlowArcBounds.lean)，在 $w\le0$ 时是上界。只需用到乘积比较 $Q_{k-1}Q_{k+1}\le Q_k^2$。[`Patterns.Weighted.AxisFlow.arc_witness`](Patterns/AxisFlowArcWitness.lean) 用于 $P\ge55$、$K\ge278$。排除两类接触仍需给出足够强的积分数值界。

<a name="saddle"></a>

## 要检查哪一个圆周？

记可用长度 $N=n-\epsilon$，槽数为 $r$。若三个相邻得分均出现，$p\ge3$ 且 $z>0$，则[半径](Patterns/AxisFlowSaddleWord.lean)是下式在 $0<x<1$ 的唯一解，
$$
 r\,x\partial_x\log B(x,z)=N+1,\qquad
 B(x,z)=\frac{x}{1-x}\frac{S+\sqrt{S^2+4zx^p}}2,\qquad
 S=\sum_{i=1}^p x^i.
$$
方差为正保证速度严格递增。令 $e=S/\sqrt{S^2+4zx^p}$，$d=p/2-xS'/S$。若 $p\ge55$、$k\ge2$ 且 $4N<3rp$，则[位移差](Patterns/AxisFlowSaddleLoss.lean)满足 $d\ge3p/25$。

将算子 $z\partial_z-(2d)^{-1}x\partial_x$ 的系数固定在所选半径，它使[单格比例的一阶变化为零](Patterns/AxisFlowSaddleShare.lean)。记该算子作用于 $\log B$ 在半径 $y$ 处的值为 $L(y)$，并记 $\beta=-xL'(x)>0$。从 $rL(y)$ 减去 $rL(x)$ 后，分别加上 $r\beta(y/x-1)$ 或 $-r\beta(x/y-1)$。[两个表达式](Patterns/AxisFlowSaddleAdjust.lean)在 $y=x$ 处的值和一阶导数均为零。两种修正分别来自前后相邻的整数串长。

若 $P\ge55$、$K\ge278$，出现第三段必然在此半径上满足[两种数值不等式之一](Patterns/AxisFlowSaddleWitness.lean)。检验只涉及实际参数。候选还满足
$$
 (k+2)^{10}x^p>1,\qquad -p\log x<10\log(k+2).
$$
[证明](Patterns/AxisFlowSaddleLimit.lean)比较普通步与双格项的权重。若半径过小，则 $n(1-x)\le2k+3$。取密度 $(1-x)(1-x/5)$ 作二项式比较就会得到 $G>1$。仍需排除上述两种数值不等式。

<a name="wave-tail"></a>

## 可以舍去多少圆弧？

对[高截断候选](Patterns/AxisFlowSaddleRange.lean)，记中心二项式阶数为 $s$，方向偏移与首边权重为 $a,b$。以 $R$ 表示实半径 $x$ 处的正特征根，置
$$
 M=\frac{x^{a+s}}{(1-x)^{s+1}}R^r(1+b/R),\qquad
 \sigma=\sqrt{r\,\mathrm{spread}},\qquad
 U(\theta)=\frac{1-x}{|1-xe^{i\theta}|}.
$$
这里的方差是速度对半径对数的导数。九个[系数积分](Patterns/AxisFlowWaveIntegral.lean)来自计数、平移差、带标记的响应，每种取中心值及两个差分坐标。下述误差是**除以中心计数之前**的误差。

[多项式递推](Patterns/AxisFlowWaveBody.lean)适用于所有角度。两特征根不同时，可用[双根分解](Patterns/AxisFlowWaveResult.lean)把差分中的公因子提出来。[绝对值上界](Patterns/AxisFlowWaveEnvelope.lean)在两根重合时仍有效，九个被积函数的模均不超过 $76(k+3)^3M U(\theta)^{k-1}$。其中两次幂的积分由[常数项](Patterns/AxisFlowWaveWidth.lean)得 $2\pi(1-x)/(1+x)$。

保留半宽为下式的对称圆弧，
$$
 u=\min\{\pi,3\pi(1-x)/(8\sqrt{x})\}.
$$
被舍去的圆弧上有 $U(\theta)\le4/5$。对 $k\ge278$，[有理数比较](Patterns/AxisFlowWaveFifth.lean)给出 $10^{12}\cdot76(k+3)^5(4/5)^{k-3}\le1$。于是 [`Patterns.Weighted.AxisFlow.SaddlePoint.truncate`](Patterns/AxisFlowWaveSpan.lean) 给出的每个圆周平均值的改变量不超过 $3\cdot10^{-12}M/\sigma$。仍须估计中央圆弧，并给出归一化所用中心计数的下界。

<a name="centered-roots"></a>

## 中央计算可以省去哪一部分？

对[高截断候选](Patterns/AxisFlowSaddleRange.lean)，将九个圆周平均值乘以 $\sigma/M$。[消去正的中心量](Patterns/AxisFlowCoreForms.lean)后，间隙检验是二次式，斜率检验是四次式。若 $P\ge55,\ K\ge278$ 时出现第三段，则以该单位下的九个截断平均值为中心、各坐标半径为 $3\cdot10^{-12}$ 的盒内必有点满足[两种符号组合之一](Patterns/AxisFlowCoreWitness.lean)。仍须排除这些组合。

记 $\mu=(N+1)/r$、$V=\sigma^2/r$、$u=\sigma\theta$、$\rho=(1-e)/(1+e)$。把原有的两个特征根各乘以
$$
 \frac{T e^{-i\mu\theta}}{R},\qquad
 T=\frac{e^{i\theta}(1-x)}{1-xe^{i\theta}}.
$$
新根 $A,B$ 按到一的距离从近到远排序。[单格与双格的居中项](Patterns/AxisFlowPhaseMixture.lean)按各自权重相加后一次项抵消。用二阶矩可得
$$
 |A-1|+|B-1|\ge1+\rho,\qquad
 |A-1||B-1|\le (1+\rho)V\theta^2/2 .
$$
在 $k\ge278$、$|u|\le10$ 时推出[根的统一间距](Patterns/AxisFlowPhaseWindow.lean)，
$$
 |A-1|\le 2u^2/(3r),\qquad |A-B|\ge 1/2 .
$$
[按质量归一的被积函数](Patterns/AxisFlowFrameSlice.lean)精确等于两项之和。若 $e\ge1/4$，则 $|B|\le4/5$。在上述中央区间内，对九个被积函数逐点估计，[第二项](Patterns/AxisFlowSecondMain.lean)的模均至多为 $10^{-16}$。比例更小时保留两项。

第一项含有因子 $A^{r-1}$。即使得分无上界，[对数的三十项多项式](Patterns/AxisFlowFramePolynomial.lean)也给出
$$
 \left|A^{r-1}-\exp\left((r-1)(A-1)
 \sum_{j=0}^{29}\frac{(1-A)^j}{j+1}\right)\right|\le 2\cdot10^{-17}.
$$
[合并误差](Patterns/AxisFlowFrameEstimate.lean)还计入剩余振幅的模。保留圆弧上的积分仍待估计。

<a name="root-decay"></a>

## 两根的衰减

令 $S(X)=\sum_{j=1}^p X^j$，$Z=e^{-ip\theta/2}S(X)/S(x)$。将原方程的根乘以同一相位，再除以实半径处的正根，得到 $Y$。[旋转后的方程](Patterns/AxisFlowEllipseRotate.lean)与[模平方的损失估计](Patterns/AxisFlowEllipseComplex.lean)给出
$$
 Y^2=(1-\rho)ZY+\rho,\qquad
 1-|Y|^2\ge e\left(1-|Z|^2+(1-e^2)(\Im Z)^2\right).
$$
虚部项保留了两种铺法之间的方差。配对长度 $j$ 和 $p-j$ 得到[虚部绝对值的下界](Patterns/AxisFlowEllipseImaginary.lean)。取[两个独立长度](Patterns/AxisFlowEllipsePairs.lean)的相位差，对余弦取平均得到单格内部的方差。再加上自由几何项，当 $p|\theta|\le2\pi$ 时，无论 $L=A$ 还是 $L=B$，均有
$$
 |L|^2\left(1+V\left(\frac{\sin(p|\theta|/2)}{p/2}\right)^2\right)\le1 .
$$
[此界](Patterns/AxisFlowEllipseWindow.lean)在重根处也成立。当 $k\ge278$、$p|\theta|\le2$ 且 $|u|\ge10$ 时，再用[与得分无关的幂估计](Patterns/AxisFlowEllipseUniform.lean)得到
$$
 |L|^{r-1}(u/10)^{46}\le5\cdot10^{-14}.
$$
[最后一式](Patterns/AxisFlowEllipseOutside.lean)只估计根的幂。其余振幅和角度范围仍须另外控制。

<a name="outer-track"></a>

## 九个读数的一段积分误差

在高截断候选的鞍点范围内，记 $u=\sigma\theta$、$a=p/\sqrt V$、$b=\sigma\,\mathrm{waveSpan}(x)$。保留圆弧上的每个归一化读数都精确等于
$$
 \frac1\pi\int_0^b f(u)\,du,\qquad b\ge18 .
$$
这里 $f$ 是角度 $u/\sigma$ 对应读数的实部。[共轭对称性](Patterns/AxisFlowTrackMirror.lean)来自实系数级数，因此[积分换元](Patterns/AxisFlowTrackIntegral.lean)不依赖根的连续选取。

当 $p|\theta|\le2$ 时，把原方程的两根 $U,W$ 按模长从大到小排序。令 $R$、$D_0$ 分别是零角度的正根和两根之差。[旋转后两根](Patterns/AxisFlowBranchOrder.lean)的实部异号，得到[间距](Patterns/AxisFlowBranchBounds.lean)和[变化量](Patterns/AxisFlowBranchTurn.lean)的界
$$
 |U-W|\ge D_0/2,\qquad
 \max(|U-R|,|U-W-D_0|)\le p|\theta|R .
$$
在斜率项中，普通步和自由步的一次项与串长平移项抵消。[剩余标记](Patterns/AxisFlowMarkCancel.lean)的模不超过 $18u^2$。较大根的[九个振幅](Patterns/AxisFlowMarkCeiling.lean)均不超过
$$
 2(1+2a|u|)^2(18u^2+74+15a|u|).
$$

设 $e\ge1/4$，令 $v=\max(10,\min(b,2\sigma/p))$。在这段区间有正长度时，[另一根](Patterns/AxisFlowBranchRetain.lean)的逐点贡献至多为 $10^{-13}/(k+3)$。[积分估计](Patterns/AxisFlowTrackShoulder.lean)为
$$
 \left|\int_{10}^v f(u)\,du\right|
 \le 5\cdot10^{-14}\left(1+\frac{20}{41}(1+20a)^2(1874+150a)\right).
$$
当 $a\le10$ 时，[只保留](Patterns/AxisFlowTrackCut.lean) $[0,10]$ 和 $[v,b]$，计入原截断后每个归一化读数的误差至多为 $1.1\cdot10^{-6}$。这两段积分以及较小单格比例的情形仍待估计。

<a name="large-circle"></a>

## 大得分时只需一段有限区间积分

沿用上文的高截断鞍点条件。记密度函数值为 $H=\mu^2/V$，并记 $Q=p^2(1-x)^2/x$ 与 $U(\theta)=(1-x)/\lvert1-xe^{i\theta}\rvert$。[倾斜上界](Patterns/AxisFlowOuterScale.lean)给出 $Q^{11}\le55^{22}(k+2)^2$。当 $k\ge5\,000\,000$ 时，故有 $Q^2\le512(k+3)$。在角度 $2/p$ 处，[弦长估计](Patterns/AxisFlowOuterCosine.lean)给出 $U(2/p)^2(1+3.9/Q)\le1$。把步数分为 [200 组](Patterns/AxisFlowOuterFast.lean)，得到
$$
 10^{12}\cdot76(k+3)^5 U(2/p)^{k-3}\le1 .
$$
对**任意**单格比例，[积分截到](Patterns/AxisFlowOuterLimit.lean) $2\sigma/p$ 时每个读数误差至多 $3\cdot10^{-12}$。若 $e\ge1/4$ 且 $a\le10$，[积分截到十](Patterns/AxisFlowOuterCenter.lean)的总误差至多为 $1.1\cdot10^{-6}$。

对三个计数坐标，大得分时只需另加 $e\ge1/4$。[积分截到十的误差](Patterns/AxisFlowFocusRead.lean)各自至多为 $23\cdot10^{-12}(1+H)$。记中心和曲率的被积函数为 $f_0,f_2$。邻列计数的[算术平均值估计](Patterns/AxisFlowFocusArithmetic.lean)给出以下[必要条件](Patterns/AxisFlowFocusSigned.lean)
$$
 \int_0^{10}\big(2f_2(u)-qf_0(u)\big)\,du
 \le69\cdot10^{-12}(1+H)\pi .
$$
全部候选都可以取 $q=1$，若 $G<0.944$ 还可以取 $q=0.948$。下一节给出一段范围内的积分下界。

<a name="profile-test"></a>

## 大得分下能排除哪些接触？

对满足 $k\ge10^{18}$、$e\ge1/4$ 的[候选鞍点](Patterns/AxisFlowSaddleRange.lean)，[密度界](Patterns/AxisFlowBellGap.lean)给出
$$
 H<1.0073,\qquad G<0.944\ \Longrightarrow\ H<0.9514 .
$$
这里 $H=\mu^2/V$ 取实际鞍点的值。当 $H\ge0.0073$ 时还有 $G>(H-0.0073)Q_k$。但在 $e\le0.41$ 时，[直接估计](Patterns/AxisFlowBellLower.lean)给出 $H\ge1.01$。因此可以[排除整段](Patterns/AxisFlowBellExclude.lean) $1/4\le e\le0.41$。这些界直接适用于整数得分，无需求极限。

**误差推导。** 记 $h=p\theta$，$u=\sigma\theta$，$v=u^2/r$。[倾斜估计](Patterns/AxisFlowBellThreshold.lean)给出 $400000p\le\sigma$。在 $0\le u\le10$ 上，[主根](Patterns/AxisFlowBellRoot.lean)满足 $\lvert A-1+v/2\rvert\le8hv$。对[两个幂之差](Patterns/AxisFlowBellPower.lean)逐项相消，可保留高斯衰减。当 $0\le q\le1$ 时，[带符号的被积函数](Patterns/AxisFlowBellPoint.lean)与
$$
 \frac{1+e}{2}(Hu^2-q)\exp(-u^2/2)
$$
的绝对误差至多为
$$
 \frac{1+H}{400000}(18u^4+50u^2+20)u\exp(-u^2/3)+3\cdot10^{-16}.
$$
其中[多项式与高斯函数之积](Patterns/AxisFlowBellPrimitive.lean)的积分至多为 $741$。当 $H\ge q$ 时，[近似式的积分](Patterns/AxisFlowBellIntegral.lean)至少为 $25(H-q)/48-H/10^5$。结合 $G\le qQ_k$ 的计数判据，得到 $H<q+0.0073$。

下一节在相同得分范围内去掉单格比例的下界。

<a name="negative-ratio"></a>

## 单格比例最低可以多小？

对于 $k\ge10^{18}$ 的[候选鞍点](Patterns/AxisFlowSaddleRange.lean)，新稿给出
$$
 e>0.41,\qquad H<1.0073,\qquad G<0.944\ \Longrightarrow\ H<0.9514 .
$$
因此在 $P\ge55$、$K\ge10^{18}$ 时，[`Patterns.Weighted.AxisFlow.thin_wide`](Patterns/AxisFlowThinProfile.lean) 把可能的反例限制到这类鞍点。这里单格比例下界由推导给出。下文先排除 $e\le1/4$，再用[上一节的估计](#profile-test)完成这一步。

**保留两条根。** 记完整的归一化中心计数和曲率为 $M,C$，槽数为 $r$，首个不小于 $k$ 的奇数为 $j$。令 $\eta=(1+1.9e)^{1-r}$。在 $0\le p\theta\le0.01$ 上，[两条根的幂](Patterns/AxisFlowThinBoth.lean)满足 $\lvert B\rvert^{r-1}\le\eta\lvert A\rvert^{r-1}$。即使两根的模彼此接近，这个比较也能保留单格比例的影响。取
$$
 L=\frac{1+e}{2}\int_0^{10}\exp(-u^2/2)\,du,\qquad
 E(g,y)=0.005(1+g)+1.005y,
$$
[两个积分估计](Patterns/AxisFlowThinApproximation.lean)给出
$$
 \lvert\pi M-L\rvert\le L E(0,\eta),\qquad
 \lvert 2\pi C-LH\rvert\le L E(H,4r\eta).
$$

**利用奇数列。** 当 $e\le0.01$ 时，按指数 $i,p-i$ 配对可得 $ze^2/p^2$ 的[下界](Patterns/AxisFlowThinWeight.lean)为 $0.55$，因此可以[选取](Patterns/AxisFlowThinChoice.lean) $w=(1+1.4e)^{-j-1}\ge1.02\eta$。其余情形取 $w=0$，利用 $r\eta\le0.001$。计数必须满足[线性不等式](Patterns/AxisFlowThinFull.lean)
$$
 (1-w)2C+\big(4(r-1)w-1.1\big)M\le0 .
$$
当 $H\ge1.2$ 时，[同一表达式的下界](Patterns/AxisFlowThinMargin.lean)严格为正。但在 $e\le1/4$ 时，[直接估计](Patterns/AxisFlowThinLower.lean)给出 $H\ge1.3$，因此不可能。

编译与公理审计待核。其余比例进入[斜率比较](#slope-errors)，较低得分也仍需处理。

<a name="radial"></a>

## 宽度与斜率主项

设 $p\ge55$、$k\ge10^{18}$，并满足[鞍点范围](Patterns/AxisFlowSaddleRange.lean)中的其余条件。记 $a=1/[p(1-x)]$，$b=1/p$，$q=x^p/(1-x^p)$，$d=1/2-a+q$。按 $p$ 和 $p^2$ 分别归一化速度和方差，得到
$$
 v=a(a-b),\quad s=v-q(1+q),\quad A=v+es,\quad f=e(1-e^2),
 \qquad m=a+1/2-ed,\quad V_0=A+fd^2 .
$$
由[差值恒等式](Patterns/AxisFlowRadialDifference.lean)
$$
 m^2-V_0=a+(1/2-ed)^2+e\big((ed)^2-1/4\big)+(1+e)ab
$$
及 $H=m^2/V_0<1.0073$，得 $a<0.09$、$d>0.41$。[尾项估计](Patterns/AxisFlowRadialTail.lean)给出 $300q(1+q)(1+2q)\le v$。若 $z/p^2<506$，再由[权重恒等式与截断幂的估计](Patterns/AxisFlowRadialBand.lean)得到 $a>0.055$ 和 $e>1/2$。

定义
$$
 B=\frac{(1+e)(2a-b)v-eq(1+q)(1+2q)-2fds}{2d},
 \qquad T=\frac{HA}{dm}-\frac{HB}{V_0}.
$$
[主项的界](Patterns/AxisFlowRadialLower.lean)为 $T<0.165$，若 $z/p^2<506$，还有 $T>0.0029$。这里估计的是代数式 $T$。[积分估计](#large-cutoff)把它与有限行的斜率联系起来。Lean 编译与公理审计待核。

<a name="slope-errors"></a>

## 反例要求多大的单侧误差？

对 $P\ge1$、$K\ge90000$ 及 $0<z\le506\max(P,55)^2$，首个保留奇数列的[参照下降率](Patterns/AxisFlowPreciseEntrance.lean)小于 $10^{-12}$。将奇数列标加一后分成两半，两次幂均落在[带二次因子的幂估计](Patterns/AxisFlowPreciseDrop.lean)范围内。

当 $K\ge10^{18}$ 时，[`Patterns.Weighted.AxisFlow.precise_witness`](Patterns/AxisFlowPreciseWitness.lean) 把第三个分支归约到两类情形。要么存在实际参数 $p<55$ 的接触，要么有一个鞍点满足以下两行之一。这里 $L$ 和 $R$ 是[误差定义](Patterns/AxisFlowPreciseContact.lean)中有限行给出的两个斜率界。
$$
 \begin{aligned}
 z/p^2<506,\quad L<10^{-12},\quad T-L&>0.0028,\\
 G<0.944,\quad R>1/4,\quad R-T&>0.085 .
 \end{aligned}
$$
若 $P\ge55$，[`Patterns.Weighted.AxisFlow.precise_wide`](Patterns/AxisFlowPreciseWitness.lean) 排除了小参数接触。[最后一步](#large-cutoff)处理两种误差。归约待编译。

**归一化。** 只把移动项乘以 $\sqrt V/p$，四次式的系数相应改为 $\pm\beta/V$，[有限行斜率](Patterns/AxisFlowSlopeScale.lean)保持不变。对同一范围的候选，[频率界](Patterns/AxisFlowSlopeFrequency.lean)为
$$
 p/\sigma\le1/4000000,\qquad z/p^2<506\ \Longrightarrow\ p/\sigma\le1/100000000 .
$$

<a name="slope-tolerance"></a>

## 九个积分量需要多高的精度？

记 $g=\mu/\sqrt V$、$h=\beta/\sqrt V$、$o=\pm1$ 及 $D=(p^2B-o\beta)/(2V)$。表中三行依次表示计数、归一化的移动项和微分项。九个读数共用同一个实数倍数。

$$
 \begin{array}{c|ccc}
  &\mathrm{mid}&\mathrm{curv}&\mathrm{skew}\\\hline
  F&1&g^2/2&0\\
  G&0&0&-og\\
  H&D&3g^2D/2-gh&0
 \end{array}
$$

当 $10^{-10}\le E\le1/100$ 时，若九个读数的绝对误差都不超过 $E$，则[斜率误差](Patterns/AxisFlowSlopeStability.lean)不超过 $7E$。先将[四次式中的两个差值](Patterns/AxisFlowSlopeBlocks.lean)分解，消去共同的质量项，再估计误差。中心计数至少为 $0.99$，因而可以控制分母的四次幂。

对 $P\ge55$、$K\ge10^{18}$，[反例条件](Patterns/AxisFlowSlopeObstruction.lean)要求至少一个坐标误差在前段超过 $1/2500$，或在后段超过 $1/100$。[中央积分界](#large-cutoff)同时处理两种情形。编译与公理审计待核。

[外圈积分估计](Patterns/AxisFlowSlopeCentral.lean)把每个归一化读数截到 $0\le u\le10$，在乘以共同倍数之前，绝对误差至多 $1/5000000$。对中间圆弧上的保留根，有 $\sqrt r\lvert Y-1\rvert\le8u$。这样尾项估计就不依赖于 $p/\sqrt V$。

<a name="large-cutoff"></a>

## 长模式与大截断的双区间结论

待核定理 [`Patterns.Weighted.AxisFlow.large_cutoff`](Patterns/AxisFlowLargeCutoff.lean) 的完整前提与结论如下。

```lean
theorem large_cutoff {P K : ℕ} (hp : 55 ≤ P) (hk : 1000000000000000000 ≤ K) :
    AtMostTwo (valid P K)
```

该稿包含解析估计，无需外部区间证书。编译、示例与公理审计待核。这个结论未覆盖 $P<55$ 或 $K<10^{18}$。

**从两个根到九个读数。** 记 $u=\sigma t$, $v=pt$, $W=\exp(-u^2/3)$。[三阶中心矩](Patterns/AxisFlowCubicMoment.lean)和[根差倒数](Patterns/AxisFlowCubicReciprocal.lean)给出[微分主项近似](Patterns/AxisFlowCubicMain.lean)
$$
 |\mathrm{waveMain}-Du^2|\le 11vu^2 .
$$
对每种模式的每个坐标，[主根误差](Patterns/AxisFlowCentralReadingError.lean)至多为 $R(u)vW$。[实部投影](Patterns/AxisFlowCentralProjection.lean)后，另一根贡献至多 $10^{-16}$。[原函数](Patterns/AxisFlowCentralPrimitive.lean)给出
$$
 R(u)=(1+u^2)(8u^4+70u^2+240),\qquad
 \int_0^{10}uR(u)W\,du\le5805 .
$$

**共同分母。** [高斯矩](Patterns/AxisFlowCentralGaussian.lean)化为共同质量和两个端点项。记 $J=\exp(-u^2/2)$ 及 $M=(1+e)\int_0^{10}J\,du/2\ge5/12$。对归一化读数 $A$ 和表中目标 $a$，[总误差](Patterns/AxisFlowCentralTolerance.lean)满足
$$
 |\pi A-Ma|\le5805\,p/\sigma+10^{-6}.
$$
取相应一侧的容差 $E$，有 $p/\sigma\le E/40000$。因此 $|\pi A/M-a|\le E$ 对九个坐标同时成立，与[反例条件](#slope-tolerance)矛盾。

<a name="remote-weights"></a>

## 大截断下的反例条件

证明稿 [`Patterns.Weighted.AxisFlow.small_parameter_alternatives`](Patterns/AxisFlowRemoteObstacle.lean) 假设 $P\ge1$，$K\ge10^{18}$ 且双区间性质失效。则存在交点 $z>1$，其实际长度参数满足 $P\le p\le54$。记 $G$ 为有限行间隙，$j$ 为不小于 $K$ 的最小奇数，取 $t=z/P^2$。两种情形的定义见 [`AxisFlowRemoteContact.lean`](Patterns/AxisFlowRemoteContact.lean)。

* **进入。** $z<1530650$，$G>1-2/10^{12}$，$\mathrm{fall}(G,z)<10^{-12}$。
* **退出。** $18\le P$，$j<\exp(129)$，$10^{32}<t$，$(j+1)^2\le129^2t$，$1600t<j^2$，$G<137/1000$，$\mathrm{fall}(G,z)>1/4$。

退出时用[试探模式](Patterns/AxisFlowRemoteTrial.lean)的参数 $330$ 和份额 $19/20$。[密度下界](Patterns/AxisFlowCompactFloor.lean) $H\ge2/13$ 在实际鞍点处给出 $H-G>1/60$。[指标估计](Patterns/AxisFlowRemoteRange.lean)限制的是截断值。当 $P\le17$ 或 $K\ge\exp(129)$ 时只剩进入情形。实际得分仍可超过指标上界。以上必要条件待核。


<a name="compact-long"></a>

## 大得分下的长串

记 $r$ 为槽数，$N$ 为可用长度。证明稿 [`Patterns.Weighted.AxisFlow.compact_long`](Patterns/AxisFlowCompactLong.lean) 以实际得分 $k$ 和实际模式参数 $p$ 为条件。对任一允许的起点和截断，
$$
 p\ge4,\quad k\ge10^{18},\quad N\ge(3r+4)p,\quad 1\le z\le1530650
 \quad\Longrightarrow\quad G>D_{P,K}(z).
$$

由[两步递推](Patterns/AxisFlowCompactPolynomial.lean)得 $(r+1)^2\mathrm{loss}_r(x)\le1/1000$，适用于 $r\ge10^{18}$，$0\le x\le1530650$。奇数槽的[位移代价](Patterns/AxisFlowCompactExpense.lean)至多为 $1/(2N)$。偶数槽的[边界估计](Patterns/AxisFlowCompactBoundary.lean)保留与比较行相同的偏移，归一化后至多损失 $128\mathrm{loss}_r(x)\le 1/(r(r+2))$。

在[反例分类](Patterns/AxisFlowCrossingLength.lean)中，长串进入点只可能出现在 $p\le3$。长串退出点的[一次项](Patterns/AxisFlowRemoteLong.lean)在实际槽数处为正，$p=P$，$r$ 为奇数，且 $25(r+2)<27(j+2)$。上述推导待编译和公理审计。


<a name="all-widths"></a>

## 进入点的原始串长上界

证明稿 [`Patterns.Weighted.AxisFlow.deep_compact_long`](Patterns/AxisFlowCompactLong.lean) 将[长串比较](#compact-long)推广到全部正宽度。记 $q=\max(p,4)$。若中心达到起点和得分截断，则
$$
 k\ge10^{18},\quad N\ge(3r+4)q,\quad 1\le z\le1530650
 \quad\Longrightarrow\quad G>D_{P,K}(z).
$$

在偏移 $a$ 和 $i$ 个槽的位置，[长度条件](Patterns/AxisFlowDeepRoom.lean)改为 $a+ip+2Rq\le N$。当 $p\ge4$ 时与原条件相同。自由均值下界为 $R(2q-1)$，方差上界仍为 $ip^2/4$。因此[斜线比较](Patterns/AxisFlowDiagonal.lean)仍保留 $p/(8N)$。[位移代价](Patterns/AxisFlowCompactExpense.lean)在 $p=1$ 时也能抵消。

因此对 $K\ge10^{18}$，若进入点满足 $p\le54$，则必有 $N<(3r+4)q$。由 $r\le k+1$ 与 $n\le N+1$ 得到[原始串长](Patterns/AxisFlowCompactLength.lean)上界 $n\le162k+378<163k$。更短的串和高权重退出点仍待排除。编译与公理审计待核。


<a name="forbidden"></a>

## 有效集之外的闭区间

证明稿 [`Patterns.Weighted.AxisFlow.entry_forbidden`](Patterns/AxisFlowEntryForbidden.lean) 直接约束有效集。若 $1\le P\le55$，$K\ge10^{18}$，则
$$
 [1187800,10^{32}P^2]\cap\mathrm{valid}(P,K)=\varnothing.
$$

* 取宽度 $55$ 和份额 $3493/4000$，[试探多项式](Patterns/AxisFlowEntryTrial.lean)在 $(0,24/31]$ 内有根，只需 $z\ge1187800$。此时几何分布的均值至多为 $24/7$，[密度比](Patterns/AxisFlowEntryRatio.lean)严格小于 $99999/100000$。
* 当 $z/P^2\le10^{32}$ 时，奇列损失给出 $D>1-2/10^{12}$。有效性要求密度比至少为 $D$。

对 $1\le P\le54$，若 $P\le17$ 或 $K\ge\exp(129)$，则[高权重范围](Patterns/AxisFlowEntryRegions.lean)也被排除，全部有效权重都小于 $1187800$。每个剩余范围内的连通分支数仍待证明。验证待核。


<a name="packed"></a>

## 小宽度下的方差上界

对 $1\le p\le54$、$0<x<1$、$0<z\le1187800$，令 $e$ 为份额，$g=x/(1-x)$，$\mu$ 为斜率，$V$ 为方差。[证明稿](Patterns/AxisFlowCompactMargin.lean)给出
$$
 \mu^2-V\ge\frac{(1+e)(1+g)}{2048},\qquad \frac{\mu^2}{V}>1.
$$
该估计不依赖截断参数。它只控制密度函数，有限串的系数仍需误差估计。编译和公理审计待核。

宽度 $1$ 在[代数恒等式](Patterns/AxisFlowPackSurplus.lean)中单独处理。宽度 $2\le p\le54$ 用 [119 个区间](Patterns/AxisFlowPackAll.lean)覆盖 $g\ge0$。令 $t=z/1187800$，引入 $U>0$、$Y=gU$，[齐次式](Patterns/AxisFlowPackInput.lean)的非负性写成
$$
 tK(A+tF)^2+(R+tS)\big(2W(A+tF)-(R+tS)\big)\ge0.
$$
这里 $K$ 是一个系数。令 $L=W^2+tK$、$M=A+tF$。[份额恒等式](Patterns/AxisFlowPackActivity.lean)给出 $e^2L=W^2$。将上式改写为 $LM^2\ge(R+tS-WM)^2$，再用 $WM\ge0$ 即得 $e(R+tS)\le(1+e)WM$。[消去正因子](Patterns/AxisFlowPackMargin.lean)就得到所需的方差上界。

1. 作代换 $g=(a+cX)/(b+dX)$，逐段取 $X\ge0$。最后一段取 $d=0$。
2. 把关于 $t$ 的三次式写入[四次 Bernstein 基底](Patterns/AxisFlowPackBernstein.lean)，五个分子都是关于 $X$ 的整系数多项式。
3. 将每个带符号多项式拆成两个自然数系数多项式，再[逐项比较](Patterns/AxisFlowPackProof.lean)。在 $1$ 处的值控制每一位，在 $2^{w+1}$ 处的值控制次数。每一位的额外标志位记录差值的符号。


<a name="single-test"></a>

## 三个有限计数共用一个积分

正权重下，若相邻三行都有支撑，[积分半径](Patterns/AxisFlowFullRadius.lean)在每个宽度 $p\ge1$ 下都存在且唯一，满足 $r\mu=N+1$。其中 $r$ 是槽数，$N$ 是可用长度。速度的左端极限为 $3/2$（当 $p=1$）或 $2$（其余宽度）。

记相邻三行计数为 $L,M,R$。设 $k\ge10^{18}$、$G\le b\le1$、$0\le b$。则对任意尺度 $a>0$，[检验积分](Patterns/AxisFlowTestWave.lean)的实部为
$$
 x^n\big((2r-b-10^{-12})M-r(aL+R/a)\big)<0.
$$
用[算术平均估计](Patterns/AxisFlowAverageScore.lean)的损失至多为 $1/r$。在鞍点处，用正根确定尺度。

* 对满足 $1\le p\le54$、$1<z<1187800$、$n<163k$ 的[低权重进入点](Patterns/AxisFlowCompactScan.lean)，可取 $b=1$。此时 $x\le163/164$ 且 $\mu^2/V>1+3/5000000$。
* 在[高权重退出点](Patterns/AxisFlowScanAlternatives.lean)处取 $b=\max(D,0)$。此时 $\mu^2/V>b+1/60$。

设 $K\ge10^{18}$。若 $P\le17$ 或 $K\ge\exp(129)$，反例必须有低权重进入点。这些都是必要条件，尚需排除负积分并核验 Lean 稿。


<a name="edge-spacing"></a>

## 与最短支撑串长的距离

设 $k\ge10^{18}$。[二项式比较](Patterns/AxisFlowEdgeGap.lean)给出 $G>1$，只要 $n\le2k+d$。若接触点满足 $G\le1$ 且权重为正，[鞍点估计](Patterns/AxisFlowEdgeSpacing.lean)给出 $n>2k+d$ 且 $rV\ge rx>B$。

| 宽度 | 权重 | $d$ | $B$ | 证明稿 |
|---|---|---|---|---|
| $4\le p\le54$ | $0\le z\le1187800$ | $4000$ | $1300$ | [宽度四](Patterns/AxisFlowEdgeRule.lean) |
| $5\le p\le54$ | $0\le z\le1187800$ | $10^7$ | $3\cdot10^6$ | [较大宽度](Patterns/AxisFlowEdgeRule.lean) |
| $18\le p\le54$ | $0\le z\le4k^2$ | $10^{13}$ | $3\cdot10^{12}$ | [二次权重](Patterns/AxisFlowEdgeRemote.lean) |

[互补下标](Patterns/AxisFlowEdgeReverse.lean)把二项式系数的下标换成它与上标之差，误差条件因此只需 $16(d+2)E\le1$。有限计数的比较也适用于宽度超过 $54$ 的情况。半径估计用到了这个宽度上界。验证待核。


当 $p=3$ 时，一块双格砖恰好多消耗一个单位的长度。[二项式求和](Patterns/AxisFlowTripleSeries.lean)在三行中给出相同因子 $z+2$，比较时可以约去。[宽度 3 的证明稿](Patterns/AxisFlowTripleGap.lean)给出 $G>1$，适用于 $z\ge0$ 和 $n\le2k+10^5$。若接触点满足 $G\le1$ 和 $0<z\le1187800$，则[总方差](Patterns/AxisFlowEdgeTotal.lean)满足 $rV>49000$。验证待核。

当 $p=2$ 时，两个最短单格砖与一个双格砖等长。令 $t=(1+\sqrt{1+4z})/2$，$e=1/(2t-1)$。把超出最短长度 $j$ 的计数乘以 $j!$，得到[精确递推](Patterns/AxisFlowDoubleRecurrence.lean)。若 $s\ge10^6$、$r\ge50000$、$0\le j\le100004$、$0\le z\le1187800$，[矩的上下界](Patterns/AxisFlowDoubleBound.lean)以 $s+er\pm(10^5+2j)$ 为底，共用因子 $et^{r+1}$，这个因子的相对误差至多为 $10^{-9}$。[三行比较](Patterns/AxisFlowDoubleGap.lean)给出 $G>1$，适用于 $n\le2k+10^5$。因此权重为正且 $G\le1$ 的接触点按鞍点记号满足 $rV>49000$。验证待核。

当 $p=1$ 时用两倍串长。若 $0\le z\le1187800$ 且 $2n\le3k+6000$，[匹配求和](Patterns/AxisFlowUnaryLeading.lean)从首个可行项开始，相邻两项的比值至多为 $1/5500$。行号每增加一，首项的单格砖数量就减少三。[三步比较](Patterns/AxisFlowUnaryGap.lean)给出 $G>1$。

**紧区间内所有宽度。** 在 $1<z<1187800$ 时，剩余候选满足[统一下界](Patterns/AxisFlowCompactTotal.lean) $rV>1199$，其中 $r$ 表示中心行的槽位数。还需在 Lean 中证明剩余范围的有限积分非负。上述代码验证待核。

<a name="scaled-test"></a>

## 两种权重范围共用的归一化积分

记 $\sigma=\sqrt{rV}$、$t=u/\sigma$，用 $b$ 表示比较阈值。[精确恒等式](Patterns/AxisFlowPulseIntegral.lean)为

$$
\sigma\pi\,\mathrm{testAt}(b)=M\int_0^{\pi\sigma}\Re W(b+10^{-12},u/\sigma)\,du,\qquad M>0.
$$

即使出现重根，$W$ 的[多项式写法](Patterns/AxisFlowPulseValue.lean)依然成立。对 $[0,2]$ 内的阈值，[整体模长界](Patterns/AxisFlowPulseGlobal.lean)为 $8r((1-x)/|1-xe^{it}|)^s$，其中 $s$ 是中心行的二项式阶数。若归一化的两个根 $A,B$ 不同，[分根表达式](Patterns/AxisFlowPulseBranch.lean)使用因子 $-r(Y-1)^2-(b+10^{-12})Y$，其中 $Y=Ae^{i\mu t}$，对 $B$ 同理。

在 $K\ge10^{18}$ 时，若有[第三段](Patterns/AxisFlowPulseCases.lean)，必有负积分且满足 $\sigma>34$ 和 $H>b+3/5000000$。紧区间取 $b=1$，高权重分支取 $b=\max(D,0)$。在 $|u|\le100$ 内，[离一更近的根](Patterns/AxisFlowPulseCentral.lean)满足 $|A-1|\le2u^2/(3r)$ 和 $|A-B|\ge1/2$。还需证明整个积分的符号。验证待核。

<a name="root-decay"></a>

## 半圆上两个根的衰减

对角度 $t$，记 $X=xe^{it}$，原来的两个根 $U,V_0$ 满足 $U+V_0=X+\cdots+X^p$ 和 $-UV_0=zX^p$。将长度 $p$ 的双格砖与总长 $2$ 的两个最短单格砖比较。[模长恒等式](Patterns/AxisFlowAngleIdentity.lean)和[相位比较](Patterns/AxisFlowAngleCosine.lean)给出两个根各自的模长界，全程无需除以根差。记份额为 $e$、零角度的正根为 $\lambda$，则[估计式](Patterns/AxisFlowAngleSuppression.lean)为

$$
\frac{|U|}{\lambda}\le 1-\frac{e(1-e)}4(1-x)^2(1-\cos((p-2)t)).
$$

紧区间内若 $x\le10^{-9}$，[归一化后的两个根](Patterns/AxisFlowAnglePowers.lean)满足 $|A|^{r-1}\le\exp(-u^2/13)$ 和 $|B|^{r-1}\le\exp(-\sigma^2/10)$，覆盖整个 $|t|\le\pi$，这里 $u=\sigma t$，离一更近的根记作 $A$。验证待核。

当 $x\le10^{-9}$ 时，紧区间分支的[逐点界](Patterns/AxisFlowCircleWhole.lean)为

$$
|\Re W(1+10^{-12},u/\sigma)|\le H\big((8u^2+4)e^{-u^2/13}+12\sigma^2e^{-\sigma^2/10}\big).
$$

从 $16$ 到 $\pi\sigma$ 的[尾积分](Patterns/AxisFlowCircleBudget.lean)绝对值至多为 $H/50000$。因此若全积分为负，$[0,16]$ 上的积分就必须小于 $H/50000$。下文的[半径下界](#tiny-exclusion)排除了这种情况。验证待核。

<a name="tiny-expansion"></a>
### 小半径时的三阶余项

在紧区间分支上假设 $x\le10^{-9}$ 且 $0\le t\le1$。记 $S=A+B$、$Z=-AB$、$v=(1+q)t^2 V$，则[中心化方程](Patterns/AxisFlowTinyAverage.lean)满足

$$
|S+Z-1+v/2|\le tv/2.
$$

估计[三阶绝对矩](Patterns/AxisFlowTinyMoment.lean)时单独处理长度为二的砖。[位移估计](Patterns/AxisFlowTinyPrice.lean)保留原来的权重，因此直到宽度 $54$ 都能使用同一误差常数。验证待核。

在 $0\le u\le8$ 上，[主根的幂](Patterns/AxisFlowTinyWindow.lean)满足

$$
|A^{r-1}-e^{-u^2/2}|\le (u/68+1/1000)u^2 e^{-u^2/3}.
$$

同一论证给出 $|A^{r-1}|\le e^{-u^2/4}$，适用范围一直到 $u=16$。验证待核。

仍取 $0\le u\le8$，从边界振幅中分离出最后的相位 $e^{-i\mu t}$，将剩余因子记为 $M$。两种边界条件的贡献构成[凸组合](Patterns/AxisFlowTinyMix.lean)。取 $t=u/\sigma$，[振幅估计](Patterns/AxisFlowTinyEnvelope.lean)给出 $|M|\le1.01$ 和 $|M-1|\le2.01t+10^{-4}$。验证待核。

<a name="tiny-exclusion"></a>
### 排除至多十亿分之一的紧区间半径

[半径下界](Patterns/AxisFlowTinyExclude.lean)断言紧区间候选必须满足 $x>10^{-9}$。为说明更小半径上的矛盾，记 $f(u)$ 为将阈值增加 $10^{-12}$ 后的实部被积函数。[两段逐点下界](Patterns/AxisFlowTinyCentral.lean)为

$$
\frac{f(u)}H\ge
\begin{cases}
u^2 e^{-u^2/2}-E(u), & 0\le u\le8,\\
-1/1000, & 8\le u\le16,
\end{cases}
\qquad
E(u)=\frac{22+(16u+77u^3+16u^5)e^{-u^2/3}}{1000}.
$$

在 $[0,8]$ 上，[高斯二阶矩](Patterns/AxisFlowTinySecond.lean)至少为 $11/10$，[误差积分](Patterns/AxisFlowTinyPrimitive.lean)至多为 $1957/2000$。因此 $[0,16]$ 上的积分至少为 $H/10$，与严格上界 $H/50000$ 矛盾。其他半径及猜想的其他分支仍需证明。验证待核。

<a name="broad-arc"></a>
### 剩余紧区间的圆弧

取 $m=54$ 的条件为 $1+\operatorname{geom}(x)\le54$，否则取 $m=164$。[两种尺度估计](Patterns/AxisFlowBroadSize.lean)给出

$$
(m/\sigma)^2\le 3\cdot10^{-6},\qquad r(m/\sigma)^2\le2916 H.
$$

[外弧](Patterns/AxisFlowBroadOutside.lean)满足 $mt\ge1/20$。[内弧](Patterns/AxisFlowBroadResidual.lean)只保留主根。两段舍去的部分都以 $12r\exp(-r/(8\cdot10^{15}))$ 为绝对值上界。该上界在整个半圆上的[积分](Patterns/AxisFlowBroadDecay.lean)至多为 $10^{-12}$。验证待核。

令 $d=mt$、$v=t^2 V$。当 $0\le d\le1/20$ 时，[主根](Patterns/AxisFlowBroadRoot.lean)满足

$$
|A-1+v/2|\le8dv/3,\qquad |\Re(A-1+v/2)|\le9d^2v.
$$

第一式给出 $|A^{r-1}|\le e^{-u^2/3}$。从 $10$ 到 $\pi\sigma$ 的[尾积分](Patterns/AxisFlowBroadBudget.lean)绝对值至多为 $H/10^9$。因此紧区间反例要求 $[0,10]$ 上的积分小于 $H/10^9$。验证待核。

记 $M$ 为分离最后的相位后的振幅，$E=A^{r-1}M-e^{-u^2/2}$，$W=e^{-u^2/3}$。在 $0\le u\le10$ 上，[幂差的二阶估计](Patterns/AxisFlowBroadTaylor.lean)和[边界估计](Patterns/AxisFlowBroadAmplitude.lean)给出[两条误差界](Patterns/AxisFlowBroadEnvelope.lean)

$$
|E|\le(8+3u^2)dW,\qquad |\Re E|\le(40+31u^2+5u^4)d^2 W.
$$

验证待核。

<a name="cutoff-reduction"></a>
### 将全称命题归约到两个截断范围

**证明稿，验证待核。** [直接结论](Patterns/AxisFlowCompactExclude.lean)是原题的区间数上界。若 $P$ 为正整数且 $K\ge10^{18}$，只要满足 $P\le17$、$P\ge55$ 或 $K\ge e^{129}$ 之一即可。特别地，$K\ge2\cdot10^{56}$ 时适用于每个正整数 $P$。

这一步的[等价归约](Patterns/AxisFlowCompactReduction.lean)将全称猜想缩至两个范围。下文的[高权重论证](#uniform-cutoff)处理第二个范围。

| 起始宽度 | 得分截断 |
|---|---|
| $P\ge1$ | $1\le K<10^{18}$ |
| $18\le P\le54$ | $10^{18}\le K<e^{129}$ |

第二个范围内的反例必须满足[剩余分支](Patterns/AxisFlowCompactExclude.lean)的高权重条件。紧区间分支由同一个积分的两条界排除。在 $0\le u\le10$ 上，主根实部贡献的[逐点误差](Patterns/AxisFlowBroadEstimate.lean)至多为

$$
(H+1)(m/\sigma)^2(91u^2+143u^4+50u^6+5u^8)e^{-u^2/3}.
$$

多项式乘高斯函数的[积分](Patterns/AxisFlowBroadIntegral.lean)至多为 $75000$。在 $H\ge2$ 时用统一的尺度界，在 $H<2$ 时用 $r(m/\sigma)^2\le2916H$。得到的[中心积分下界](Patterns/AxisFlowBroadExclude.lean)为 $H/10^8$，与反例所需的严格上界 $H/10^9$ 矛盾。

<a name="high-share"></a>
### 高权重下两根的贡献

**证明稿，验证待核。** 当 $K\ge10^{18}$ 时，[归约](Patterns/AxisFlowFarShort.lean)把潜在反例分为长串和短串两类[候选](Patterns/AxisFlowFarCandidate.lean)。记列数为 $r$，鞍点半径为 $x$，单格比例为 $\eta$。短串必须满足

$$
r\eta<10^5,\quad x>1/10,\quad \eta\le10^{-13},\quad r\le10^{63}.
$$

若乘积达到或超过上述界限，[次根和外弧](Patterns/AxisFlowFarCost.lean)合计的积分误差至多为 $(H+1)10^{-12}$，其中 $H$ 是剖面值。这时[中心积分下界](Patterns/AxisFlowFarLower.lean)超过[尾积分容许值](Patterns/AxisFlowFarTail.lean)。


[短串的次根系数](Patterns/AxisFlowFarExponential.lean)还有一个加法上界。取 $j=\min\{i\ge K:i\text{ odd}\}$ 和 $L=j\,\mathrm{loss}(j,z/P^2)$。[有符号比较值](Patterns/AxisFlowFarLevel.lean)为 $1001/1000-L$。[幂和估计](Patterns/AxisFlowFarWords.lean)将前面的项配对后保留末项，得到 $2\sqrt z\,\eta\ge P-3/25$。结合首个奇数位置的估计可得

$$
4r\exp(-2(r-1)\eta)\le L+8/25.
$$

这一步控制次根积分前的系数。

对角度变化，[方差比较](Patterns/AxisFlowFarVariance.lean)给出 $H\ge1.43$。[两根乘积](Patterns/AxisFlowFarProduct.lean)保留了两个几何因子。取上述有符号比较值时，[次根分支](Patterns/AxisFlowFarBranch.lean)的模至多为 $(L+17/50)\exp(-u^2/2)$，适用范围为 $0\le u\le10$。在整个内弧上可用 $4\exp(-u^2/3)$ 控制。

[有符号判据](Patterns/AxisFlowFarSigned.lean)要求积分为负。两处损失项[逐点抵消](Patterns/AxisFlowFarCenter.lean)，留下的比较值 $1.341$ 低于剖面下界。[中心积分](Patterns/AxisFlowFarPositive.lean)至少为 $(H+1)/100$，而[尾积分绝对值](Patterns/AxisFlowFarIntegral.lean)至多为 $(H+1)/10^8$。这个矛盾排除了短串。

[最终归约](Patterns/AxisFlowFarExclude.lean)要求 $K\ge10^{18}$ 时的任何潜在反例都给出一个[长串](Patterns/AxisFlowRemoteLong.lean)，其宽度为 $p=P$，列数为奇数，满足 $j\le r$ 和 $25(r+2)<27(j+2)$。

<a name="high-long"></a>
### 高权重长串

**证明稿，验证待核。** 记列数为 $r$、二项式阶数为 $s$、可用长度为 $n$。[适用范围](Patterns/AxisFlowHighRange.lean)为 $p\ge18$、$r,s\ge10^{18}$、$|r-s|\le1$、$n\ge(3r+4)p$。取 $t=ps/n$，令

$$
b=\frac{s}{2n}\left(1-\frac{11}{25}t\right),\qquad p'=p(1-b).
$$

用三个连续余项的符号证明二项式系数的[三次下界](Patterns/AxisFlowHighDifferences.lean)。[对单格耗时取平均](Patterns/AxisFlowHighMidpoint.lean)时保留二阶差分，并计入奇数宽度的半格偏移。[各偏移处的统一下界](Patterns/AxisFlowHighSingle.lean)使整个递推可以采用同一修正宽度。

设 $C_i^s$ 表示列数为 $i$、阶数为 $s$ 的行。当 $r$ 为奇数时，[同阶比较](Patterns/AxisFlowHighCassini.lean)为

$$
C_{r-1}^s C_{r+1}^s\le (1+\mathrm{loss}(r,z/(p')^2))(C_r^s)^2.
$$

原题两侧的行分别为 $s-1$ 和 $s+1$ 阶，恢复原阶数还需要额外估计。


[高权重候选行](Patterns/AxisFlowHighModel.lean)在无标记模型中的单格数均值至多为 $1.33p$。[切线不等式](Patterns/AxisFlowHighTangent.lean)在该均值处控制权重变化，[一阶系数](Patterns/AxisFlowHighLoss.lean)限制变化产生的损失。

对两侧的阶数，记 $U$ 为右行在 $s$ 阶的剩余长度均值，$V$ 为左行在 $s-1$ 阶的剩余长度均值，$B$ 为未按二项式加权的耗时均值差加一。[两个充分条件](Patterns/AxisFlowHighCriterion.lean)为

$$
U\le n-0.49ps,\qquad V-U\ge B-0.05pt.
$$

[反例的必要条件](Patterns/AxisFlowHighContact.lean)表明，若 $K\ge10^{18}$ 时原命题失败，必有一行违反上述条件中的至少一条。

[第一个均值不等式](Patterns/AxisFlowHighVariance.lean)来自[二阶矩归纳](Patterns/AxisFlowHighInduction.lean)。对递推中每个偶数列，[首步走单格的占比](Patterns/AxisFlowHighRare.lean)至多为 $10^5/r$，双格则不改变中心化耗时。因此方差至多为 $4\cdot10^{10}p^2$，均值离中心至多为 $2\cdot10^5p$，两者均与列数无关。

同一个方差上界还能控制[变换阶数](Patterns/AxisFlowHighOrder.lean)和[移动位置](Patterns/AxisFlowHighShift.lean)的代价。偏移 $d\le p$ 格时，自由均值的下降量介于 $(1-10^{-7}t)d$ 与 $d$ 之间，其中 $t=ps/n$。记单格条件概率为 $q$，零阶时为 $q_0$，则[概率之差](Patterns/AxisFlowHighDistance.lean)满足 $\lvert q-q_0\rvert\le6tq$。保留因子 $q$ 才能在最后一个偶数列用到单格占比的上界。

记条件均值的单步降幅与零阶降幅之差为 $e_i$，其中 $i$ 为列索引。[递推式](Patterns/AxisFlowHighError.lean)抵消前一步误差的 $1-q$ 倍，[归纳上界](Patterns/AxisFlowHighAccumulation.lean)为 $\lvert e_i\rvert\le(6+10^{-7}i)pt$。到 $i=r-1$ 时，由 $q\le10^5/r$ 得 $e_i+e_{i+1}\ge-pt/50$。[还原阶数](Patterns/AxisFlowHighMeans.lean)再多耗至多 $10^{-7}pt$。至此两个均值不等式都有了证明稿。

<a name="uniform-cutoff"></a>
## 大截断下所有起点的原题结论

**证明稿，验证待核。** [Patterns.Weighted.AxisFlow.all_widths_cutoff](Patterns/AxisFlowHighCutoff.lean) 只要求 $P\ge1$ 和 $K\ge10^{18}$。结论针对[全部正中心](Patterns/AxisWords.lean)，采用[原题的闭区间定义](Patterns/AxisShape.lean)，允许第二段为孤立点，末段也可以无界。

1. [大起点论证](#large-cutoff)与[紧区间估计](#cutoff-reduction)把反例限制到高权重分支。
2. [高权重短串](#high-share)由带符号积分排除。
3. 长串若产生反例，[必要条件](Patterns/AxisFlowHighContact.lean)要求两个均值不等式至少有一个失效。[两条均值界](Patterns/AxisFlowHighMeans.lean)排除了这种情况。

[Patterns.Weighted.AxisFlow.universal_below](Patterns/AxisFlowHighCutoff.lean) 将全称命题归约到 $P\ge1$ 且 $1\le K<10^{18}$。这个上界只约束截断，实际得分 $k\ge K$、模式宽度和串长都仍然没有上界。

<a name="actual-score"></a>
## 较小截断下排除高实际得分

**证明稿，验证待核。** 任取 $P,K\ge1$。若权重 $0\le z<1187800$、实际得分 $k\ge10^{18}$，则[宽度 $p\le54$ 的所有正中心](Patterns/AxisFlowTailCompact.lean)均有 $G>D$。对较短的串，[紧区间积分](Patterns/AxisFlowBroadExclude.lean)在三列都为正且 $z>1$ 时给出 $G>1$。更长的串用[离散估计](Patterns/AxisFlowCompactLong.lean)直接与原参照比较。

取不小于首个保留奇数得分的上限 $J$，并要求 $J+1\ge10^{18}$。[得分窗口等价式](Patterns/AxisFlowTailWindow.lean)在窗口外只保留宽度 $p\ge55$、可用长度 $N$ 满足 $4N<3rp$ 的中心，其中 $r$ 为槽数。这一范围内的违例无需假设局部最小性，即可使用[鞍点估计](Patterns/AxisFlowTailSaddle.lean)。

若 $K\le11990$，[相对积分估计](Patterns/AxisFlowTailRelative.lean)给出的下界为最小密度乘以 $1-1/12000$，再乘实际得分的缩放因子。对 $0<z\le1187190.2024$，[原参照的余量](Patterns/AxisFlowTailMargin.lean)足以覆盖两项损失。因此在 $0\le z\le1187190.2024$ 内，任意起始宽度的有效性均等价于[得分窗口本身](Patterns/AxisFlowTailUniversal.lean)，可取 $J=10^{18}-1$。这里的窗口仅限制实际得分，定义中仍允许任意大的宽度和串长。

<a name="low-window"></a>
## 整条权重轴共用一个得分窗口

**证明稿，验证待核。** 记 $j$ 为不小于 $K$ 的最小奇数。设 $(j+1)P\le\max(11556,90(P+35))$，这包括所有 $1\le K\le89$ 的情形。若正中心的 $p\ge55$ 且 $k\ge10^{18}$，则在所有非负权重下都有[严格余量](Patterns/AxisFlowTailRegion.lean)。对 $z/p^2\ge2000$，[试取一个奇数得分](Patterns/AxisFlowTailNegative.lean)给出 $D<-1/40$，而[计数估计](Patterns/AxisFlowTailFloor.lean)给出潜在违例处的 $G>-1/40$。

因此当 $P\ge55$ 时，[原有效集](Patterns/AxisFlowTailExact.lean)等于上限为 $10^{18}-1$ 的得分窗口。若还有 $P<j$，全轴可共用一张有限表。另对任意 $P\ge1$ 和 $1\le K\le11990$，[有限表](Patterns/AxisFlowTailBounded.lean)在 $[0,1187190.2024]$ 内统一有效。证明用到紧致性，尚未给出实用的表长，也未将区间数限制为二。

[半圆比较](Patterns/AxisFlowFarShort.lean)单独列出对普通块总占比的要求，可以脱离截断大小使用。当 $18\le p\le54$、$k\ge10^{18}$ 且 $1<z\le2\cdot10^7kp^2$ 时，它给出[短串上得分差为正](Patterns/AxisFlowTailBand.lean)。在紧区间上限以外，[试取第 123 列](Patterns/AxisFlowTailTrial.lean)可知 $P\le54$ 且 $K\le123$ 时原参照为负。

因此在 $18\le P\le54$、$1\le K\le123$ 时，每个有界权重区间都可共用[一张有限表](Patterns/AxisFlowTailList.lean)。若 $P<j$，再用一次项上界，就有全轴共用的有限表。此时有效集的分界点有限且为代数数。

### 去掉剩余的权重限制

当 $p\ge6$ 且 $k\ge10^9$ 时，[相邻三列的比值](Patterns/AxisFlowLooseRatio.lean)满足
$$
\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\le2784+\frac{152z}{5p^2k^2}.
$$
这对任意串长都成立。在[全为双格的情形](Patterns/AxisFlowLooseFull.lean)，用幂的二次下界控制两个二项式计数之差的平方。[五类移位的求和](Patterns/AxisFlowLooseProduct.lean)中允许损失十六倍，使其余比较可用到宽度六。

若 $32(j+2)\le k$ 且 $z/P^2\ge1000(k+1)(j+2)$，[奇数列上界](Patterns/AxisFlowLooseExtreme.lean)即给出 $G>D$。配合积分估计，[同一固定得分上限](Patterns/AxisFlowLooseCut.lean)在**所有权重**下都有效，覆盖 $18\le P\le54$、$1\le K\le123$，以及任意 $P\ge18$、$1\le K\le89$。

当 $6\le p\le17$ 时，[增大得分门槛](Patterns/AxisFlowTailEdge.lean)就能沿用靠近支撑边缘时的估计。由此得到的[全轴窗口](Patterns/AxisFlowTailFamilies.lean) $k<10^{40}$ 覆盖 $P\ge6$、$1\le K\le89$ 和 $6\le P\le54$、$1\le K\le123$ 两组参数。在一次项允许范围的任意有界部分，[一张有限表连同原参照](Patterns/AxisFlowTailOptima.lean)还可确定下确界本身。表外最优中心只能是与参照平坦取等的情形。若 $P<j$，整个允许范围可共用一张表。

<a name="small-edge"></a>
## 宽度四的短串

**证明稿，验证待核。** 若 $p=4$、$k\ge10^{160}$ 且 $n\le2k+10^{45}$，则对任意 $z\ge0$ 都有[间隙大于一](Patterns/AxisFlowEdgeFourGap.lean)。这个估计与起始宽度、得分截断无关。

每个配对消耗两个单位的额外长度，所以用以下级数作比较。

$$E_j(x,y)=\sum_{i=0}^{\lfloor j/2\rfloor}\frac{x^i y^{j-2i}}{i!(j-2i)!}.$$

[偶数项与奇数项](Patterns/AxisFlowEdgeParity.lean)分别满足加强的对数凹不等式。证明卷积保留这个性质时，可以比较一个序列及其生成函数求导后的系数。[乘积求导公式](Patterns/AxisFlowEdgeDerivative.lean)多出的那一项正好是原序列的常数倍，在行列式里相消。若 $8\le d$ 且 $0\le j\le d$，就有[三列比较](Patterns/AxisFlowEdgeMixed.lean) $(2d+2)E_{j+4}E_j\le(2d-1)E_{j+2}^2$。取 $d=10^{45}$ 后，余量足以覆盖每列至多 $10^{-60}$ 的[相对误差](Patterns/AxisFlowEdgeFourRow.lean)。

对 $4\le p\le54$、$k\ge10^{160}$，若 $1\le K\le123$ 且 $0\le z\le6\cdot10^{12}k$，则在每个串长上都能[严格超过参照值](Patterns/AxisFlowTailLinear.lean)。宽度四时，只要 $x\le1/4$，[鞍点速度](Patterns/AxisFlowTailFourEdge.lean)至多为 $2+3x+4zx^2$。因此总半径较小时，串长在上一段给出的范围内。宽度五只需[二次幂估计](Patterns/AxisFlowTailFiveEdge.lean)。总半径较大时，[积分估计](Patterns/AxisFlowTailNarrow.lean)的余量足以容纳放宽后的方差上界。

对任意 $n$、$p\ge4$、$k\ge10^9$，[三列之比](Patterns/AxisFlowLooseAllRatios.lean)至多为 $C_p(174+1.9z/(P^2k^2))$。除宽度五外，常数都为 $16$。宽度五取 $10^7$。[宽度四移回一对](Patterns/AxisFlowLooseFlat.lean)时，两边的额外长度都不变。[宽度五删去一对](Patterns/AxisFlowLooseFive.lean)时，计数增加一个得分因子。当 $P\le5$ 且 $1\le K\le123$ 时，[试取得分 123](Patterns/AxisFlowLooseFiveExtreme.lean)可覆盖 $z\ge6\cdot10^{12}k$。所以 $4\le P\le54$、$1\le K\le123$ 时，[同一个窗口](Patterns/AxisFlowLooseFourAll.lean) $k<10^{160}$ 对整个非负轴都适用。

<a name="initial-range"></a>
## 所有起始宽度共用的得分窗口

**证明稿，验证待核。** 记 $j$ 为不小于 $K$ 的第一个奇数。对下表中的任意一组参数，[得分窗口](Patterns/AxisFlowTailAllWidths.lean) $k<10^{160}$ 给出的有效集与原有效集完全相同。

| 起始宽度 | 截断 |
| --- | --- |
| $P\ge1$ | $1\le K\le89$ |
| $1\le P\le54$ | $1\le K\le123$ |
| $P\ge55$ | $K\ge1$ 且 $(j+1)P\le\max(11556,90(P+35))$ |

实际宽度为二、三时，[行列式估计](Patterns/AxisFlowTailWeakGap.lean)给出 $k^2G\ge-4(k+1)z$。实际宽度为一时，如果一次项条件失败，得分 $j$ 就能给出反例。在一次项允许的范围内，[剩下的比较](Patterns/AxisFlowTailInitial.lean)由有界权重估计或截断为一的结论给出。

[三次式判据](Patterns/AxisFlowTailCap.lean)给出更小的窗口 $k<10^{18}$，适用条件为 $1\le K\le11990$、$P<j$ 且 $(j+2)^3P^2\le4748760(j-P)$。其中包括 $1\le P\le16$、$1\le K\le123$ 且 $P<j$ 的情形。

对表中三组参数，在一次项允许范围的任意有界部分，[一张有限中心表连同参照值](Patterns/AxisFlowTailAllMinima.lean)可确定下确界。若 $P<j$，则整个允许范围共用一张表，有效集只有有限多段，端点都是代数数。仅凭得分窗口还不能断定至多两段。

<a name="hit-pairs"></a>
## 首个截断的系数配对判据

**条件结论，验证待核。** 设 $a_i,b_i,c_i$ 分别为相邻三列中恰好额外命中 $i$ 次的串数。四个方向都保留首边项。设 $r$ 为中列的格数，$L=k+1$。[间隙估计](Patterns/AxisFlowHitRows.lean)需要两项前提。

1. 中列系数满足[有限阶超对数凹性](Patterns/AxisFlowHitVariance.lean)。Lean 用似然比序表示，即 $i b_i$ 先于 $(r+1-i)b_{i-1}$，其中 $b_{-1}=0$。
2. 存在 $A,B\ge0$ 满足[对角及配对不等式](Patterns/AxisFlowHitMinor.lean)。对角上要求 $a_i c_i\le b_i^2$。若 $i>j$，则要求

$$L(a_i c_j+a_j c_i-2b_i b_j)\le A\frac{(i-j)^2}{i}b_{i-1}b_j+\frac{B}{L}(i-j)^2 b_i b_j.$$

两项前提合起来，推出所有非负权重下的正支撑中心都有 $G\ge-Az-B/4$。[平移后的和](Patterns/AxisFlowHitOrder.lean)逐项相消，剩下一项用方差上界 $r/4$ 和 $r\le L$ 控制。[首个截断的判据](Patterns/AxisFlowHitFirst.lean)只要求指定范围内的中心满足 $Az+B/4\le(4z-2)/3$。仍需对所有相关中心证明前述两项前提。

下列[长度估计](Patterns/AxisFlowUlcOrder.lean)不依赖系数配对假设。令 $F_s$ 为一个非负对数凹序列与 $(1-x)^{-s-1}$ 的系数的卷积。原序列的正支撑须从零起且无空档。记 $u_s(t)=F_s(t-1)/F_s(t)$，在 $t=0$ 时分子取零。若 $s\ge4$ 且 $d\ge0$，令 $u=u_s(t)$，则由[平方恒等式](Patterns/AxisFlowUlcSquare.lean)可得

$$s(u_s(t+1)-u)\le(1-u)^2,\qquad (s-2)(u_{s-2}(t+d)-u)\le2u(1-u)+d(1-u)^2.$$

若 $s\ge7$，[剩余系数](Patterns/AxisFlowUlcFloor.lean)还满足 $F_{s-2}(t)\ge(6/7)(1-u)^2 F_s(t)$。

<a name="ulc-shift"></a>
## 两次长度平移

**证明稿，验证待核。** 沿用[相邻比值估计](#hit-pairs)中的 $F_s$，负下标补零。令 $d=p-2\ge0$、$S=1+x+\cdots+x^{p-1}$、$M=x^{-d}S^2$，在 $[-d,d]$ 上令 $T_a=\binom{p+1-|a|}{3}$，区间外置零。Lean 用[非负下标数组](Patterns/AxisFlowUlcCubic.lean)表示 $x^d T$。[展开两个有界因子](Patterns/AxisFlowUlcSplit.lean)得到

$$M F_s=p^2xF_s+T F_{s-2}\quad(s\ge2).$$

对 $i\le j$，记 $A\preceq B$ 表示所有这样的下标对都满足 $A_i B_j\ge A_j B_i$。利用修正项递减的半边可得[序关系](Patterns/AxisFlowUlcWedge.lean) $MF_s\preceq xF_s$。当 $s\ge4$ 时，令 $Y=TF_{s-2}$。第二次平移后，[两个纯项](Patterns/AxisFlowUlcCross.lean)分别由平方控制。[余下的交叉项](Patterns/AxisFlowUlcTwice.lean)满足

$$(M^2 F_s)_t F_s(t)-(M F_s)_t^2\le2p^2(Y_{t-1} F_s(t)-Y_t F_s(t-1)).$$


为控制交叉项，保留 $x^dT$ 在上升半边的[一阶矩](Patterns/AxisFlowUlcMoment.lean)：

$$\sum_{i=0}^d iT_{i-d}=4\binom{d+4}{5}\ge(28/75)p^2d^2.$$

[对比值估计求和](Patterns/AxisFlowUlcSum.lean)并利用上面的因子 $6/7$，可以扣除至少 $5p^2d^2(1-u)^4F_s(t)/16$，其中 $u=F_s(t-1)/F_s(t)$。[配方](Patterns/AxisFlowUlcSave.lean)后得到所有 $s\ge7$ 和 $t\ge0$ 下的[二次平移上界](Patterns/AxisFlowUlcShift.lean)：

$$(M^2F_s)_t F_s(t)\le\left(1+\frac{5}{3(s-2)}\right)(MF_s)_t^2.$$

<a name="ulc-boundary"></a>
## 首边项比较

**证明稿，验证待核。** 记 $D_q(t)=[x^t]\,(1-x)^{-s-1}S^q$。对 $p\ge1$，令 $g_q(t)=D_q(t+1)/D_{q+1}(t)$，其中 $t\ge0$。同一个比值的[上下界](Patterns/AxisFlowUlcOdds.lean)为

$$\max\left(\frac{s+1}{t+1},\frac1p\right)\le g_q(t)
\le\frac{s+q+1}{s+1}\left(\frac{s+1}{t+1}+\frac1p\right).$$

因此 $g_q(n)\le4g_w(t)$ 对所有 $n\ge t$ 和 $q\le s+1$ 成立，$w$ 不受限制。[交叉相乘](Patterns/AxisFlowUlcShare.lean)后，标记项占比的降幅至多为 $1/3$，起点也成立。对 $p\ge2$ 和 $s\ge4$，先把三个长度都取为[相同标记权重](Patterns/AxisFlowUlcFixed.lean)。若左端权重相对增加 $y\ge0$、右端相对减少至少这么多，则只需[额外乘以](Patterns/AxisFlowUlcRestore.lean) $1+y/3$，条件是左端分子至多有 $s+1$ 个有界因子。


对中心命中数 $i\ge1$，令 $q=r-2i\ge2$、$m=q+i$。[二项式恒等式](Patterns/AxisFlowUlcChoose.lean)给出如下判据。设三个计数为 $\binom{m+1}{i-1}A,\binom mi B,\binom{m-1}{i+1}C$。若 $AC\le xB^2$，则只要满足下式就能得到[局部不等式](Patterns/AxisFlowUlcCombine.lean)：

$$q(q-1)(m+1)^2x\le(q+2)(q+1)m^2.$$

当 $s\ge3$ 且 $q+1\le s$ 时，平移因子乘以 $1+(2m-q)/(3q(m+1))$ [满足判据](Patterns/AxisFlowUlcCost.lean)。当 $q=2$ 时，右端标记项消失。此时 $g_3(n)\le(7/2)g_1(t)$ 对 $n\ge t$ 成立，可在平移因子上[改乘](Patterns/AxisFlowUlcLast.lean) $9m/(4(m+1))$，仍满足判据。

<a name="ulc-rows"></a>
## 固定得分的超对数凹性

**证明稿，验证待核。** 固定 $p\ge2$、$s\ge0$、$r\le s+1$ 和任一首边 $b\in\{0,1\}$。对任意串长，令 $w_i$ 为有 $i$ 次额外命中的[实际计数](Patterns/AxisFlowUlcCounts.lean)。[分项公式](Patterns/AxisFlowUlcRead.lean)先合并两项贡献，再应用[相邻比较](Patterns/AxisFlowUlcNeighbor.lean)：

$$i(r-i)w_i^2\ge(i+1)(r-i+1)w_{i-1}w_{i+1}\qquad(1\le i<r).$$

正支撑为空或从零起连续。[对下标距离归纳](Patterns/AxisFlowUlcOrderAll.lean)得到 **HitULC** 定义所要求的全部交叉乘积不等式，包括零行。[代回四个方向](Patterns/AxisFlowUlcRows.lean)时取 $r=k+\rho$ 和 $s=k+d$。因此对每个 $k\ge1$，[配对证明](#hit-pairs)只需再给出 **HitPairs** 就能推出 $G\ge-Az-B/4$。跨得分的配对不等式还需另证。


**为什么可以去掉最低得分限制。** 若 $s\ge4$，保留[完整的一阶矩扣减](Patterns/AxisFlowUlcRetain.lean) $c=28(s-1)/(75s)$，平移因子可取

$$1+\frac{8c}{(8c-1)(s-2)}=1+\frac{224(s-1)}{(149s-224)(s-2)}.$$

[二次式估计](Patterns/AxisFlowUlcQuadratic.lean)用到平方 $(A-(4c-1)B)^2$。当 $s=3$ 时，唯一需要比较内点的情形是 $r=4$。此时输入为 $(1-x)^{-4}$。从长度 $t=2$ 起，前一项与当前项之比至少为 $1/3$。在 $t=0,1$ 处，[两项比较](Patterns/AxisFlowUlcThreeFirst.lean)用二项式系数完成。[平移因子至多为二](Patterns/AxisFlowUlcThree.lean)。当 $s<3$ 时，至多有两个命中数取值，无需比较内点。[首个截断的判据](Patterns/AxisFlowUlcThrough.lean)只剩跨得分配对这一项额外假设。

**宽度为一。** 剩余长度随命中次数增加，[正支撑](Patterns/AxisFlowUlcOneSupport.lean)可能从正下标开始。当 $n+i=s+r+t$ 且 $2i\le r$ 时，[提出](Patterns/AxisFlowUlcOneCount.lean) $\binom{r-i}{i}\binom{s+t}{t}$。无标记首边的剩余因子为一，有标记首边的剩余因子为

$$\frac{t}{s+t}+\frac{r-2i}{r-i},$$

分母为零时该分式置零。沿下标递增，[两项都是凹函数](Patterns/AxisFlowUlcConcave.lean)。[统一定理](Patterns/AxisFlowUlcAll.lean)合并两类宽度，对任意得分和串长都给出 **HitULC**，无需得分下限或行和为正的假设。

<a name="transport"></a>
## 相邻三个得分的比较

**证明稿，验证待核。** 记 $a_i,b_i,c_i$ 为相邻三个得分下有 $i$ 次额外命中的串数。增加一个得分，在长度级数上相当于各加一个自由部件和一个有界部件。即使第二行起初的有界部件更多，[两个长度序列的序关系](Patterns/AxisFlowTransportWalk.lean)仍保持。[二项式因子](Patterns/AxisFlowTransportCore.lean)满足同向比较。合并两种首边后得到[相同下标的不等式](Patterns/AxisFlowTransportDiagonal.lean)

$$a_i c_i\le b_i^2.$$

这覆盖所有宽度、串长和中心得分，包括零项。[配对判据](#hit-pairs)只剩 $i>j$ 待证。[OffHits](Patterns/AxisFlowTransportOff.lean)恰好表示这个剩余条件。加上 $A,B\ge0$ 即可推出 $G\ge-Az-B/4$，适用于 $z\ge0$ 且中行有正支撑的情形。


对 $p,k\ge4$，先[分开两侧首边](Patterns/AxisFlowTransportMerge.lean)再比较两个下标。记两侧剩余槽数为 $r,w$，自由指标为 $s$，共同偏移为 $a$。两侧中间项的起始长度分别为 $L_i=a+s+r+(p-2)i$ 和 $L_j=a+s+w+(p-2)j$。[长度差](Patterns/AxisFlowTransportDistance.lean)满足 $0<L_i-L_j\le(p-1)(i-j)$。若存在严格超出，则[两个分母](Patterns/AxisFlowTransportActive.lean)为正，即第一侧下标 $i-1$ 和第二侧下标 $j$ 的中间计数。

[四种情形](Patterns/AxisFlowTransportCases.lean)包括两个内部方向和两个支撑边缘。内部的[相对超出量](Patterns/AxisFlowTransportRatio.lean)至多为 $(U-V)^2/(UV)$，其中 $U,V$ 是外侧与中间计数的交叉乘积，取 $U>V>0$。正向边缘有 $L_i=n+1$ 或 $L_i=n+2$。反向边缘有 $2i=r+1$。

**正向边缘。** 设 $p\ge5$、$k\ge4$、$A\ge0$，且 $A\ge1$ 或 $A(p-1)^2\ge32$。两个缺失长度的配对不等式都由[正向边缘定理](Patterns/AxisFlowTransportForwardEdge.lean)推出，无需使用 $B$。令 $d=p-2$。当 $d\ge5$ 时，[两个估计](Patterns/AxisFlowTransportSeventh.lean)

$$d^2(d-1)\le\binom{d+5}7,\qquad (d+1)^2d^2(d-1)\le32\binom{d+5}7$$

可在 $d=5$ 处展开证明。当 $d=3,4$ 时，保留[可用位置之比](Patterns/AxisFlowTransportShortEdge.lean) $q/(q+2)$，其中 $q=r-2i$。另一侧的[右邻得分比较](Patterns/AxisFlowTransportEarlyRight.lean)抵消余下因子。

**反向边缘。** 对 $p,k\ge4$，[反向边缘](Patterns/AxisFlowTransportReverseEdge.lean)只需 $Ap(p-1)\ge12$。记 $W(t)=D_{s+1,0}(t)$、$T=t+p$。[两次累加增长下界](Patterns/AxisFlowTransportPrefix.lean)得到

$$2T^2D_{s,1}(T)\ge(p-1)(s+1)(p(s+1)+T)W(t).$$

[另一侧的估计](Patterns/AxisFlowTransportReverseBoxes.lean)含有相同的因子 $p(s+1)+T$，在比较选择数之前就能消掉。对 $p\ge5$、$k\ge4$，正向边缘的系数条件也能覆盖反向边缘。[剩下两种情形](Patterns/AxisFlowTransportInterior.lean)的两侧中间计数都为正。

<a name="transport-ratio"></a>
## 支撑内部的比值

**证明稿，待验证。** 比较同一串长、同一命中次数下两个相邻得分的计数，去掉选择数后，比值为

$$g_{s,q}(t)=D_{s,q}(t+2)/D_{s+1,q+1}(t).$$

当 $p\ge1$ 时，它[随长度不增](Patterns/AxisFlowTransportRate.lean)。逐个把新增的受限部件放宽为自由部件，对 $t\le v$ 有

$$g_{s,q+h}(v)\le\frac{(s+h+1)(s+h+2)}{(s+1)(s+2)}g_{s,q}(t).$$

反向比较时，设 $s\ge1$、$q+2i\le s+1$、$t\le v\le t+pi$，记 $\delta=(v-t)/(t+1)$。当 $\delta\le1$ 时，用[四次方界](Patterns/AxisFlowTransportFourth.lean) $(1+\delta)^4$ 控制 $g_{s,q}(t)/g_{s,q+h}(v)$。当 $\delta\ge1$ 时，长度满足 $t\le pi$，可用[平方界](Patterns/AxisFlowTransportLong.lean) $4(1+\delta)^2$。所以对满足 $1\le U/V\le g_{s,q}(t)/g_{s,q+h}(v)$ 和 $V>0$ 的任意两数，都有

$$(U-V)^2\le16\delta^2 UV.$$

**两个标量判据。** 记 $K=k+1$、$q=r-2i$、$m=r-i$、$Q=(q+1)(q+2)$，令 $H(t)=D_{s,q+2}(t+p-2)/D_{s,q}(t)$。[前一命中数的计数](Patterns/AxisFlowTransportPrevious.lean)满足 $Q b_{i-1}=i(m+1)H(t)b_i$。根据[两个判据](Patterns/AxisFlowTransportCertificate.lean)，设 $p\ge5$、$k\ge4$、$A,B\ge0$ 且满足 $A\ge1$ 或 $A(p-1)^2\ge32$，只需证明

$$QK^2 x\le AK(m+1)H(t)+BQ.$$

* [正向](Patterns/AxisFlowTransportForwardRatio.lean)取 $x=16(p-1)^2/(t+1)^2$，范围为 $1\le q<k$、$m\ge q+1$、$t\ge0$。
* [反向](Patterns/AxisFlowTransportReverseRatio.lean)取 $x=(9+75(q+2)/K)/Q$，范围为 $0\le q<k$、$2(m+1)\ge K$、$t\ge2$。

两个判据都成立时，所有非负权重下，只要中间计数为正，就有 $G\ge-(Az+B/4)$。这两个充分条件都只涉及第一列。

**反向判据。** 对 $p\ge5$、$s\ge16$，[反射三次修正项](Patterns/AxisFlowTransportPileReflect.lean)可得到包含 $t=0$ 的下界。修正项的总质量为 $p^2(p^2-1)/12$。把负下标处的值延拓为零后，每对对称位置之和至少为中心值的两倍。记 $u=D_{s,q}(t-1)/D_{s,q}(t)$，[两步估计](Patterns/AxisFlowTransportRateFloor.lean)给出

$$H(t)\ge p^2\left(u+\frac{15}{8}(1-u)^2\right)\ge\frac{13}{15}p^2.$$

因此，当 $Ap^2\ge200$ 或同时有 $A\ge1$、$B\ge2000$ 时，[反向判据](Patterns/AxisFlowTransportReverseAll.lean)成立。后一种情形用 $B Q\ge1000(q+2)^2$ 配方控制一次项。对 $k\ge16$，在同一边缘条件下只剩正向判据。

<a name="transport-gaps"></a>
## 由命中数配对得到的间隙界

**证明稿，待验证。** 对 $p\ge15$、$k\ge16$，所有非负权重和中心计数为正的任意串长，[大宽度估计](Patterns/AxisFlowTransportLarge.lean)给出

$$G\ge-\frac{200z}{(p-1)^2}.$$

验证正向时，取 $X=t+1$、$Y=(s+1)(p-1)$。对从 $t$ 开始的序列使用[前缀和递推](Patterns/AxisFlowTransportTail.lean)，依次提取系数为 $\binom{p}{a+2}$ 的各项。只保留前四项。对二项式因子及长度增长率分别下估，得到

$$\frac{H(t)}{(p-1)^2}\ge\frac12+\frac{31Y}{200X}+\frac{29Y^2}{1000X(X+1)}+\frac{19Y^3}{5000X(X+1)(X+2)}.$$

当 $X\ge1$、$Y\ge238$ 时，[多项式估计](Patterns/AxisFlowTransportFourSquare.lean)表明右侧乘以 $X^2$ 后至少为 $2Y^2/25$。清去分母后，证明只用到 $10X-Y$ 和 $2Y-15X-120$ 的平方及非负余项。由此得到 $A=200/(p-1)^2$、$B=0$ 的[正向判据](Patterns/AxisFlowTransportSufficient.lean)。另一方向使用前面的[反向判据](#transport-ratio)。

**中等宽度。** 当 $p\ge7$、$k\ge75$ 时，只保留含 $\binom p6$ 的一项。[四阶下界](Patterns/AxisFlowTransportSixthRate.lean)为

$$\frac9{2000}Y^4\le X(X+1)(X+2)(X+3)H(t),\qquad Y\ge456.$$

当 $1\le X\le4$ 时，右侧的四个长度因子的乘积至多为 $57X^2$。当 $X\ge5$ 时乘积至多为 $45X^4/16$，利用 $200X^2-Y^2/25$ 的平方可得 $16Y^2\le X^2(H(t)+40000)$。两种情形均有[间隙界](Patterns/AxisFlowTransportMiddle.lean) $G\ge-(z+10000)$。

**首个截断。** 对 $P=K=1$，[大宽度分支](Patterns/AxisFlowTransportFirstLarge.lean)在 $p\ge15$、$k\ge16$ 时覆盖全部非负权重，且比较严格。若有失败点则必须 $8(p-3)z>p(p-1)$，故 $z>35/16$。此时 $-200z/(p-1)^2$ 已严格大于 $(2-4z)/3$。对 $p\ge7$、$k\ge75$，中等宽度估计在 $z>30002$ 时给出严格比较。[剩余判据](Patterns/AxisFlowTransportFirstWindow.lean)保留了原来的支撑和长串条件。

<a name="separated"></a>
## 比较相隔至少两位的长度

**证明稿，待验证。** 在铺砖模型中，对任意自由部件数及任意相邻得分的两行 $F,G$，要求

$$F(v)G(u)\le F(u)G(v)\quad(u+2\le v).$$

这个[间距条件](Patterns/AxisFlowSepOrder.lean)已足以在 $p\ge3$、中心计数为正时推出[间隙界](Patterns/AxisFlowSepGap.lean) $k^2(6p-14)G_{n,k}\ge-4(k+1)z$。特别地，满足条件的中心在[首个截断处严格安全](Patterns/AxisFlowSepFirst.lean)。

普通砖至少移动两位。处理交叉比较时，在两侧加上同一个双格砖乘积。普通核与双格核之和[恰好是两个自由部件](Patterns/AxisFlowSepCombine.lean)，因此这里只需比较相隔 $p$ 位的长度。要应用这一推论，仍需证明所考察各行满足间距条件。

**两个长度变量。** [子式级数](Patterns/AxisFlowBiMinor.lean)中 $x^iy^j$ 的系数是 $f_i g_j-f_j g_i$。若反对称级数在 $i<j$ 一侧系数非负，称它满足符号条件。乘上一个因子后若总能保留该条件，就称这个因子稳定。对角线上系数非负、向中间不减的[对称因子](Patterns/AxisFlowBiBalanced.lean)是稳定的。证明时把乘积中下标为 $(a,b)$ 和 $(b,a)$ 的项配在一起，所得两个差同号。

较弱的要求是乘上任意稳定因子后，在 $i+2\le j$ 一侧的系数非负。两行同时与正长度上支撑为区间的对数凹行、或卷积单位元做[共同卷积](Patterns/AxisFlowBiFree.lean)时，仍能保留该要求。因此任意自由部件数下的间距条件，可以归约到零个自由部件时的较弱符号要求。

<a name="bivariate"></a>
## 宽度四的二元级数

**证明稿，验证待核。** 记 $I=xy$、$P=x+y$、$H=x^2+y^2$、$h_d=\sum_{i=0}^d x^iy^{d-i}$、$E_d=y^d-x^d$。满足符号条件的级数乘上 $H$ 后，间距一处可能出现负系数。间距二处的移位至多落到对角线，其系数为零。因此即使再乘任意稳定因子，仍满足[较弱的条件](Patterns/AxisFlowBiJump.lean)。

令 $S(X)=1+X+X^2+X^3$，$D=(1-x)(1-y)$。两个二格因子的交叉项满足
$$
 F=\frac{x^2 S(y)^2+y^2 S(x)^2}{D^2}=H+2P h_2+R.
$$
[余项](Patterns/AxisFlowBiCross.lean)是一组稳定乘积之和，其中一个因子是尾和 $\sum_{d\ge3}h_d=(h_3-I h_2)/D$。代入并清分母后，一个[多项式恒等式](Patterns/AxisFlowBiCrossPoly.lean)就覆盖了所有次数。


**哪些项能配在一起？** 在 $P H^m$ 中每个二项式系数重复两次，因此这个因子稳定。偶数下标的[向内比较](Patterns/AxisFlowBiEven.lean)说明 $E_{2d}H^m$ 满足符号条件。令 $C=2P h_2$。只要含有 $C$，再乘任意个二次因子得到的乘积就稳定。若初始级数满足任一符号条件，[两项判据](Patterns/AxisFlowBiPass.lean)只要求对所有 $n\ge0$，乘上 $H^{n+1}+(n+1)C H^n$ 后仍满足该条件。[其余各项](Patterns/AxisFlowBiCubic.lean)至少含两个三次层。归纳加入稳定余项，就能得到乘上任意 $F^m$ 后的符号条件，特别适用于[偶次幂差](Patterns/AxisFlowBiRun.lean)。

**两个例外。** 记 $J_5=2E_5+I E_3-I^2 E_1$、$Q_7=E_7+I^3 E_1$。两者各乘 $H^m$ 后，最靠近对角线的系数可能为负，但它和前一项的和非负。减去 $I^a H E_1$ 的非负倍数即可[修正这两项](Patterns/AxisFlowBiCorrection.lean)。[五次层](Patterns/AxisFlowBiFive.lean)的相邻和把偏移量 $(0,6)$ 和 $(1,5)$ 分别配对，[七次层](Patterns/AxisFlowBiSeven.lean)的配对为 $(0,8),(1,7),(3,5)$。各对中较小偏移量对应的二项式系数更大或相等。

[第二个标记核](Patterns/AxisFlowBiSecond.lean)为 $Q=E_4(x^3S(y)+y^3S(x))/D^4$。其分子为 $Q_7+I E_6+I^3 E_2+P I^2 E_4+2 I^3 E_4$。因此 $QF^m$ 对所有 $m\ge0$ 满足较弱的条件。

**补偿奇数层。** 设 $a_d\ge0$、$a_1=0$ 且 $a_{2l+1}\le2a_{2l}$。对生成函数之差 $A(y)-A(x)$，[按次数提取](Patterns/AxisFlowBiDifference.lean)得到第 $d$ 层为 $a_d E_d$。在奇数层 $d=2l+1\ge3$，$E_d H^{n+1}$ 中的负移位只出现在 $i=d+2b$。在 $i<j$ 一侧就有 $2b+l\le n$。记 $C_b=\binom nb$，$C_{-1}=0$。计入权重前，前一偶数层的[预留三次项](Patterns/AxisFlowBiPayment.lean)贡献至少 $2(n+1)(C_b-C_{b-1})\ge2\binom{n+1}b$。由[奇数项上界](Patterns/AxisFlowBiOdd.lean)得到乘任意 $F^m$ 后的强符号条件。

当 $d\ge1$ 时系数分别为 $\min(d-1,p)$ 和 $d-1$、常数项均为零的[两种长度行](Patterns/AxisFlowBiStep.lean)都满足假设，其中包括宽度四的 $\alpha$。同一估计的偶数位置版本处理[短多项式](Patterns/AxisFlowBiPlus.lean) $E_2+2I E_1$。

**第一个标记核。** [部件公式](Patterns/AxisFlowBiTiles.lean)给出普通部件 $A(X)=X^2 S(X)/(1-X)$ 和双格部件 $B(X)=X^6/(1-X)^2$。设 $\alpha=A(y)-A(x)$、$\beta=A(x)B(y)-A(y)B(x)=I^2 E_4/D^2$。记 $W=(x^3 S(y)+y^3 S(x))/D^2$，余下的核为
$$
 J=\alpha W+E_4(xS(x)+yS(y))/D^3 .
$$
$3J$ 的[分子恒等式](Patterns/AxisFlowBiFirstPoly.lean)按 $D$ 的幂次分组。每个 $E_2-2I E_1$ 都带至少两个几何级数因子，可用无上界长度对处理。[其余各组](Patterns/AxisFlowBiFirstSigns.lean)只用偶次幂差、$J_5$ 和 $E_2+2I E_1$。这样无需有限系数表即可得到[四个符号结论](Patterns/AxisFlowBiFirst.lean)。

对边界 $L(X)=X/(1-X)$，令 $K_1=L(x)A(y)+L(y)A(x)$、$K_3=L(x)A(x)B(y)+L(y)A(y)B(x)$。由两个截断长度之和可知[第一个乘子](Patterns/AxisFlowBiMarkStep.lean)稳定。将[两个交叉项](Patterns/AxisFlowBiMarked.lean)一起整理，得到 $\alpha K_3+\beta K_1=I^3 J$ 和 $\beta K_3=I^5 Q$。

**回到得分行。** 记无标记行为 $V_i$，$P_i=V_i(x)V_i(y)$，并令 $Y_i=V_i+bL V_{i-1}$，其中边界权重 $b\ge0$。[路径分解](Patterns/AxisFlowBiPath.lean)把 $P_i$ 拆成稳定因子与 $F$ 的幂的乘积之和。因此 $Y_i(x)Y_i(y)$ 关于 $b$ 的常数项和二次项都能保留所需比较。记一次项系数为 $X_i$。$\alpha X_{i+1}+z\beta X_i$ 的[联合递推](Patterns/AxisFlowBiExchange.lean)中，来自无标记行的三项恰好用到 $K_1$、$I^3 J$ 和 $I^5 Q$。

[两步恒等式](Patterns/AxisFlowBiDescent.lean)把相邻得分行的子式归约到上述比较与早两步的子式乘稳定因子。两个[初始子式](Patterns/AxisFlowBiInitial.lean)均满足强符号条件。因此对任意非负权重、任意个自由部件和任意得分，间距至少二的长度都满足[所需次序](Patterns/AxisFlowBiSeparation.lean)。中心计数为正时，[宽度四的界](Patterns/AxisFlowBiFour.lean)为 $10k^2G\ge-4(k+1)z$。在 $P=K=1$ 时，余下中心满足 $p\ge5$。

<a name="first-widths"></a>
## 首个截断的实际宽度上界

**证明稿，验证待核。** [反向比较](Patterns/AxisFlowTransportJoined.lean)同时保留两列的剩余位置数，记为 $U,V$。利用 $U+V\le2(k+1)$ 可去掉原来对较大位置数的限制。这样两个标量判据从 $k\ge4$ 就适用。

对 $p\ge24$ 和 $s\ge k\ge4$，记 $X=t+1$、$Y=(s+1)(p-1)\ge115$。[前缀和](Patterns/AxisFlowTransportSmallTriangle.lean)保留四项得到
$$
 \frac{H(t)}{(p-1)^2}\ \ge\
 \frac12+\frac{13Y}{100X}+\frac{9Y^2}{500X(X+1)}+\frac{Y^3}{800X(X+1)(X+2)}
 \ \ge\ \frac{Y^2}{32X^2}.
$$
[最后一个不等式](Patterns/AxisFlowTransportSmallSquare.lean)分 $1\le X\le4$ 和 $X\ge4$。在后一段，将变量平移四个单位就能判定判别式的符号。取 $A=512/(p-1)^2$ 和 $B=0$ 得 $G\ge-Az$。由于 $A\le1$，且这一宽度范围内首个截断的失效要求 $z>35/16$，所以比较严格成立。

与宽度四的比较合用，得到 $P=K=1$ 的[等价判据](Patterns/AxisFlowTransportSmallWide.lean)，仅需考虑 $5\le p\le23$。余下情形仍涉及权重、得分和串长。


### 剩余宽度的反向配对

记 $R$ 为得分比率。[位移不等式](Patterns/AxisFlowTransportPairedShift.lean)在 $s\ge2$ 时给出 $R_{s,q+2b}(t+(p-1)b)\le R_{s,q}(t)$。多出 $d=i-j>0$ 次命中时，对侧低分项至少多出 $(p-2)d+1$ 个长度单位。因此当 $p\ge5$ 时可作 $b=\lfloor(3d+1)/4\rfloor$ 次位移。直接比较高分项与对侧低分项的乘积，另一乘积由两个对角不等式控制。所得 [$d^2$ 的系数](Patterns/AxisFlowTransportShiftExcess.lean)至多为
$$\frac{4+5(q+2)/(k+1)}{(q+1)(q+2)}.$$
当 $s\ge4$ 时，[前一项比率](Patterns/AxisFlowTransportShiftFloor.lean)至少为 $5p^2/6$，故 $Ap^2\ge15$ 足以处理所有内部反向配对。在边界条件 $A\ge1$ 或 $A(p-1)^2\ge32$ 下，若 $p\ge5$、$k\ge4$ 且 $A,B\ge0$，则[只需正向判据](Patterns/AxisFlowTransportShiftAll.lean)。

### 正向比较的两个界

直接比较低分项与对侧高分项能省下两个长度单位，位移至多为 $(p-2)d-1$。[直接判据](Patterns/AxisFlowTransportDirectCost.lean)可估计得分比率的变化，也可估计整个混合乘积。后一种估计保留因子 $(t+1)(t+2)$，也适用于 $t=0$。

当 $B=0$ 时，记 $H$ 为前一项比率。正向比较的一个[充分条件](Patterns/AxisFlowTransportDirectLength.lean)是
$$16(p-2)^2(k+1)(q+1)\le (t+1)^2 A H.$$
使用前面的四项可得[更强的界](Patterns/AxisFlowTransportDirectWide.lean) $G\ge-200(p-2)^2z/(p-1)^4$，适用于 $p\ge15$、$k\ge16$。

<a name="bounded-parts"></a>
## 长度估计中保留受限部件

**证明稿，验证待核。** 记 $B_{s,q}(t)$ 为 $s+1$ 个自由部件与 $q$ 个取值在 $0,\ldots,p-1$ 的部件组成长度的方案数，负长度按零计。当 $p,s,q\ge1$ 时有[一阶矩恒等式](Patterns/AxisFlowTransportMoment.lean)
$$(t+1)B_{s-1,q}(t+1)=(s+q)B_{s,q}(t)-pq B_{s,q-1}(t+1-p).$$
将窗口内的项反向配对，再取[切线界](Patterns/AxisFlowTransportTangentLoss.lean)，所得下界乘子为 $s+15q/16-at$，条件是 $8a(p-1)s\ge9q$ 且 $p\ge2$。

当 $p\ge11$、$s\ge4$、$1\le q<s$ 时，令 $X=s+q$。依次取 $a=1/8,1/8,3/16$ 可得[三次多项式](Patterns/AxisFlowTransportMomentPoly.lean) $F(X,t)$。[比率估计](Patterns/AxisFlowTransportMomentFloor.lean)为
$$(p-2)^2 F(X,t)\le(t+1)(t+2)(t+3)H.$$
两组平方分解分别处理[短长度](Patterns/AxisFlowTransportMomentShort.lean) $0\le t\le13$ 与[长长度](Patterns/AxisFlowTransportMomentLong.lean) $t\ge14$，用于正向比较。

### 对首个截断的推论

当 $p\ge11$、$k\ge4$、$z\ge0$ 且中间计数为正时，[两段比较](Patterns/AxisFlowTransportEleven.lean)合起来给出
$$G\ge-15z/16.$$
对 $t\ge14$ 使用 $4(k+1)(q+1)\le(X+1)(X+3)$。对 $t\le13$，得分比率分子中的附加因子至多为 $5/4$，两个长度因子的乘积至多为 $25(p-2)^2/4$。短长度多项式估计正好包含这两个上界的乘积。

当 $P=K=1$ 时，宽度至少为十一的竞争中心必须满足 $z>55/32$，这时所得线性下界严格高于参考值。与有效性等价的[剩余判据](Patterns/AxisFlowTransportElevenFirst.lean)仅涉及 $5\le p\le10$。每个宽度仍涉及不同的得分、长度和权重。

### 宽度十

四个二项式权重恰为 $45,120,210,252$。记命中次数差为 $d$。[两段长度估计](Patterns/AxisFlowTransportTenSquares.lean)分别从 $t\ge9$ 开始处理 $d=1$，从 $t\ge16$ 开始处理任意 $d\ge1$。其余情形有 $t\le15$ 且 $t\le8d$，故[整个乘积](Patterns/AxisFlowTransportTenHead.lean)中的两个长度因子分别至多为 $16d$ 和 $17d$。

由此得到 [$G\ge-11z/12$](Patterns/AxisFlowTransportTen.lean)，条件是 $p=10$、$k\ge4$。当 $P=K=1$ 时，若出现等号则 $z>45/28$，在此范围所得下界严格高于参考值。[剩余判据](Patterns/AxisFlowTransportTenFirst.lean)仅涉及 $5\le p\le9$。

### 宽度九

用权重为 $36,84,126,126$ 的[三次式 $F$](Patterns/AxisFlowTransportNinePoly.lean)。设 $k\ge4$、$k\le s$、$1\le q<k$、$d\ge1$。[长度估计](Patterns/AxisFlowTransportNineLength.lean)在 $t\ge40$ 或 $t\ge9d+3$ 时可按斜率 $8/9$ 支付正向代价。多出一、二、三次命中时，阈值依次是 $12,21,30$。

短词取 $X=s+q$、$U=(31X+15-3t)/32$。在 $X-5$ 和 $X$ 处分段，得到[整个乘积的不等式](Patterns/AxisFlowTransportNineShort.lean)
$$
145(X+1)(X+3)X(X-1)(t+3)\le F(X,t)U(U+1)\qquad(0\le t\le39).
$$

保留 $U$ 的作用可从另一侧看出。把另一侧的受限部件数记为 $u$，两格平移后的余量记为 $v$。由 $u+1\ge q+2d$ 和 $v+1\le t+7d$，在 $t\le9d+2$ 时有 $U\le s+1+15u/16-9(v+1)/64$。[两次应用矩估计](Patterns/AxisFlowTransportRateTrade.lean)得到 $(v+1)(v+2)R(s,u,v)\ge U(U+1)$。由于 $513<580\cdot8/9$，这就足够支付代价。

[所得下界](Patterns/AxisFlowTransportNine.lean)为 $G\ge-8z/9$，条件是 $p=9$、$k\ge4$。在 $P=K=1$ 处，若出现等号则 $z>3/2$，此时下界严格高于参考值。[剩余判据](Patterns/AxisFlowTransportNineFirst.lean)仅涉及 $5\le p\le8$。

<a name="window-change"></a>
## 受限窗口末项的变化

**证明稿，待核验。** 记 $B_{s,q}(t)$ 为 $(1-x)^{-s-1}(1+x+\dots+x^{p-1})^q$ 的 $x^t$ 系数，负下标取零。令 $r_t=B_{s,q}(t-1)/B_{s,q}(t)$。对 $p\ge1$、$s\ge2$ 有[保留两端因子的估计](Patterns/AxisFlowTransportRatioSpan.lean)
$$
s(r_{t+d}-r_t)\le d(1-r_t)(1-r_{t+d}).
$$
逐步除以两端的剩余比例，所得相邻不等式可以直接相加。

现设 $p\ge2$、$s\ge1$，记 $D=B_{s+1,q+1}$、$a_t=1-pB_{s+1,q}(t-p+1)/D(t)$。从每一项中减去相同的量，得到[三角加权和](Patterns/AxisFlowTransportWindowMass.lean)
$$
a_t D(t)=\sum_{i=0}^{p-2}(i+1)B_{s,q}(t-i).
$$
该比例随长度非增、随受限部件数非减。[一步的降幅](Patterns/AxisFlowTransportWindowPeel.lean)满足
$$
s(a_t-a_{t+1})D(t)\le p(p-1)(1-r_t)B_{s,q}(t-p+2)
$$
其中 $t+2\ge p$。更早的步数中该比例始终为一。

### 宽度五至八的一段位移

对 $p=5,6,7,8$，依次取 $c_p=13/10,7/5,3/2,3/2$。[几何估计](Patterns/AxisFlowTransportWindowBound.lean)用窗口末端的比率控制此前的每个比率。只需要如下单变量不等式
$$
p(p-1)(p-2)(1-x)x^{p-2}\le c_p\sum_{i=0}^{p-2}(i+1)x^i\qquad(x\ge0).
$$
分点依次为 $61/100,2/3,5/7,3/4$。分点以上平移原点至分点，分点以下用分点除以 $1+u$ 代入，取 $u\ge0$，零点单独处理。两次展开的系数都非负。

由此对任意长度得到[整段位移的上界](Patterns/AxisFlowTransportWindowDelay.lean)
$$
s(a_t-a_{t+p-2})\le c_p a_t .
$$
后一个窗口还可以增加受限部件数。

### 分母中的自由部件

取 $p\ge2$、$s\ge1$。用自由部件替换受限部件时产生因子 $W_q(t)=B_{s+1,q}(t)/B_{s,q+1}(t)$。增加两个受限部件后，位移 $p-1$ 的比较由卷积平方的次序得到。当位移为 $p-2$ 时，[少走一步的代价](Patterns/AxisFlowTransportWindowPriceDelay.lean)满足
$$
(s+1)(W_q(t)-W_{q+2}(t+p-2))\le W_q(t) E,\qquad
E=\frac{p B_{s,l}(t-p+1)}{B_{s+1,l+1}(t)},\quad l=\max(q-1,0).
$$
后面会用到[两条三角估计](Patterns/AxisFlowTransportWindowLastScale.lean)，即 $(p-1)E\le2a_t$ 和 $(p+1)E\le2$，其中剩余比例取下标 $l$。

### 增加两个受限部件

取 $5\le p\le8$、$s\ge4$ 和 $q+2\le s$，记
$$
Q_q(t)=(t+1)(t+2)\frac{B_{s-1,q}(t+2)}{B_{s,q}(t)}.
$$
[归一化后的比较](Patterns/AxisFlowTransportWindowMove.lean)是
$$
Q_q(t)\le Q_{q+2}(t+p-2).
$$
[因式分解](Patterns/AxisFlowTransportWindowFactor.lean)给出两个相邻的矩因子和 $W_q(t)$。把两项矩因子写成 $s+qa_1$ 和 $s+1+qa_2$。这里的比例取 $l=\max(q-1,0)$，对应长度 $t+1,t$ 和自由阶数 $s,s+1$。[相邻比较](Patterns/AxisFlowTransportWindowAdjacent.lean)给出 $a_2\le2a_1$。由于第一个矩因子至多是第二个的两倍，可以把第一项增量的四分之一计入第二项。

[合并后的增量](Patterns/AxisFlowTransportWindowMarginLower.lean)足以支付分母修正中的两项，
$$
2-c_p+\frac14\left(2-\frac{c_p s}{s-1}\right)
\ge \frac2{p-1}+\frac{2(s-1)}{(s+1)(p+1)}.
$$

### 正向配对的代价

对 $d=i-j\ge1$，在完整位移 $d(p-2)$ 上迭代比较 $d$ 次。另一侧实际位移较小，最后使用未归一化比率的单调性。记 $h=p-2$，把[正向超额](Patterns/AxisFlowTransportMoveSquare.lean)除以中列两项的乘积，所得上界为
$$
d^2\frac{h^2(2t+h+3)^2}{(t+1)(t+2)(t+h+1)(t+h+2)}.
$$
[所得判据](Patterns/AxisFlowTransportMoveTest.lean)与 $d$ 无关，适用于内部正向配对，边界与反向比较仍需单独处理。

### 宽度六至八

把四个二项式权重除以 $(p-2)^2$ 后分别保留 $7/9,5/4,15/16,3/8$。[同一个三次式](Patterns/AxisFlowTransportSixPoly.lean)适用于 $6\le p\le8$。在 $s+q=t+5$ 处划分，两侧的[多项式展开](Patterns/AxisFlowTransportSixSquare.lean)系数都非负。代价除以位移的平方后单调递减，故只需用四步代价。对最早的两个长度，[直接二项式比较](Patterns/AxisFlowTransportMoveEarly.lean)覆盖包括五在内的四个宽度。

对 $6\le p\le8$、$k\ge4$，由此得到 [$G\ge-4z/5$](Patterns/AxisFlowTransportSixFirst.lean)。当 $P=K=1$ 时，较小得分已经严格。若 $z\le5/4$，用初始窗口。若 $z>5/4$，新下界严格高于参考值。[剩余判据](Patterns/AxisFlowTransportSixFirst.lean)只涉及 $p=5$。

宽度五时令 $X=s+q$、$D_j=B_{5,s-j,q}(t+j)$、$H=B_{5,s,q+2}(t+3)/D_0$。用受限和中的五项给出末项贡献的[二次上界](Patterns/AxisFlowTransportFiveEndpoint.lean)。当 $s\ge4$、$1\le q<s$ 时，记 $w_j=9(t+j)^2/25+L_j(t+j)$，其中 $(L_0,L_1,L_2)=(0,1/2,13/4)$。[三次平移](Patterns/AxisFlowTransportFiveSteps.lean)满足 $[X(X-j)-w_j]D_j\le X(t+j+1)D_{j+1}$。按权重 $10,10,5,1$ 合并得到[多项式下界](Patterns/AxisFlowTransportFiveFloor.lean) $F(X,t)\le X(t+1)(t+2)(t+3)H$。

<a name="first-ray"></a>
## 首个截断的整条非负射线

**草稿，验证待核。** 当 $P=K=1$ 时，[成立集](Patterns/AxisFlowTransportFirstRay.lean)为 $[0,\infty)$。对每个 $z\ge0$，任一有限串的正中心都满足 $D_1(z)<G$。由锐性知下确界等于 $D_1(z)$，且永远取不到。串长和得分均无上界限制。

最后一个宽度是 $p=5$。沿用[上节记号](#window-change)，所需的估计为

$$
45(k+1)(q+1)(t+3)^2\le H(t+1)(t+2)(t+4)(t+5).
$$

* 当 $t=0$ 时，[精确比率](Patterns/AxisFlowTransportFiveStart.lean)为 $\binom{X+5}{3}$。在 $X=5$ 处直接代入 $k=s=4$、$q=1$。
* 当 $1\le t\le X-3$ 时，[三次多项式展开](Patterns/AxisFlowTransportFiveMiddle.lean)分别代入 $(X,t)=(5+u+4v,1+v),(5+4u+v,1+u+v),(5+u,2+u)$，其中 $u,v\ge0$。前两种覆盖 $X\ge t+4$，第三种覆盖 $X=t+3$。
* 当 $t\ge X-2$ 时，[常数下界](Patterns/AxisFlowTransportFiveLong.lean) $H\ge125/6$ 已经足够。

由此对 $p=5$、$k\ge4$ 得到 [$G\ge-4z/5$](Patterns/AxisFlowTransportFiveBudget.lean)。汇总所有宽度的严格比较，再结合[大截断定理](Patterns/AxisFlowHighCutoff.lean)，得到中间范围 $1\le K<10^{18}$、$P\ge1$、$P+K\ge3$。下文再用[第二组参数的全轴定理](#second-ray)缩小这一范围。

<a name="diagonal-gain"></a>
## 固定命中次数时比较相邻得分

**草稿，验证待核。** 对任意正宽度和正得分，记自由阶数为 $s=k+\delta$，得分行中 $z^i$ 的系数为 $b_{k,i}$。对任意串长、四个方向及每个 $i\ge0$，有

$$
(s+1)b_{k-1,i}b_{k+1,i}\le s b_{k,i}^2 .
$$

为说明这个因子，记 $R_{s,q}(t)=B_{p,s,q}(t+2)/B_{p,s+1,q+1}(t)$，用 $L$ 表示[窗口一阶矩](Patterns/AxisFlowTransportWindowLevel.lean)。令 $A=L_{s,q}(t+1)$、$B=L_{s+1,q+1}(\max(t-1,0))$。在 $q\le s$、$s\ge1$ 时，增加自由阶数会[降低末项占比](Patterns/AxisFlowPivotShare.lean)，从而有 $A\le2s$、$(s+1)A\le sB$。因此

$$
\frac{(s+1)A}{A+t+2}\le\frac{sB}{B+t},\qquad
(s+1)R_{s-1,q}(t)\le sR_{s,q}(t).
$$

在第一个不等式中清分母可得[第二个不等式](Patterns/AxisFlowPivotRate.lean)。即使右侧增加受限部件、缩短剩余长度，结论仍然成立。按首边拆开的[四个乘积](Patterns/AxisFlowPivotDiagonal.lean)都有同一上界。不同命中次数的乘积还需单独比较。

### 从对角项到整行

将低一分的行和前一命中次数的系数同时乘以 $\lambda=(s+1)/s$。这时对角项已有所需符号。若[不同命中次数的配对比较](Patterns/AxisFlowPivotCut.lean)在代价 $A,B\ge0$ 下成立，用同一方差估计便得到

$$
G\ge \frac{k+1}{s+1}-Az-\frac{B}{4}.
$$

当 $k\ge2$ 时，截距严格大于 $2/3$。若 $B=0$、$A\le4/(3P^2)$，便可推出[得分截断为一时的严格比较](Patterns/AxisFlowPivotLine.lean)。这些推论以缩放后不同命中次数的配对比较为条件。

### 最低得分为一时缩小宽度范围

[原来的三个判据](Patterns/AxisFlowPivotCertificates.lean)足以推出缩放后的配对不等式。在两个支持边界上，中间项为零。在内部，缩放保留低一分的两项之比，并增大前一命中次数的系数。对 $K=1$，所有满足 $p\ge24$ 且 $(p-1)^2\ge384P^2$ 的有限正中心都严格超过参考值。若 $k\ge16$，只需 $p\ge15$ 且 $(p-1)^2\ge150P^2$。

取 $P=2$ 时，[第一步归约](Patterns/AxisFlowPivotSecond.lean)只涉及 $2\le p\le40$ 且 $k\ge4$ 的中心，若 $p\ge26$ 则另有 $k\le15$。这里仍需考察所有满足正性条件的长度。

<a name="width-two-newton"></a>
## 实际宽度二的牛顿不等式

**证明稿，待验证。** 只要所有配对权重下的双格长度序列都对数凹，就有[固定次数的比较](Patterns/AxisFlowFibreMinor.lean)。在 $p=2,3$ 时，这对一切 $z\ge0$ 成立。证明先分离可选的首边，比较相差一格和两格的无标记行，再把首边合回去。

取 $p=2$。用 $B_{r,s}$ 表示 $r$ 格、二项式次数为 $s$ 的加权计数，长度 $n$ 已扣除边界偏移。首边标记为 $e=0,1$。[根的位置](Patterns/FourRecurrence.lean)和相应的[牛顿不等式](Patterns/AxisFlowFibreNewton.lean)只需权重非负。令 $t=n-2r+\lfloor3(r+e)/2\rfloor-s$。若 $1\le r\le s+1$、$2r\le n$、$s,t\ge1$ 且 $B_{r,s}>0$，[两次比较](Patterns/AxisFlowFibreRectangle.lean)给出

$$
(s+1)(t+1)B_{r-1,s-1}B_{r+1,s+1}\le stB_{r-1,s}B_{r+1,s}.
$$

余下的问题是比较**二项式次数相同**的三行。

令 $F_j=\binom{n-2i-j}{s}$，在支撑外取零。对 $r\le s+1$，[卡西尼递推](Patterns/AxisFlowFibreDefect.lean)把 $B_{r-1,s}B_{r+1,s}-B_{r,s}^2$ 的上界化为以下[端点项](Patterns/AxisFlowFibreEnds.lean)。

* 当 $r=2i+1$ 时，上界为 $z^{2i+1}F_0F_2$。
* 当 $r=2i+2$ 时，若 $e=0$，上界为零。若 $e=1$ 且 $z\ge1$，上界为 $z^{2i+1}F_2(F_0+F_1)$。

估计中间行的下界时，奇数情形保留[一个普通块](Patterns/AxisFlowFibreTerms.lean)，偶数情形保留[零个或两个普通块](Patterns/AxisFlowFibreTwoTerms.lean)。在 $r=4$、$e=1$ 时，[三个最短普通块](Patterns/AxisFlowFibreFourth.lean)还能多给出 $F_1$。

记 $h=n-(2i+1)-s$、$D=s+h$。两个[二项式比值](Patterns/AxisFlowFibreAdjacent.lean)给出 $(h+1)F_0=(D+1)F_1$ 和 $DF_2=hF_1$。在奇数格且 $i\ge2$ 时，[清去分母](Patterns/AxisFlowFibreOddTest.lean)得 $6F_0F_2\le(i+1)(F_1+F_2)^2$。有首边标记的偶数格情形用 $2F_1\le(2i+5)F_2$ [配方](Patterns/AxisFlowFibreEvenSquare.lean)。若 $z\ge1$、$4\le k\le r\le s+1$、$s\le r+1$ 且 $n\ge r+s+1$，两种情形得到[同一相对误差界](Patterns/AxisFlowFibreError.lean)

$$
3(k+1)(B_{r-1,s}B_{r+1,s}-B_{r,s}^2)\le zB_{r,s}^2.
$$

回到实际得分，用 $G$ 表示归一化间隙。在 $k\ge4$ 且 $z\ge1$ 时，右邻行计数为正保证 $n\ge r+s+1$。利用 $s\le k+1$，结合牛顿因子和相对误差得

$$
G\ge\frac{k+1}{s+1}-\frac{s}{s+1}\frac z3>\frac{2-z}{3}.
$$

右邻行计数为零时，$G=k+1$，所以[四种方向](Patterns/AxisFlowFibreWords.lean)都满足此比较。结合单位区间和前三个得分的结论，对 $(P,K)=(2,1)$ 在所有 $z\ge0$ 上都能[排除实际宽度二](Patterns/AxisFlowFibreSecond.lean)。这一步把范围缩至 $3\le p\le40$、$k\ge4$，且 $p\ge26$ 时可限于 $k\le15$。

<a name="row-newton"></a>
## 前缀和的阶乘加权不等式

**证明稿，待验证。** 取在零点为零、托普利茨二阶子式非负的非负行 $F$。记 $Y_n=\sum_{i<n}F_i$、$Z_n=\sum_{i<n}Y_i$、$F_{-1}=0$。对 $i<j$ 考察[双下标条件](Patterns/AxisFlowRowDelta.lean)

$$
2s(F_iY_j-F_jY_i)\ge (j-i-1)F_iF_{j-1}+(j-i+1)F_{i-1}F_j.
$$

此条件在[卷积下封闭](Patterns/AxisFlowRowProduct.lean)。若两行分别满足参数 $s,t$ 的条件，卷积就满足参数 $s+t$ 的条件。证明把一阶矩的平移分配到两个因子，再用乘积法则和[柯西–比内公式](Patterns/AxisFlowRowConvolution.lean)。取 $j=n$，以较小的 $F_{i-1}F_n$ 替代 $F_i F_{n-1}$。[对 $i<n$ 求和](Patterns/AxisFlowRowSums.lean)得

$$
(s+1)F_n Z_n\le sY_n^2.
$$

在 $p=3$ 时，[自由因子与普通块](Patterns/AxisFlowRowFree.lean)满足参数为一的条件。[双格因子](Patterns/AxisFlowRowPairTest.lean)的参数为二，对所有 $z\ge0$ 适用。其长度 $4,5,6$ 处的值是 $1,4+z,10+2z$，从长度 $7$ 起等于 $9(n-5)+z(n-4)$。因此一次式范围之外只需检查有限个短长度。

[路径分解](Patterns/AxisFlowRowBatch.lean)覆盖所有无标记行。恢复首边时有四个乘积，格数之差为零到二。若 $2\le r\le s+1$、$n\ge r-1+s$ 且 $B_{r,s}>0$，[比较结果](Patterns/AxisFlowRowDiagonal.lean)为

$$
(s+1)B_{r-1,s-1}B_{r+1,s+1}\le sB_{r-1,s}B_{r+1,s}.
$$

估计[宽度三的误差](Patterns/AxisFlowRowThreeError.lean)时，写成 $r=2i+1$ 或 $r=2i+2$，取 $x,y,u$ 为延迟 $3i+1,3i+2,3i+3$ 处的三个二项式。由二项式关于上标的对数凹性，奇数格的损失至多为 $z^{2i+1}xy$。当 $z\ge1$ 时，有首边标记的偶数格损失至多为 $z^{2i+1}(xy+xu+yu)$。最小的偶数情形也有[精确的平方分解](Patterns/AxisFlowRowThreeSquare.lean)

$$
(2x+2y+3u)^2-15(xy+xu+yu)=\tfrac{15}4(x-y)^2+\tfrac14(x+y-6u)^2.
$$

当 $k\ge4$ 时，得到与宽度二相同的相对误差界。在 $p=3$、$z\ge1$ 时，[四种方向](Patterns/AxisFlowRowThreeWords.lean)均有 $G>(2-z)/3$。计入更小的得分和权重后，$(P,K)=(2,1)$ 的[剩余比较](Patterns/AxisFlowRowThreeSecond.lean)只涉及 $4\le p\le40$、$k\ge4$，且 $p\ge26$ 时有 $k\le15$。

<a name="row-blocks"></a>
## 先合并因子再比较长度

**证明稿，待验证。** 固定次数的比较只要求[整条无标记行对数凹](Patterns/AxisFlowFibreBase.lean)，可以在合并因子后验证。对于含 $i$ 格的因子组或整行，[前缀和条件](#row-newton)的参数在 $i=0$ 时取 $0$，在 $i=1$ 时取 $2$，在 $i\ge2$ 时取 $2i-1$。每个额外自由因子使参数增加一。若中心满足 $2\le k$、$1\le s\le k+1$、$2\le r\le\min(k+1,s+1)$，则低一分的计数行可把[总参数](Patterns/AxisFlowRowParameters.lean)提高到 $2k$。当 $p\ge1$、$n\ge r-1+s$ 且 $B_{r,s}>0$ 时，得到[有条件的乘积界](Patterns/AxisFlowRowScaled.lean)

$$
(2k+1)B_{r-1,s-1}B_{r+1,s+1}\le 2k B_{r-1,s} B_{r+1,s}.
$$

当 $p=4$ 时，[整数检验](Patterns/AxisFlowRowGridCheck.lean)同时检查核不等式和前缀和不等式的混合项，覆盖所有长度对。对 $h$ 格的块取 $c=4h+1$。在三角形 $i\le j<c$ 内逐点检查，在 $i<c\le j$ 时沿 $j$ 作向前差分，在 $c\le i\le j$ 时改用变量 $i-c,j-i$。各变量的[次数上界](Patterns/AxisFlowRowGridDegree.lean)为 $4h+1$，因此后两项也只需有限次检查。[二格与三格](Patterns/AxisFlowRowGridSmall.lean)的端点分别为 $0,4$ 和 $0,13$。[四格](Patterns/AxisFlowRowGridFour.lean)的两个参数都取自 $\{0,13\}$，交换顺序的两组端点只需计算一次。这三种块的前缀和参数依次为 $3,5,7$。

由[双线性](Patterns/AxisFlowRowGridPolar.lean)可把端点不等式推广到角点行的非负线性组合。对参数[分别作线性插值](Patterns/AxisFlowRowGridInterpolate.lean)可知，权重在 $[0,4]$ 的双格、单格与权重在 $[0,13]$ 的双格的卷积，以及两个权重均在 $[0,13]$ 的双格的卷积，都满足[两项分块条件](Patterns/AxisFlowRowGridBlocks.lean)。

当 $0\le z\le16/5$ 时，缩放后的谱权重均不超过 $64/5<13$。把因子两两分组，若奇数路径剩下一个因子，就把它与单格合并。在正偶数路径上，完美匹配唯一，故最高项系数为 $1$，可以把[权重不超过一的因子](Patterns/AxisFlowRowSmallFactor.lean)放在最前面。缩放后这个因子的权重至多为 $16/5<4$。这样在 $p=4$ 时可证[任意长度的无标记路径都满足条件](Patterns/AxisFlowRowFourAssembly.lean)。

另一项估计只要求无标记路径满足核条件。记 $B=B_{r,s}$，$H=B_{r-1,s}B_{r+1,s}$。当 $p\ge4$、$z\ge1$、$4\le k\le r\le s+1$ 时，两种边界都满足[同次数估计](Patterns/AxisFlowRowWideError.lean)

$$
6(k+1)(H-B^2)\le zB^2.
$$

令 $f_j$ 表示偏移为 $pi+j$ 的二项式系数，记 $T=\sum_{j=1}^{p-1}f_j$。对称偏移配对给出[平方界](Patterns/AxisFlowRowWideSquare.lean) $T^2\ge(p-1)^2 f_0f_p$。若 $r=2i+2$ 且边界为一，[保留首个普通格](Patterns/AxisFlowRowWideExtra.lean)可将下界提高到 $B\ge z^i(i+1)(T+pf_p)$。平方中的交叉项足以控制偶数情形的剩余误差。

事实上，[乘积比较](Patterns/AxisFlowRowWideGain.lean)的非负参数只要满足 $t\le2k+1$ 即可，因为 $z\ge1$ 时有 $6(k+1)-4(t+1)+(t+2)z\ge1$。因此在 $p=4$ 时，上面的估计给出 $G>(2-z)/3$，其有效范围到达 $z=16/5$，要求 $k\ge4$ 且 $z\ge1$。更大的权重由[分离下界](Patterns/AxisFlowSepFirst.lean) $G\ge-z/8$ 处理。单位区间和不超过三的得分已知有严格不等式。因此在 $(P,K)=(2,1)$ 时，[余下比较](Patterns/AxisFlowRowFourSecond.lean)只需考虑 $5\le p\le40$、$k\ge4$，其中 $p\ge26$ 时还可要求 $k\le15$。

<a name="adjacent-lengths"></a>
## 宽度从五起的相邻长度比较

**证明稿，验证待核。** 设 $F$ 按词长计数一个 $h$ 格的块，令 $U_i=\sum_{j<i} F_j$。对 $i\ge2$，在对数凹性之外再检查

$$
2s(F_iU_{i+1}-F_{i+1}U_i)\ge F_{i+1}(F_{i-1}+F_i)
$$

对谱区间各端点的行，把两条不等式都写成双线性形式。[平移后的分区](Patterns/AxisFlowLagCover.lean)覆盖每个整数 $p\ge5$。在 $p=3+x+y$ 的条带上，检查象限 $x\ge2$ 及从 $(0,2)$ 和 $(1,1)$ 出发的两条线。在最后的条带上只平移宽度。上式的[混合项多项式](Patterns/AxisFlowLagCheck.lean)对每个变量的次数至多为 $4h-1$。向前差分非负即可证明整个条带上的不等式。

| 格数 | 谱区间 | 参数 |
|---|---|---|
| [二格](Patterns/AxisFlowLagSmall.lean) | $[0,2]$ | $4$ |
| [三格](Patterns/AxisFlowLagThree.lean) | $[0,4]$ | $6$ |
| [四格](Patterns/AxisFlowLagFour.lean) | $[0,8]^2$ | $8$ |
| [二格](Patterns/AxisFlowLagTwoHigh.lean) | $[0,4]$ | $8$ |
| [三格](Patterns/AxisFlowLagThreeHigh.lean) | $[0,8]$ | $12$ |
| [四格](Patterns/AxisFlowLagFourHigh.lean) | $[0,16]^2$ | $16$ |

对 $F_1=0$ 的非减核，从一个正项开始[累加相邻不等式](Patterns/AxisFlowRowAdjacent.lean)。滞后一项的比值 $F_{i-1}/F_i$ 单调不减且至多为一，因而可推出任意 $i\le j$ 的双长度判据。起始零项单独处理。[单个普通格](Patterns/AxisFlowRowSingle.lean)在任意宽度只需参数 $2$。对有 $2m+1$ 格的奇数路径，最高项系数是 $m+1\le2^m$。当 $m>0$ 时可以[选出一个权重不超过二的谱因子](Patterns/AxisFlowRowOddFactors.lean)和单格合并。因此三格块只需取四格块单个权重上界的一半。

对 $b\in\{2,4\}$ 和 $0\le z\le b$，把谱因子两两配对，至多留下一个。偶数路径上留下的因子缩放后权重至多为 $b$，奇数路径上则至多为 $2b$。其余因子的权重至多为 $4b$。因此在所有 $p\ge5$ 时，[两张表](Patterns/AxisFlowRowRateActual.lean)都推出任意正长度 $i$ 的[无标记路径](Patterns/AxisFlowRowRatePath.lean)满足核与前缀和条件，参数为 $bi$。空路径使用卷积单位元。

从路径到对角乘积要再添 $s-i$ 个自由因子。当 $1\le b$、$i\le k$、$s\le k+1$ 时，总参数满足 $s-i+bi\le bk+1$。对任一可用的参数 $t$，[统一估计](Patterns/AxisFlowRowScaled.lean)给出 $(t+1)A\le tH$，其中 $A$ 是对角乘积，$H$ 则在同样的两个外侧行取中央次数。[线性选取](Patterns/AxisFlowRowLinear.lean)给出 $t=bk+1$。

在固定次数估计中，因 $p\ge4$ 时 $2p\le(p-1)^2$，内部和估计中的因子 $8$ 可换为 $2p$，偶数行平方的交叉项也能用它控制。再用 $i\ge1$ 时的 $4(2i+3)\le5(i+1)^2$，在上面同样的光滑性、次数和边界条件下得到[误差界](Patterns/AxisFlowRowWideError.lean) $d(k+1)(H-B^2)\le zB^2$，其中 $0\le d\le8p/5$。当 $p\ge5$ 时取 $d=8$。在 $0\le t\le4k+1$ 和 $z\ge2$ 时有 $24(k+1)-16(t+1)+(5t+8)z>0$，从而可与 $(2-z)/3$ 作[严格比较](Patterns/AxisFlowRowWideLinear.lean)。

[合并上述估计](Patterns/AxisFlowRowSecondInitial.lean)得到 $[0,4]\subseteq V_{2,1}$。整个区间上的下确界是 $(2-z)/3$，且没有正的有限中心能取到它。当 $1\le z\le2$ 时用 $t=2k+1$ 和 $d=6$，当 $2\le z\le4$ 时用 $t=4k+1$ 和 $d=8$。其余情形由已有的小宽度、低分数及单位区间估计覆盖。权重大于四的部分还需单独处理。

<a name="wide-moments"></a>
## 在矩估计中保留两个格数

**证明稿，验证待核。** 记 $B_{s,q}(t)$ 为 $(1-x)^{-s-1}(1+x+\cdots+x^{p-1})^q$ 中 $t$ 次项的系数，令 $L=B_{s,q+2}(t+p-2)/B_{s,q}(t)$。对 $p\ge18$、$s\ge4$、$1\le q<s$ 和 $t\ge0$，[前一项的估计](Patterns/AxisFlowPivotMomentRate.lean)为

$$
(t+1)^2 L\ge48(p-2)^2s(q+1).
$$

保留移位卷积的[前四项](Patterns/AxisFlowPivotMomentWeights.lean)，各自的权重除以 $(p-2)^2$ 后至少为 $1/2,51/16,191/16,267/8$。三步矩估计给出关于 $X=s+q$ 和 $t$ 的多项式。当 $X\ge6$ 时用 $4s(q+1)\le(X+1)^2$，当 $X=5$ 时用 $s(q+1)=8$。两种情况下，[扣除明确的平方项](Patterns/AxisFlowPivotMomentScalar.lean)后各项系数都非负。

在[正向比较](Patterns/AxisFlowPivotExactForward.lean)中直接配对低一分与高一分的项。这样省下两个位置，在命中次数 $i>j$ 时，延迟至多为 $(p-2)(i-j)-1$。提高自由阶数就能吸收低一分项的因子 $(s+1)/s$。[前一项](Patterns/AxisFlowPivotExact.lean)上也保留这一因子。于是当中央项为正时，上述估计给出的正向比较可取斜率 $1/3$。

在[反向比较](Patterns/AxisFlowPivotExactReverse.lean)中，令 $m=r-i$、$q=r-2i$，保留 $2(m+1)\ge k+1+q$。因 $p\ge18$ 时 $L\ge5p^2/6\ge270$，可用同一斜率。对 $k\ge4$ 和 $z\ge0$，[合并后的不等式](Patterns/AxisFlowPivotWider.lean)为 $G\ge(k+1)/(s+1)-z/3$。再加上低分数情形，对所有 $p\ge18$ 的正有限中心都有 $G>(2-z)/3$。

因此对 $(P,K)=(2,1)$，[整条非负射线都有效](Patterns/AxisFlowPivotRemaining.lean)这一命题等价于只在 $z>4$、$5\le p\le17$、$k\ge4$ 时验证 $G\ge(2-z)/3$。下文的[几何和估计](#window-slope)把这十三个宽度进一步缩到两个。

其中一部分可以推广到更小的宽度。在反向比较中设 $d=i-j$、$u=w-2j$、$a=\max(0,u-1-q-2\lfloor(3d+1)/4\rfloor)$。当 $a>0$ 时，[二项式系数的分母](Patterns/AxisFlowPivotDelay.lean)至少多出 $a$ 个位置，可以吸收一个因子 $1+a/(k+1)$，另一个因子用平方估计。这样斜率 $1/3$ 的[反向比较](Patterns/AxisFlowPivotDelayBudget.lean)只要求 $L\ge30$，故在 $p\ge6$ 且 $2i\le r$ 时成立。正向比较和零项边界需另证。

当 $2i=r+1$ 时，中间项为零。迭代五次前缀不等式，边界只需对 $x\ge0$ 证明 [$18x(px+1)\le p((1+x)^5-1)$](Patterns/AxisFlowPivotFifth.lean)，这在 $p\ge5$ 时成立。合并两种情形，$p\ge6$ 的[反向比较](Patterns/AxisFlowPivotFifthEdge.lean)全部成立。

在中间项首次为正之前，只有紧挨着的两个长度可能贡献正向边界项。当 $p\ge6$ 时，相应的[二项式系数](Patterns/AxisFlowPivotIncrement.lean)至少按 $(p-2)^2$ 的速度增长。因此在 $p=6$ 展开即可得到这段范围内斜率为 $1/3$ 的[两条边界比较](Patterns/AxisFlowPivotEarly.lean)。下一步处理中间项为正的正向比较。

<a name="window-slope"></a>
## 几何和的统一估计

**证明稿，验证待核。** 对 $p\ge7$、$m=p-2$ 和 $x\ge0$，[统一不等式](Patterns/AxisFlowPivotGeometric.lean)为

$$
 p(p-1)(p-2)(1-x)x^m\le (2-4/p)\sum_{i=0}^m(i+1)x^i.
$$

把右侧的和除以 $x^m$，在 $x>0$ 时取 $a=m/(m+2)$ 处的[切线](Patterns/AxisFlowPivotTangent.lean)。逐项相消可得[斜率](Patterns/AxisFlowPivotSlope.lean)，保留 $(1+2/m)^m$ 的前六项可得[切点处的函数值下界](Patterns/AxisFlowPivotContact.lean)。齐次形式的证明还覆盖 $x=0$。下面用这个估计控制系数比值。

在自由格数 $s\ge4$ 时记 $R(q,t)=B_{s,q}(t+2)/B_{s+1,q+1}(t)$。若 $p\ge5$ 且 $q+2d\le s$，则[归一化比值](Patterns/AxisFlowPivotIterate.lean) $(t+1)(t+2)R(q,t)$ 在把 $(q,t)$ 换成 $(q+2d,t+(p-2)d)$ 时不减。对 $p\ge7$，两个[层因子](Patterns/AxisFlowPivotGain.lean)各自的增量至少是相应窗口占比的 $4/p$ 倍，合起来足以抵消[代价的变化](Patterns/AxisFlowPivotPrice.lean)。所得[正向估计](Patterns/AxisFlowPivotDistortion.lean)保留了两个长度因子。

另一个几何和估计控制有界窗口的最后一项。对 $p\ge7$ 和 $y\ge0$，[连续幂的和](Patterns/AxisFlowPivotMean.lean)满足 $\sum_{i=0}^{p-1}(1+y)^i\ge8py$。当 $p=7$ 时减去 $35(y+5/3)(y-1/3)^2$ 即可。取 $y=s/t$，倒序读取窗口，得到对 $q\ge1$ 和 $s\ge1$ 成立的[系数比较](Patterns/AxisFlowPivotEndpoint.lean)

$$
 (s+q-qt/(8s))B_{s,q}(t)\le(t+1)B_{s-1,q}(t+1).
$$

当 $t=0$ 时，最后一项为零，结论也成立。

将倒序窗口估计连用三次。当 $p\ge7$、$s\ge4$ 且 $1\le q<s$ 时，得到[系数估计](Patterns/AxisFlowPivotSevenLength.lean)

$$
3s(q+1)(p-2)^2(2t+p+1)^2\le L(t+1)(t+2)(t+p-1)(t+p).
$$

这里 $L$ 是[矩估计](#wide-moments)中定义的比值。[四个二项式权重](Patterns/AxisFlowPivotSevenWeights.lean)除以 $(p-2)^2$ 后，分别至少为 $1/2,7/5,7/5,21/25$。最后的[多项式比较](Patterns/AxisFlowPivotSevenSquare.lean)把 $s+q$ 平移五个单位，再减去五个带非负因子的平方项。

合并这些估计，得到对 $p\ge7$、$z\ge0$ 的所有正有限中心成立的[严格比较](Patterns/AxisFlowPivotTwoWidths.lean)。具体来说，当 $k\ge4$ 时，[间隙下界](Patterns/AxisFlowPivotSevenPay.lean)为 $G\ge(k+1)/(s+1)-z/3$，其中 $s\le k+1$。更小的得分由低得分结论覆盖。因此对 $(P,K)=(2,1)$，整条非负半轴都有效等价于每个正中心满足

$$
G\ge(2-z)/3\qquad(z>4,\ p\in\{5,6\},\ k\ge4)
$$

下文的[放置数估计](#six-slots)将进一步排除其中的宽度六。

<a name="six-slots"></a>
## 宽度六的二项式因子

**证明稿，验证待核。** 对 $p=6$、$s\ge4$ 和 $1\le q<s$，前一项系数的估计保留五个二项式项。[六项不等式](Patterns/AxisFlowPivotSixMean.lean) $\sum_{i=0}^5(1+x)^i\ge40x$ 对所有 $x\ge0$ 成立。它给出单步矩估计中的损失项 $3qt/(20s)$。连续应用四次，每次把自由格数减一。

即使 $s=4$，仍能精确算出长度为零时的[最后一个卷积系数](Patterns/AxisFlowPivotSixWeights.lean)。因此五个权重 $15,20,15,6,1$ 全部可以用于 $(t+1)(t+2)(t+3)(t+4)L$ 的[四次多项式下界](Patterns/AxisFlowPivotSixFloor.lean)。

[多项式证明](Patterns/AxisFlowPivotSixScalar.lean)以 $9t=4(s+q-5)$ 为分界。在两侧分别用非负的差作新变量，所有系数随即非负。所得[长度比较](Patterns/AxisFlowPivotSixRate.lean)右侧带有因子 $(19q+7t+12)/(20q)$。要得到斜率 $1/3$，还需在配对比较中处理这个因子。

记 $d=i-j$，其中 $j<i$。[放置数比较](Patterns/AxisFlowPivotPlacement.lean)在比值上界中保留了因子 $q/(q+d)$。用不等式 $(1-x)^2(19+56x)\le20$ 在 $x\le1$ 时[消去乘子](Patterns/AxisFlowPivotSixRatio.lean)，再与前面的情形合并，得到对 $p\ge6$、$z\ge0$ 的所有正有限中心成立的[严格不等式](Patterns/AxisFlowPivotSixLift.lean)。

对 $(P,K)=(2,1)$，整条非负半轴都有效等价于下列[最后一个宽度的比较](Patterns/AxisFlowPivotFiveOnly.lean)

$$
G\ge(2-z)/3\qquad(z>4,\ p=5,\ k\ge4).
$$

比较须对满足这些参数条件的每个正中心成立，得分和串长仍无上界。

<a name="five-slots"></a>
## 宽度五的反向比较

**证明稿，验证待核。** 一个宽度五的有界变量可换成两个长度单位的位移。其示性函数与 $n+1$ 的卷积在 $n=2$ 处为 $6$，从 $n\ge3$ 起等于 $5(n-1)$。加入其余变量后，[所得的序关系](Patterns/AxisFlowPivotSingle.lean)仍然成立。因此当 $s\ge2$ 时，对所有 $b\ge0$，$(q+b,t+2b)$ 处的[比率](Patterns/AxisFlowPivotSingleRate.lean)不超过 $(q,t)$ 处的比率。

当 $p=5$、$k\ge4$ 时，取一对允许的行，命中次数满足 $i>j$、$2i\le r$。令 $q=r-2i$、$d=i-j$。在反向项起作用时，[反向乘积](Patterns/AxisFlowPivotSingleShift.lean)与中心乘积的比值至多为 $(q+1+2d)/(q+1)$。由此得到斜率为 $(k+2)/(3(k+2-j))$ 的[系数估计](Patterns/AxisFlowPivotSingleBudget.lean)。这一步覆盖系数对的反向比较。

取非负命中序列 $f$，其超对数凹阶数为 $r\le k+1$，且超过 $r$ 的系数为零。记 $f_{-1}=0$。当 $i>j$ 且 $j\le r$ 时，[保留槽数的比较式](Patterns/AxisFlowPivotSlotPrice.lean)为

$$
\frac{k+2}{3(k+2-j)}\frac{(i-j)^2}i f_{i-1}f_j
\le \frac{i-j}3(f_{i-1}f_j-f_{j-1}f_i).
$$

只需考虑 $j\le r$ 的项。当 $p=5$ 时，[两侧边界](Patterns/AxisFlowPivotShortEdge.lean)的斜率都可取常数 $1/3$。正向边界从剩余长度一出发，先算出[精确初始比率](Patterns/AxisFlowPivotShortGate.lean)，再迭代位移。正向内部比较仍待解决。

还可以[按命中总数给出精确上界](Patterns/AxisFlowPivotBalanceFixed.lean)。设序列 $f$ 的超对数凹阶数为 $r$ 且 $f_N=0$。在 $0\le i,j\le N$ 的方格内记 $h=i+j$、$d=i-j$。对每个固定的 $h$，

$$
(2r-1)\sum_{i+j=h}d^2 f_i f_j\le h(2r-h)\sum_{i+j=h} f_i f_j .
$$

证明在带符号的子式和中[移动一个下标](Patterns/AxisFlowPivotSkew.lean)，也覆盖总权重为零的分组。若 $f$ 非负且支撑止于 $r<N$，则对任意 $b_h\ge0$，较简单的修正项 $b_h(d^2-h)f_if_j$ 求和后非正。当 $z\ge0$ 时，乘以 $z^h$ 后求和仍然非正。由此得到的[充分判据](Patterns/AxisFlowPivotBalanceTest.lean)在 $k\ge4$ 时推出 $G>(2-z)/3$。仍需选定合适的 $b_h$ 并证明相应的系数不等式。

在 $p=5$ 时，重新缩放后的行满足[随长度变化的对角估计](Patterns/AxisFlowPivotPaceDiagonal.lean)。当 $1\le r\le s+1$、$s\ge1$、剩余长度 $t\ge0$ 时，两个相邻系数之积至多为中心系数平方乘以

$$
\left(\frac{3s+6}{3s+5}\right)^2 \frac{t}{t+4}.
$$

若两个剩余长度的均值不超过 $L$，$k\le s$，且两种方向的乘积都不超过正的中心乘积的 $Y>0$ 倍，则两种乘积之和除以中心乘积再减二，[至多为](Patterns/AxisFlowPivotPacePaid.lean)

$$
\left(1+\frac{49}{4(L+72)}\right)\frac{(Y-1)^2}{Y}
-\max\left(0,\frac7{L+16}-\frac2{k+1}\right).
$$

当 $h>0$ 时取 $b_h=(k+1)\max(0,7/(L+16)-2/(k+1))/h$，另取 $b_0=0$。同一命中总数使用相同的 $L$。当 $p=5$、$k\ge4$ 且中心乘积为正时，只要正向乘积不超过反向和中心乘积中的较大者，加入带符号的修正项后[反向估计](Patterns/AxisFlowPivotTurnApply.lean)仍然成立。对[相同命中次数](Patterns/AxisFlowPivotSamePay.lean)，先把两个混合乘积平均，再扣除修正项。这也覆盖槽数相差一的情形。

### 不含权重变量的充分条件

令 $d=i-j$，$q$ 为未用槽数，$t$ 为较大命中次数处的剩余长度。取 $k\ge4$、$k\le s\le k+1$、$q\ge1$、$k-1\le q+2i\le k+1$、$i>j$、$t\ge0$，令 $t+3d/2\le L\le t+3d/2+1$。记 $R$ 为 $(5,s,q,t)$ 处的[前一命中项的系数比](Patterns/AxisFlowTransportPrevious.lean)，并记

$$
Y=\frac q{q+d}\frac{3s+6}{3s+5}
\frac{(t+3d)(t+3d+1)}{(t+1)(t+2)},\qquad
A=\frac{(s+1)(k+2)(q+i+1)R}{3s(k+2-j)(k+1)(q+1)(q+2)}.
$$

当 $2(t+3(d-1))\le s$ 时取 $Y'=Y\cdot5s/(5s+7(d-1))$，否则取 $Y'=Y$。考虑[正向判据](Patterns/AxisFlowPivotForwardTest.lean)，它要求在 $Y'\ge1$ 时满足

$$
\left(1+\frac{49}{4(L+72)}\right)\frac{(Y'-1)^2}{Y'}\le
d^2\left(A+\frac{\max(0,7/(L+16)-2/(k+1))}{i+j}\right).
$$

这个条件[推出](Patterns/AxisFlowPivotMeanRay.lean) $E(2,1)=[0,\infty)$。正向乘积的初步上界 $Y$ 用到了[最后一个长度步](Patterns/AxisFlowPivotPaceAhead.lean)。四种边界选取共用同一[剩余长度均值上界](Patterns/AxisFlowPivotMeanPosition.lean)。

当 $s\ge4$、$1\le q<s$ 时，三个矩不等式给出 $R$ 的[三次多项式下界](Patterns/AxisFlowPivotFivePoly.lean)。令 $X=s+q$、$a=X-t/5$、$b=X-1-(t+1)/5$、$c=X-2-3(t+2)/10$，则

$$
R\ge 10+\frac{10a}{t+1}+\frac{5ab}{(t+1)(t+2)}+\frac{abc}{(t+1)(t+2)(t+3)}.
$$

[五项幂和估计](Patterns/AxisFlowPivotFiveMean.lean)控制有界变量达到上限带来的损失。三次多项式下界对所有剩余长度成立。

当 $5q\le2t+1$ 时，[正向因子](Patterns/AxisFlowPivotFiveLong.lean)满足 $Y\le(q+1+2d)/(q+1)$。由于 $(Y-1)^2/Y$ 在 $Y\ge1$ 上递增，反向估计就能推出这一段的[目标不等式](Patterns/AxisFlowPivotFiveLongPay.lean)。当 $Y'\ge1$ 时，同样的比较也适用于 $Y'\le Y$。

在较短的剩余长度上还有一个更强的估计。记 $C_s(q,t)=(t+1)(t+2)\operatorname{scoreRate}(5,s,q,t)$。当 $s\ge4$、$q+2\le s$、$2(t+3)\le s$ 时，[单步增长估计](Patterns/AxisFlowPivotFiveStep.lean)给出

$$
C_s(q+2,t+3)\ge\left(1+\frac7{5s}\right)C_s(q,t).
$$

[相邻的两个层级](Patterns/AxisFlowPivotFiveBoost.lean)各自至少增加 $3/2$，足以抵消限制每一项大小时[最后一个因子可能出现的损失](Patterns/AxisFlowPivotFiveProduct.lean)。

对前 $l\le d$ 步，只要 $2(t+3l)\le s$，[迭代估计](Patterns/AxisFlowPivotFiveRepeat.lean)就给出至少 $1+7l/(5s)$ 倍的增长。条件允许时取 $l=d-1$，得到[上界 $Y'$](Patterns/AxisFlowPivotScaledAhead.lean)。因此只需证明 $2t+1<5q$ 时的[短段判据](Patterns/AxisFlowPivotScaledTest.lean)。该判据能推出 $(2,1)$ 的整条射线，判据本身由下文的[多项式证明](#second-ray)给出。

### 核验多项式的符号

[整数比较](Patterns/AxisFlowPackSign.lean)现在也适用于有符号系数。对四元多项式，先将[四个指数按混合进位制编码](Patterns/AxisFlowPackIndex.lean)。若系数绝对值之和严格小于 $2^k$，就以 $2^{k+1}$ 为底，给每个系数加上 $2^k$。所得数位的最高位为一，当且仅当原系数非负。[可靠性定理](Patterns/AxisFlowPackTerm.lean)证明了检验通过的多项式在四个变量均非负时取非负值。系数界和位掩码都由 Lean 内核核验。

记 $x=q-1$、$y=j$、$u=d-1$、$e=s+1-q-2i$。[多项式判据](Patterns/AxisFlowPackFiveForm.lean)按是否使用增长估计划分为两种。对 $0\le e\le3$ 且 $2t\le5x+3$ 的情形，[覆盖定理](Patterns/AxisFlowPackFiveCover.lean)证明，或者原多项式非负，或者 $2t+4u\le x+2y$ 且改进后的多项式非负。证明将 $2t\le5x$ 的区域分成[十一个锥](Patterns/AxisFlowPackFiveJoinRight.lean)，其余三个可能的差值按[奇偶性](Patterns/AxisFlowPackFiveEdges.lean)处理。四个变量均没有搜索上限。

<a name="second-ray"></a>

## $(P,K)=(2,1)$ 时的整条非负射线

对每个 $z\ge0$，[第二组参数的全轴定理](Patterns/AxisFlowPivotSecondRay.lean)给出

$$
E(2,1)=[0,\infty),\qquad \Gamma_{2,1}(z)=\frac{2-z}{3}.
$$

中心权重为正时，任何有限串都取不到这个下确界。结论覆盖全部四种方向、所有实际宽度 $p\ge2$ 和所有得分 $k\ge1$。

最后一步是[短段比较](Patterns/AxisFlowPackFiveShort.lean)。[多项式归约](Patterns/AxisFlowPackFiveClear.lean)用到的分母均为正。[前一命中项的贡献](Patterns/AxisFlowPackFiveCost.lean)用三次多项式下界估计，取 $L$ 所在区间的两个端点分别控制[误差和方差修正](Patterns/AxisFlowPackFiveCredit.lean)。[单对命中数的比较](Patterns/AxisFlowPackFivePay.lean)随后给出含 $Y'$ 的目标不等式。

原全称命题等价于只在 $1\le K<10^{18}$、$P\ge1$ 且 $P\ge3\ \lor\ K\ge2$ 的范围内证明区间数上界。见 [Lean 定理与归约](Patterns/AxisFlowPivotSecondRay.lean)。

<a name="third-cutoff"></a>

## 首个奇得分相同的两组参数

取 $P=1$、$K\in\{2,3\}$。当 $z\ge1$ 时，两个参照函数都不超过

$$
T(z)=\frac45\left(1-\frac{4z^3}{(1+2z)^2}\right).
$$

[两个初等比较](Patterns/AxisFlowTipTarget.lean)分别给出 $T(z)\le7/9-z/3$（$z\ge1$）和 $T(z)\le(2-z)/3$（$z\ge3/2$）。用后者可在任意宽度 $p\ge2$ 下直接应用第二组参数的全轴定理。用前者可在 $k\ge4$ 时处理[宽度二和三](Patterns/AxisFlowTipWords.lean)，再借助[宽度至少六的估计](Patterns/AxisFlowPivotSixLift.lean)处理 $p\ge6$。

当 $p=4,5$ 且边界项非零时，次数必为 $k$，因此 [Newton 比较](Patterns/AxisFlowTipBudget.lean)中的对角参数可减一。这就给出了[偶数行情形的界](Patterns/AxisFlowTipEvens.lean)，其中 $p=5$、$k=4$ 的系数估计恰好取等。当 $z>1$ 时，[参照函数严格低于直线](Patterns/AxisFlowTipPrice.lean)，补足了最后所需的严格性。合并各宽度后，在必要区间内，任何低于或等于参照值的中心都必须满足 $p=1$、$k\ge4$ 和 $z>1$。见[归约定理](Patterns/AxisFlowTipOuter.lean)。

### 宽度一与任意非负权重

记 $r$ 为槽数，$s$ 为二项式次数，$n$ 为扣除边界偏移后的长度，$e\in\{0,1\}$ 为边界指示量。定义

$$
F_0=1,\quad F_1=1+e(1+X),\quad F_{r+2}=F_{r+1}+z(1+X)F_r.
$$

当 $z\ge0$ 时，[虚部符号的递推](Patterns/AxisFlowStemSide.lean)证明了[所有根均为实根](Patterns/AxisFlowStemFactor.lean)。多项式在非负轴上为正，因此每个根都为负。[逐次分离一次因子](Patterns/AxisFlowStemSplit.lean)给出阶数为 $\lfloor(r+e)/2\rfloor$ 的 Newton 不等式。当 $r\le n$ 时，[次数生成函数](Patterns/AxisFlowStemSeries.lean)的系数是 $B_{r,s}=[X^s]\,(1+X)^{n-r}F_r$。令 $t=n-r+\lfloor(r+e)/2\rfloor-s$。在 $1\le r\le s+1$、$s,t\ge1$ 且 $B_{r,s}>0$ 时，可得[对角比较](Patterns/AxisFlowStemRectangle.lean)

$$
(s+1)(t+1)B_{r-1,s-1}B_{r+1,s+1}\le stB_{r-1,s}B_{r+1,s}.
$$

上邻项为正时，[长度条件自动满足](Patterns/AxisFlowStemSupport.lean)。

[同次比较的误差](Patterns/AxisFlowStemLoss.lean)随奇偶性而变。当 $e=0$ 且 $r$ 为偶数时没有损失。当 $e=1$ 且 $r=2i+1$ 时，利用首项可在 $s=k$ 下得到[斜率为 $-1/2$ 的直线比较](Patterns/AxisFlowStemMarked.lean)。对另外两种情形，记 $X=\binom{n-i}{s}$、$Y=\binom{n-i-1}{s}$。当 $z\ge1$ 时，损失至多为 $z^{2i+1}XY$。在 $e=0$、$r=2i+1$ 且 $i\ge2$ 时，[两项下界](Patterns/AxisFlowStemTwoTerms.lean)保留了五个槽中放置一对相邻槽的 $4$ 种方式带来的贡献。

对 $e=0$、$r=2i+1$ 且 $i\ge2$，[两个相邻二项式恒等式](Patterns/AxisFlowFibreAdjacent.lean)给出

$$
z(s+t)B_{r,s}\ge z^iY\big((i+1)z(s+t)+4t\big).
$$

对 $e=1$、$r=2i+2$，相应下界为 $B_{r,s}\ge z^iY(z+i+1)$。[消去分母后的多项式](Patterns/AxisFlowStemTest.lean)需要[五组系数检查](Patterns/AxisFlowStemSigns.lean)。奇数行取较大次数时，分别检查 $t=1$ 和 $t\ge2$。区间 $1\le z\le9/2$ 的变量替换包括两个端点。这给出了[奇数行比较](Patterns/AxisFlowStemOdd.lean)与[偶数行比较](Patterns/AxisFlowStemEven.lean)。

<a name="third-interval"></a>

### 截断二和三的精确区间

[宽度一的估计](Patterns/AxisFlowStemWords.lean)补齐了前面的归约。对 $K\in\{2,3\}$，[严格界](Patterns/AxisFlowTipStrict.lean)在整个必要区间内成立。任一合法有限中心的间隙均严格大于下确界，右端点也一样。[共同端点定理](Patterns/AxisFlowTipQuartic.lean)给出

$$
E(1,2)=E(1,3)=[0,w],\qquad 4.413436023<w<4.413436024,
$$

其中 $w$ 是方程 $3+16z+30z^2+10z^3-4z^4=0$ 的唯一正根。两个参照函数的常数项不同，但成立集相同。

[剩余的全称命题](Patterns/AxisFlowTipRemaining.lean)要求在正整数 $P,K$ 满足 $K<10^{18}$ 且符合下式时证明区间数上界。

$$
P\ge3\quad\lor\quad(P=2\ \land\ K\ge2)\quad\lor\quad K\ge4.
$$

<a name="trio-ray"></a>

### 最低得分为一时的宽度三估计

取 $P=3,K=1$，在 $[0,5]$ 上的[下确界](Patterns/AxisFlowPathLineInitial.lean)为 $2/3-4z/27$，任何有限中心都取不到。[两个宽度的判据](Patterns/AxisFlowSixSpreadGap.lean)先将 $E(3,1)=[0,\infty)$ 归约到以下不等式

$$
G\ge 2/3-4z/27\qquad(4\le p\le5,\ k\ge4,\ z>1).
$$

[路径多项式比较](Patterns/AxisFlowPathLineRemainder.lean)将范围缩小到 $p=4,\ 4\le k\le14,\ 28/5<z<29$ 和 $p=5,\ k\ge4,\ z>5$。下文的[行列式加强界](Patterns/AxisFlowSpareLine.lean)排除了第一类。现在只需检查第二类中任意长度的正支撑中心。

在实际宽度 $p=3$ 时，计入偶数行的[两个额外位置](Patterns/AxisFlowTrioFirst.lean)后，三个连续项的重数为 $1,2,3$。由[平方估计](Patterns/AxisFlowTrioSquares.lean)得到

$$
G\ge\frac{k+1}{k+2}-\frac{z}{\max(7,k+2)}
\quad(k\ge4,\ z\ge1).
$$

结合单位区间和低得分的结果，这一宽度在所有非负权重下都满足[严格比较](Patterns/AxisFlowTrioWords.lean)。[第一步归约](Patterns/AxisFlowTrioRange.lean)排除了宽度至少六十的情形。

由[四项估计](Patterns/AxisFlowTrioWeights.lean)和[平方证书](Patterns/AxisFlowTrioSquare.lean)可以降低宽度上界。[宽度至少十的估计](Patterns/AxisFlowTrioTen.lean)为 $G\ge(k+1)/(s+1)-4z/27$，其中 $k\ge4$，$s\in\{k,k+1\}$。由此得到[六个宽度的判据](Patterns/AxisFlowTrioNarrow.lean)。

当 $p\in\{8,9\}$ 时，在前一命中数的计数中保留[第五项](Patterns/AxisFlowOctWeights.lean)，再保留位置因子，就能处理[内部正向乘积](Patterns/AxisFlowOctForward.lean)。[三个多项式比较](Patterns/AxisFlowOctSigns.lean)以首个可行位置为起点，按 $3(s+q-5)/4$ 和 $s+q-5$ 两处分段。

反向比较中，当 $p\ge5$ 时，[一个受限段](Patterns/AxisFlowDelayOrder.lean)只需移动 $p-3$ 个长度单位。结合之前两个受限段移动 $p-1$ 的结果，可以[每两次命中处理三个受限段](Patterns/AxisFlowDelayThird.lean)。在估计中保留命中数的差，就能处理 $p\ge7$ 的[内部反向乘积](Patterns/AxisFlowDelayPay.lean)。[反向边界](Patterns/AxisFlowDelayBoundary.lean)使用连续七步的估计。结合正向比较，得到[四个宽度的判据](Patterns/AxisFlowDelayFour.lean)。

当 $p=7$ 时，[保留六个系数](Patterns/AxisFlowSevenRate.lean)，权重依次为 $6,5,4,3,2,1$。相邻下标可以[节省一个位置](Patterns/AxisFlowSevenUnit.lean)，将移动步数从五步降到四步。下标间距更大时，在 $t+5d\le s+q$ 的范围内利用[连续移动带来的增量](Patterns/AxisFlowSevenRepeat.lean)加强比较。[七个多项式检查](Patterns/AxisFlowSevenChecks.lean)及其[覆盖证明](Patterns/AxisFlowSevenSigns.lean)给出全部范围内的[正向不等式](Patterns/AxisFlowSevenPay.lean)。

当 $p=6$ 时，[两个支撑边界](Patterns/AxisFlowSixEdgeEnds.lean)都已处理。反向边界用到的[六步估计](Patterns/AxisFlowSixEdgeGain.lean)在前五步使用倒数第二个位置，保留了 $k=4$ 时需要的一项。

对于内部反向比较，当 $p\ge5$ 时，[位置数不等式](Patterns/AxisFlowReverseBoundPlaces.lean)能消去两个比值因子。当 $p\ge6$ 时，得到的[反向估计](Patterns/AxisFlowReverseBoundPay.lean)还留有 $25/24$ 的因子。

在 $p=6$ 的[正向比较](Patterns/AxisFlowSixSpreadForward.lean)中，保留[五个系数](Patterns/AxisFlowSixWindowChain.lean)，权重依次为 $5,4,3,2,1$。当 $t<3q$ 时，由[整数范围覆盖](Patterns/AxisFlowPackSixCover.lean)选取两个估计中的一个。当 $t\ge3q$ 时，[长区间不等式](Patterns/AxisFlowPackSixLong.lean)允许直接使用反向比值。

对一对命中次数 $i,j$，剩下的修正项是 $(i-j)^2-(i+j)$ 的倍数。[平均位置](Patterns/AxisFlowSixSpreadMean.lean)只依赖于总数 $i+j$，所以总数给定后，每对下标的乘数相同。超对数凹性保证加权和非正。由此得到[从宽度六开始的严格界](Patterns/AxisFlowSixSpreadGap.lean)，从[原判据](Patterns/AxisFlowSevenThree.lean)中排除了 $p=6$。

对宽度四和五，从两端开始[配对路径多项式的根](Patterns/AxisFlowPathPairsArrange.lean)。每对的参数 $x,y$ 满足 $x+y\le5$。若剩下一个参数，偶数长度路径上它至多为一，奇数长度路径上至多为二。

对 $x,y\ge0$ 和 $x+y\le2u$，由 $xy\le u(x+y)/2$ 知 $(x+y,xy)$ 落在以 $(0,0),(2u,0),(2u,u^2)$ 为顶点的[三角形](Patterns/AxisFlowPathLineTriangle.lean)内。每对参数只需检查[三个顶点](Patterns/AxisFlowPathGridFour.lean)及其混合乘积。结合[各分块的估计](Patterns/AxisFlowPathLineIntervals.lean)，得到宽度四到 $28/5$、宽度五到 $5$ 的[严格界](Patterns/AxisFlowPathLineMedium.lean)。宽度四超过 $28/5$ 后，分离子式还覆盖了 $k\ge15$ 或 $z\ge29$ 的情形。

宽度四时，逐步移除双格的过程中可以[保留更多中心行的项](Patterns/AxisFlowSpareRetain.lean)。每个双格至少有十种等长的普通格替换方式。[预留一个有上界的格子](Patterns/AxisFlowSpareCap.lean)还可在[边界估计](Patterns/AxisFlowSpareBoundary.lean)中多计四份。结合分离比较可得

$$
56(z+5)^2G\ge -5z^3\qquad(p=4,\ k\ge4,\ z\ge0).
$$

当 $z\ge28/5$ 时，这一下界严格大于 $2/3-4z/27$。由此完成[宽度四在任意长度的证明](Patterns/AxisFlowSpareLine.lean)。

<a name="pieces"></a>

## 不改变双格数时的逐项比较

对较短的串，按双格数把铺法分组。取 $p\ge1$，记
$$
 B(s,q,i,t)=\binom{q+i}{i}D_{s,q}(t),\quad
 D_{s,q}(t)=[x^t]\,(1-x)^{-s-1}(1+x+\cdots+x^{p-1})^q .
$$
这里 $s+1$ 个部件无上界，$q$ 个部件至多为 $p-1$，$t$ 为余量。[原始计数公式](Patterns/AxisFlowTwoPieces.lean)将 $i$ 个双格的放置数与权重分开。[相邻余量的增长界](Patterns/AxisFlowBoxes.lean)为
$$
 1+\frac{s}{t+1}\le \frac{D_{s,q}(t+1)}{D_{s,q}(t)}
 \le 1+\frac{s+q}{t+1}.
$$

对非负整数指标，若 $q\le s+2$ 且满足下列任一组条件，[`Patterns.Weighted.AxisFlow.unchanged`](Patterns/AxisFlowTwoPieces.lean) 给出
$$
 B(s,q,i,t+2) B(s+2,w+1,j,v)
 \le 64 B(s+1,q+1,i,t) B(s+1,w,j,v+2).
$$
两组条件分别为

* $q+1<3(w+2)$, $w+j+1\le q+i+3$, $6\le q+i+1$, $v+2\le t+1$.
* $j\le i$, $q\le w$, $2(v+2)\le7(t+1)$.

在 $v+2\le h(t+1)$ 时，[部件比较](Patterns/AxisFlowUnmoved.lean)的代价至多为 $4h(h+1)$。[二项式因子](Patterns/AxisFlowPlacements.lean)在第一组至多为八，第二组至多为一。这里比较单个乘积，整行比较还要覆盖双格数需要改变的项。

<a name="to-left"></a>

## 从右邻移走一个双格

沿用[固定双格数的计数](#pieces) $B$。设 $p\ge55$, $i\le j$, $v\le t$, $q\le s+3$, $d(p-2)\le t$。若 $w=0,\ q\le2d$ 或 $2(w+1)\le q+1,\ q\le3d$，则 [`Patterns.Weighted.AxisFlow.transfer`](Patterns/AxisFlowTransfer.lean) 给出
$$
 B(s,q+1,i,t+p) B(s+2,w,j+1,v)
 \le 25 B(s+1,q,i+1,t) B(s+1,w+1,j,v+p).
$$
双格总数不变。[交换部件](Patterns/AxisFlowTransferBoxes.lean)至多引入因子 $2(1+q/(t+1))^p$。其中[幂次部分](Patterns/AxisFlowStepCost.lean)在第一种情形至多为 $10$，在第二种至多为 $25$。第二种情形中[二项式因子](Patterns/AxisFlowTransferCounts.lean)至多为一半。

两边都没有普通格时，将右邻一个双格移除。若 $p\ge32$, $15(t+p)\le4p(s+2)$ 且 $k\le2(i+1)$，则 [`Patterns.Weighted.AxisFlow.full_piece`](Patterns/AxisFlowFullCost.lean) 给出
$$
 5(kp)^2 B(s,0,i,t+p+2) B(s+2,0,i+1,t)
 \le 9 B(s+1,1,i,t+p)^2 .
$$
补回权重后，这一项多出一个因子 $z$。上述两个结论均为逐项比较。

<a name="to-right"></a>

## 从左邻移走一个双格

取 $p\ge55$, $k\ge278$, $H=p-4$，沿用[分项计数](#pieces)。左邻移走一个双格后多一个自由部件、三个有界部件。这四个部件的[余量前缀](Patterns/AxisFlowFour.lean)截至 $h<p$ 时有 $\binom{h+4}4$ 种选法。

* **移到右边。** 若 $j\le i$, $q+2\le w$, $k\le2(q+i+2)$, $w+j+3\le k+2$, $25(s+1+w)\le51s$, $51t+26H\le25v$ 且 $25(v+s+2)\le18p(s+2)$，则 [`Patterns.Weighted.AxisFlow.return_dimer`](Patterns/AxisFlowReturnDimer.lean) 给出
$$
 B(s,q,i+1,t) B(s+2,w+3,j,v+H)
 \le 85 B(s+1,q+3,i,t+H) B(s+1,w,j+1,v).
$$
[铺法数](Patterns/AxisFlowLeftCounts.lean)至多引入因子 $41/10$。对[部件计数](Patterns/AxisFlowFourCost.lean)，余量不超过 $H-1$ 的公共部分至多引入因子一，尾部至多再加 $(18/25)/(37/1000)$。

* **移除。** 若 $k\le s+1$, $5(t+H)\le11p$, $v+2\le5p$, $q\le w$ 且 $w+j+1\le2k$，则 [`Patterns.Weighted.AxisFlow.drop_dimer`](Patterns/AxisFlowDropDimer.lean) 给出
$$
 10(kp)^2 B(s,q,i+1,t) B(s+2,w+1,j,v)
 \le B(s+1,q+3,i,t+H) B(s+1,w,j,v+2).
$$
这里[短前缀](Patterns/AxisFlowRapid.lean)取到 $\lfloor p/5\rfloor$，仍留下至少 $24$ 步增长。补回权重后多出一个因子 $z$。

<a name="short-words"></a>

## 高权重下的短串

记 $N=n-\epsilon$ 为扣除方向偏移后的可用长度。取 $p\ge55$, $k\ge278$, $4N\le3(k+1)p$, $z\ge0$。对**四个方向**的原始计数 $b_i$，[`Patterns.Weighted.AxisFlow.short_product`](Patterns/AxisFlowShortProduct.lean) 给出
$$
 10(kp)^2 b_{k-1} b_{k+1}
 \le \left(1740(kp)^2+19z\right)b_k^2 .
$$
这是对每个权重的比较，包含零权重，无需假定 $b_k$ 为正。

**常数的来源。** 固定左右两边的首边选择后，[`Patterns.Weighted.AxisFlow.Strip.related`](Patterns/AxisFlowLowerCases.lean) 覆盖每个有序双格数对。[不移动](#pieces)、[向左移动](#to-left)、[向右移动](#to-right)三种情况合计为 $64+25+85=174$。两种移除的代价合计为 $9/5+1/10=19/10$ 乘以 $z/(kp)^2$。每种移动固定改变两个指标。[对移位后的行求和](Patterns/AxisFlowPriceSum.lean)时，每种移动至多计入每个像一次。最后合并[首边的两种选择](Patterns/AxisFlowSlabRow.lean)，得到中心行的平方。

当 $P\le p$, $K\le k$ 且 $P,K\ge1$ 时，记 $j$ 为首个不小于 $K$ 的奇数。若间隙不高于参照值，[`Patterns.Weighted.AxisFlow.short_contact`](Patterns/AxisFlowShortGap.lean) 给出
$$
 \frac{z}{P^2}<85(k+1)(j+2).
$$
这里用的是**起始宽度** $P$，结论来自与[奇数列的仿射估计](Patterns/AxisFlowShortOdd.lean)比较。较小权重下的短串和中间长度范围还需要单独的论证。

<a name="tight"></a>

## 在末次通过之后紧接着失效

假设至少有三段。对任意 $P,K\ge1$，[`Patterns.Weighted.AxisFlow.near_exit`](Patterns/AxisFlowNearExit.lean) 给出两个全局有效权重 $0<b<d$。对每个 $t>b$，得分上限足够高的有限窗口都有一次恢复 $u\le b$ 和一次离开 $b\le v<\min(t,d)$。证明取第二个失效点之前的末次通过，再在紧接着的空隙中选一个介于 $b$ 与 $t$ 之间的失效点。

当 $P\ge55$, $K\ge278$ 时，[`Patterns.Weighted.AxisFlow.tight_wide`](Patterns/AxisFlowTight.lean) 因此给出一个**一次项严格为正**的接触点。对同一个中心，达到相应长度条件时，[短串](#short-words)和[长串](#long-band)的限制都适用。前侧接触不可能是长串。后侧接触满足
$$
 z>756P^2,\qquad z/P^2\ge10^{28}\ \Longrightarrow\ G<1/5.
$$
最后一项取 $t=2b$。先在有效权重 $b$ 取宽度 $\max(P,270)$、半径参数 $54$ 的[密度试验](Patterns/AxisFlowLargeTrial.lean)，再用参照值到 $v$ 的单调性。有限窗口的接触点 $v$ 未必全局有效。[`Patterns.Weighted.AxisFlow.tight`](Patterns/AxisFlowTight.lean) 也覆盖 $P<55$ 且 $PK\ge45000$ 和 $K\ge278$，此时允许额外的 $p<55$ 接触，且 $z$ 下界中的 $P$ 改用 $\max(P,55)$。

<a name="three"></a>

## 首个截断的全部三位模式

取 $p=1$，记铺砖长度 $r=k+\rho$ 及 $b=\lfloor r/2\rfloor$。对所有得分 $k\ge K$、任意串长和每个 $z>0$，[`Patterns.Weighted.AxisBand.three_gain`](Patterns/AxisBandGain.lean) 把[三位模式的损失界](ThreeBit.zh-CN.md#cap)加强为
$$
 \frac{-G}{z}\left(1+\frac{b}{12z}\right)^2 < \operatorname{cap}(K).
$$
偶数行或右邻为空时左边为负。若 $r=2b+1$，行列式只有最高次系数可能为负。记中间行的系数为 $m_i$。由[次高项估计](Patterns/AxisBandPrevious.lean)，$b\ge1$ 时有 $12m_{b-1}\ge b m_b$，包括边界修正。分母中[保留这两项](Patterns/AxisBandTwoTerms.lean)就得到平方因子。

现在取 $P=K=1$。在 $z\ge1$ 和 $k\ge4$ 时使用 $b\ge2$ 和 $\operatorname{cap}(4)=6/7$。由 $(4z-2)(1+1/(3z))/(3z)\ge8/9$ 得 $G>(2-4z)/3$。更小的得分和单位区间也有严格比较。由 [`Patterns.Weighted.AxisBand.first_iff`](Patterns/AxisBandThree.lean)，只须对 $p\ge2$、$k\ge4$、$2k+p\le n+4$ 的三个得分行都为正的中心继续检验，仍使用**原参照**。 结合[上面的界](#first-short)，可以再把 $p\ge2$ 提高到 $p\ge4$。

<a name="reduction"></a>

## 双区间的条件归约

对剩余的 $2\le P\le24$，$E_+$ 只保留实际 $p\ge55$ 的中心，仍然使用原来的 $P$ 计算 $D$。先由[无条件拆分](Patterns/AxisFamilies.lean)去掉零邻列。再对 $p\le24$ 的三列正中心，暂时只要求 $t\ge6$ 或 $G\ge D$。这里 $t$ 是倾斜参数，在低列或 $p=2$ 时可取 0。

| Lean 的输入 | 输入的数学内容 | 对应证明 |
|---|---|---|
| [Contacts](Patterns/AxisPrefix.lean) | 倾斜参数连续。$t=6$ 时严格成立。$t<6$ 时每次取等都有 $(G-D)'_-<0$ | [低列](../two-run/critical-function/17-rows.md) · [小倾斜](../two-run/critical-function/19-tilt.md) · [实际参数二](../two-run/critical-function/20-double.md) · [分界](../two-run/critical-function/23-belt.md) |
| [Restoration](Patterns/AxisRecovery.lean) | 在 $E_+$ 和长串上界内，$25\le p\le54$ 及 $t>6$ 时严格成立 | [中等模式](../two-run/critical-function/22-axis.md) · [短串归约](../two-run/critical-function/23-belt.md) · [剩余证明](../two-run/critical-function/25-axis.md) |
| [LongAlternative](Patterns/AxisRecovery.lean) | 在长串上界内，$E_+$ 覆盖全段或删去一个开区间与该段的交集 | [长模式子族](../two-run/critical-function/16-offset.md) |

[`Patterns.Weighted.Axis.relaxed_down`](Patterns/AxisContact.lean) 从左导数排除恢复，允许参照换支。[`Patterns.Weighted.Axis.Contacts.segment_initial`](Patterns/AxisPrefix.lean) 对任意多个中心取交，得到闭初段 $[0,B]$，允许 $B=\infty$。[`Patterns.Weighted.Axis.Contacts.factor`](Patterns/AxisRecovery.lean) 给出 $E=[0,B]\cap E_+$。若 $E_+=[0,U]\cup[V,\infty)$ 且 $B$ 有限，则 [`Patterns.Weighted.Axis.Contacts.clip`](Patterns/AxisRecovery.lean) 给出

$$
E=[0,\min(B,U)]\cup[V,B].
$$

$B<V$ 时第二段为空，$B=V$ 时保留单点。[`Patterns.Weighted.Axis.Contacts.two_intervals`](Patterns/AxisRecovery.lean) 覆盖所有这些情况，包括无界右端。

<a name="check"></a>

## 复算

在本目录按[依赖说明](README.md)准备 Lean 4.28.0 和 Mathlib，再运行

~~~sh
lake build Patterns.AxisRecovery Patterns.AxisTable Patterns.FifthOptimal
lake build Patterns.FifthLengths Patterns.FifthLocal Patterns.FifthWindow
lake build Patterns.FifthAsymptotic Patterns.FifthConstant
lake build Patterns.AxisBandAll
lake env lean AxisTest.lean
lake env lean AxisBandTest.lean
lake env lean FifthTest.lean
python -B -E -S -X utf8 ../two-run/check_index.py
~~~

[AxisTest](AxisTest.lean) 包括折点、单点、射线、错误候选和 $P=500$。[FifthTest](FifthTest.lean) 检查临界值、最优长度、间距和跨模式条件归约。完整构建后执行 `lake env lean Audit.lean` 可查看公理依赖。[持续集成](../../../.github/workflows/verify.yml)逐行比较实际输出与预期列表。
