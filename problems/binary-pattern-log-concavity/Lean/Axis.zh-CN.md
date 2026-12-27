# 双区间定理中哪些步骤已经过 Lean 验证？

[English](Axis.md) · [全参数证明](../two-run/critical-function/25-axis.md) · [离散差分证明](../two-run/critical-function/04-discrete.zh-CN.md) · [全部 Lean 结果](README.md) · [复算](#check)

**已经证明。** 有效集闭、包含 $[0,1]$。若首个保留奇数列 $j>P$，则长串给出唯一的临界根 $W$，所有 $z>W$ 都严格失效。对每个 $P$，判断哪一奇数列的一阶修正最先变号，只需比较相邻列。在 $P=2$ 的方向 IV，第 5 列可一直验证到根本身，覆盖全部有限串长与三种拆分。

**仍需外部证明。** [双区间定理](../two-run/critical-function/25-axis.md)的全参数结论还要用短串估计、长模式子族分类和严格区间计算。Lean 已从这些局部假设推出第 2 节的交集公式和区间数上界。下文把假设与无条件定理分列。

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
这三处标记 $u,v,w$ 都属于 $E_J$。在 $u,w$ 紧左侧以及 $v$ 紧右侧，得分范围内有比较失效。每处都能选出一个有限中心，在该点及紧邻的失效侧始终取到整段得分的最小值。中心允许随位置和 $J$ 改变。三处权重均为代数数，所选得分至少为三。允许 $u=v$，从而覆盖单点。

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
