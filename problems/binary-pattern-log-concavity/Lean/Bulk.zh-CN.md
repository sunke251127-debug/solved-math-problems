# 从连续密度到有限列

[English](Bulk.md) · [Lean 导航](README.md#critical) · [双区间检验](LocalAxis.zh-CN.md) · [切换到最优串长](Turning.zh-CN.md) · [原解析证明](../two-run/envelope-effective.md)

**直接用显式界时**，见[临界权重证明](Barrier.zh-CN.md)。出现密度低谷需要 $z>72p^2\exp(70/p+800/p^2)>10^6$。[最小的临界权重](Peak.zh-CN.md)严格介于 $1187190.2024$ 和 $1187190.20276$ 之间。当 $K\le89$ 或满足[更广的参数条件](Barrier.zh-CN.md#region)时，参照在所有正权重下都严格低于截在 1 的密度下确界。此时下文的搜索只需[一条高得分估计](Barrier.zh-CN.md#tail)。

**哪些模式长度值得检查？** 对任意实际模式参数 $p\ge1$、半径 $0<x<1$ 和权重 $z>0$，Lean 证明

$$
H_p(x,z)\le1\quad\Longrightarrow\quad p\ge14,\qquad (p+2)^2<16z .
$$

因此权重不超过 $U$ 时，只需在长度 $16\le p+2<4\sqrt U$ 中寻找密度低谷。下文[前三步](#proof)对连续函数的结论已全部形式化。[从密度回到整数计数](#columns)还需高得分估计和特定情形下的严格改进。[长模式界](LongPattern.zh-CN.md)已有显式公式。全文中的 $x$ 是生成函数的半径，权重始终为原始的 $z$。

[长度界](#proof) · [有限得分](#pressure) · [大权重](#share) · [分隔区间](#strip) · [严格分离](#separation) · [全局最优](#columns) · [双区间](#side) · [复算](#check)

<a name="proof"></a>

## 1　几何和给出的长度界

用[密度公式](Patterns/DensityKernel.lean) $H_p=\mu^2/V$，其中 $\mu,V$ 是正根生成函数对数的一、二阶对数导数。见[与原始生成函数的联系](Patterns/DensitySharp.lean)。写 $S_\ell=\sum_{i=0}^{\ell-1}x^i$，$S=S_p$，$T=(1-x)^{-1}$，$m$ 为按 $x^i$ 加权的 $0,\ldots,p-1$ 的均值，$e=xS/\sqrt{(xS)^2+4zx^p}$。

**第一步。** 把首尾项配对得 $xS_\ell^2\ge\ell^2x^\ell$。对 $\ell=2p$，这给出 $2px^p\le S_{2p}$，也就是 $S\le2(1+m)$。结合 $S\le T$，得[`Patterns.Weighted.LocalAxis.series_bound`](Patterns/LocalGeometric.lean)中的 $S^2\le2T(1+m)$。对任意正整数拆分 $r+s=p$，分别截到前 $r$ 项和前 $s$ 项再相乘，得[`Patterns.Weighted.LocalAxis.series_fourth`](Patterns/LocalGeometric.lean)中的 $(rs)^2x^p\le x^2S^4$。

**第二步。** [短模式定理](Patterns/DensityLength.lean)已排除 $p\le13$。对余下参数，写 $M=e(1-e^2)(p/2-1-m)^2$。由截断几何分布的方差至多为 $m(1+m)$、$\mu\ge T+1/2+m$ 和 $0\le2m\le p-1$，得到[`Patterns.Weighted.LocalAxis.diagonal`](Patterns/LocalSpread.lean)和[`Patterns.Weighted.LocalAxis.mixed`](Patterns/LocalSpread.lean)的两个界

$$
\mu^2-V\ge2T(1+m)+1/4-M,\qquad M(xS)^2\le(p-2)^2zx^p.
$$

所以 $H_p\le1$ 迫使 $(rs)^2x^p\le x^2S^4<(p-2)^2zx^p$。取 $r=\lfloor p/2\rfloor,\ s=\lceil p/2\rceil$，利用 $4rs\ge(p+2)(p-2)$，得到[`Patterns.Weighted.LocalAxis.weight_bound`](Patterns/LocalProfile.lean)。有时保留[`Patterns.Weighted.LocalAxis.split_bound`](Patterns/LocalProfile.lean)更好，例如 $p=15$、$z=37/2$ 时，$56^2>13^2z$，已严格排除低谷。

**第三步。** 令 $d=(p-2)^2$。若 $H_p\le1$ 且 $z\le U$，则[`Patterns.Weighted.LocalAxis.dip_radius`](Patterns/LocalRadius.lean)给出

$$
\frac{1}{1+dU}\le x\le\frac{d}{1+d}.
$$

左界用 $S\ge1$ 和 $x^p\le x^3$，右界用 $T-1\le d$。两端都避开了奇点。对 $P\ge1$ 定义

$$
h_P(z)=\inf\big(\{1\}\cup\{H_p(x,z):p\ge P,\ 0<x<1\}\big).
$$

[`Patterns.Weighted.LocalAxis.compact_least`](Patterns/LocalFloor.lean)把这个下确界化成有限多个闭半径区间上的最小值，另保留常数 $1$。由[`Patterns.Weighted.LocalAxis.bulk_continuous`](Patterns/LocalTube.lean)，$h_P$ 在正权重上连续。若 $16z\le\max(16,P+2)^2$，则[`Patterns.Weighted.LocalAxis.bulk_one`](Patterns/LocalBelow.lean)给出 $h_P(z)=1$，包括边界。

<a name="pressure"></a>

## 从有限比较推出密度界

固定 $P,K\ge1$ 和 $z>0$，记[原始参照](Axis.zh-CN.md)为 $D$。由 [`Patterns.Weighted.AxisPressure.valid_bound`](Patterns/AxisPressureWitness.lean)，
$$
 z\in E(P,K)\quad\Longrightarrow\quad D\le h_P(z).
$$
若 $h_P(z)<D$，则 [`Patterns.Weighted.AxisPressure.high_failure`](Patterns/AxisPressureWitness.lean) 在方向 III 给出超过任意得分上限的有限违例。等号情形留待另证。

**按串长递推。** 固定 $p\ge2$ 与半径 $0<x<1$。取两段长度为 $p+1,1$ 的[字面模式](Patterns/AxisPressureLiteral.lean)。记[正根给出的底数](Patterns/DensityRoot.lean)为 $B(x)$，$t=1/B(x)$，$F_n=\sum_k b_{n,k}t^k$。[辅助行](Patterns/AxisPressureRows.lean)增加一个自由位置。它的和 $A_n$ 与[主行之和](Patterns/AxisPressureTotal.lean)在 $n\ge p$ 时满足
$$
 A_{n+1}=A_n+F_n,\qquad
 F_{n+1}=F_n+t\sum_{i=1}^{p}F_{n-i}+zt^2 A_{n-p}.
$$
一组解是 $F_n=x^{-n}$、$A_n=x^{1-n}/(1-x)$。在长度 $1,\ldots,p+1$ 处比较，再按[非负系数递推](Patterns/AxisPressureCompare.lean)，得到[固定上下界](Patterns/AxisPressureBounds.lean) $0<c\le x^nF_n\le C$。

**最优得分。** 在有限和中任选一个使该项最大的得分 $r_n(x)$，该项至少为 $F_n/(n+1)$。沿任意 $r_n(x)/n\to a$ 的子列，将同一项换到另一半径比较，可知 $\log y-a\log B(y)$ 在 $y=x$ [取最大值](Patterns/AxisPressureStationary.lean)。于是 [`Patterns.Weighted.AxisPressure.score_limit`](Patterns/AxisPressureConvergence.lean) 给出
$$
 r_n(x)/n\to 1/\mu(x),\qquad \mu(x)=xB'(x)/B(x).
$$

**两个半径。** 假设从 $K$ 起所有有支撑的中心都满足 $G\ge D>0$。令 $R_k=b_{n,k+1}/b_{n,k}$。在所用正比值处，$(k+1)(R_{k-1}-R_k)\ge D R_{k-1}$。对 $x<y$，写 $r=r_n(x)$、$s=r_n(y)$。最终有 $s\ge K$。若 $r>s$，则用 $R_s\le B(y)$ 和 $R_{r-1}\ge B(x)$，[累加比值下降量](Patterns/AxisPressureSensitivity.lean)。所得界在 $r\le s$ 时也成立。
$$
 D B(x)(r-s-1)\le r(B(y)-B(x)).
$$
除以串长[取极限](Patterns/AxisPressureSecant.lean)，再在 $y=x$ 处从右求导，得 $D x\mu'(x)\le\mu(x)^2$。这就是[密度检验](Patterns/AxisPressureProfile.lean)。非正目标由密度为正即得。$p=1$ 的密度严格大于一。

<a name="share"></a>

## 大权重下的必要斜率

取任意 $p\ge\max(P,55)$ 与 $z\ge2000p^2$。记不小于 $K$ 的首个奇数为 $j$，$t=z/P^2$，奇数支的对数下降量为 $S=-tO_j'(t)$。由 [`Patterns.Weighted.AxisPressure.trial_bound`](Patterns/AxisPressureUpper.lean) 和 [`Patterns.Weighted.AxisPressure.large_drop`](Patterns/AxisPressureLarge.lean)，每个有效点都满足 $D<23/25$ 和 $S>1/4$。若 $S\le1/4$，则存在得分任意高的有限违例。

**先固定单体比例。** [试探半径](Patterns/AxisPressureTrial.lean) $x_*=1-40/(3p)$ 满足 $x_*^p\ge1/4600000$。由[介值定理](Patterns/AxisPressureChoose.lean)，方程
$$
196zx^{p-2}(1-x)^2=15(1-x^p)^2
$$
存在解 $0<x\le x_*$，使 $e=7/8$ 精确成立。令 $a=1/(p(1-x))$、$d=1/p$、$q=x^p/(1-x^p)$，则 $a\le3/40$、$d\le1/55$、$q\le1/10000$。[缩放比较](Patterns/AxisPressureScaled.lean)给出
$$
\left(\frac{15a}{8}+\frac1{16}-\frac{7q}{8}\right)^2<
\frac{23}{25}\left(\frac{15a(a-d)}8-\frac{7q(1+q)}8+\frac{105}{512}(1/2-a+q)^2\right).
$$
由此该点密度严格小于 $23/25$。

**估计参照。** 若 $S\le1/4$，由[指数下界](Patterns/AxisPressureSeventh.lean)得 $(j+1)/\sqrt t>7$。再对[二步递推](Patterns/AxisPressureVelocity.lean)求导并利用共轭根幂次的符号，得到
$$
(1+4t)tE_j'(t)\ge ((j+1)\sqrt{1+4t}-1)E_j(t),\qquad E_j(t)=t^j/C_j(t)^2.
$$
此时 $t\ge2000$，故奇数支相对初值的损失[至多](Patterns/AxisPressureRadial.lean)为 $3/40$。参照的两支都严格大于 $23/25$，从而出现[严格低谷](Patterns/AxisPressureLarge.lean)，得到上述有限违例。仅凭有效点处的斜率还不能确定区间个数。

<a name="strip"></a>

## 整个闭区间都失效

当 $P\ge55$、$K\ge278$ 时，记 $t=z/P^2$。由 [`Patterns.Weighted.AxisPressure.separate`](Patterns/AxisPressureSeparate.lean)，每个正的有效权重都满足以下两种情形之一。

* $t<506$ 且 $S<3/100$。
* $t>756$ 且 $S>1/4$。

对每个 $506\le t\le756$ 和任意得分上限 $N$，[`Patterns.Weighted.AxisPressure.excluded_strip`](Patterns/AxisPressureSeparate.lean) 都给出方向 III、$p=P$、$k>N$ 的有限违例。这就分开了两个候选范围，各自内部的[连通性检验](Axis.zh-CN.md#hole)仍需证明。

**四个半径给出的上界。** 取 $p=P$，沿用上文方程，把试探半径换成 $1-c/P$。当 $8\le c\le15$ 时，该半径的 $P-2$ 次幂[随 $P$ 递增](Patterns/AxisPressureShifted.lean)。[四次有理数检验](Patterns/AxisPressureFour.lean)保证当 $t\ge u$ 时，方程左边在试探半径处至少为 $15$。所选根处 $a\le1/c$、$q\le10^{-5}$。将上界代入[二次式比较](Patterns/AxisPressureQuadratic.lean)，得到密度严格小于 $r$。

| $u$ | $c$ | $r$ |
|---:|---:|---:|
| $506$ | $1000/79$ | $0.980$ |
| $600$ | $1000/78$ | $0.964$ |
| $702$ | $2500/193$ | $0.952$ |
| $756$ | $4000/307$ | $0.944$ |

**参照下界。** 写 $m=j+1$。当 $t=s(s+1)$ 时，两个特征根为 $s+1,-s$。直到 $s=27$ 为止，[幂估计](Patterns/AxisPressureMonomial.lean)将 $m^2(s/(s+1))^m$ 的上界归结为 $m=280$ 的值。在 $s=22$ 处得到[起点的斜率界](Patterns/AxisPressureEntrance.lean)。取 $s=24,26,27$，分别给出截至 $t=600,702,756$ 的[参照下界](Patterns/AxisPressureFloors.lean)，与前三个目标逐一配合。再往右，若 $S\le1/4$，[连续两次改进](Patterns/AxisPressureBootstrap.lean)给出 $m/\sqrt t>8$、$m/\sqrt t>9.7$，奇数支的损失至多为 $25/484$，足以使用第四个目标。

<a name="separation"></a>

## 严格分离只用逐点输入

记 $D$ 为[固定列参照值](Axis.zh-CN.md)，$G_c$ 为有限中心 $c$ 的实际间隙。目标是在每个权重找到某个 $G_c<h_P$。若 $D<h_P$，原始计数的[极限逼近](Patterns/AxisWords.lean)已经足够。因为 $D<1$，只有 $h_P\le D$ 才需要[额外的严格改进](Patterns/LocalBelow.lean)。此时密度最小值一定在内部取得。若有一列合法取值满足 $k(G_k-h_P)\to a<0$，[`Patterns.Weighted.LocalAxis.improvement_of_limit`](Patterns/LocalBelow.lean)即可推出所需的严格比较。这个极限在[鞍点分析](../two-run/density-onset.md)中另证。

[`Patterns.Weighted.LocalAxis.uniform_sample`](Patterns/LocalMargin.lean)证明，在任意正权重紧集上，只要每点有上述严格分离，就有同一个整数 $N$，使每个权重都能选到满足下式的有限中心

$$
p,k,n\le N,\qquad G_c(z)+\frac1{N+2}<h_P(z).
$$

中心可以随权重改变。特别地，对所有 $P,K\ge1$，这条结论在 $[1,16]$ 无需额外假设。

<a name="columns"></a>

## 从得分上界到全局最优值

取 $1\le z\le U$。有了严格分离，下一步只需从外部输入高得分估计。固定得分的长模式界已通过与零权重直接比较，对所有串长成立。

| 范围 | 估计与验证范围 | Lean 推论 |
|---|---|---|
| [高得分](../two-run/envelope-tail.md) | 每给定 $m\ge0$，所有充分高的得分处都有 $G_c\ge(1-1/(m+2))h_P$，一致覆盖权重、模式和串长。 | [`Patterns.Weighted.LocalAxis.ScoreTail.cut`](Patterns/LocalScore.lean)取 $m=N$，用有限清单严格改进任何高得分。高得分本身仍可能失效。 |
| [固定得分的长模式](LongPattern.zh-CN.md) | Lean 证明，当 $p\ge5$ 且 $32(k+3)^2z\le p$ 时，$G_c\ge D+1/(3n)$。 | [`Patterns.Weighted.LongPattern.pattern_tail`](Patterns/LongPatternBound.lean)直接给出矩形归约所需的模式界。 |

[`Patterns.Weighted.LongPattern.rectangles`](Patterns/LongPatternApplications.lean)把低密度处的严格改进和高得分估计合在一起。所得矩形具有以下性质。若矩形外某个值不超过参照，矩形内总有一个串长也有界的中心严格胜过它。设矩形为 $p,k\le B$。在每个有界区间 $[0,U]$ 上，[`Patterns.Weighted.LocalAxis.Rectangles.uniform_minimum`](Patterns/LocalMinimum.lean)给出一个共同的 $B$，使

$$
\Gamma_{P,K}(z)=\min\big(\{D(z)\}\cup
 \{G_c(z):P\le p\le B,\ K\le k\le B,\ b_{n,k}>0\}\big).
$$

所有有限取等中心都在矩形内。若只有参照项取到最小值，原计数的下确界可以不取到。这个公式仍允许串长无界。在[一阶修正非负的范围](ScoreBands.zh-CN.md#all)内，[`Patterns.Weighted.LongPattern.full`](Patterns/LongPatternFull.lean)还在每个紧区间上给出共用的有限串长表。若 $16U\le\max(16,P+2)^2$，只需高得分估计。[`Patterns.Weighted.LocalAxis.Rectangles.failures`](Patterns/LocalApplications.lean)进一步证明，若在根右侧最短反例长度趋于无穷，那么该侧足够近的**所有**反例都在矩形内。这给出[串长切换判据](Turning.zh-CN.md#global)所需的更强输入。

<a name="side"></a>

## 判定双区间用到哪些估计

在有效权重 $t>1$，所有有限值都至少为 $D(t)$。严格分离于是保证 $D(t)<h_P(t)$。由连续性和高得分估计，[`Patterns.Weighted.LocalAxis.ScoreTail.left`](Patterns/LocalScoreSide.lean)排除 $t$ 左侧足够近的一切高得分失效。[`Patterns.Weighted.LocalAxis.two_of_estimates`](Patterns/LocalScoreSide.lean)把它接到[短模式的恢复判据](LocalAxis.zh-CN.md#transfer)。这条路线只需长模式子族的区间形状、短模式接触的左侧符号、有效点处的严格改进和高得分估计，不用上表第二行。

若只保留长模式子族的区间形状、短模式接触的符号和高得分估计，[`Patterns.Weighted.LocalAxis.Obstruction.dip`](Patterns/LocalDip.lean)说明新增恢复点 $t$ 必须同时满足

$$
16t>\max(16,P+2)^2,\qquad h_P(t)\le D(t)<1.
$$

这类点的内点密度最小值可以由上面的有限范围描述。本文没有把高得分渐近式、鞍点修正的符号或整个双区间证明中的区间计算纳入 Lean。

<a name="check"></a>

## 复算

[专项测试](BulkTest.lean)覆盖 $p=14,\ z=16$ 的边界、$p=15$ 的拆分改进、实际的内部低谷和有限列结论。

~~~sh
lake build
lake env lean AxisPressureTest.lean
lake env lean BulkTest.lean
lake env lean LocalAxisTest.lean
lake env lean InventoryTest.lean
python3 -B -E -S -X utf8 ../two-run/check_index.py
~~~
