# 从首次失效到最优串长

[English](Turning.md) · [Lean 导航](README.md#switches) · [首次失效是否稳定](Joint.zh-CN.md) · [第 5 列的精确实例](Fifth.zh-CN.md)

**首次低于参照值的串有多长？最小值又在哪个串长取得？** 对下面一列的所有充分长串，权重从右边趋近临界根时，第二个长度除以第一个长度趋于 **2**。每个足够大的整数长度都有一段独自最优的开区间。两个相邻长度交接时，最优值连续，导数发生跳跃。

[参数范围](#scope) · [两个阈值](#cuts) · [长度与误差](#rates) · [全局结论的条件](#global) · [复算](#check)

若已知该列在根处全部通过，可用[任意阶数的长度与折点定理](CriticalOrder.zh-CN.md#rates)。它允许二阶项为零，并给出有限取等中心参与竞争时的判据。

<a name="scope"></a>

## 先固定一列

用[原始带权计数](Axis.zh-CN.md)和正整数 $P,K$。取方向 IV，基本模式 $10$，额外模式为 $1^{a+1}0^{b+1}$，其中 $a+b=P$。得分 $j$ 为不小于 $K$ 的最小奇数。所有拆分在每个正串长给出[相同的行与间隙](Patterns/TurningSeparation.lean)。写 $G_n(z)$ 为该列串长 $n$ 的归一化间隙，$D(z)$ 为全体模式的参照值。

设 $j>P$，记 $t$ 为[一阶修正的唯一正根](Axis.zh-CN.md)。在根的紧右侧，列极限等于参照。把 $u=1/n$，将计数作[有理延拓](Patterns/JointGap.lean)，得到

$$
G_n(z)-D(z)=uL(z)+u^2B(z,u),\qquad L(t)=0,\quad A=-L'(t)>0,\quad C=B(t,0).
$$

以下单列结论只需 $C>0$。若根有效，知道 $C\ne0$ 就够了。[斜率与符号](Patterns/TurningTarget.lean)把这里的量与[二阶矩计算](Second.zh-CN.md)对接。这里的 $C$ 是间隙本身的系数，已包含正因子 $j+1-D(t)$。

### 哪些参数无需另证正号？

[`Patterns.Weighted.Turning.certified_count`](Patterns/TurningCertified.lean)用内核计算核对 486 组不同的 $(P,K)$，来自 243 组 $(P,j)$。同一个奇数得分对应两个原始截断。[`Patterns.Weighted.Turning.certified_switches`](Patterns/TurningCertified.lean)对每一组证明根存在且唯一，并对所有拆分构造下面的两列阈值。

| $P$ | 已验证的截断 $K$ |
|---|---|
| $1$ | $2\le K\le9$ |
| $2$ | $2\le K\le57$ |
| $3$ | $4\le K\le31$ 或 $K\in\{688,689\}$ |
| $4\le P\le30$ | $K\le31$ 且 $j>P$ |

正号本身只控制这一列的长串。另有 [26 组负号参数](Second.zh-CN.md#scope)，在那里有限串已在根处严格失效。

<a name="cuts"></a>

## 两列阈值控制全部长串

[`Patterns.Weighted.Turning.Target.ladder`](Patterns/TurningLadder.lean)给出公共下限 $N$ 和宽度 $d>0$。当 $n\ge N$ 且 $t\le z\le t+d$ 时中心计数为正。两个阈值都在 $(t,t+d)$ 内，随串长严格递减到根。表中的等价逐点成立，包括阈值自身。

| 阈值 | 左侧 | 取等 | 右侧 |
|---|---|---|---|
| $v_n$ | $G_n>D$ | $G_n=D$ | $G_n<D$ |
| $w_n$ | $G_n>G_{n+1}$ | $G_n=G_{n+1}$ | $G_n<G_{n+1}$ |

* 首次严格失效长度 $m(z)$ 取满足 $v_n<z$ 的最小整数。此后每个长度都失效。恰在 $v_n$ 时，首次失效长度为 $n+1$。
* 最短的最优长度 $\ell(z)$ 取满足 $w_n\le z$ 的最小整数。在 $(w_{n+1},w_n)$ 内只有 $n+1$ 最优。在 $w_n$ 恰有 $n,n+1$ 并列，而且 $v_n<w_n$。见[`Patterns.Weighted.Turning.Ladder.shared`](Patterns/TurningMinima.lean)和[`Patterns.Weighted.Turning.Ladder.unique`](Patterns/TurningMinima.lean)。
* 每个阈值都是代数数，[代数次数至多 $2j$](Patterns/TurningAlgebraic.lean)，与串长无关。相邻两项的交叉相乘多项式在根处非零，因此不会恒等。

**为何会出现因子 2？** 与极限比较时，除去正因子后得到 $L(z)+uB(z,u)$。比较相邻串长时，除去 $u-u/(1+u)$ 后得到 $L(z)+uB_2(z,u)$，且 $B_2(t,0)=2C$。[精确差商](Patterns/TurningAdjacent.lean)保留余项，再用[两点差分](Patterns/TurningPatch.lean)同时控制任意接近的两点。

<a name="rates"></a>

## 串长、间距与取整误差

只在 $t<z\le t+d$ 讨论这两个整数长度。令 $c_1=C/A,\ c_2=2C/A$，则[`Patterns.Weighted.Turning.Ladder.ratio`](Patterns/TurningValue.lean)和[`Patterns.Weighted.Turning.Ladder.value`](Patterns/TurningValue.lean)给出

$$
(z-t)m(z)\to c_1,\qquad (z-t)\ell(z)\to c_2,\qquad
\frac{\ell(z)}{m(z)}\to2,\qquad
\frac{G_{\ell(z)}(z)-D(z)}{(z-t)^2}\to-\frac{A^2}{4C}.
$$

每次取 $r=v,\ c=c_1$ 或 $r=w,\ c=c_2$，都存在各自的常数 $q$ 使

$$
r_n=t+\frac c n+\frac{cq}{n^2}+o(n^{-2}),\qquad
n^2(r_n-r_{n+1})\to c,\qquad n-\frac{c}{r_n-t}\to q .
$$

[`Patterns.Weighted.Turning.Track.spacing`](Patterns/TurningSpacing.lean)直接比较相邻两根。[`Patterns.Weighted.Turning.Ladder.first_phase`](Patterns/TurningSharp.lean)和[`Patterns.Weighted.Turning.Ladder.next_phase`](Patterns/TurningSharp.lean)还证明，若 $f$ 是相应的整数长度，则对任意 $\epsilon>0$，充分靠近根时有

$$
q-\epsilon<f(z)-\frac c{z-t}<q+1+\epsilon .
$$

这个区间的极限宽度不能再缩小。每个 $x\in(q,q+1)$ 都是任意靠近根时会精确取到的误差值。证明在每个开区间上固定整数串长，再对误差使用介值定理。

**折点。** [斜率极限](Patterns/TurningTransverse.lean)为

$$
n(G_n-D)'(v_n)\to-A,\qquad
n(n+1)(G_n-G_{n+1})'(w_n)\to-A.
$$

[`Patterns.Weighted.Turning.Ladder.description`](Patterns/TurningCorners.lean)说明，在根的一个开右邻域内，最小值连续，恰在相邻串长的交点不可导。[`Patterns.Weighted.Turning.Ladder.count`](Patterns/TurningCount.lean)给出精确计数。固定足够大的 $M$，对 $t<z\le w_M$，区间 $(z,w_M]$ 中恰有 $\ell(z)-M$ 个折点。左端点取开，和并列时选择较短串长的约定一致。

<a name="global"></a>

## 哪些结论适用于全体模式？

以下各行仍假设上述一阶根和 $C>0$，并假设 [`Patterns.Weighted.Joint.escape_iff`](Patterns/JointEscape.lean) 所在文件定义的 `escapes` 成立，即从右边靠近根时，所有严格反例的串长都趋于无穷。[根处所有有限中心严格成立](Patterns/JointEscape.lean)是充分条件。

| 还需要的输入 | 在根的一个开右邻域内成立的全局结论 |
|---|---|
| [有限列覆盖](Patterns/JointCover.lean) | 任何反例都能在固定有限列中找到不比它大的间隙。由此[`Patterns.Weighted.Turning.Ladder.global_least`](Patterns/TurningGlobal.lean)证明 $\Gamma=G_{\ell(z)}$，最小值达到。二阶极限、[折点判定](Patterns/TurningCorners.lean)和[折点数](Patterns/TurningCount.lean)都适用于 $\Gamma$。 |
| 有限列覆盖，且所有最优中心的 $p,k$ 有统一界 | [`Patterns.Weighted.Turning.Ladder.cells`](Patterns/TurningAll.lean)和[`Patterns.Weighted.Turning.Ladder.ties`](Patterns/TurningAll.lean)确定每段及每个切换点的全部最优中心，包括等价拆分。 |
| 所有反例的 $p,k$ 有统一界 | 这蕴含上面两行的输入。[`Patterns.Weighted.Turning.Ladder.all_failures`](Patterns/TurningAll.lean)和[`Patterns.Weighted.Turning.Ladder.shortest`](Patterns/TurningAll.lean)给出全部反例及最短反例，最短长度为 $m(z)$。 |

[有限列归约](Bulk.zh-CN.md#columns)把上表的三种界联系起来。若矩形外任何不超过参照的中心都能被矩形内长度有界的中心严格改进，那么最短反例长度发散时，所有失效中心都只能在矩形内。

列的界允许任意串长。有限列覆盖本身允许表外并列。一般参数的[有效截断](../two-run/envelope-effective.md)、[二阶项非零](../two-run/critical-function/04-rigidity.md)及[有效性判定](../two-run/critical-function/25-axis.md)仍另用分析和证书。本页不给出一般参数的显式起始串长或区间宽度。要看带具体数值的实例，可从[第 5 列](Fifth.zh-CN.md)开始。

<a name="check"></a>

## 复算

在本目录按[环境说明](README.md)准备好依赖后执行。[测试](TurningTest.lean)包括 $P=3,\ K=688$ 的次数上界 1378、正负号分界和两类全局结论。

~~~sh
lake build
lake env lean TurningTest.lean
lake env lean InventoryTest.lean
python3 check_second.py
python3 -B -E -S -X utf8 ../two-run/check_index.py
~~~
