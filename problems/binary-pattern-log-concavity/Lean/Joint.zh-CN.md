# 临界根右侧，最短反例和最优串长怎样变化？

[English](Joint.md) · [原始模型](Axis.zh-CN.md#model) · [二阶项](Second.zh-CN.md) · [全轴证明第 3、4 节](../two-run/critical-function/25-axis.md) · [复算](#check)

**最短反例**只需使 $G<D$，**最优中心**要达到所有候选的下确界 $\Gamma$。即使同一列，两者的长度也可相差很远。[第 5 列](Fifth.zh-CN.md)在 $z=35$ 时，前者长 $461$，后者长 $913$。本页的判据允许全部列一起竞争。

固定正整数 $P,K$，令 $j$ 为不小于 $K$ 的首个奇数。中心指定方向、模式拆分、得分和串长，列则允许串长变化。只取 $p\ge P,\ k\ge K$ 且中心计数为正的候选。记 $E=\{z\ge0:\Gamma(z)=D(z)\}$。当 $j>P$ 时，令 $W$ 为方向 IV、$p=P,\ k=j$ 的一阶修正项的唯一正根。[`Patterns.Weighted.Joint.algebraic`](Patterns/JointRoot.lean)证明 $W$ 是代数数。

若有限中心与基准相切，见[无导数假设的切换判据](CriticalOrder.zh-CN.md#switch)。其中也证明了只要右侧最小值都能取到，有限多个有理公式就等价于同一个固定中心持续最优。

<a name="first"></a>
## 最短反例的无条件二分

由于所有 $z>W$ 都有反例，可以询问 $z\downarrow W$ 时最短反例的长度。[`Patterns.Weighted.Joint.root_dichotomy`](Patterns/JointFirst.lean)证明恰有一种情形发生。

1. 某个固定中心在整个紧右邻域内始终是最短反例之一。
2. 任给 $N$，在足够小的右邻域中，**所有**反例的长度都大于 $N$。因此能达到下确界的每个中心也都满足这个长度下界。

若 $W\notin E$ 则必为第一种。[`Patterns.Weighted.Joint.negative_stable`](Patterns/JointExamples.lean)将它应用到[全部 26 组负号参数](Second.zh-CN.md#scope)，其中包括 $P=2,\ K=58,59$。这里没有指定哪个方向或得分会最先失效。

若 $W\in E$，第一种情形恰好要求某个有限中心在根处取等，且在右边任意近处严格失效。此时同一个取等中心可以在整个紧右邻域保持失效。见[`Patterns.Weighted.Joint.escape_iff`](Patterns/JointEscape.lean)和[`Patterns.Weighted.Joint.fixed_first_iff`](Patterns/JointFirst.lean)。

**为何无需预先给出有限列？** 满足 $G\le D$ 的中心必有 $p+2\le n,\ k\le2n$。因此仅需对 $n\le N$ 归约到[一张有限表](Patterns/JointBound.lean)。原始计数关于权重是多项式。[`Patterns.Weighted.Joint.bounded_failure_pieces`](Patterns/JointCells.lean)与[`Patterns.Weighted.Joint.bounded_contact_pieces`](Patterns/JointCells.lean)把失效与取等各自分成有限个代数区间和分点，分点单独取值，保留孤立点。

<a name="switch"></a>
## 最优值能否由有限组有理函数表示？

`FiniteFormulas` 允许每个权重任选列表中一个分母非零的公式，允许实系数、无规则地换支和并列最优。以下两项假设在 [Lean 的定理签名](Patterns/JointSwitch.lean)中显式出现。

| 假设 | 需要证明的内容 |
|---|---|
| [`RightCover`](Patterns/JointCover.lean) | 在根的紧右邻域，有固定有限列，使每一个反例都能在表内找到间隙不大于它的候选。表内串长没有上界。 |
| [`Transverse`](Patterns/JointSwitch.lean) | 若根有效，每个有限取等中心的差 $G-D$ 在根处都有非零右导数。 |

在这两项假设下，[`Patterns.Weighted.Joint.infinite_iff`](Patterns/JointSwitch.lean)给出
$$
\neg\mathrm{FiniteFormulas}\quad\Longleftrightarrow\quad
 W\in E\ \land\ \nexists c:\ G_c(W)=D(W),\ (G_c-D)'_+(W)<0.
$$
[`Patterns.Weighted.Joint.finite_iff_fixed`](Patterns/JointSwitch.lean)与[`Patterns.Weighted.Joint.fixed_iff_stable`](Patterns/JointSwitch.lean)还证明，有限组公式可用、一个固定中心始终最优、最短反例稳定这三件事等价。两个固定中心可以不同。

**排除偶然重合。** 在第二种情形下，只要右侧邻域内处处有最优中心，[`Patterns.Weighted.Joint.escapes.no_finite`](Patterns/JointRational.lean)就能排除有限组公式。把每个中心与待选公式交叉相乘。除恒等情形外，每对只有有限个重合点。中心可数，开区间不可数。避开这批点后，若某个公式任意靠近根仍被选用，它就与一个固定中心恒等，和所有最优长度都趋于无穷矛盾。

<a name="boundary"></a>
## 有限列如何控制无穷多个长度

* **哪一列能取等？** 当 $z\ge1$，[`Patterns.Weighted.Joint.active_iff`](Patterns/JointActive.lean)证明固定列极限等于参照，当且仅当它是方向 IV、$p=P,\ k=j$，且 $O_j(z/P^2)\le Q_K$。这允许同一模式长度的不同拆分。若常数支严格更小，没有固定列取等。
* **为何同一个长度界管用？** 将三行计数同时写成关于 $z,1/n$ 的有理式。[`Patterns.Weighted.Joint.joint_limit`](Patterns/JointUniform.lean)、[`Patterns.Weighted.Joint.first_joint`](Patterns/JointRate.lean)和[`Patterns.Weighted.Joint.second_joint`](Patterns/JointRate.lean)允许权重趋于任意 $t>0$ 的同时令 $n\to\infty$。令 $g$ 为固定列极限，[`Patterns.Weighted.Joint.residual_variation`](Patterns/JointMixed.lean)给出
$$
(G_n-g)(z)-(G_n-g)(t)=(z-t)o(1).
$$
  因此有效点处严格下穿的有限中心在紧右侧胜过任何给定有限列中全部充分长的候选，见[`Patterns.Weighted.Joint.downward.dominates`](Patterns/JointDrop.lean)。
* **如何找到边界？** [`LocalDetection`](Patterns/JointBoundary.lean)只要求一张有限列的表能在邻域中检出每个失效权重。给定它，[`Patterns.Weighted.Joint.boundary_witness`](Patterns/JointBoundary.lean)证明正的有效边界点是代数数。除一阶根外，必有一个有限中心取等且在附近任意近处严格失效。

**验证界限。** 本页的有限列假设和取等导数条件在[全轴论文](../two-run/critical-function/03-all-axis.md)和[取等分类](../two-run/critical-function/25-axis.md)中另行论证。当二阶项为正时，[整数切换规律](Turning.zh-CN.md)给出该列的长串最优次序，并列出[全局结论所需的附加条件](Turning.zh-CN.md#global)。第 5 列的[独立形式化](Fifth.zh-CN.md)还给出每次切换的唯一性和间距渐近。

<a name="check"></a>
## 复算

在本目录执行。依赖安装及完整公理核对见 [Lean 项目说明](README.md)。[测试文件](JointTest.lean)包含无条件结论与带假设的应用。

```sh
lake build
lake env lean JointTest.lean
python3 check_axioms.py
```
