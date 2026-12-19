# 四个方向、任意模式长度的统一极值定理

[研究索引](../RESULTS.md) · [精确端点](envelope-endpoint.md) · [插入估计](endpoint-insertion.md) · [列极限与 Lean 证明](envelope-exact.md) · [小目标的独立证明](envelope-low.md) · [大截断的充要条件](envelope-finite.md) · [全部非负最优值](envelope-phases.md) · [任意截断的有限归约](envelope-effective.md) · [无穷次切换](envelope-steps.md) · [复算](#checks)

**Abstract.** For overlapping two-run patterns we determine the largest activity for which column limits give the exact finite-word infimum simultaneously at every cutoff and minimum pattern length. The endpoint is the positive root of $4z^4-10z^3-30z^2-16z-3$. We classify all optimal values and minimizers through activity $9/2$. Exactly one family of exceptions requires a finite word length, with infinitely many switches. For arbitrary positive activities and sufficiently large cutoffs the minimizer passes from a column limit to a long pattern and finally to the shortest allowed pattern. An effective finite reduction covers every cutoff at any given nonnegative algebraic weight.

**Where the endpoint comes from.** [The degree-four obstruction](PRIOR_ART.md#critical) follows from a first correction in one explicit column. The separate task is to prove sufficiency uniformly and to include the root itself. Beyond the endpoint the [finite list for all weights](global-activity.md) may still require unbounded word lengths in one column. [Contributions and proof status](../../../CONTRIBUTIONS.md#section-joint)

## 1. 问题

在以 1 结尾的二进制串里，统计两个连续模式的总命中数 $k$。重叠全部计入。每命中一次额外模式，整串权重乘 $z$。长度 $n$、分数 $k$ 的总权重为 $b_{n,k}$。允许 $a,b\ge1$，写 $p=a+b-2$。每个方向中计数只取决于 $p$，由[字面计数公式](pattern-families.md)得到。

| 方向 | 基本模式 | 额外模式 |
|---|---|---|
| I | $10$ | $0^a1^b$ |
| II | $01$ | $1^a0^b$ |
| III | $01$ | $0^a1^b$ |
| IV | $10$ | $1^a0^b$ |

固定整数 $P,K\ge1$。现在**同时允许全部四种方向和无上限的模式长度**，额外模式最短为 $P+2$。求
$$
 G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),\qquad
 \Gamma_{P,K}(z)=\inf_{\substack{\text{四方向},\ p\ge P,\ n\ge1\\ k\ge K,\ b_{n,k}>0}} G_{n,k}.
$$
也问给定 $\eta\ge0$，哪些 $z$ 使每个允许的有限中心都严格满足 $G_{n,k}>\eta$。下确界本身是否取到会影响端点。

**全部权重共用有限个模式长度和得分。** [全局定理](global-activity.md)对固定的每个 $P,K$ 同时覆盖 $0\le z<\infty$。只有 $10$ 配最短下降模式的首个保留奇数列可能需要无界的最优串长。给出至多一个切换聚点的代数方程，以及右邻域的双候选规则。此结论用到[大权重组合估计](global-tail.md)。

**固定截断，先把串长取得充分大，权重无需上界。** [严格对数凹定理](envelope-eventual.md)把每个充分大的串长上的权重范围化成一列的多项式根，其极限端点只切换一次。[逐行最小值定理](eventual-minimum.md)覆盖全体方向、无上限的额外长度与任意有界闭权重区间，至多五个候选。[任意实目标](eventual-targets.md)的权重范围也可精确比较。下面的全长问题另要求包含全部短串。

**任意截断与任意非负目标。** 取首个保留的奇数 $j$，置 $C_0=1,C_1=P,C_{i+2}=P C_{i+1}+z C_i$。若 $0\le z\le9/2$ 且 $\eta\ge0$，则有[充要条件](envelope-endpoint.md)
$$
 \boxed{\big[\text{所有有限位置都有 }G>\eta\big]\quad\Longleftrightarrow\quad
 \eta\le\frac{K+1}{K+2}\quad\text{且}\quad (j+1)z^j\le\left(1-\frac{j+2}{j+1}\eta\right) C_j^2.}
$$
取 $\eta=0$ 时只需第二项，即判定普通严格对数凹性。$P=1,\ K\le5$ 或 $P=2,3,\ K=1$ 时，上式对所有 $z\ge0$ 都成立，因为在 $z>9/2$ 时对应的奇数列极限已为负。$P=1,\ K=2$ 或 $3$ 时，目标 $1/8$ 的临界权重为 $3/2$。

**任意截断也有精确归约。** [有效有限归约](envelope-effective.md)及[尾部估计](envelope-tail.md)给出对任意正截断、给定任意有界权重区间的有限模式和列号范围。指定非负代数权重，或指定端点为非负代数数的闭区间时，最优值为可计算的实代数数，有限取等也可判定。单个有理权重的最优值一定是有理数。这里未给出实用的复杂度保证。

**为什么还需要随权重选串长？** 取 $P=1,\ K=2$ 或 $3$，$4.4\le z\le4.5$。最优值为负，且 [最坏串长有无穷次切换](envelope-steps.md)。定义 $\zeta$ 为 $4z^4-10z^3-30z^2-16z-3=0$ 的唯一正根。$z\le\zeta$ 时只有列极限决定答案。从 $4.5$ 降到 $\zeta$ 的过程中，最坏串长依次取遍从 283 起的每个整数。最优值函数有无穷多个不可微点。[Lean](../Lean/Patterns/ThresholdSwitches.lean)从字面计数证明决定性一列的全长比较，[分离引理](envelope-separation.md)另用解析证明与整数证书。

## 2. 定理 A，两项公式的精确适用范围

令 $j$ 是首个不小于 $K$ 的奇数，$Q_i=(i+1)/(i+2)$，令 $C_0=1,\ C_1=P,\ C_{i+2}=PC_{i+1}+zC_i$。**对 $0\le z\le\zeta=4.413436023838113\ldots$ 及每个 $P,K$**，
$$
 \boxed{\displaystyle\Gamma_{P,K}(z)
   =\min\left\{Q_K,\ Q_j\left(1-\frac{(j+1)z^j}{C_j^2}\right)\right\}.} \tag{1}
$$
每个有限位置严格高于自己的列极限，故也严格高于 (1)。删除任意有限个初始串长或把权重放宽到整个 $[0,z]$，答案不变。$K$ 奇时直接取第二项。$K$ 偶时，第一项不大于第二项当且仅当 $(j+1)^3z^j\le C_j^2$。例如 $P=2,\ K=2,\ z=1$ 时得 $3/4$，需要模式长度也趋于无穷才能逼近。

**$\zeta$ 是同时适用于所有 $P,K$ 的最大端点。** 对任意 $z>\zeta$，取 $P=1,K=2,3$，第 3 列在所有充分大的串长都低于 (1)。若 $\zeta<z\le9/2$，这两种截断用[有限最小值](envelope-steps.md)，其余所有 $P,K$ 仍满足 (1) 且有限处严格。例取 $P=2,\ K=2,\ z=9/2$，得到 $623/1690$。

对于**任意 $z\ge0$**，(1) 右边始终是全部固定列极限的下确界。见[列极限与单位区间](envelope-exact.md)和[精确端点](envelope-endpoint.md)。对 $[l,u]\subseteq[0,9/2]$ 和任意无界串长子集，[逼近序列定理](envelope-extremizers.md)给出全部最小点和全部逼近方式。只需取 $z=u$。例外时比较转折点两侧的保留串长，删去任意多个串长后仍有无穷次切换，只要保留集合无界。

## 3. 定理 B，给定间隙的全部正权重

**对每个固定 $P$，存在只依赖 $P$ 的 $K_0$。** 只要 $K\ge K_0$，对所有 $z>0,\ 0\le\eta\le1$，包括随 $K$ 变化的目标，有
$$
 \boxed{\displaystyle
 \big(\text{所有允许位置均有 }G_{n,k}>\eta\big)
 \quad\Longleftrightarrow\quad
 \eta\le q_K(z)\quad\text{且}\quad z<\min(S_K(\eta),L_K(\eta)).} \tag{2}
$$
目标大于 1 时无解。这里
$$
 q_K(z)=\begin{cases}
 Q_K,&K\text{ 偶},\\
 Q_K(1-(K+1)z^K/C_K^2),&K\text{ 奇}.
 \end{cases}
$$

* $q_K$ 是由方向 IV、第 $K$ 列给出的必要上界。在 (2) 中这里允许等号，因为固定列极限可能只由无限序列逼近。
* $S_K$ 取最短的 $p=P$、方向 IV、首个保留奇数 $k=j$。按[短模式规则](envelope-short.md)解一个或两个指定串长的有限方程。
* $L_K$ 取方向 I、$k=K$。先由[实长度定理](envelope-shape.md)找到至多两个相邻整数 $p$，再对每个 $p$ 按[长模式规则](envelope-finite.md) (2)、(3) 只比较两个相邻串长。两个有限分支都使用原始计数的方程 $(k+1-\eta)b_{n,k}^2=(k+1)b_{n,k-1}b_{n,k+1}$。

精确定义见[证明](envelope-finite.md)第 1、2 节。其约定是当 $\eta>h_P/2$ 时略去短模式根，$\eta=0$ 或 $B_P(8/\eta)>K^3$ 时略去长模式根，略去的根赋值为无穷。证明表明这时它们不会决定较小端点。任一约束被严格越过，必有严格反例。$\eta\le q_K(z)$ 且 $z$ 等于较小的有限端点时，恰好在达到它的上述候选中心取等，其他位置全部严格。

**普通严格对数凹性。** 取 $\eta=0$，允许权重恰为 $0<z<S_K(0)$。首次取等由最短的下降模式配 $10$ 决定。$P=1$ 时 $n=(3j+9)/2$，$S_K(0)\sim1.0116451695\ldots\, K$。$P\ge2$ 时
$$
 S_K(0)\sim a_P^2 K^2/\log^2 K,\qquad
 a_P=\inf_{0<x<1}\sum_{i=1}^P x^{i-P/2}.
$$

## 4. 定理 C，最坏模式怎样随权重改变

对同样的充分大截断，存在 $0<z_b<z_s<S_K(0)$。给定 $z$ 时，按下表可求所有非负最优值及全部有限取等位置。

| 权重 | 最优常数 | 最坏参数 |
|---|---|---|
| $0<z<z_b$ | $q_K(z)$ | 只由列极限逼近 |
| $z_b\le z\le z_s$ | $L_K^{-1}(z)$ | 方向 I，$k=K$，长模式 |
| $z_s\le z\le S_K(0)$ | $S_K^{-1}(z)$ | 方向 IV，$k=j$，最短模式 |
| $z>S_K(0)$ | $<0$ | 存在普通对数凹性的严格反例 |

在 $z_b$ 处等于 $q_K$ 且有有限位置取到。在 $z_s$ 处两种有限极值同时出现。长模式这一段中，模式长度逐个增加，每次只有相邻两项交叉。最后切到最短模式。详见[两次转换及有限修正](envelope-phases.md)，其中还给出最后一段的宽度。定理 B、C 没有给出 $K_0(P)$ 的有效数值。严格反转区内的负下确界另由[有限归约](envelope-effective.md)处理。

## 5. 长模式的尺度和前几个实例

用[密度公式](density-shape.md)的 $H=\mu^2/V$。给定 $0<\eta\le1$，设 $M=8/\eta$。用 $Z_p(\eta)$ 表示存在 $0<x<1$ 使 $H(x,z)\le\eta$ 的最小权重，不存在时取无穷。令 $B_P(M)=\min_{p\ge P} Z_p(8/M)$，此处取整数 $p$。

将 $p$ 延拓到实数后，在有限定义域上有唯一非退化最低点 $p_c(M)$，且 $p_c'(M)>0$。只需比较其向下、向上取整，若它低于 $P$ 则只取 $P$。在 $P=1$ 时，下表列出若干**连续密度**的整数最优长度。数值给出近似，长度由有理区间严格隔离。它们不假设某个有限 $K$ 已经足够大。

| 目标 $\eta$ | 额外模式长度 $p+2$ | 临界权重 $B_1(8/\eta)$ 约值 | 触点 $n/k$ 约值 |
|---|---:|---:|---:|
| $1$ | 57 | $1\,187\,190.202759$ | 11.801426 |
| $4/5$ | 74 | $1.596897\cdot10^7$ | 13.640916 |
| $2/3$ | 94 | $1.869891\cdot10^8$ | 15.673871 |
| $1/2$ | 138 | $2.019359\cdot10^{10}$ | 19.419354 |
| $1/3$ | 252 | $1.450435\cdot10^{14}$ | 27.257801 |
| $1/4$ | 398 | $7.645266\cdot10^{17}$ | 35.120447 |
| $1/8$ | 1,303 | $2.016391\cdot10^{32}$ | 66.818197 |
| $1/32$ | 17,494 | $3.212464\cdot10^{116}$ | 258.496061 |

当 $\eta\downarrow0$，
$$
 p_c(M)=M^2/4+13M/3-67/36+O(1/M),\qquad
 B_P(8/\eta)\sim e^{8/\eta+9}/\eta .
$$
[四阶展开](envelope-series.md)给出整数长度造成的振荡。令 $K\to\infty,\ \eta=\eta(K)\to0^+$，允许正权重的上确界等价于
$$
 \min\{S_K(0),\ e^{8/\eta+9}/\eta\}.
$$
这是由 (2)、[有限端点修正](envelope-finite.md) (4) 和[短模式导数](envelope-short.md) (3) 得到的。在 $B_P>K^3$ 时直接由短模式决定。反过来，在长模式取等段若 $z\to\infty$，有
$$
 \Gamma_{P,K}(z)=\frac{8}{\log z-\log\log z+\log8-9+o(1)},\quad
 p\sim\frac{\log^2 z}{4},\qquad n/K\sim\log z .
$$

<a name="checks"></a>

## 6. 证明与复算

定理 A 的[单位区间结论](../Lean/Patterns/EnvelopeUnit.lean)、[任意权重的列极限下确界](../Lean/Patterns/EnvelopeSharp.lean)和[越过端点的反例](../Lean/Patterns/EndpointQuartic.lean)由 Lean 从字面模式计数证明。扩展区间的充分性还使用[插入比较](endpoint-insertion.md)、解析估计和整数证书。定理 B、C 为解析证明，其中实长度的全局曲率与有限修正使用计算机辅助的有理区间证书。证明的关键是先用[同时增长的一致估计](envelope-saddle.md)排除未落入候选区域的模式，不能对各个固定长度的结论直接交换下确界和极限。

[精确计算器](sharp_bound.py)接收整数 $P,K$ 和有理权重 $z$，小数按十进制精确值读取。在本目录运行以下示例。

```sh
python3 sharp_bound.py 2 2 4.5
python3 sharp_bound.py 1 3 4.41343602383812
python3 sharp_bound.py 1 3 9/2 --min-word 2 --stride 2
python3 sharp_bound.py 1 3 6 --columns
python3 sharp_bound.py 1 2 1.5 --target 1/8
python3 sharp_bound.py 1 2 --threshold 0
```

第一条给出下确界 $623/1690$，所有有限位置都严格。第二条给出唯一最坏串长 3,534,123,909,962,772。默认模式对 $0\le z\le9/2$ 求全部方向、模式长度、串长和保留列的精确下确界。第三条的 `--columns` 对任意 $z\ge0$ **仅求固定列极限的下确界**。第四条检验每个有限位置是否严格超过 $1/8$，在临界值 $z=3/2$ 答案仍为是。第五条给出普通严格对数凹性的临界权重，精确夹在 $1.68261500670704$ 和 $1.68261500670705$ 之间。`--threshold` 接受任意非负目标。若根超过 $9/2$，程序会标明它仅给出有限串的必要上界。一般权重的[有效有限归约](envelope-effective.md)是可计算性证明，程序没有实现全局量词消去。

以下命令检查证明所用的证书。完整工程的检查见 [Lean 指南](../Lean/README.md) 和 [CI](../../../.github/workflows/verify.yml)。

```sh
python3 -B -E -S verify_density.py
python3 -B -E -S verify_envelope_shape.py
python3 -B -E -S verify_envelope_series.py
python3 -B -E -S verify_envelope.py
python3 -B -E -S verify_envelope_minimum.py
python3 -B -E -S verify_envelope_steps.py
python3 -B -E -S verify_envelope_low.py
python3 -B -E -S verify_envelope_endpoint.py
python3 -B verify_global_activity.py
python3 -B verify_eventual.py
python3 -B -E -S verify_envelope_endpoint_words.py
```

* [形状证书](verify_envelope_shape.py)核验 3,201 个终端盒子，逐项说明见[实长度证明](envelope-shape.md)第 3 节。[密度证书](verify_density.py)给出有限修正及高度 1 的严格界。
* [有理幂级数](verify_envelope_series.py)独立计算驻点、五个权重系数、整数振荡与有限交叉位移。
* [交叉验证](verify_envelope.py)用另一种归一化在 11 组目标严格比较候选整数与两邻项。它另作 45,056 次列极限比较、15,920 次字面计数的有限比较及 40 次方向修正的数值积分检查。后者仅用于检错。浮点建议的接触盒必须通过整数端点的变号与间隔测试。
* [单列求解器](verify_envelope_minimum.py)精确比较全部正整数串长，独立核对了 17,280 个系数。[切换证明](verify_envelope_steps.py)使用 15,255 个有限差分和边界值，还从原计数重算临界四次式与相邻差六次式。
* [小目标判据](verify_envelope_low.py)检查斜率估计、低列和三位模式的整数证书，以自动机复核 338,381 个位置，并核验计算器的临界权重和严格端点。
* [精确端点证书](verify_envelope_endpoint.py)检查逐列严格界、铺砖分组、标记估计和无穷尾部的起始不等式。[自动机复核](verify_envelope_endpoint_words.py)另从二进制串比较 910,076 个位置，并测试 525 组精确最优值。
