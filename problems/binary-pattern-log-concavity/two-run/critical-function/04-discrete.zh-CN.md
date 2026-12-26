# 哪个奇数列的一阶修正最先变号？

[English](04-discrete.md) · [原来的双曲函数证明](04-critical.md) · [Lean 导读](../../Lean/Axis.zh-CN.md) · [整数表](verification/critical.txt)

给定正整数 $P$。方向 IV 取基本模式 $10$，额外模式 $1^a0^b$，其中 $a+b=P+2$。固定奇数得分 $j$，令 $m=j+1$。记列极限为 $g_j$，并按[一阶公式](../../Lean/Patterns/AxisRatio.lean)定义 $d_j$，

$$
\lim_{n\to\infty}n(G_{n,j}-g_j)=(m-g_j)d_j(P,z),\qquad m-g_j>0.
$$

**结论。** 正根 $W_j$ 恰在 $j>P$ 时存在，且唯一。所有这些正根有最小值。要证明 $W_j$ 最小，只须检查 $d_{j-2}(P,W_j)$ 和 $d_{j+2}(P,W_j)$ 均非负。两者均严格正，等价于 $j$ 是唯一的最优奇数列。

以下证明直接在整数格上取差分。它允许弱比较时相邻并列。[一般的无并列结论](04-rigidity.md)另有消元证明。这里的最小值针对长串的一阶项，有限串可能[提前失效](02-boundary.md)。

## 1　固定权重后比较不同列

置 $L=P+1$ 和 $y=P^2/(P^2+4z)$。当 $z>0$ 时，$0<y<1$。从 $v_0=0$ 出发，定义

$$
v_{m+1}=\frac{y+v_m}{1+v_m},\quad
D_m=\frac{(1-y)v_m}{y-v_m^2},\quad C_m=v_mD_m,\quad
H_m=C_m+L(D_m+v_m).
$$

这里 $C_m,D_m$ 是本页的辅助数列。对 $m\ge1$ 设

$$
F_m=2v_m+\frac{H_m}{m}-m.
$$

[缩放恒等式](../../Lean/Patterns/AxisSecant.lean)为

$$
(v_m+D_m)d_{m-1}=m F_m\qquad(m\ge2).
$$

验证时令 $b$ 为[另一条迭代分支](../../Lean/Patterns/AxisFraction.lean)在第 $m-1$ 步的值，故 $bv_m=y$。一阶项等于

$$
L+b-\frac{(m+1)^2(b-v_{m+1})+(m-1)^2(b-v_{m-1})}{2}.
$$

将它乘以 $v_m+D_m$。三项 $b,b-v_{m+1},b-v_{m-1}$ 分别变成 $1+C_m,1-v_m,1+v_m$，合并即得恒等式。对偶数得分，右边仅用作两奇数列之间的辅助比较量。

## 2　严格正的二阶差分

以下 $\Delta f_m=f_{m+1}-f_m$。目标是对每个 $m\ge1$ 证明

$$
\Delta^2 F_m\ \ge\ \frac{2y(1-y)}{3}>0.
$$

**有界部分。** [分式迭代](../../Lean/Patterns/AxisCurve.lean)给出 $0\le v_m$、$v_m^2<y$ 和 $0<\Delta v_m\le y$。令 $q_m=(y-v_m^2)/(1-v_m^2)$，则 $0<q_m\le y$ 且 $q_m$ 递减。由

$$
\Delta^2v_m=-2v_{m+1}q_{m+1},\qquad 2v_m<1+y
$$

得到 $\Delta^2v_m\ge-y(1+y)$。再差分一次，$v_{m+2}(q_{m+2}-q_{m+1})\le0$，而 $q_{m+1}\Delta v_{m+1}\le y^2$，所以 $\Delta^3v_m\ge-2y^2$。

**增长部分。** [消去分母](../../Lean/Patterns/AxisGrowth.lean)得到

$$
\begin{aligned}
\Delta D_m&=1+\frac{2(yD_m+C_m)}{1-y},&
\Delta C_m&=y+\frac{2y(D_m+C_m)}{1-y},\\
\Delta^2D_m&=\frac{4y}{1-y}D_{m+1},&
\Delta^2C_m&=2y+\frac{4y}{1-y}C_{m+1}.
\end{aligned}
$$

因此 $\Delta D_m\ge1,\ \Delta C_m\ge0$。结合 $L\ge2$，

$$
\Delta^3 H_m\ge L\left(\frac{4y}{1-y}-2y^2\right)\ge 8y+4y^2.
$$

**除以列号。** 对 $R_0=0$ 定义

$$
N_m=m(m+1)\Delta^2R_m-2\{m R_{m+1}-(m+1)R_m\}.
$$

直接相减得到 $N_0=0$，$\Delta N_m=(m+1)(m+2)\Delta^3R_m$。若 $\Delta^3R_m\ge c$，归纳得 $N_m\ge c\,m(m+1)(m+2)/3$。对 $m\ge1$ 有

$$
\Delta^2(R_m/m)=\frac{N_m}{m(m+1)(m+2)}\ge c/3.
$$

取 $R=H$，加上 $2\Delta^2v_m$ 的下界，就得到目标估计。[Lean 中的差分引理与曲率证明](../../Lean/Patterns/AxisCurvature.lean)

## 3　从三点比较到整数证书

固定 $z>0$。严格凸性说明，若两个奇数列的一阶项均非正，则中间每个奇数列的一阶项都严格负。曲率还有与列号无关的正下界，所以 $F_m$ 最终严格正。[一阶项随权重严格递减](../../Lean/Patterns/AxisRoot.lean)，在零权重取 $P+2$，在无穷远趋于 $P-j$。因此任何有界权重段只含有限多个临界列，最小正根存在。

取一个候选根 $W_j$。若有更远的列在该处已有非正一阶项，夹在中间的同侧相邻奇数列必为严格负。于是[两侧邻列的符号](../../Lean/Patterns/AxisMinimum.lean)足以排除所有更远的列。严格比较还排除了邻列并列。

实际计算只要找两个非负有理数 $l,h$，使

$$
d_j(P,l)>0,\quad d_j(P,h)\le0,\quad
d_{j-2}(P,h)>0,\quad d_{j+2}(P,h)>0.
$$

那么 $l<W_j\le h$，且 $j$ 唯一最优。[整数递推](../../Lean/Patterns/AxisInteger.lean)证明了 [critical.py](critical.py) 所用整数与 $d_j$ 同号。[四符号判据](../../Lean/Patterns/AxisBracket.lean)不要求候选列 $j$ 的选择方法正确，选错时证书无法通过。

| $P$ | 唯一最优 $j$ | 严格下界 | 上界 |
|---|---|---|---|
| 2 | 5 | 34.40365248857920 | 34.40365248857921 |
| 3 | 7 | 130.46067250831554 | 130.46067250831555 |
| 500 | 867 | 5142410143649292545105455 / $10^{14}$ | 5142410143649292545105456 / $10^{14}$ |

[25 组数据](verification/critical.txt)均由 [Lean 内核重算](../../Lean/Patterns/AxisTable.lean)。在 [Lean 目录](../../Lean/README.md)执行 `lake build Patterns.AxisTable`。在本目录执行 `python -B -E -S -X utf8 critical.py` 可独立生成数值表。两者均只判定奇数列一阶项的最小正根。
