# 哪些三位模式的计数会失去对数凹性？

[English](dimer-sign.md) · [路径计数](weighted-three.md) · [高分估计](global-tail.md) · [精确检验](verify_global_activity.py) · [四到六位](small-pattern-sign.zh-CN.md)

下面用有限计数回答两个问题。得分和串长固定时，增加权重能让对数凹性的符号改变几次？得分和串长都变化时，损失最多能有多大？证明只比较原始计数的系数。

<a name="result"></a>
## 1　固定中心的符号和锐界

对[四个方向](envelope.md)都允许附加模式的两种三位拆分，即 $p=1$。令 $r=k+\rho$、$s=k+d$、$N=n-\epsilon$、$m=2n-2s-r-\epsilon$。

| 方向 | I | II | III | IV |
|---|---|---|---|---|
| $(\epsilon,\rho,d)$ | $(1,1,0)$ | $(1,0,0)$ | $(0,0,0)$ | $(0,0,1)$ |

固定 $n,k\ge1$，用 $b_i=b_{n,i}(z)$ 记每次附加命中赋权 $z>0$ 时的计数。假设 $b_k>0$，这个条件与正权重取值无关。记

$$
\Delta(z)=b_k^2-b_{k-1}b_{k+1},\qquad G=(k+1)\Delta(z)/b_k^2.
$$

**定理。** 对 $0\le t<r$，系数 $[z^t]\Delta$ 全部非负。唯一可能为负的是 $t=r$ 的最高次项。

* 若 $r$ 为偶数或 $m<3$，则整个正半轴上 $\Delta(z)>0$。
* 其余情况写成 $r=2l+1$，令 $w=N-s-l-1=(m-1-\epsilon)/2\ge1$。恰有一个正根 $Z$，且为单根。$\Delta$ 在根前为正，根后为负。损失 $-G/z$ 在 $[Z,\infty)$ 上严格递增，在整个正半轴上满足

$$
-\frac Gz <
\frac{(k+1)s\,w(s+w+1)}
 {(s+1)(w+1)(w+2)\big(l+1+\epsilon(s+w+1)/(w+1)\big)^2}.
\tag{1}
$$

右端就是 $z\to\infty$ 时的极限。例如方向 IV 在 $k=3$、$w=2$ 时得到 $14/15$。因此不能把渐近常数 $2/3$ 当成有限得分时的一致上界。

**推论。** 四个方向在 $m\ge3$ 时，对每个 $z>0$ 都有

$$
\boxed{\displaystyle -\frac Gz < \frac4{k+1}+\frac8{m+4}.}
\tag{2}
$$

所以当 $k,m\to\infty$ 时，损失的上极限至多为零。若沿此序列存在正根，还必有 $Z/k\to\infty$。两条结论都无需限制权重的增长速度。第 6 节给出 $Z$ 的显式下界。

<a name="layers"></a>
## 2　固定铺砌长度，移动二项式次数

[式 (4) 的 Lean 陈述](../Lean/Patterns/DimerSignMove.lean) · [整数水平集](../Lean/Patterns/DimerSignLevels.lean) · [反射和单峰性](../Lean/Patterns/DimerSignWeights.lean)

令 $D_s(v)=\binom{s+v}{s}$，其中 $v<0$ 时置零。取 $W(a,i)=\binom{a-i}{i}$，在 $0\le2i\le a$ 外置零。由[铺砌展开](../Lean/Patterns/ExcessRows.lean)，

$$
F_{a,s}=\sum_{i\in\mathbb Z}W(a,i)D_s(N-s-a+i)z^i,\qquad
b_{k+q}=F_{r+q,s+q}+\epsilon F_{r+q-1,s+q},\quad q=0,\pm1 .
\tag{3}
$$

每个和都是有限和，特别地 $F_{-1,s}=0$。用 $\preceq$ 表示逐系数比较。对 $L,d'\ge0$ 和 $s\ge1$ 有

$$
 F_{L,s-1}F_{L+d',s+1}\preceq F_{L,s}F_{L+d',s}.
\tag{4}
$$

固定总次数 $t$。记 $j=t-i$、$U_i=W(L,i)W(L+d',j)$、$A_i=N-s-L+i$、$B_i=N-s-L-d'+j$。取 $H_i=D_s(A_i)D_{s+1}(B_i)$。由包含补零情形的 Pascal 等式，

$$
D_{s-1}(A_i+1)D_{s+1}(B_i-1)-D_s(A_i)D_s(B_i)=H_{i+1}-H_i.
\tag{5}
$$

$U_i$ 的每个非空正水平上集都是整数区间 $[u,v]$。事实上 $W(L,i)$ 的相邻比值 $(L-2i)(L-2i-1)/((i+1)(L-i))$ 在正值范围递减。反射后相乘仍保持对数凹性。并且 $u+v\ge t-d'$。若 $i<j-d'$ 且 $U_i>0$，反射到 $j-d'$ 后权重不会小于 $U_i$，因为

$$
\frac{W(L+d',b+d')}{W(L,b)}
=\prod_{q=0}^{d'-1}\frac{L-2b-q}{b+1+q}
$$

当后一个位置的分子为正时，该比值在 $b=i$ 与 $b=j-d'$ 之间不增。将此用于左端点即可。

因此区间内 (5) 的无权和为 $H_{v+1}-H_u\le0$。事实上 $A_{v+1}>B_u$ 且 $B_{v+1}<A_u$，两个自变量总和相同，在 $v+1$ 处分得更开。由对数凹性，乘积 $D_s(A)D_s(B)$ 不会增加。两处乘积均为正时，额外的因子 $(s+1+B)/(s+1)$ 严格减小。只要 $H_u>0$，差即严格为负。对整数水平 $1,\ldots,\max U_i$ 求和就证明了 (4)。

<a name="cassini"></a>
## 3　固定二项式次数，移动铺砌长度

[式 (6) 的 Lean 陈述](../Lean/Patterns/DimerSignLength.lean) · [一次变号](../Lean/Patterns/DimerSignCrossing.lean) · [质量交错恒等式](../Lean/Patterns/DimerSignCassini.lean) · [配对差](../Lean/Patterns/DimerSignExchange.lean) · [加权符号判据](../Lean/Patterns/DimerSignOrder.lean)

对 $a\ge1$、$h=0,1$，第二步比较为

$$
[z^t] F_{a-1,s}F_{a+h+1,s}\ \le\ [z^t] F_{a,s}F_{a+h,s}
\quad (0\le t<a,\ \text{or }t=a\text{ even}).
\tag{6}
$$

仍取 $j=t-i$，对全体整数 $i$ 求和。左侧指标取 $i-1,j+1$，右侧取 $i,j$。两边出现共同因子

$$
 f_i=D_s(N-s-a+i)D_s(N-s-a-h+j).
$$

此因子关于 $i\leftrightarrow j-h$ 对称，向两端不增。记 $x=i$、$y=j-h$。其余权重的差，按左减右排列，是

$$
T(x,y)=
\binom{a-x}{x-1}\binom{a-y}{y+h+1}
-\binom{a-x}{x}\binom{a-y}{y+h}.
\tag{7}
$$

仍约定二项式系数的下标若不在零和上标之间，该项为零。乘以 $f_i$ 前，差的总和为 $-(-1)^a\mathbf1_{t=a}$。这是因为 $C_a(z)=\sum W(a,i)z^i$ 满足 $C_{a+2}=C_{a+1}+zC_a$、$C_0=C_1=1$，由递推可知两种 $C_a C_{a+h}-C_{a-1}C_{a+h+1}$ 都等于 $(-z)^a$。特别地，在 (6) 的范围内差的总和非正。

**一次变号。** 将 (7) 按 $x\le y$ 配对，相等时只取一次。随 $\delta=y-x$ 增加，略去零后，配对差只能由负变正。先设 $0\le x\le y\le a/2$。令

$$
\begin{gathered}
g(b)=\frac{a-2b+1}{b+h+1}
 \frac{\binom{a-b}{b+h}}{W(a,b)},\quad
 A=2a+h+3,\quad B=(h+1)(2a+2-t+h)>0 .
\end{gathered}
$$

这里 $g$ 非负且不增，末尾分式为 $1$ 或 $(a-2b)/(b+1)$。在 (7) 中比较相邻二项式系数，得到

$$
T(x,y)+T(y,x)=
\frac{W(a,x)W(a,y)}{2(a-2x+1)(a-2y+1)}
\big((A\delta-B)g(x)-(A\delta+B)g(y)\big).
\tag{8}
$$

核对 $T(x,y)$ 的分子只需用 $x(a-2y-h)-(a-2x+1)(y+h+1)=-(A\delta+B)/2$。当 $A\delta<B$ 时符号非正。之后将括号除以 $A\delta+B$，第一项不减，被减去的第二项不增。

若 $y>a/2$ 或 $x<-h$，两个减项都为零。只剩 $h=1,x=-1,y=t$。当 $t\ge1$，此时的差为 $(a+1)W(a-1,t-1)-W(a,t)\ge0$，因为 $W(a,t)>0$ 时两项中的铺砌数之比为 $t/(a-2t+1)$。当 $t=0$，直接比较 $f_1$ 和 $f_0$ 即得 (6)。这就证明了变号断言。由于 $f_i$ 向外不增，给每对乘上共同的 $f_i$ 后总和仍然非正。事实上，若存在正项对，将全部因子换成第一对正项处的值，就得到一个上界。(6) 得证。

<a name="combine"></a>
## 4　四个乘积与边界系数

[四个乘积](../Lean/Patterns/DimerSignDet.lean) · [低次系数](../Lean/Patterns/DimerSignPositive.lean) · [边界恒等式](../Lean/Patterns/DimerSignEdge.lean) · [系数符号](../Lean/Patterns/DimerSignSigns.lean)

展开 (3)。对 $b_{k-1}b_{k+1}$ 的每个乘积，下表前两列为铺砌长度，对应次数 $s-1,s+1$。先用 (4)，必要时再用 (6)。后两列为所得 $b_k^2$ 中的两个铺砌长度，次数都是 $s$。

| 左邻 | 右邻 | 第一中心 | 第二中心 | (6) 中的 $(a,h)$ |
|---|---|---|---|---|
| $r-1$ | $r+1$ | $r$ | $r$ | $(r,0)$ |
| $r-2$ | $r$ | $r-1$ | $r-1$ | $(r-1,0)$ |
| $r-1$ | $r$ | $r-1$ | $r$ | — |
| $r-2$ | $r+1$ | $r-1$ | $r$ | $(r-1,1)$ |

当 $\epsilon=0$ 时只用第一行。左邻长度为 $-1$ 时乘积为零。每次使用 (6) 时乘积次数都不超过 $a$。于是低次项只剩 $\epsilon=1$ 且 $r$ 为偶数时的 $t=r-1$。

在此情形写 $r=2l$、$w=N-s-l$、$X=s+w$，故 $l\ge1$、$s=2l-\rho$，且正支撑给出 $w\ge0$。将系数除以 $D_s(w)^2$。从 (3) 中每个因子的最高两项直接得到

$$
\frac{[z^{r-1}]\Delta}{D_s(w)^2}=
\frac{l(l+1)w}X+2l-
\frac{sw}{(s+1)(w+1)}
\left(\frac{l(l+1)(w-1)}X+\frac{X+1}{w+2}+l+
\frac{(l+1)(X+1)(w-1)}{X(w+2)}\right).
\tag{9}
$$

乘以 $X(s+1)(w+1)(w+2)$。以下依次是 $\rho=0,1$ 时 $(l-1)^i w^j$ 的系数矩阵，行按 $i$、列按 $j$，均从零开始。

$$
\begin{pmatrix}24&60&18&0\\64&132&33&1\\56&92&19&1\\16&20&4&0\end{pmatrix},
\qquad
\begin{pmatrix}8&32&18&2\\32&92&33&1\\40&80&17&1\\16&20&4&0\end{pmatrix}.
$$

两个常数项都为正，低次项全部证完。若 $r$ 为偶数，次数 $r$ 的系数也严格为正，因为只有 $b_k^2$ 达到该次数，且中心最高项为正。对任意 $r$，若 $m<3$，则由 (3) 有 $b_{k+1}=0$。

<a name="limit"></a>
## 5　唯一负项

[次高系数的严格性](../Lean/Patterns/DimerSignStrict.lean) · [最高次项](../Lean/Patterns/DimerSignLast.lean)

设 $r=2l+1$ 且 $m\ge3$。在表中第一行取 $t=r-1$，(4) 的权重仅可能在 $i=l-1,l$ 非零，高度分别为 $\binom{l+1}{2},\binom{l+2}{2}$，在 $l=0$ 时前者为零。特别地，单点水平集 $i=l$ 在 (5) 中给出严格比较，因为 $A_l=w+1$、$B_l=w-1$。因此 $[z^{r-1}]\Delta>0$。最高项为

$$
\begin{aligned}
 [z^r]\Delta&=-H,\qquad H=D_{s-1}(w+2)D_{s+1}(w-1)>0,\\
 [z^l]b_k&=C=(l+1)D_s(w)+\epsilon D_s(w+1)>0 .
\end{aligned}
$$

故 $\Delta(z)/z^r$ 在 $z>0$ 时导数严格为负，两端极限分别为 $+\infty$ 和 $-H$。这证明了正根的断言。当 $z\ge Z$ 时，下式中分子非负且严格递增，分母为正且不增。

$$
 -G/z=(k+1)\frac{-\Delta(z)/z^r}{(b_k/z^l)^2}
$$

极限值 $(k+1)H/C^2$ 化简即得 (1)。根的另一侧损失为负。由 $2(l+1)\ge k+1$、$s\le k+1$ 和 $2(w+1)\ge m$，再用 $w(w+3)\le(w+1)(w+2)$，(1) 的右端至多为

$$
 \frac4{k+1}\frac{s+w+1}{w+3}
 \le \frac4{k+1}+\frac4{w+3}
 \le \frac4{k+1}+\frac8{m+4}.
$$

这就证明了 (2)。特别地，[有界余量序列判据](../Lean/Excess.zh-CN.md#result)推广到任意余量。要逼近两个正锐常数中的任何一个，余量必有界，否则可取余量趋于无穷的子列。

<a name="root"></a>
## 6　变号位置的定量下界

保留第 5 节的假设，并令 $l\ge1$。在表中第一行取 $t=r-2$，(4) 中只有 $l-2,l-1,l$ 三个指标可能有贡献，权重依次为 $\binom{l+2}{4}$、$\binom{l+1}{2}\binom{l+2}{2}$、$\binom{l+3}{4}$。故恰有 $M=l(l+1)(l+2)(5l+3)/24$ 层为单点 $i=l-1$。此时 $A_i=w$、$B_i=w-1$。于是

$$
 \frac{H_i-H_{i+1}}{H_i}=\frac{2s+w+1}{(w+1)(s+w)}\ge\frac1{w+1},
 \qquad
 \frac{H_i}{H}=\frac{(w+1)(w+2)}{s(s+w+1)}.
$$

同一次数下，其余各层及各步比较的贡献都非负。只取这些单点层，再用 $r-1$ 次系数严格为正，得到

$$
 Z^2>\frac{[z^{r-2}]\Delta}{H}
 \ \ge\ \frac{l(l+1)(l+2)(5l+3)(w+2)}{24s(s+w+1)} .
\tag{10}
$$

除以 $k^2$ 后，当 $k,w$ 足够大时右边至少是 $\min(k,w)$ 的一个正常数倍。所以 $Z/k\to\infty$。这已足够处理[三位模式临界证明](hermite.md)中的普通符号问题。若指定正的定量下界，仍须另行估计。

<a name="score"></a>
## 7　有显式门槛的得分界

固定边界标志。下面的修正对每个 $z>0$ 及所有串长成立，余量无需预先有界。

| $\epsilon$ | $f_\epsilon(w)$ | $C_\epsilon=\max_{w\ge1} f_\epsilon(w)$ | 最优的 $m$ 所成集合 $\mathcal M_\epsilon$ | 其余情形的最大值 $B_\epsilon$ |
|---|---|---|---|---|
| $0$ | $4w/((w+1)(w+2))$ | $2/3$ | $3,5$ | $3/5$ |
| $1$ | $4w(w+1)/((w+2)(w+3)^2)$ | $40/147$ | $10$ | $15/56$ |

表中取整数最大值。损失为正时 $r$ 为奇数，$m=2w+1+\epsilon$ 且 $w\ge1$。为了把 (1) 同表中数值比较，只用

$$
\frac{s(s+w+1)}{s+1}\le k+1+w,\qquad
2\left(l+1+\epsilon\frac{s+w+1}{w+1}\right)
 \ge (k+1)\left(1+\frac{2\epsilon}{w+1}\right).
$$

第一式来自 $s\le k+1$，第二式来自 $s\ge k$ 和 $2l+1\ge k$。于是 (1) 的右端至多为 $f_\epsilon(w)(1+w/(k+1))$。再用 $wf_\epsilon(w)\le4$ 和[整数极值](../Lean/Patterns/HermiteRateMaximum.lean)，得到

$$
-\frac Gz<C_\epsilon+\frac4{k+1},\qquad
-\frac Gz<B_\epsilon+\frac4{k+1}\quad
(m\notin\mathcal M_\epsilon).
\tag{11}
$$

第二式适用于余量不在最优集合内的情形。损失非正时两条界自然成立。所以要保证 $-G/z<u$，只需检查 $(k+1)(u-C_\epsilon)\ge4$。例如没有边界修正时，$k\ge119$ 就可取 $u=7/10$。

[有限修正](../Lean/Patterns/DimerSignCorrection.lean) · [指标换算](../Lean/Patterns/DimerSignProfile.lean) · [显式门槛](../Lean/Patterns/DimerSignPeak.lean)

## 验证范围

本页是有限组合证明。[独立检验](verify_global_activity.py)用精确算术复核实例。[有界余量的 Lean 结果](../Lean/Excess.zh-CN.md)处理另一条极限论证。

Lean 文件分步处理[望远镜求和恒等式](../Lean/Patterns/DimerSignKernel.lean)、[区间端点比较](../Lean/Patterns/DimerSignEndpoint.lean)、[两张边界系数矩阵](../Lean/Patterns/DimerSignBoundary.lean)以及[从 (1) 到 (2)](../Lean/Patterns/DimerSignRate.lean) 的推导。

要看原始计数界，先读[行展开](../Lean/Patterns/DimerSignRows.lean)和[行列式恒等式](../Lean/Patterns/DimerSignLiteral.lean)。由[严格有限不等式](../Lean/Patterns/DimerSignFinite.lean)得到[原始计数的统一界](../Lean/Patterns/DimerSignBound.lean)。[变号判据](../Lean/Patterns/DimerSignCross.lean)包含根处导数严格为负和[准确的极限损失](../Lean/Patterns/DimerSignLimit.lean)。正根的定量下界 (10) 另见第 6 节论证。
