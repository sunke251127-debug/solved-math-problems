# 四到六位额外模式的有限系数判据

[English](small-pattern-sign.md) · [三位情形](dimer-sign.zh-CN.md) · [大权重尾界](global-tail.md) · [独立核对](verify_small_sign.py) · [任意多个正根](many-roots.zh-CN.md)

<a name="result"></a>
## 1　结论和适用范围

给定 $2\le p\le4$，额外模式长 $p+2$。沿用[四种方向](envelope.md)与[原始权重](global-tail.md)。两段的任意正长度拆分均可。字长 $n\ge1$，中心得分 $k\ge1$，记 $b_i=b_{n,i}(z)$。令

$$
 r=k+\rho,\quad \sigma=\epsilon+d-\rho,\quad
 \Delta(z)=b_k^2-b_{k-1}b_{k+1},\quad G=(k+1)\Delta/b_k^2 .
$$

| 方向 | I | II | III | IV |
|---|---|---|---|---|
| $(\epsilon,\rho,d)$ | $(1,1,0)$ | $(1,0,0)$ | $(0,0,0)$ | $(0,0,1)$ |

**定理。** $\deg\Delta\le r$，所有 $0\le t<r$ 都满足 $[z^t]\Delta\ge0$。若中心有正支撑，则常数项严格为正。对每个正权重都有

$$
 \boxed{\quad -G/z<4/(k+1).\quad} \tag{1}
$$

只有在下列两条件同时满足时，$\Delta$ 才有正根。

$$
 r=2l+1,\qquad n\ge\sigma+(p+2)(l+1).
 \tag{2}
$$

此时正根唯一且为单根。根前为正，根后为负。从根开始，损失 $-G/z$ 严格递增至[显式锐界](#top)。其余情形始终严格为正。这些符号断言均以中心有支撑为前提。

**范围恰好到六位。** [三位](dimer-sign.zh-CN.md)也满足低次系数结论。对每个 $p\ge5$，取方向 IV、$k=4$、$n=p+6$。中心与右邻都只能用零个双格，左邻可以用一个，右邻常数项为正。故 $[z]\Delta<0$，尽管 $r=4$ 为偶数。这反驳的是低次系数的推广。成立集问题比较 $G$ 与随权重变化的参照 $D$，还需另外论证。

<a name="negative"></a>
**每个正奇数次都有反例。** 对任意 $p\ge5$ 的拆分和方向，取 $m\ge0$、$r\ge2m+3$。令

$$
 n=k+d+r+(p-2)m+(p-3).
$$

使用 $i$ 个双格的最短长度是 $k+d+r+(p-2)i$，在 $2i=r$ 时还要加 $\epsilon$。中心用 $m$ 个双格后留下 $p-3$ 步，右邻留下 $p-5$ 步。左邻使用 $m+1$ 个双格，在扣除可能的边界步之前还余一步。因此三行在相应次数上都为正，更高次都为零。于是

$$
 \deg\Delta=2m+1<r,\qquad
 [z^{2m+1}]\Delta=-[z^{m+1}]b_{k-1}\,[z^m]b_{k+1}<0.
$$

允许的最高次数 $r$ 可奇可偶。上例对应 $m=0$。

<a name="kernel"></a>
## 2　按行指标求和

令

$$
 C=\frac{x}{1-x},\quad L=x+\cdots+x^p,\quad
 a=CL,\quad b=x^p C^2,\quad c=\epsilon C,\qquad
 T=\frac{x^\sigma}{(1-x)^{1+d-\rho}} .
$$

本页不带下标的 $b$ 表示一个双格的生成函数。取 $F_{-1}=0,F_0=1$，按 $F_{j+1}=aF_j+zbF_{j-1}$ 递推。记 $H_j=F_j+cF_{j-1}$。由[单格与双格的展开](global-tail.md)得

$$
 b_k=[x^n]T(x)H_r(x).
 \tag{3}
$$

邻项只改变 $r$。单格的最低次数是 $2$，双格是 $p+2\ge4$。每一项的最早支撑均可用零个双格达到，其后整段有支撑。故有支撑就有 $b_k(0)>0$。每个双格占两步，第 $j$ 行的次数至多为 $\lfloor j/2\rfloor$，由此得到行列式的次数界。

以下在 $x,y$ 两个长度变量中计算。下标 $x,y$ 表示代入的变量。用 $u$ 标记行指标，先写 $v=zu$，再把 $u,v$ 看成独立变量。记

$$
 X=v b_x,\quad Y=v b_y,\quad J=1-XY,\quad
 A=a_x+X a_y,\quad B=a_y+Y a_x,\quad
 P=(J^2-uAB)^{-1}.
$$

以 $U=\sum_{j\ge0}u^j H_j(x)H_j(y)$ 记平方的生成函数。由递推，

$$
 U=P\big[J(1+u c_xc_y)+u(c_xB+c_yA)\big].
 \tag{4}
$$

具体地，先令 $c=0$。此时平方和为 $JP$，两个错行和 $\sum_{j\ge1}u^j F_j(x)F_{j-1}(y)$ 及交换变量的和分别为 $uAP,uBP$。将这三式代回递推即得。展开 $H_j$ 给出 (4)。

设 $\mathcal D$ 为 $U$ 减去 $\sum_{j\ge1}u^jH_{j-1}(x)H_{j+1}(y)$ 及其交换式的平均。则

$$
 \begin{aligned}
 \mathcal D
 &=\left(1-\frac{X+Y}2\right)U
   -\frac{u}{2J}\left((a_xA+a_yB)U+
    a_x(c_x+Xc_y)+a_y(c_y+Yc_x)\right)\\
 &=-\frac u2\,\frac{(A-B)^2}{J^2}U
   +\mathcal E,\qquad \deg_u\mathcal E\le1 .
 \end{aligned}
 \tag{5}
$$

第一行利用 $H_1=a+c$，从下一行起递推齐次。末项只含 $u$ 的零次和一次幂。第二行用 $J(a_xA+a_yB)=A^2+B^2-(X+Y)AB$ 及 (4)。因此 $t\le r-2$ 时，所求系数正好是第一项乘 $T_xT_y$ 后的 $[u^{r-t}v^t x^ny^n]$。

<a name="slices"></a>
## 3　对称系数的乘积

称二元级数具有性质 $\mathcal S$，若每个齐次部分的系数非负、对称，且从两端到中点不减。令 $h_j=\sum_{i=0}^j x^i y^{j-i}$。逐层相减表明这等价于各部分都是 $(xy)^i h_j$ 的非负组合。两个 $h$ 相乘仍有这一性质，故 $\mathcal S$ 对和、积封闭。非负且对数凹、支撑无空洞的序列 $f$ 给出的 $f(x)f(y)$ 具有此性质。特别地，

$$
 W\in\mathcal S\quad\Longrightarrow\quad
 [x^ny^n]\left(-\tfrac12(x-y)^2 W\right)
 =[x^{n-1}y^{n-1}]W-[x^ny^{n-2}]W\ge0 .
 \tag{6}
$$

所以只需对 $u,v$ 逐系数检查 $U((A-B)/(x-y))^2$。令 $S=1+x+\cdots+x^{p-1}$，$E=(1-x)^{-2}(1-y)^{-2}$。写成

$$
 \begin{aligned}
 (A-B)/(x-y)&=D_0+v D_1,\\
 D_0&=\sum_{i\ge1}\min(i,p)h_i,\quad D_1=x^2 y^2 E h_{p-1},\\
 AB&=a_xa_y+v x^4y^4 R+v^2 b_xb_y a_xa_y,\\
 R&=E(x^{p-2}S_y^2+y^{p-2}S_x^2),\\
 c_xB+c_yA&=\epsilon(xy K_0+v x^3 y^3 K_1),\\
 K_0&=\frac{L_x+L_y}{(1-x)(1-y)},\qquad
 K_1=E(x^{p-1} S_y+y^{p-1} S_x).
 \end{aligned}
 \tag{7}
$$

其中 $D_1$ 来自 $b_xa_y-b_ya_x=x^2y^2 E(x^p-y^p)$。展开 $P=\sum_{m\ge0}u^m(AB)^m/J^{2m+2}$。在 (4) 的第一项先消去一个 $J$。剩余的分母只贡献形如 $b_x^j b_y^j$ 的因子和非负常数。$a,b,C,T$ 的系数都是无空洞的对数凹序列。$K_0$ 的 $(i,j)$ 项为 $\min(i,p)+\min(j,p)$。它们在配对后都满足 $\mathcal S$。

**仅有的例外。** 去掉下表列出的齐次部分后，$R,K_1$ 均满足 $\mathcal S$。表内多项式按次数列出，记 $Q=x^2+y^2$。

| $p$ | $R$ | $K_1$ |
|---|---|---|
| $2$ | 无 | 无 |
| $3$ | 无 | $Q$ |
| $4$ | $Q$ | $x^3+y^3,\ 2(x^4+y^4)+3xyQ$ |

这里有一个只需短表的验证方法。对 $R$ 取 $(a_0,q)=(p-2,2)$，对 $K_1$ 取 $(a_0,q)=(p-1,1)$。设 $f(i)=(i-a_0+1)_+$，$g(i)=\sum_j [x^j]S^q\, (i-j+1)_+$，则系数为 $f(i)g(j)+g(i)f(j)$。比较 $(i,j)$ 与 $(i+1,j-1)$，取 $j\ge i+2$。令 $b_0=\max(a_0,q(p-1))$。若 $i\ge b_0$，两函数均仿射，向内一步的增量为 $2p^q(j-i-1)$。其余 $i$ 逐个取 $i+2\le j\le b_0+2$ 即可，因为从 $j=b_0+1$ 起增量关于 $j$ 仿射且斜率非负。表中恰列出出现负增量的各次。

当 $p=3$ 时 $Qh_i$ 对 $i\ge1$ 属于 $\mathcal S$，故 $K_1$ 的例外可乘上任意一个 $D_0$ 或 $D_1$ 消除。这就证完 $p=2,3$ 时的低次结论。

<a name="six"></a>
## 4　六位模式的奇偶修正

此处 $p=4$。首先，$Q^m h_1$ 的系数是第 $m$ 行二项式系数各重复两次，故属于 $\mathcal S$。每个 $Q^m h_{2a-1}$ 也属于 $\mathcal S$，因为 $h_{2a-1}=h_1 h_{a-1}(x^2,y^2)$，按步长二的变量相乘仍对称单峰。特别地 $R^mD_1$ 属于 $\mathcal S$，只需按 $R=Q+(R-Q)$ 展开。

**处理 $R^m D_0$。** $R$ 在 $Q$ 之后的紧邻一层是 $V=2h_1h_2$。因 $R-Q-V$ 属于 $\mathcal S$，只需处理 $(Q+V)^mD_0$。含 $V$ 的项各自均无问题，但要留出一部分来抵消 $Q^mD_0$ 的下降。具体地，对 $a,m\ge1$，

$$
 Q^m h_{2a} + m Q^{m-1}h_1h_2 h_{2a-1}\in\mathcal S.
 \tag{8}
$$

令 $y=1$，乘 $1-x$，只检查次数不超过 $m+a$ 的系数。第一项可能给负值的次数是 $2j+1$，其中 $j\ge a$，负贡献为 $-\binom{m}{j-a}$。记 $N=m-1,\ i=j-a$，则 $i+j\le N$。第二项在该处贡献

$$
 m\left(2\left[\binom Nj-\binom Ni\right]
       +\binom N{j-1}-\binom N{i-1}\right)
 \ \ge\ m\left(\binom Ni-\binom N{i-1}\right)
 =(m-2i)\binom mi .
$$

这里 $i\le j-1\le j\le N-i$，且 $m-2i\ge a+1$。这就证明 (8)。由于 $2\min(2a-1,4)\ge\min(2a,4)$，展开式中恰含一个 $V$ 的项足以支付 (8) 的第二项，每层只用一次。故 $R^mD_0$ 也属于 $\mathcal S$。

**边界项。** 乘 $h_3$ 后表中 $K_1$ 的两项均对称单峰。所以 $K_1D_1$ 没有问题。把 (7) 最后一组与 $(D_0+vD_1)^2$ 相乘后，剩下只需处理 $v$ 的一次项。移除共同因子 $x^3y^3$ 后，乘上 $R^m$ 得

$$
 R^m D_0 F,\qquad F=K_1 D_0+2K_0 E h_3 .
$$

$K_1$ 的两处例外乘任意 $h_i$、$i\ge2$ 后均对称单峰，可逐项相加验证。故只需看 $F$ 的第 4、5 次，系数依次为

$$
 (3,5,4,5,3),\qquad(12,27,33,33,27,12).
$$

第 5 次已经合格。第 4 次记为 $F_4=h_1 B_3$，其中 $B_3$ 的系数是 $(3,2,2,3)$。若 $i\ge2$，则 $B_3 h_i$ 属于 $\mathcal S$，故 $Q^j F_4 h_i$ 对任意 $j\ge0$ 都合格。若 $i=1$，用 $F_4=3h_2(x^2,y^2)+5xy h_1(x^2,y^2)+x^2y^2$，逐项与 $Q^j h_1$ 相乘，也得到同一结论。按 $R=Q+(R-Q)$ 展开，证得 $R^mD_0 F$ 满足 $\mathcal S$。由 (5)、(6) 得到所有 $t\le r-2$ 的结论。

<a name="last"></a>
## 5　次高项

记 $[f]=[x^n]f(x)$，$B_j=T b^j$，$H=x^p C$。这里的 $H$ 不带行指标。会用到一个直接的比较。若 $F$ 系数对数凹且支撑无空洞，$a\le b$，$w\ge0$，则式 (9) 的非负位移都作用于同一个取系数指标。

$$
 [Fx^b][Fx^{a+w}]\ge[Fx^a][Fx^{b+w}].
 \tag{9}
$$

左边两个指标更接近。此处 $a,b$ 表示非负整数位移。下文只对非负系数逐项相加，且 $H$ 的每个指数都严格大于 $L$ 的每个指数。

**奇数行 $r=2l+1$。** 略去 $l=0$ 时所有带 $B_{l-1}$ 的项。有

$$
 \begin{aligned}
 [z^{2l}]\Delta
 =&\big((l+1)[B_l a]+\epsilon[B_l C]\big)^2\\
 &-[B_l]\left(\binom{l+2}2[B_l a^2]+\epsilon(l+1)[B_l a C]\right)\\
 &-[B_{l+1}]\left(\binom{l+1}2[B_{l-1}a^2]+\epsilon l[B_{l-1} a C]\right).
 \end{aligned}
$$

第二行的两个乘积依次由 $[B_l a]^2$、$[B_l a][B_l C]$ 控制，用 (9) 即得。第三行也由同样两个乘积控制。令 $F=B_{l-1} C^2$，就只需

$$
 [FHL]^2\ge[FH^2][FL^2],\qquad
 [FHL][FH]\ge[FH^2][FL].
$$

对第一式，把两个大的 $H$ 指数与两个小的 $L$ 指数各分一个到两边。第二式用一个小指数为零。两式均为 (9) 的逐项求和。因 $\binom{l+2}2+\binom{l+1}2=(l+1)^2$，结论成立。

**偶数行 $r=2l$。** 取 $F=B_{l-1}C$，写 $V=[FH]$。展开得到

$$
 [z^{2l-1}]\Delta =
 V\big(l(l+1)[F C L^2]+2\epsilon l[F C L]\big)
 -[F(lL+\epsilon)][F C H((l+1)L+\epsilon)].
 \tag{10}
$$

当 $\epsilon=0$ 时，$[FH][F C L^2]\ge[FL][F C H L]$ 正是 (9) 的求和式。设 $\epsilon=1$。写 $F=x^a/(1-x)^u$，其中 $u=2l-\rho$。令 $y=n-a-p-1$。若 $y\le0$，(10) 右边的减项为零。下设 $y\ge1$，$t=y+p$。对 $0\le i,j\le p$ 记

$$
 Y_i=[F x^i],\quad Z_j=[F C H x^j],\quad
 X_j=[F C x^j],\quad g_v=\binom{u+v}u
$$

把 $X_j$ 按同一定义延伸至 $j=2p$。并将 $g_v$ 在负指标处置零。则 $V=g_y$，$X_j=g_{t-j}$，$Y_i=u g_{t-i}/(t+1-i)$，$Z_j=(y-j)_+ g_{y-j}/(u+1)$。用 $g_{t-i}g_{y-j}\le g_y g_{t-i-j}$ 得

$$
 Y_i Z_j\le \frac{u}{u+1}\frac{(y-j)_+}{t+1-i} V X_{i+j}.
 \tag{11}
$$

把 (10) 乘以 $(u+1)(t+1)$。按 $(i,j)$ 的顺序，式 (11) 给出放大后各乘积的上界 $u w V X_{i+j}$，其中可以取

$$
\begin{array}{c|cccc}
 (i,j)& i,j\ge1 & i\ge1,\ j=0 & i=0,\ j\ge1 & (0,0)\\
 \hline
 w & t & t & t-2 & t-p .
\end{array}
$$

例如 $(t-p)(t+1)\le t(t+1-i)$ 来自 $i\le p$。纯项 $(i,j)$ 至少留下 $u(t+1)V X_{i+j}$，因为 $l(l+1)\ge u$。每个 $i\ge1$ 的两个交叉项至少留下 $2u^2 V X_i$，因为

$$
 2l(u+1)(t+1)-lut-(l+1)u(t-2)-2u^2
  =(2l-u)(t+1)+u(4l+3-2u)\ge0.
$$

只需保留 $(1,1)$ 和 $i=1$ 的两个交叉项，便足够抵消缺失的角项。事实上 $X_0\ge X_1\ge X_2$，连续两次用相邻二项式系数之比可得

$$
 (t-p)X_0\le (u+t)X_1-X_1
 =(u+t-1)X_2+uX_1\le (t+1)X_2+2uX_1 .
$$

两边乘以 $uV$ 就证得 (10)。这个次高项证明对所有 $p\ge1$ 都成立。

<a name="top"></a>
## 6　从系数回到权重

先核对严格性。若 $r\ge2$，令 $F=T(a+c)a^{r-2}$。常数项为 $[Fa]^2-[F][Fa^2]$。$a+c=C(L+\epsilon)$ 系数对数凹、无空洞，故 (9) 适用。若 $r=1$，用 $F=T$，中项为 $[F(a+c)]$，右项为 $[F(a+c)a]$，同样比较。有正支撑且 $[Fa]>0$ 时，若 $F$ 的起始次数是 $q$，在两个 $a$ 中都选取指数 $n-q\ge2$，(9) 给严格不等式。$r=1$ 且 $[Fa]=0$ 时右项为零，常数项仍严格为正。此处用到卷积保对数凹性。两个下三角 Toeplitz 矩阵的乘积中，每个二阶子式都是两因子非负二阶子式的乘积之和。

若 $r$ 为偶数，最高次只可能来自平方。若 $r=2l+1$，则

$$
 [z^r]\Delta=-[B_l][B_{l+1}],\qquad
 M=[z^l]b_k=(l+1)[B_l a]+\epsilon [B_l C].
$$

右邻的最高项有支撑当且仅当 (2) 成立。此时 $[B_l]$ 和 $M$ 也都为正。因 $p\ge2$ 且 $a$ 逐系数不小于 $xC$，用 (9) 得

$$
 [B_l][B_{l+1}]
 \le [B_l][B_l(xC)^2]\le [B_l xC]^2\le [B_l a]^2.
$$

故在 (2) 下有

$$
 -\frac Gz <
 \frac{(k+1)[B_l][B_{l+1}]}{M^2}
 \le\frac{k+1}{(l+1)^2}\le\frac4{k+1}.
 \tag{12}
$$

这里严格号来自行列式常数项。第一个分式就是 $z\to\infty$ 时的极限。按 $z$ 的倒数展开 $\Delta/z^r$，得到负常数与一组非负的正次幂项，至少一项严格为正。因此正根唯一且为单根。过根后 $-\Delta/z^r$ 非负、严格递增，$(b_k/z^l)^2$ 为正且不增，从而得到所述单调性。

**对高分估计的作用。** 对 $p=2,3,4$，(1) 在所有正权重上一致，直接得到[高分估计](global-tail.md)中 $k\to\infty$ 时的第一行。与[三位模式的估计](dimer-sign.zh-CN.md#score)合用，剩余的是 $p\ge5$ 的统一问题。本文不声称对 $p\ge5$ 排除了其他方法。

每个长度的[锐界](fixed-rate.zh-CN.md#full)还可把 $4/(k+1)$ 换成 $C_p/(k+2)$，并给出逼近最优常数的序列。

### Lean 形式化范围

[实际串计数与行列式](../Lean/Patterns/SmallSignLiteral.lean) · [各奇数次的反例](../Lean/Patterns/SmallSignFailure.lean) · [(4)、(5) 的环恒等式](../Lean/Patterns/SmallSignSeries.lean) · [(8) 的奇偶估计](../Lean/Patterns/SmallSignParity.lean) · [$\epsilon=1$ 时 (10) 的二项式形式](../Lean/Patterns/SmallSignEven.lean) · [首末系数的符号](../Lean/Patterns/SmallSignHighest.lean) · [存在正根](../Lean/Patterns/SmallSignRoot.lean)

Lean 文件覆盖以上步骤。生成函数、对称单峰的封闭性与最终的串计数符号结论仍需形式化衔接。[整数脚本](verify_small_sign.py)复核代数公式和独立计数。有限测试不替代全参数证明。
