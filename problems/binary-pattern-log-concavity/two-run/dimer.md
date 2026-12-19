# 长度与分数的二阶子式

对固定串长的一行，定量对数凹性比较三个相邻分数。这里换一个问题。增加串长时，高分相对于低分的计数增长得有多快？答案可以精确到一个二项式因子的实指数。

**比较范围。** 似然比序和二阶全正性的关系见 [Dümbgen 与 Mösching](https://arxiv.org/pdf/2209.07868#page=6)。临界指数 $\alpha=1$ 时的严格性、支撑与局部斜率是关键。其下的结论由单调因子给出，其上的反例由固定列首项给出。[前三个首项系数](review.zh-CN.md#r16)还排除了直接采用一种 Riordan 表示。三阶结论仅针对列出的子式。[命题、来源与验证范围](../../../CONTRIBUTIONS.zh-CN.md#minors)

## 1. 结论

末位固定为 1。基础模式为 $10$ 或 $01$，额外模式为 $0^a1^b$ 或 $1^a0^b$，$a,b\ge1$，总长度 $p+2=a+b\ge5$。每个匹配加一分，允许重叠。记 $b_{n,k}$ 为长度 $n$、分数 $k$ 的串的总权重，有 $u$ 次额外匹配的串权重为 $z^u$，$0\le z\le1$，$0^0=1$。

| 基础模式 | 额外模式 | $\epsilon$ | $\rho$ | $d$ | $c=1+d-\rho$ | $D_n$ |
|---|---|---:|---:|---:|---:|---:|
| $10$ | $0^a1^b$ | 1 | 1 | 0 | 0 | $2n-1$ |
| $01$ | $1^a0^b$ | 1 | 0 | 0 | 1 | $2n-1$ |
| $01$ | $0^a1^b$ | 0 | 0 | 0 | 1 | $2n+1$ |
| $10$ | $1^a0^b$ | 0 | 0 | 1 | 2 | $2n$ |

置 $t_n=n+1-\epsilon$，$D_n=2t_n-d-1$，并令
$$
B_{n,k}(\alpha)=\frac{b_{n,k}}{\binom{D_n}{k}^{\alpha}}.
$$
零计数位置总是定义为零。正计数的充要条件是 $2k+\mathbf1_{\{\text{基础为 }10\}}\le n$，此时 $D_n\ge k$。

**临界指数定理。** 固定任意 $0\le k<l$，任意起点 $M\ge1$。下述条件等价。

- 对所有 $M\le m<n$ 有 $B_{m,k}(\alpha)B_{n,l}(\alpha)\ge B_{n,k}(\alpha)B_{m,l}(\alpha)$。
- $\alpha\le1$。

允许的指数下，严格不等当且仅当 $b_{m,k}b_{n,l}>0$。特别地，整个非负矩阵具有二阶全正性（本文采用非严格 TP$_2$ 约定）。反过来，当 $\alpha>1$，对每个满足 $b_{m,l}>0$ 的固定 $m$，**所有充分大的 $n$** 都使该子式严格为负。

[Lean 等价命题](../Lean/Patterns/DimerSharp.lean)逐对列量化起点，包含 $k=0$。[严格条件](../Lean/Patterns/DimerScaled.lean)包含左上、右下都正而右上为零的情形。[原始定义](../Lean/Patterns/WeightedWords.lean)中记录的两个长度参数为 $a-1,b-1$。

**临界比值。** 置
$$
C_0=1,\qquad C_1=p+\epsilon,\qquad C_{j+2}=pC_{j+1}+zC_j,\qquad
H_k=\frac{C_{k+\rho}\, k!}{2^k(k+d)!}.
$$
在 $b_{n,k}>0$ 的任意长度尾部，$B_{n,l}(1)/B_{n,k}(1)$ 非减，从分子第一次为正起严格递增，其上确界恰为 $H_l/H_k$，有限处始终严格小于此数。例取 $01,00111$，$z=1$，$k=1,l=3$。此时 $C_1=3,C_3=33$，比值严格逼近 $11/4$。这是[独立测试](../Lean/DimerTest.lean)中的一个例子。

另有两条直接对原计数的结果。

1. 对每个 $k\ge0$，沿长度方向有 $b_{m,k}b_{n+u,k}\le b_{m+u,k}b_{n,k}$，其中 $1\le m\le n,\ u\ge0$。
2. 对每个 $k\ge1$ 以及 $b_{n,k+1}>0$，定义
   $$
   T_{n,k}=(k+d+1)\frac{\sum_{i=1}^{n-1}b_{i,k}}{b_{n,k}}.
   $$
   则
   $$
   \boxed{\displaystyle T_{n,k}-T_{n,k+1}>
   \delta(p,z):=\frac13-\frac{z}{6p-14+z}\ \ge\ \frac{2}{15}.}
   $$
   同列中 $T_{n+u,k}\le T_{n,k}+u$。见[从字面计数出发的三个命题](../Lean/Patterns/DimerLiteral.lean)。

## 2. 两个基本次序如何决定指数

以下所有乘积都是普通生成函数的乘积。记 $X_i=[x^i]X$，$\mathcal E X=xX'$，并记 $X\preceq Y$ 当且仅当 $X_jY_i\le X_iY_j$ 对 $i\le j$ 成立。它等价于正支撑内的比值 $Y_i/X_i$ 非减，端点还需满足原来的交叉乘积条件。和非负、无内部零的对数凹列作卷积保持这个次序，见[卷积证明](../Lean/Patterns/LengthOrder.lean)。

置
$$
L=\frac{x}{1-x},\quad U=x+\cdots+x^p,\quad A=LU,\quad D=L^2x^p,\quad K=\tfrac12+L.
$$
下文用 $[x^t]D$ 书写双格砖系数，$D_n$ 专指上表的二项式上标。给定非负整数 $c$，置
$$
Y_0=L^c,\qquad Y_1=(A+\epsilon L)L^c,\qquad
Y_{j+2}=A Y_{j+1}+zD Y_j.
$$
由[游程计数](../Lean/Patterns/WeightedBridge.lean)和[系数转换](../Lean/Patterns/DimerBridge.lean)，取表中 $c$ 时 $b_{n,k}=[x^{t_n}]Y_{k+\rho}$。下文固定 $j$，写 $h=c+j$，$Y=Y_j$，$P=LY$。正支撑上令 $T_Y(i)=hP_i/Y_i$。

证明将用到两条次序
$$
\mathcal E Y \preceq K Y\quad (h\ge1),\qquad LY_j\preceq Y_{j+1}. \tag{1}
$$
第一条称为斜率条件，证明在第 3 节。第二条的证明在第 4 节。先说明二者的用处。

写 $Y=L^h W$，其中 $W$ 的系数非负。乘积求导给出
$$
(W' x L^h)_v=(v-h)Y_v-hP_v\ge0.
$$
因此 $0\le T_Y(v)\le v-h$。再由 $W\preceq \mathcal E W$，卷积 $L^h$ 后得到 $v-T_Y(v)$ 非减。见[可用长度](../Lean/Patterns/DimerReserve.lean)。

取 $u<v$ 且 $Y_u,Y_v>0$。斜率条件给出
$$
uY_uP_v-vY_vP_u\ \ge\ (v-u)Y_uY_v/2.
$$
将上式乘 $2v-h$，再减 $h(v-u)Y_uP_v$，得到
$$
v\big((2u-h)Y_uP_v-(2v-h)Y_vP_u\big)
\ge (v-u)Y_uY_v\,h/2>0.
$$
由 $P\preceq Y_{j+1}$，只要 $(Y_{j+1})_v>0$，就可将括号中的 $P$ 同时换成 $Y_{j+1}$ 并保留严格正性。这一步用交叉相乘，也允许 $P_u=0$。见[降阶乘比较](../Lean/Patterns/DimerFalling.lean)。

在字面计数中 $h=k+d+1$，于是 $2t_n-h=D_n-k$。取 $u=t_m,v=t_n$ 得
$$
(D_n-k)b_{n,k}b_{m,k+1}<(D_m-k)b_{m,k}b_{n,k+1}.
$$
当 $b_{m,k+1}>0$ 时，所需的二项式交叉比恰为
$$
\frac{\binom{D_m}{k}\binom{D_n}{k+1}}
{\binom{D_n}{k}\binom{D_m}{k+1}}=\frac{D_n-k}{D_m-k}>1.
$$
将它取 $\alpha\le1$ 次方只会减小或保持原值。由此得到相邻列结论。高分列在较短长度处为零时直接判断。沿列相乘或用[无除法的归纳](../Lean/Patterns/DimerWords.lean)得到一般结论。同一方法略去上面的 $h$ 修正，也给出 $b_{n,k}/t_n^k$ 的二阶子式和相同严格条件。

[固定列渐近式](../Lean/Patterns/WeightedFamily.lean)和 $D_n/n\to2$ 给出
$$
\frac{B_{n,k}(1)}{n^d}\to H_k,\qquad
\frac{B_{n,l}(\alpha)}{B_{n,k}(\alpha)}
=\frac{B_{n,l}(1)}{B_{n,k}(1)}
 \left(\frac{\binom{D_n}l}{\binom{D_n}k}\right)^{1-\alpha}.
$$
第二个因子的底数趋于无穷。故比值在 $\alpha<1$ 时趋于无穷，在 $\alpha=1$ 时趋于正的有限极限，在 $\alpha>1$ 时趋于零。最后一项与任意给定的正比值比较，得到定理的逆向。见[上确界](../Lean/Patterns/DimerLimits.lean)和[反向不等式](../Lean/Patterns/DimerSharp.lean)。

## 3. 用两个自由因子证明任意长度的斜率条件

本节同时证明 $Y_j$ 的长度列对数凹且无内部零，以及 (1) 的第一式。下面将非负、首项为零、无内部零且对数凹的序列称为核。Lean 中的定义直接要求所有平移二阶子式非负。斜率条件对两个满足它的核的乘积封闭，对两个求导项分别应用保持次序的卷积即可。$L,U,A,A+L$ 由[基本因子](../Lean/Patterns/DimerFactors.lean)和[边界计算](../Lean/Patterns/DimerEdge.lean)满足要求。因此可先令 $c=0$。当 $j=0$ 时另用 $L^c$ 处理。

### 路径分解与一次替换

令 $Q_0=Q_1=1,\ Q_{j+2}=Q_{j+1}+XQ_j$。有
$$
Q_j=\prod_{i=1}^{\lfloor j/2\rfloor}(1+a_i X),\quad 0\le a_i\le4.
$$
为免使用三角函数，形式证明直接排除非实根和区间 $[-1/4,\infty)$。对实数 $x\ge-1/4$ 归纳 $0<Q_j(x)\le2Q_{j+1}(x)$。对非实 $x$，令
$E(v,w)=\operatorname{Im}(x)\operatorname{Im}(v\bar w)$，则
$$
E(v+xw+xv,v+xw)=(\operatorname{Im}x)^2\lvert v\rvert^2+\lvert x\rvert^2 E(v,w).
$$
取 $v=Q_{j+1}(x),w=Q_j(x)$，结合初值即排除非实根。由常数项和次数得到[实因子分解](../Lean/Patterns/DimerPathSplit.lean)。

由递推求导或归纳得
$$
\begin{aligned}
(j+1)Q_{j-1}&=2jQ_j-(1+4X)Q'_j\\
&=2(j\bmod2)Q_j+\sum_i(4-a_i)\prod_{h\ne i}(1+a_hX).
\end{aligned}
$$
这里 $j\ge1$。令 $R_u=A^2+uD$，$u_i=za_i$。当 $\epsilon=0$ 时得到普通乘积 $\prod_i R_{u_i}$，奇数 $j$ 还要乘 $A$。当 $\epsilon=1$ 时，将上述乘积中一个因子 $R_{u_i}$ 替换成 $R_{u_i}+LA$，给它权重 $(4-a_i)/(j+1)$。在奇数情形还可将单独的 $A$ 换成 $A+L$，权重 $2/(j+1)$。权重之和为 1，混合结果恰为 $Y_j$。这可以把上式齐次化后逐项核对，Lean 的[标记恒等式](../Lean/Patterns/DimerPathMark.lean)与[转回生成函数](../Lean/Patterns/DimerBoundary.lean)全程没有除以零常数项的级数。

### 局部化

对四个非负线性函数 $a,b,c,d$，若某个非负组合上 $ab>cd$，该组合满足 $ra-d>0,\ b-rc>0$，其中 $r$ 可在 $d/a$ 的右侧取得足够近。把生成元投影到这两个线性函数组成的平面中。平面中非负锥的任意点可用至多两个生成元非负组合表示。因此只须检查每对替换的任意非负组合。Lean 使用[分离论证](../Lean/Patterns/DimerHull.lean)和[二元约化](../Lean/Patterns/DimerTwo.lean)，也允许分母为零。

$j=1$ 已由基本因子处理，$j=2$ 时直接检查 $A^2+zD+\epsilon LA$。当 $j\ge3$ 时，取出两个可能被替换的因子。一个单独的 $A$ 与一个二格因子共占三格，两个二格因子共占四格。若二者重合则补入一个未改动因子。所得[三、四格组合](../Lean/Patterns/DimerProducts.lean)只需满足以下性质
$$
B=L^2 Z,\quad Z\text{ 是核},\quad \mathcal E B\preceq K B.
$$
对余下每个普通因子 $R$，只需它是核且
$$
L^2\mathcal E R\preceq K L^2 R.
$$
确实，$\mathcal E(BR)=(\mathcal E B)R+Z(L^2\mathcal E R)$，两项分别先于 $KBR$。又 $ZR$ 是核，故可以反复使用同两个 $L$，与余下因子个数无关。这是[乘积引理](../Lean/Patterns/DimerPad.lean)。若剩下单独的 $A$，它也满足这里对 $R$ 的要求。

### 有限差分验证

为便于复核，令
$$
V_{h,\ell}(e,s,m,d)=L^\ell\big(U^h+eU^{h-1}+s x^pU^{h-2}
   +m x^p U^{h-3}+d x^{2p}\big)
$$
并略去系数为零的项。$h=2$ 时两端点为 $(e,0,0,0),(e,q,0,0)$。$h=3,4$ 的端点由下列各行给出。

| $h$ | $e$ | 其余三个坐标 $(s,m,d)$ |
|---:|---:|---|
| 3 | 0 | $(0,0,0),(4,0,0)$ |
| 3 | 1 | $(0,0,0),(4,0,0),(4,4,0)$ |
| 4 | 0 | $(0,0,0),(4,0,0),(8,0,16)$ |
| 4 | 1 | $(0,0,0),(4,0,0),(4,4,0),(8,4,16)$ |

每个活动参数在 $[0,4]$，按每个参数分别线性插值得到此表。每对端点都检查二次不等式的对称双线性形式，包括对角线。核条件检查 $X_{t+1}^2-X_tX_{t+2}$，斜率条件检查
$$
(t-a)X_t(KX)_{t+1}-(t+1-a)X_{t+1}(KX)_t .
$$
所有 $V$ 都含至少一个 $L$，故系数非减，相邻条件足够。实际[检查列表](../Lean/Patterns/GridTwo.lean)如下。

- $h=2,\ell=2$ 时核条件对 $(e,q)=(0,4),(1,1)$ 检查，普通斜率 $a=0$ 对 $(0,1),(1,1)$ 检查。
- $h=2,\ell=4$ 时对 $(0,4)$ 检查 $a=1$。这是上面 $L^2\mathcal E R$ 的条件，因为 $(\mathcal E-1)(L^2R)=L^2\mathcal E R+2KL^2R$。
- $h=3,4$ 时，核条件取 $\ell=h-2$，斜率取 $\ell=h,a=0$，均覆盖两种 $e$。见[三格](../Lean/Patterns/GridThree.lean)、[普通四格](../Lean/Patterns/GridFourBare.lean)与[边界四格](../Lean/Patterns/GridFourEdge.lean)。

为验证无限多个 $p,t$，将 $L^\ell U^m x^{ip}$ 的第 $t$ 项写成
$$
\sum_{\nu=0}^m (-1)^\nu \binom m\nu
\binom{t-1-(i+\nu)p}{\ell+m-1}.
$$
当 $q<h$ 时，用 $p=3+x+y,\ t=qp+1+x$，再补 $p=3+x,\ t=(q+1)p-1,(q+1)p$ 两条边。最后用 $p=3+y,\ t=hp+1+x$，其中 $x,y\ge0$ 是整数。这个划分使涉及 $t,t+1,t+2$ 的每个截断二项式在各片上恒为零或有非负仿射上标。核和斜率行列式的各变量次数分别至多 $2(\ell+h-1)$ 和 $2(\ell+h)$。在原点求各阶混合前向差分，它们就是二项式基底的系数。全部 49,713 个系数非负，故各片上处处成立。

[划分](../Lean/Patterns/GridCharts.lean)、[次数](../Lean/Patterns/GridMinors.lean)、[差分推回原函数](../Lean/Patterns/GridSigns.lean)和所有有限化简均在 Lean 内核中证明。这给出[任意格数的结论](../Lean/Patterns/DimerRegular.lean)。若把边界系数扩成 $0<\epsilon<1$，单格 $A+\epsilon L$ 在长度 1 和 2 处即违反斜率条件。这个限制与 $z$ 可以连续取值相容。

## 4. 反射与长度平移

由斜率条件消去正的指标之差可得 $Y\preceq LY$，也直接适用于 $Y=1$。于是 $LY$ 是核。令 $Z_i=(L^2Y)_{i+1}$，负下标补零。有
$$
Z_i=(L^2Y)_i+(LY)_i,\qquad Z_{i-1}+Z_{i+1}=2Z_i+Y_i.
$$
由 $Y\preceq LY$ 和卷积保持次序得 $Y\preceq Z$，所以 $Z_{i-1}+Z_{i+1}\preceq Z_i$，这里把两边看成关于 $i$ 的序列。

**反射引理。** 若 $Z_0=0$ 且 $Z$ 非减，则上面的距离 1 条件等价于所有 $a\ge0$ 的 $Z_{i-a}+Z_{i+a}\preceq Z_i$。事实上，固定 $a$ 时
$$
J_i=Z_{i+a} Z_{i+1}-Z_{i+a+1} Z_i
$$
非减，这是在 $i+1,i+a+1$ 处应用距离 1 条件得到的。相邻位置所需的不等式就是 $J_i\ge J_{i-a}$，若 $a>i$ 用 $J_i\ge J_0\ge0$。由非减性可将相邻位置的比较接起来。见[反射引理](../Lean/Patterns/DimerMirror.lean)及[应用](../Lean/Patterns/DimerPotential.lean)。

把 $A^2Y$ 的两个受限长度 $u,v\in\{1,\ldots,p\}$ 与 $p+1-u,p+1-v$ 配对。相应两项为 $Z$ 关于位移 $p+2$ 的对称平移和，而中心就是 $xDY$ 的系数。另由 $L^2Y$ 是核，$ALY$ 中的每项也先于 $xDY$。因此
$$
A^2Y\preceq xDY,\qquad ALY\preceq xDY.
$$
现在联立归纳
$$
AY_{j+1}\preceq xDY_j,\qquad AY_j\preceq xY_{j+1}. \tag{2}
$$
第一式初值由刚证的两式给出。递推展开 $AY_{j+1}$，对 $A^2Y_j$ 用反射，对 $zD AY_{j-1}$ 用较小下标的第二式。第二式的初值由 $A\preceq x(A+\epsilon L)$ 直接得到。对一般下标，将第一式与核 $AY_j$ 自身的平移比较合成即可。最后，$AY_j=U(LY_j)$，故把第二式双方提前一位，左端是 $LY_j$ 的延迟 $0,\ldots,p-1$ 之和。核 $LY_j$ 先于这个和，从而 $LY_j\preceq Y_{j+1}$。见[平移](../Lean/Patterns/DimerShift.lean)和[消去一个受限长度](../Lean/Patterns/DimerHorizontal.lean)。

## 5. 任意位置的插入余量

这部分用于[加权铺砖不等式](weighted-kernel.md)第 4.2 节中的斜线比较。它适用于全部 $j\ge1,c\ge0$。

先建立逐系数不等式
$$
A^2\ge(6p-14)D,\qquad
6A\mathcal E Y\le h(6\mathcal E A+A)Y. \tag{3}
$$
第一式在 $t\le p+1$ 时直接成立，在 $p+2,p+3$ 时用 $[x^t]A^2=\binom{t-1}3$。以后 $D$ 的相邻系数差为 1，而 $A^2$ 的相邻系数差非减，因为 $(1-x)^2 A^2=x^2 U^2$。在 $p+3$ 处向前的差为 $\binom{p+2}2-2$，至少为 $6p-14$。见[逐系数比较](../Lean/Patterns/DimerBudget.lean)。

第二式对 $L,A,A+\epsilon L$ 分别成立，也可按 $h$ 相加做乘积。递推从 $X=Y_{j-1}$ 和 $Y=Y_j$ 得 $AY+zDX$。用 $\mathcal E A\ge 2A+LA$ 和 $\mathcal E D=(p+2)D+2LD$ 得
$$
A\mathcal E D\le2D\mathcal E A+(p-2)AD.
$$
于是 $DX$ 在 (3) 的第二式中至多超出 $(6p-14)ADX$，而 $AY$ 留出 $A^2Y$。因 $Y\ge AX$，第一式保证 $A^2Y\ge z(6p-14)ADX$。这就完成了[标记递推](../Lean/Patterns/DimerInduction.lean)。

在长度 $t$ 处，分别以 $a,b,c_0,d_0,u,v$ 表示 $Y,AY,LY,LAY,(\mathcal E A)Y,A\mathcal E Y$ 的系数，假设 $a,b>0$。有
$$
u\ge2b+d_0,\qquad 6v\le h(6u+b),\qquad
(u+v)a(b/2+d_0)\le v(a/2+c_0)b.
$$
最后一式来自斜率条件在 $t-i,t$ 两处的比较，乘 $A_i$ 后求和并用 $u+v=tb$。前两式给出 $v(d_0+b/3)<hu(d_0+b/2)$，与第三式合并得 $T_Y(t)-T_{AY}(t)>1/3$。见[单格插入](../Lean/Patterns/DimerSlope.lean)。

双格部分由 (2) 满足 $T_{DX}(t)\le T_{AY}(t+1)$，右端至多 $T_{AY}(t)+1$。在 $AY+zDX$ 中双格部分所占的比例至多 $z/(6p-14+z)$，因为 $AY\ge A^2X$。两部分的自由格数相同，故对 $T$ 作同样加权，得到
$$
T_{Y_j}(t)-T_{Y_{j+1}}(t)>\delta(p,z).
$$
若双格部分为零，单格插入已足够。Lean 中[混合比较](../Lean/Patterns/DimerMixture.lean)直接用交叉乘积。字面计数中 $k\ge1$ 时，$(LY_j)_{t_n}$ 恰为此前所有正长度的计数之和，故得到第 1 节的余量公式。这里没有前十列的例外。

## 6. 为什么只说二阶

取 $10$ 配任意上升额外模式，仍令 $p=a+b-2\ge3$。取 $\alpha=1$，行号 $p,p+1,p+2$，列号 $0,1,2$。前两行只会命中基础模式，三个原计数为 $\binom n1,\binom n3,\binom n5$。最后一行只有额外模式自身这个词会产生额外命中，故三个计数的改变量为 $-1,z,0$。代入 $D_n=2n-1$ 得
$$
\det B=-\frac{p(p-2)(p+1)}{720(2p-1)(2p+1)(2p+3)}
\left((p+1)(p+2)(2p^2-11p-9)+(24p^2-42p-90)z\right).
$$
它严格为负当且仅当 $p\ge7$，或 $p=6$ 且 $z>28/87$。例如 $p=6,z=1$ 给出 $-413/10725$。因而临界指数下整族的二阶结论不能统一加强至三阶。这里只分类了指定的三阶子式。见[公式](../Lean/Patterns/DimerOnset.lean)与[判据](../Lean/Patterns/DimerThird.lean)。

## 7. 复核

在本目录执行下列命令。

```sh
python3 verify_dimer.py
cd ../Lean
lake build
lake env lean DimerTest.lean
lake env lean Audit.lean
```

[独立程序](verify_dimer.py)用容斥重建有限差分，并用后缀自动机复核 156 组模式、长度 $1\le n\le32$、权重 $0,1/3,1/2,1$，其中 $n\le10$ 还与逐串枚举比较。自动机检查 891,072 个严格二阶子式，另检查长度对数凹、临界上界、插入余量和三阶子式公式。无限参数的结论由 Lean 证明。
