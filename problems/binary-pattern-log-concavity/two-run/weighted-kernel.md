# 加权铺砖的逐列严格不等式

本文证明[多模式定理](pattern-families.md)所用的统一不等式。参数 $z$ 是额外命中的权重，$\epsilon$ 控制边界，$s$ 控制可自由分配的长度。特别地，$z=1,\epsilon=1,s=r-1$ 给出原来的 $10$ 与 $0^a1^b$ 模型。

[统一 Lean 证明](uniform.md)从字面串计数出发，覆盖四个方向和单位区间的全部权重、串长与截断。它在短串范围使用插入余量和一元多项式下界。本页保留独立的 Bernstein 证书路线。

对四个字面模型，[精确端点证明](envelope-endpoint.md)将逐列严格界扩大到 $0\le z\le4.413436023838113\ldots$，上端点取文中指定的四次方程正根。扩展证明使用[新的插入估计](endpoint-insertion.md)和整数证书。

对 $z=0$ 的全部 $p$ 和串长，[有序拆分证明](avoidance.md)直接给出 (1) 并多得因子 $(N-s)/(N+1-s)$。该有限界允许任意非负边界权重，已有 Lean 形式化。

对 $p=1$ 的四种字面计数，[首边带权的路径证明](weighted-three.md)给出无需有限证书的证明和 Lean 形式化。

对 $p=2$ 的四种字面计数，[复根与延迟序关系的证明](weighted-four.md)已在 Lean 中覆盖任意串长和截断。

对 $p\ge2$，另有[长串的统一锐界](long-walk.md)。它允许 $\epsilon$ 取 $[0,1]$ 中任意实数，在 $N\ge2ps(s+1)$ 时以有限加权和证明 (1)，已有 Lean 形式化。

## 1. 定理与记号

取整数 $p\ge1$，实数 $0\le z\le1$，$\epsilon\in\{0,1\}$。置

$$
U=x+\cdots+x^p,\quad V=x^p,\quad H_{-1}=0,\quad H_0=1,\quad
H_{r+1}=U H_r+zV H_{r-1},\qquad W_r=H_r+\epsilon H_{r-1}.
$$

令 $C_r=W_r(1)$。对非负整数 $N$ 和列号 $u$ 定义

$$
M(r,u)=\sum_i[x^i]W_r(x)\binom{N-i}u.
$$

二项式上标小于下标时取零。下文省略 $M$ 对 $N,p,z,\epsilon$ 的依赖。沿固定的斜线 $u=j+c-1$，记 $B_j=M(j,j+c-1)$。

**定理。** 若 $r\ge1$，$c\in\{0,1,2\}$，$s=r+c-1\ge1$，$B_r>0$，则

$$
\boxed{\displaystyle
\frac{B_{r-1}B_{r+1}}{B_r^2}<
\frac{s}{s+1}\frac{C_{r-1}C_{r+1}}{C_r^2}.} \tag{1}
$$

等价地，$(j+c-1)!B_j/C_j$ 在这些位置严格对数凹。对应的放大差满足

$$
(s+1)\left(1-\frac{B_{r-1}B_{r+1}}{B_r^2}\right)>
1+\frac{s\,d_r}{C_r^2},
\qquad d_r=(-z)^{r-1}\big[\epsilon(p+\epsilon)-z\big]. \tag{2}
$$

式 (2) 的右边是固定 $p,z,\epsilon,r,c$，令 $N\to\infty$ 时的精确极限。幂次为零时取值 1。

**极限与支撑。** 因 $C_0=1,\ C_1=p+\epsilon,\ C_{j+1}=pC_j+zC_{j-1}$，故

$$
C_r^2-C_{r-1}C_{r+1}=d_r .
$$

这是二阶递推行列式逐次乘以 $-z$ 的直接结果。固定一列，$M(j,u)\sim C_jN^u/u!$，故只需证明有限不等式 (1)。记 $m_r$ 为 $W_r$ 的最低次数，$m_0=0$。对 $r\ge1$ 有

$$
m_r=\begin{cases}
\lceil(r-\epsilon)/2\rceil,&p=1,\ z>0,\\
r-\epsilon,&p\ge2\ \text{或}\ z=0.
\end{cases}
$$

这由每个单格代价至少 1、双格代价 $p$ 立即得到。$B_r>0$ 等价于 $N\ge s+m_r$。邻列为零时 (1) 显然成立。

## 2. 前十个下标的有限证书

对 $1\le r\le10$，以下证书同时处理全部 $p,N,z,c,\epsilon$。由铺砖中选 $j$ 个双格的公式，

$$
H_v=\sum_{j=0}^{\lfloor v/2\rfloor}\binom{v-j}j z^j U^{v-2j}V^j.
$$

将 $U=x(1-x^p)/(1-x)$ 代入，记 $R(v,u)$ 为 $M$ 中只取 $H_v$ 的贡献，则

$$
[z^j]R(v,u)=\binom{v-j}j
\sum_{\ell=0}^{\min(v-2j,\lfloor N/p\rfloor-j)}
(-1)^\ell \binom{v-2j}\ell
\binom{N-(j+\ell)p}{u+v-2j}. \tag{3}
$$

这也可从 $[x^{N-u}]H_v/(1-x)^{u+1}$ 直接得到。求和上限为负时取零。令 $R(-1,u)=0$，则 $M(v,u)=R(v,u)+\epsilon R(v-1,u)$。

要证明严格为正的多项式为

$$
P=s C_{r-1} C_{r+1} B_r^2-(s+1)C_r^2 B_{r-1}B_{r+1}.
$$

令 $X,Y$ 为非负整数。有如下不重叠的区域。

- 对 $q=\lfloor N/p\rfloor=0,\ldots,r$，取 $p=1+X+Y,\ N=qp+X$。
- 对 $\lfloor N/p\rfloor\ge r+1$，取 $p=1+Y,\ N=(r+1)p+X$。

每个区域内 (3) 的求和范围固定，所有上标非负。$P$ 对 $X,Y$ 的总次数至多 $d=4r+2s$，对 $z$ 的次数至多 $l=2r-1$。后者来自 $2\lfloor r/2\rfloor+\lfloor(r-1)/2\rfloor+\lfloor(r+1)/2\rfloor=2r-1$。在基底

$$
\binom Xi\binom Yj z^a(1-z)^{l-a}\qquad(i+j\le d,\ 0\le a\le l)
$$

上展开。$X,Y$ 两方向取前向差分。若所得的某项为 $\sum_v b_v z^v$，则对应的 $a$ 项系数为 $\sum_{v=0}^a b_v\binom{l-v}{a-v}$，由乘入 $(z+1-z)^{l-v}$ 得到。

[verify_kernel.py](verify_kernel.py) 验证所有系数非负。程序在 $X+Y\le d$ 的三角网格上取值，包含所有 $i+j\le d$ 所需的差分数据。在每个格点，程序还分别检验 $z=0,1$ 时只要 $B_r>0$ 就有 $P>0$。若 $0<z<1$，支撑与 $z=1$ 相同，而 $a=l$ 项已经严格为正，故整个多项式严格为正。在网格外，先将 $X$ 截到 $d$，再将 $Y$ 截到使和不超过 $d$。当 $q\ge1$ 或在最后区域，截后 $N\ge d$。当 $q=0$ 时，$N=X$，若截小了 $N$ 则新 $N=d$，否则 $N$ 不变且可用的铺砖均不含双格。故支撑条件保留。非负系数确保多项式随 $X,Y$ 分别非减，严格性得以传回。

共 444 个区域，7,202,268 个系数，其中 6,371,056 个为正，831,212 个为零。此后设 $r\ge11$，且左右邻列均正。

## 3. 两个方向的比较与加权行列式

记 $f_i=\binom{N-i}s,\ \mathcal A(P)=\sum_i [x^i]P\,f_i$。记 $P\preceq Q$ 表示 $P_i Q_j\ge P_j Q_i$ 对 $i<j$ 成立，其中下标表示系数。与区间支撑的对数凹列卷积保持该次序，证明见[一般矩阵引理第 1 节](一般模式的矩阵引理.md)。

先有

$$
\frac{W_j}{(1-x)^{s+1}}\preceq
\frac{W_{j+1}}{(1-x)^{s+1}}\qquad(0\le j\le s+1). \tag{4}
$$

对于 $p\ge2$，将[一般矩阵引理第 2 节](一般模式的矩阵引理.md)中的 $V$ 换成 $zV$。分解中的各二次因子变为 $R_i=U^2+c_i V$，其中 $c_i=4z\cos^2(i\pi/(j+1))\in[0,4]$。该文引理 1 对整个参数区间成立，部分分式权重不变，$U\preceq V$ 和 $R_i\preceq VU$ 仍然成立。于是同一分母指数 $s+1\ge j$ 下，$H_j$ 先于 $H_{j+1}$。再比较 $H_{j-1},H_j,H_{j+1}$ 并按 $W_j$ 展开即可。$p=1$ 时 $U=V=x$，$R_i=x^2+c_i x$ 已经对数凹，且 $R_i\preceq x^2$，其余完全相同。$z=0$ 也可直接用 $H_j=U^j$。

(4) 给出 $M(j,s)M(j+1,s+1)\le M(j+1,s)M(j,s+1)$。它也说明，当 $b>a\ge0$ 时

$$
\mathcal A(x^b W_j)\mathcal A(x^a W_{j+1})
\ge\mathcal A(x^a W_j)\mathcal A(x^b W_{j+1}).
$$

令 $\mathcal D_j(f)=\mathcal A(W_j)^2-\mathcal A(W_{j-1})\mathcal A(W_{j+1})$。对 $j\ge3$，按递推展开有

$$
\begin{aligned}
\mathcal D_j(f)-z^2\mathcal D_{j-2}(f_{\cdot+p})
={}&\mathcal A(W_j)\mathcal A(UW_{j-1})-\mathcal A(W_{j-1})\mathcal A(UW_j)\\
&+z\big(\mathcal A(VW_{j-2})\mathcal A(UW_{j-1})
-\mathcal A(UW_{j-2})\mathcal A(VW_{j-1})\big)\ge0 .
\end{aligned}
$$

第一行用 $a=0$，第二行用 $b=p$。初始两式为

$$
\begin{aligned}
\mathcal D_1(f)&\ge f_0(\epsilon\mathcal A(W_1)-z f_p),\\
\mathcal D_2(f)&\ge z f_p(z f_p-\epsilon\mathcal A(W_1)).
\end{aligned}
$$

第一式利用 $f_0 f_{a+b}\le f_a f_b$。第二式将 $\mathcal A(W_2)^2$ 的一个因子展开，用 (4) 抵消含 $UW_2$ 的项，剩余 $z(f_p\mathcal A(W_2)-\mathcal A(W_1)\mathcal A(VW_1))$。再用 $f_p\mathcal A(UW_1)\ge\mathcal A(U)\mathcal A(VW_1)$ 与 $f_0\mathcal A(VW_1)\le f_p\mathcal A(W_1)$ 即得。

记 $J_a=\epsilon(\epsilon f_a+\sum_{i=1}^p f_{a+i})$。故有

$$
\boxed{\begin{aligned}
\mathcal D_{2h+1}(f)&\ge z^{2h} f_{ph}(J_{ph}-z f_{ph+p}),\\
\mathcal D_{2h+2}(f)&\ge z^{2h+1} f_{ph+p}(z f_{ph+p}-J_{ph}).
\end{aligned}} \tag{5}
$$

这两个式子同时保留了边界项和双格权重。在 $f_i=1$ 的形式代换下，右端正好为 $d_r$。

## 4. 斜线比值中的额外因子

记

$$
\mathcal H=\frac{M(r-1,s)M(r+1,s)}{B_r^2}
=1-\frac{\mathcal D_r(f)}{B_r^2},\qquad
\mathcal R=\frac{s+1}{s}\frac{B_{r-1}B_{r+1}}{B_r^2}.
$$

本节证明

$$
\mathcal R\le
\begin{cases}
\mathcal H\,e/(e+1),\quad e=N-m_r-s,&p=1,\\
\mathcal H(1-1/(2N)),&p=2,\\
\mathcal H(1-1/(8N)),&p\ge3.
\end{cases} \tag{6}
$$

### 4.1 $p=1,2$ 的行多项式

(4) 在斜线的两侧分别使用一次，给出

$$
\mathcal R\le \mathcal H\frac{s+1}s
\frac{M(r,s-1)M(r,s+1)}{M(r,s)^2}.
$$

在左侧使用时，分母指数是 $s\ge r-1$，满足 (4) 的条件。正邻列保证 $N\ge\deg W_r$，因为 $p=1$ 时 $\deg W_r=r$，$p=2$ 时 $\deg W_r=2r$，且 $N\ge s+1+m_{r+1}$。令 $J(x)=x^{-m_r}W_r(x)$，则行多项式为

$$
\sum_u M(r,u)y^u=(1+y)^{N-m_r}J((1+y)^{-1}).
$$

当 $p=1$ 时，$W_r=x^r\sum_D x^{-|D|}\prod_{i\in D}w_i$，其中 $D$ 遍历 $r+1$ 个顶点的路径匹配，边权依次为 $\epsilon,z,\ldots,z$。这是按第一条边是否使用分类得到的。取对称三对角矩阵，主对角为零，邻对角为 $\sqrt{w_i}$。其特征多项式为 $t^{r+1}\sum_D(-1/t^2)^{|D|}\prod_{i\in D} w_i$。实对称矩阵的特征值均实，故 $J$ 的根为负实数。行多项式也有此性质，Newton 不等式即得第一行。

当 $p=2$ 时，写 $P_0=1,P_1=1+x,\ P_j=(1+x)P_{j-1}+zP_{j-2}$。若 $\epsilon=0$，则 $J=P_r$。若 $\epsilon=1$，则 $J=xP_r+P_{r-1}$。两者均为 $\det((1+x)I-T)$。前者的 $T$ 为 $r$ 阶实反对称三对角矩阵，上对角为 $\sqrt z$。后者在左上方添加一个首顶点，主对角首项为 1，其余为零，新增上下邻接项分别为 $1,-1$。对特征向量取内积，得每个特征值实部非负，且它们的实部总和至多 1。非实特征值成共轭对，故实部至多 $1/2$。

因此 $J$ 的每个非实根 $-a+ib$ 满足 $a\ge1/2$，对应的行多项式根 $-u+iv=1/(-a+ib)-1$ 满足

$$
|v|/u\le 1/(2\sqrt{a^2+a})\le1/\sqrt3.
$$

故共轭二次因子的系数补一个零后满足 3 阶超对数凹性。由 [Liggett 卷积定理，见 Gurvits 定理 1.1](https://arxiv.org/pdf/0804.1181#page=1)，行多项式系数具有 $N-m_r+l$ 阶超对数凹性，其中 $l\le(r+1)/2$ 是非实根对数。具体计算同[四位模式证明第 3 节](四位模式的最优常数.md)。相应因子至多 $1-1/(N-m_r+l-s+1)\le1-1/(2N)$。

### 4.2 $p\ge3$ 的插入比较

[两个自由因子的证明](dimer.md)和[对应的 Lean 定理](../Lean/Patterns/DimerRegular.lean)把本节的比较加强为 $T_{r-1}-T_r>1/3-z/(6p-14+z)$，对全部 $r\ge2,c\ge0$ 成立。下面保留原来的大下标证明，便于复现原整数证书。

令 $L=x/(1-x)$，$A=LU$，$D_*=L^2V$，$Z_j=L^j W_j$。则

$$
Z_0=1,\quad Z_1=A+\epsilon L,\quad
Z_{j+1}=A Z_j+zD_* Z_{j-1}\quad(j\ge1),\qquad
B_j=[x^{N+1}]L^cZ_j .
$$

$Z_j$ 占 $j$ 格，每个 $L$ 再占一格。对占 $a$ 格的级数 $Y$ 记

$$
T_Y(n)=a\,[x^n]\left(LY\right)/[x^n]Y,\qquad F_Y(n)=n-T_Y(n).
$$

以下 $n=N+1$。写 $T_j=T_{L^cZ_j}(n)$，则 $T_j=(j+c)M(j,j+c)/B_j$。由 (4) 在 $(r,s)$ 处的比较有

$$
\mathcal R\le\mathcal H\, T_r/T_{r-1}.
$$

这里 $0<T_{r-1}\le N$，因为 $T_{r-1}$ 是 $N-i-s+1$ 按 $[x^i]W_{r-1}\binom{N-i}{s-1}$ 归一化后的均值。因此证明 $T_{r-1}-T_r\ge2/15$ 即可。

**加入单格。** 置 $j=r-1\ge10$，$Y=L^cZ_j$。我们用[插入一格砖的统一估计](插入一格砖的统一估计.md)第 1 至 5 节证明

$$
F_{AY}(n)-F_Y(n)\ge 1/3. \tag{7}
$$

为说明带权及边界变化不影响该证明，下面逐项核对它的前提。

1. 将该文的 $M,D$ 分别读作 $A,D_*$。无边界部分 $L^jH_j$ 的二格因子为 $A^2+bD_*$，其中 $b=4z\cos^2(i\pi/(j+1))\in[0,4]$。$\epsilon=1$ 时由不变的部分分式权重作单次替换的凸组合。固定旧的 $F$ 均值，将混合约化到至多两个替换位置，得到该文式 (2) 中的边界组。$\epsilon=0$ 时完全没有替换，只需普通因子。
2. 选择至多两个边界位置后仍有至少 $\lfloor j/2\rfloor-2\ge3$ 个普通二格因子。按该文第 4 节对它们的无序对赋权，每个因子的总权重为 1。若有单独的 $A$，它由交换对称性处理。各因子的最短长度之和以及添加 $A$ 后的最短长度均不超过 $n$，因为 $n\ge2r+c-\epsilon$。这是该证明中有关格数和支撑的要求。
3. [局部斜率证书](局部斜率证书.md)及[插入比较证书](verify_insertion.py)分别覆盖边界组与普通二格因子对，允许整个实区间 $b\in[0,4]$。它们给出每组 $Y_i$ 添加前后的期望之差
   $\mathbb E F_{Y_i}-\mathbb E'F_{Y_i}\le\beta_*(\mathbb E t_i-\mathbb E't_i)$，其中 $t_i$ 为组长，$\beta_*=(\mathbb E'F_A(t)-1/3)/\mathbb E't\ge0$，$t$ 为新砖长度。该文第 2 至 3 节只要求组外乘积对数凹，故额外的 $L^c$ 可以留在组外。
4. 每个额外 $L$ 自身的 $F_L(t)=1$。添加 $A$ 后，其条件长度分布向小值移动，因为其余乘积对数凹，所以它也满足上面的组比较，左边为 0。对所有组加权求和，总长度由 $n$ 变为 $n-\mathbb E't$。这就给出 $\mathbb E'F_A(t)-\beta_*\mathbb E't=1/3$ 的净增量。混合情形再按添加后的系数重新加权，得到 (7)。

**加入双格。** 先注意各 $Z_j$ 的系数均对数凹。$\epsilon=0$ 时这来自上面的二格因子分解及[一般矩阵引理 1](一般模式的矩阵引理.md)。$\epsilon=1$ 时使用[铺砖计数的对数凹性](铺砖计数的对数凹性.md)的局部比较，其参数已经覆盖 $0\le b\le4$。该文的初值 $j=2$ 中 $q_p=p+1$ 在这里变成 $p+z$，介于 $p$ 与 $p+1$ 之间。下标 $p-1$ 处的不等式只会加强，从 $p$ 起系数仍非增。

按[原均值差证明第 3 节](任意长度的最优常数.md)的移位比较，有

$$
x^{-1} A Z_i\preceq D_*Z_{i-1},\qquad
x^{-1} A Z_i\preceq Z_{i+1}\quad(i\ge1).
$$

具体地，$x^{-1}A^2\preceq D_*$，且 $L\preceq A$，故第一式在 $i=1$ 成立。归纳时用
$x^{-1}AZ_i=(x^{-1}A^2)Z_{i-1}+z D_*(x^{-1}A Z_{i-2})$。对第二项使用较小下标的第二式，所需初值 $x^{-1}A\preceq A+\epsilon L$ 在 $\epsilon=0$ 时由 $A$ 的对数凹性得到，在 $\epsilon=1$ 时由 $t\ge1$ 处的系数 $\min(t,p)$ 与 $\min(t,p+1)$ 直接得到。第一式与 $x^{-1}AZ_i\preceq A Z_i$ 相加即得第二式。卷积 $L^c$ 保持比较。

由此，在双格部分权重非零时，

$$
T_{D_*L^c Z_{j-1}}(n)
\le T_{AY}(n+1)\le T_{AY}(n)+1 .
$$

第一步是对移位比较求和，第二步用 $F_{AY}(n)$ 非减，详见[同一证明式 (8)](任意长度的最优常数.md)。又 $A^2\ge4D_*$ 逐系数成立，故 $AY\ge4D_* L^c Z_{j-1}$，双格项在 $L^cZ_r=AY+zD_* L^c Z_{j-1}$ 中的条件权重至多 $1/5$。两项格数相同，$F$ 按系数混合。由 (7) 得 $T_{r-1}-T_r\ge1/3-1/5=2/15$。这证明了 (6)。

## 5. 比较有限行与极限

令

$$
A_*=prs,\qquad E_r=\frac{z^{r-1}(\epsilon(p+\epsilon)+z)}{C_r^2}.
$$

若 $z=0$，则 $r\ge11$ 时 (5) 给出 $\mathcal H\le1$ 且 $d_r=0$，(6) 已足够。以下设 $z>0$。当 $p\ge2$ 时 $E_r\le(p+2)/p^{2r}$。当 $p=1$ 时 $E_r\le3/F_r^2$，其中 $F_i$ 是 Fibonacci 数。事实上，$H_j(1)\ge z^{j/2}F_{j+1}$，因为每种铺砖所用双格数至多 $j/2$。若 $\epsilon=0$ 用 $j=r$，若 $\epsilon=1$ 保留 $j=r-1$ 项即可。

**长串 $N\ge2A_*$。** 由从 $N$ 个位置选 $s$ 个的并集界，$1\ge f_i/f_0\ge1-is/N\ge1-A_*/N$ 对 $0\le i\le pr$ 成立。故 $1\ge B_r/(C_r f_0)\ge1-A_*/N$。在 (5) 中将各项除以 $B_r^2$。每一项中乘积 $f_i f_j/B_r^2$ 与 $1/C_r^2$ 的比介于 $1-2A_*/N$ 与 $1+6A_*/N$ 之间，后者由 $(1-u)^{-2}\le1+6u$，$0\le u\le1/2$ 得出。因此

$$
\mathcal H\le1-d_r/C_r^2+6A_*E_r/N.
$$

令 $a=1$ 若 $p=1$，其余取 $a=1/8$。由 (6)，$\mathcal R\le(1-a/N)\mathcal H$。当 $r\ge11$ 时

$$
(6A_*+a)E_r<a .
$$

对 $p=1$ 只需 $3(6r(r+1)+1)<F_r^2$，用 $F_{11}=89,F_{12}=144$ 和 $F_{r+2}\ge2F_r$。对 $p\ge2$ 则用 $(48pr(r+1)+1)(p+2)<p^{2r}$，从 $p=2,r=11$ 起右边相对增长更快。因 $|d_r|/C_r^2\le E_r$，两项相乘严格小于 $1-d_r/C_r^2$。

**较短的串 $N<2A_*$。** 当 $d_r>0$，(5) 的右边非负。这里用到 $\epsilon=1$ 时 $J_{ph}\ge z f_{ph+p}$。于是 $\mathcal H\le1$，上面的 $(6A_*+a)E_r<a$ 和 (6) 已足够。下设 $d_r<0$。仅有两种选择：

- $\epsilon=0,\ r=2h+1$，令 $j=r$。
- $\epsilon=1,\ r=2h+2$，令 $j=r-1$。

两种情形都有 $j=2h+1\ge11$。下面证明更强的 $\mathcal R<1$。

**$p\ge3$。** 由 (5)，$\mathcal H\le1+(p+1)f_{ph}^2/B_r^2$。若 $f_{ph}=0$ 直接成立。否则 $W_r$ 逐系数支配 $U^j$。$U^j$ 中次数不超过 $ph$ 的系数和 $L_*$ 满足 $L_*>6p(r+1)$。当 $p=3$ 时选 4 个 $x^2$，其余选 $x$，得到 $\binom j4>18(j+2)$ 个选择，且 $j+4\le3h$。当 $p\ge4$ 时，前两项取 $x$，其余指数任选 $1,\ldots,\lfloor p/2\rfloor$。总次数不超过 $ph$，选择数至少 $(2p/5)2^{j-3}>6p(j+2)$。两处严格比较均从 $j=11$ 开始成立。故 $B_r\ge L_* f_{ph}$ 且 $L_*^2>8N(p+1)$。与 (6) 相乘即得所需。

**$p=2$。** 此时 $m_r=j$。由 $f_{j-1}f_{j+1}\le f_j^2$ 和 (5)，$\mathcal H\le 1+3z^j f_j^2/B_r^2$。而 $H_j$ 的最低次系数至少为 $z^{j/2}F_{j+1}$，所以 $\mathcal H\le1+3/F_r^2$。由 $N<4r(r+1)$ 及 $F_r^2>24r(r+1)$，得 $3/F_r^2<1/(2N)$，可用 (6)。

**$p=1$。** 此时 $m_r=h+1$。令 $e=N-s-m_r$，$L_*=B_r/(z^{j/2} f_{m_r})$。由 (5) 和 $f_{m_r-1}/f_{m_r}=1+s/(e+1)$，

$$
\mathcal H\le 1+\frac{2+s/(e+1)}{L_*^2}.
$$

结合 (6)，只须 $L_*^2>2e+s$。取 $H_j$ 的前两项可得

$$
L_*\ge h+1+\binom{h+2}{3}\frac{e}{e+s}.
$$

因为 $h\ge5,\ s\le2h+3$，可分三段直接比较。

- $e\le s/2$ 时，$(h+1)^2>2s$。
- $s/2<e<2s$ 时，$L_*>h+1+\binom{h+2}3/3$，平方大于 $5s$。
- $e\ge2s$ 时，$L_*\ge h+1+2\binom{h+2}3/3$，平方大于 $(4r+1)s>2e+s$，最后一步用 $e<N<2rs$。

前两项的下界可用 $\binom{h+2}3\ge 7h$ 和 $h\ge5$ 逐项核对，第三段还用 $r\le2h+2$。至此 (1) 的全部情形得证。$\square$

## 6. 证明范围

此证明覆盖各个固定权重 $0\le z\le1$，不要求 $z$ 有理。前十个下标的证书在本目录独立运行 `python3 verify_kernel.py`。插入和铺砖处用到的原证书由 `python3 check_proof.py` 重建。关于 $\epsilon$，这里只取 0 和 1，关于 $c$ 只取 0、1、2。若贸然放宽到任意额外长度因子，结论会失效。例如 $p=1,z=1,\epsilon=0,c=10,r=1,N=12$ 时，相邻三值为 $220,11,1$，于是 $220/121=20/11$，而 (1) 右端正好也是 $20/11$。
