# 让链长与串长同时变化的区间估计

这里验证[积分引理](chains-arc.md)的全部假设。假设处在[全长分类](chains-uniform.md)的区域 (3)。以下数值小数均表示精确有理数，证明计算只依赖有向取整和整数比较。

## 1. 两个特征值和尺度

原变量 $y>0$ 下用 $Q(y)=1+y+\cdots+y^{q-1},\ B(y)=Q(y)+y^q$。令 $\lambda>\mu$ 为下式两根
$$
x^2-(1+B(y))x+Q(y)=0.
$$
由 $T_m=(\lambda^{m+1}-\mu^{m+1})/(\lambda-\mu)$ 知 $P_m,T_m$ 的主项振幅分别为
$$
A_P=\frac{\lambda-1}{\lambda-\mu},\qquad
A_T=\frac{\lambda}{\lambda-\mu}.
$$
次项交换两根即可。四个模型均用 $U_m=y^eS_m$。记 $\mathcal A$ 为其主项振幅。由[全长分类第 3 节](chains-uniform.md)可用以下两种等价写法，第一种对取模方便，第二种用于微分。
$$
\begin{aligned}
\mathcal A_{\rm I}
 &=A_P(1+(Q(y)-y^{q-1})/\lambda)+y^{q-1}A_T/\lambda\\
 &=2 A_P-(y^q-y^{q-1}/\lambda)/(\lambda-\mu),\\
\mathcal A_{\rm II}&=A_P+y A_T,\qquad
\mathcal A_{\rm III}=A_P,\qquad \mathcal A_{\rm IV}=y A_T .
\end{aligned} \tag{1}
$$

由[块级数的正实极点](chains.md)，$h=D_y\log\lambda$ 严格递增，$v=D_y h>0$。也可见[三模式的极点证明](triple-phase.md)中对块长和得分的方差公式，任意 $q$ 的块仍含有不同分长比。由根式两端的首项，$h$ 从 0 增至 $q$。因此 $s/m\in(0,q)$ 时有唯一倾斜点。以下按 $t=\min(y,1/y)$ 分正序和逆序两张表，$t$ 不再表示得分变量。

记 $B_0=B(t), Q_0=Q(t)$。逆序时把两根乘 $t^q$，正序不变。设置
$$
\begin{array}{c|ccc}
 &\rho & j_0 & D_0=B_0-\rho\\ \hline
y\le1&1&1&tQ_0\\
y\ge1&t^q&0&Q_0
\end{array}
\qquad
r=\frac{t^q}{D_0^2},\quad
d=\frac{D_0}{B_0},\quad c=1-d,\quad w=\sqrt{1+4r}.
$$
令 $\epsilon=2r/(1+w),\ \Lambda=1+d\epsilon$，则 $\epsilon(1+\epsilon)=r$，缩放后的两根为 $B_0\Lambda,\ \rho-D_0\epsilon$，差为 $D_0w$。这些公式也在相应复弧上使用，逆序将角度变号。

第二个尺度 $\zeta$ 用来控制大的 $q$。本页 $W=(q+1)\zeta$，
$$
B_*=\zeta B_0,\quad Q_*=\zeta Q_0,\quad g=(1-t)/\zeta.
$$
对 $R_0=B_0,Q_0$，按 $t^i/R_0$ 给其各次幂分配概率，分别记
$$
H_{R_0}=\zeta\mathbb E i,\qquad
V_{R_0}=\zeta^2\operatorname{Var}(i),\qquad
M_{R_0}=\zeta^4\mathbb E(i-\mathbb E i)^4 .
$$
下标简写为 $B,Q$。$\zeta$ 只乘在微分后的值上，在求导时固定。积分引理的尺度依然是 $\ell=\max(1,\sqrt v)$。本页写 $L_0=\zeta\ell$。

### 1.1 实轴导数

用 $\zeta D_t$ 作微分，记
$$
d_r=W-\zeta-2(H_Q+j_0\zeta),\qquad d_d=H_Q+j_0\zeta-H_B.
$$
它们就是 $r,d$ 的对数导数。设
$$
\begin{aligned}
\epsilon'&=r d_r/w,\qquad
\epsilon''=(r d_r^2-2rV_Q-2(\epsilon')^2)/w,\\
h_*&=d(d_d\epsilon+\epsilon')/\Lambda,\\
v_*&=d[(d_d^2+V_Q-V_B)\epsilon+2d_d\epsilon'+\epsilon'']/\Lambda-h_*^2.
\end{aligned}
$$
于是 $h_0=H_B+h_*$ 在正序为 $\zeta h$，在逆序为 $\zeta(q-h)$。两表都有 $\zeta^2v=V_B+v_*$。以此计算 $R=v/\ell^2,\ u=\ell/(1+h),\ \Gamma^{-1}=Ru^2/h$。因 $s\ge112$ 且 $qm-s\ge104$，有
$$
T=mR\ \ge\ \max\{m_0R,\ 112R/h,\ 104R/(q-h)\}. \tag{2}
$$
核验程序使用右边经区间下界取整后的整数 $T_0$。

为减少公共因子的重复估计，当 $t<1$ 时还能写
$$
h_0=tX(1+\eta_h),\quad
\zeta^2v=tX^2(1+\eta_v),\qquad X=1/g,\qquad
\eta_h=\frac{h_*-Wt^{q+1}/(1-t^{q+1})}{tX},\quad
\eta_v=\frac{v_*-W^2t^{q+1}/(1-t^{q+1})^2}{tX^2}.
$$
在正序，$\Gamma^{-1}=(1-t)(1+\eta_v)/[(1+\eta_h)(1+t\eta_h)^2]$。当 $\ell=1$ 时，两表都可用 $R\zeta/h_0=(1+\eta_v)/[(1-t)(1+\eta_h)]$。程序只在相应分母严格为正时使用这些等价写法。

## 2. 有限区间如何表示所有 $q$

置 $p=1/(q+1)$，$\omega=-(q+1)\log t$。程序 [chain_wide_moments.py](triple/chain_wide_moments.py) 分三段计算。

### 2.1 $0\le\omega\le4$

取 $\zeta=p$，因此 $W=1$。令 $S(x)=(1-e^{-x})/x$，$S(0)=1$，则
$$
B_*=\frac{S(\omega)}{S(p\omega)},\qquad
Q_*=\frac{(1-p)S((1-p)\omega)}{S(p\omega)},\qquad
g=\omega S(p\omega).
$$
定义 $C_i(x)=(-1)^i\partial_x^i\log S(x)$，即 $[0,1]$ 上密度正比于 $e^{-xu}$ 的分布的累积量。取 $a=1,1-p$ 分别对应 $B,Q$。第 $i$ 个缩放累积量为 $a^i C_i(a\omega)-p^i C_i(p\omega)$，直接对数求导即可。第一、二个给出 $H,V$，第四个加 $3V^2$ 给出 $M$。

为在零点附近可靠计算，令 $Y=2\cosh x-2$，
$$
A=Y/x^2,\qquad B'=(Y-x^2)/x^4.
$$
则
$$
\begin{aligned}
C_1&=\frac{\sum_{i\ge0}x^i/(i+2)!}{\sum_{i\ge0}x^i/(i+1)!},\qquad C_2=B'/A,\\
C_4&=\frac{6Y^2-x^4(2\cosh x+4)}{x^8 A^2}
=\frac{-1/120+\sum_{j\ge5}2a_j x^{2j-8}/(2j)!}{A^2},\\
a_j&=6(4^j-4)-(2j)(2j-1)(2j-2)(2j-3).
\end{aligned}
$$
这些式子在 $x=0$ 均取连续值。$C_1$ 的导数为 $-C_2$，其余级数按单调性取端点。$a_5>0$，从 $j=5$ 起四因子乘积的相邻比小于 4，故 $a_j>0$。前四个正项级数（$C_1$ 的分子分母及 $A,B'$）用到下标 32，末项连同尾部至多两倍末项。$C_4$ 分子的正项取到 $j=24$ 同样有效，因为 $j\ge24$ 有 $4^j\le a_j\le6\cdot4^j$，故后继比至多 $24\cdot16/(49\cdot50)<1/2$。

指数与 $S$ 使用 $z=x/256\le1/8$ 处 $(e^z-1)/z$ 的正项级数到 $z^{12}$，最后一项也乘区间 $[1,2]$。得到 $e^{-z},S(z)$ 后利用 $S(2z)=S(z)(1+e^{-z})/2$ 和八次平方。两者对非负实数都单调不增。

### 2.2 $4\le\omega\le32$

取 $\zeta=1-t$，于是 $g=1,\ W=\omega S(p\omega)$。对 $l=q+1$ 或 $q$，令 $b=t^l,\ U=l\zeta/(1-b),\ f(x)=x(1+4x+x^2)$。由有限几何级数的对数导数
$$
\zeta\sum_{i<l}t^i=1-b,\quad H=t-bU,\quad
V=t-bU^2,\quad M=f(t)-f(b)U^4+3V^2.
$$
这里 $l\zeta$ 分别为 $W,W-\zeta$。直接用 $t=e^{-p\omega},t^q=e^{-(1-p)\omega},t^{q+1}=e^{-\omega}$。前两段都能在 $p=0$ 求值。

### 2.3 $\omega\ge32$

仍取 $\zeta=1-t$，先假定 $t\ge1/25$。由 $q+1\ge10$ 以及 $x\mapsto x(1-e^{-32/x})$ 递增，$9\le W\le\omega$。对 $0\le i\le4$ 有
$$
0\le t^{q-2}W^i\le e^{-0.7\omega}\omega^i\le e^{-22.4}32^i. \tag{3}
$$
因此程序以 $[0,e^{-22.4}]$ 包住 $t^{q-2}$，以 (3) 包住每个带幂的乘积，$t^q,t^{q+1}$ 分别再乘 $t^2,t^3$。只有在带这些衰减因子的单项上才允许把 $W$ 用 32 代入上界。例如 $\epsilon''$ 中把 $rd_r^2$ 与 $2rV_Q$ 分开估计。相位中 $|d_r|$ 及下节所有含 $W$ 的频率的绝对值都不超过 $W$，由 $0\le H_B\le q\zeta/2,\ 0\le H_Q\le(q-1)\zeta/2$ 即得。对不含衰减因子的另一侧斜率，程序使用
$$
0\le\frac{\zeta}{W-\zeta-h_0}\le\frac{\zeta}{9-\zeta-h_0}.
$$
逆序的 $u=L_0/(W-h_0)$ 同理。这样不必给 $W$ 本身设上界。

## 3. 中心弧上验证积分引理的 (C)

本节对应 [chain_wide_derivatives.py](triple/chain_wide_derivatives.py)。在 $|z|=|\ell\theta|\le a$ 上以 $z$ 为实自变量，正序用 $t e^{i\theta}$，逆序用 $t e^{-i\theta}$。相位的共同正负号不影响以下绝对值界。

### 3.1 有限几何和的对数

令 $\mathcal B,\mathcal Q$ 为 $B_0,Q_0$ 除以实点值再消去线性相位的函数。例如
$$
\mathcal B(z)=\mathbb E\exp\left(\pm i(i_0-\mathbb E i_0)z/\ell\right),
$$
$i_0$ 为 $B_0$ 的随机指数。置 $V=V_B/L_0^2,\ M=M_B/L_0^4$，另令 $V'=V_Q/L_0^2,\ M'=M_Q/L_0^4$。有
$$
\Re\mathcal B\ge b_c=1-Va^2/2,\qquad
\Re\mathcal Q\ge q_c=1-V'a^2/2 .
$$
程序验证 $b_c>0,\ q_c\ge0.7,\ Va^2<1,\ r\le1/50$。

对 $\log\mathcal B$ 取下列上界
$$
|\Im\log\mathcal B|\le f_3 |z|^3,\qquad
-c_- z^4/2\le\Re\log\mathcal B+Vz^2/2\le c_+ z^4/2,
$$
其中 $U=(M+3V^2)/12$，可用
$$
f_3=\frac{\sqrt{VM}}{6b_c},\qquad
c_+=U-\frac12\max(0,V-Ua^2)^2,\qquad
c_-=\frac{V^2}{2(1-Va^2)}.
$$
虚部由 $|\sin x-x|\le|x|^3/6$ 和 Cauchy–Schwarz 得到。模平方是两个独立指数之差的特征函数，余弦的二次、四次多项式分别给出 $1-Vz^2$ 与 $1-Vz^2+Uz^4$ 的上下界。对其取一半对数，并用 $\log(1-x)\le-x-x^2/2$ 及 $\log(1-x)\ge-x-x^2/(2(1-x))$ 即得实部界。

当 $t<1$，还可取 $X=1/(gL_0),\ Y=W/((1-t^{q+1})L_0)$，令 $b=t^{q+1}$，逐项把上述三个界与下式取小
$$
f_3=\max\{t(1+t)X^3,\ b(1+b)Y^3\}/6,\qquad
c_+=f(t)X^4/12,\qquad c_-=f(b)Y^4/12 .
$$
这是将 $\log B(t)=\log(1-b)-\log(1-t)$ 分开作幂级数。对 $x\ge0$，$x-\sin x$ 与 $\cos x-1+x^2/2$ 非负，且分别至多 $x^3/6,x^4/24$。两个级数的误差符号相反，故虚部用较大者，实部按方向各用一个。

### 3.2 其余因子的导数

使用一列非负数 $v_i$ 控制中心弧上 $|f^{(i)}(z)|/i!$，最多算到 4。乘法用卷积。若 $|f|\ge c_0>0$，倒数从 $u_0=1/c_0$ 开始，递推 $u_i=\sum_{j=1}^i v_j u_{i-j}/c_0$。单项 $b e^{ifz}$ 用 $|b|\,|f|^i/i!$。$\mathcal B$ 的一列界是
$$
(1,Va,V/2,\sqrt{VM}/6,M/24),
$$
因一阶导数在 0 为零。$\mathcal Q$ 同理。

把各函数延拓到弧上，用下标 $z$ 标记。用 $E(f)=\exp(\pm ifz/L_0)$，有
$$
r_z=\frac{rE(d_r)}{\mathcal Q^2},\qquad
d_z=d E(d_d)\frac{\mathcal Q}{\mathcal B}
=1-\frac{c E(f_c)}{\mathcal B},\qquad
f_c=\begin{cases}-H_B&\text{正序},\\W-\zeta-H_B&\text{逆序}.\end{cases}
$$
$d_z$ 的两种上界按阶取小。若 $r_i$ 控制 $r_z$ 的导数，置 $w_0=\sqrt{1-4r_0}$。由 $r_0\le r/q_c^2$ 可取从正根延拓的 $\epsilon_z$。它的导数上界满足
$$
e_0=\frac{2r_0}{1+w_0},\qquad
e_i=\frac{r_i+\sum_{0<j<i}e_j e_{i-j}}{w_0}\quad(i\ge1).
$$
这是对 $\epsilon_z(1+\epsilon_z)=r_z$ 求导，因为 $|1+2\epsilon_z|\ge w_0$。令 $\Lambda_z=1+d_z\epsilon_z$，程序同时验证 $|d_z\epsilon_z|<1$。于是可以对 $\Lambda_z'/\Lambda_z$ 作卷积，得 $\log\Lambda_z$ 的三、四阶导数除以相应阶乘的上界 $l_3,l_4$。用 $J_z=(1+2\epsilon_z)^{-1}$ 处理振幅。

$\log\lambda$ 除去线性相位后来自 $\log\mathcal B+\log\Lambda_z$。在实点泰勒展开时奇阶项纯虚、偶阶项实，二阶项已由 $R$ 给出。于是积分引理中可用
$$
F=(f_3+l_3)/R,\qquad
C_+=\max\{0,(c_++2l_4)/R\},\qquad C_-=(c_-+2l_4)/R .
$$

### 3.3 四个振幅的归一化

由 (1)，$A_P$ 的弧上值为 $(1+J_z)/2$。模型 IV 的振幅除以其正点值为
$$
\frac{w}{\Lambda}J_z\Lambda_z
\left(1-b_0+b_0\frac{E(f_b)}{\mathcal Q}\right).
$$
这是因为 $y B(y)/(B(y)-1)=B(y)/Q(y)=1+y^q/Q(y)$。模型 II 的归一化振幅是上述两种归一化振幅的凸组合。另记 $D_*=\zeta D_0$，模型 I 的弧上振幅为
$$
1+J_z-J_z\left(x_1\frac{E(f_1)}{\mathcal Q}
-x_2\frac{E(f_2)}{\mathcal Q\mathcal B\Lambda_z}\right).
$$
其正点值为 $(1+w-x_1+x_2/\Lambda)/w$。为便于复算，各系数列在下表。

| 量 | 正序 | 逆序 |
|---|---|---|
| $b_0$ | $t^q\zeta/B_*$ | $\zeta/B_*$ |
| $f_b$ | $W-\zeta-H_Q$ | $-\zeta-H_Q$ |
| $x_1$ | $t^q\zeta/D_*$ | $\zeta/D_*$ |
| $x_2$ | $x_1\zeta/(tB_*)$ | $x_1 t^{q+1}\zeta/B_*$ |
| $f_1$ | $W-2\zeta-H_Q$ | $-H_Q$ |
| $f_2$ | $W-3\zeta-H_Q-H_B$ | $W-H_Q-H_B$ |

用上一小节的规则分别控制各归一化振幅的一阶导数和二阶导数的一半，取最大值就是积分引理的 $A,H$。相位的正负在此取绝对值。

## 4. 次项和外弧

本节验证每个 $I_d$ 的误差 $\mathcal E$。用大写 $D_0$ 标记本页第 1 节的实轴差 $B_0-\rho$。为避免和积分引理的 $d$ 混淆，以下把相邻列位移记作 $d'\in\{-1,0,1\}$。

### 4.1 中心弧上的次项

由第 3 节，缩放后的次根模至多
$$
\rho+D_0\frac{2r}{q_c(1+\sqrt{1-4r/q_c^2})}
\le B_0(1-0.95d).
$$
相对正点主根的衰减率可取 $c_1=0.95d/R$，即根的模比至多 $e^{-c_1R}$。$A_P$ 的次项振幅除以正点主振幅，模至多 $1+1/\sqrt{1-4r/q_c^2}<3$。$A_T$ 对应比值至多 $w/(q_c\sqrt{1-4r/q_c^2})<3$。用 (1) 的正项分解，出现的 $P_i,T_i$ 下标最小为 $m-2$，故中心弧次项被积函数至多 $3e^{-c_1(T-2R)}$。

### 4.2 外弧的特征值损失

缩放后，$P_i$ 是矩阵
$$
\begin{pmatrix}B_0&t^{q/2}\\ t^{q/2}&\rho\end{pmatrix}
$$
的 $i$ 次幂的左上元，缩放指逆序乘 $t^{qi}$。可由同一递推与初值验证。对复点按路径取模，把左上元改成 $|B(te^{i\theta})|$，右下元和两个非对角元用正点的模。两非对角元只用到乘积 $t^q$。最大特征值记作 $\lambda_a(\theta)$，正点为 $\lambda_0=B_0\Lambda$。

在外弧分段取 $|z|$ 的端点
$$
a,\ a+0.04,\ a+0.10,\ a+0.18,\ a+0.30,\ a+0.50,\ 1.32,\ 1.60,\ \pi\ell .
$$
左端点为 $x$。求 $1-|B(te^{i\theta})|^2/B_0^2$ 的下界 $\delta$。

- 由几何级数分子模至多 $1+t^{q+1}$，以 $G=(x/L_0)^2(1-(\zeta x/L_0)^2/12)$ 作为 $2(1-\cos\theta)/\zeta^2$ 的下界，可用
$$
\delta=\frac{t(G-4t^q/B_*^2)}{g^2+tG}.
$$
- 除最后一段外，由第 3.1 节也可用 $Vz^2-Uz^4$ 在两端点的较小值，因为它是 $z^2$ 的凹函数。

取可用下界的较大者，程序验证 $0<\delta\le1$。将矩阵左上元降为 $B_0(1-\delta_1)$，其中
$$
\delta_1=\min(1-\sqrt{1-\delta},d/2).
$$
记新最大特征值为 $\lambda_d$，则 $\lambda_a(\theta)\le\lambda_d$。在这个变化区间，两个对角元之差至少为 $D_0/2$，因此最大特征值对左上元的导数至少为 $(1+1/\sqrt{1+16r})/2$。于是
$$
\frac{\lambda_d}{\lambda_0}\le1-\eta\le e^{-c_2 R},
\qquad \eta=\frac{\delta_1(1+1/\sqrt{1+16r})}{2\Lambda},\qquad
c_2=(\eta+\eta^2/2)/R.
$$

### 4.3 末段为何不会留下随 $q$ 增大的因子

用 $a_\theta=\lambda_a(\theta)/\lambda_0,\ b_d=\lambda_d/\lambda_0$，以及 $r_0=\rho/\lambda_0$，有 $r_0\le a_\theta\le b_d$。相对正点主项，$P_i$ 的绝对值至多 $2 a_\theta^i$，而 $T_i$ 的上界为
$$
\frac1{A_T}\sum_{l=0}^i r_0^l a_\theta^{i-l}\le2w b_d^i .
$$
因为 $T_i=\sum_{h=0}^i P_h$，逆序才多出 $\rho^l$，且
$1/[(1-r_0/b_d)A_T]\le2w$。用正项分解后，长度为 $\Delta z$ 的一段在正半轴上可按 $3\Delta z\,e^{-c_2(T-2R)}$ 计。

末段的 $\Delta z$ 可以很大。此处把上式的前 $i-1$ 项留下两次 $a_\theta$，末两项留下至少一次 $r_0\le1/B_0$。得到 $T_i$ 的相对上界 $2w(a_\theta^2+1/B_0)b_d^{i-2}$，它也适用于 $P_i$。由矩阵平方的迹及 Parseval 恒等式
$$
\frac1{2\pi}\int_{-\pi}^{\pi} a_\theta^2\,d\theta
\le\frac{\sum_{j=0}^q t^{2j}+\rho^2+2t^q}{\lambda_0^2}
\le\frac{1+3/B_0}{B_0}.
$$
因此在全圆平均意义下，末段的相对误差至多 $16e^{-c_2(T-4R)}/B_0$，这里使用了 $w\le\sqrt{1.08}$。对正半轴的 $z$ 积分，改用 $51 L_0/B_*$ 乘指数即可，因为 $16\pi<51$。这正好消除了 $\ell$ 的增长。

最后对中心弧次项、除末段外的分段界和末段界求和，再乘 $2\sqrt{T/(2\pi)}\le0.8\sqrt T$，得到 $\mathcal E$。程序逐段要求 $c_iT_0\ge2$。指数上界使用 $e^{-v}\le(1+v/4096)^{-4096}$。

## 5. 单独处理 $0<t\le1/25$

这一段不用对趋于零的量作区间除法。取 $\zeta=1$，半径 $a=0.58$。对 $q\ge9$，
$$
(q+1)^4 t^{q-2}\le10^4 t^7<t/20000,\qquad
(q+1)^4 t^q<10^{-7}t.
$$
这是因为增加 $q$ 时相邻比至多 $(11/10)^4/25<1$。用几何级数公式（第 2.2 节的 $H,V,M$ 分别除以 $(1-t),(1-t)^2,(1-t)^4$），对 $B,Q$ 都有
$$
0.999t\le H\le1.042t,\qquad
0.999t\le V\le1.086t,\qquad
M\le1.53t.
$$
例如四阶中心矩至多 $[f(t)+3t^2]/(1-t)^4$。$r\le t^{q-2},\ |d_r|\le q,\ |d_d|\le1.1$，代入第 1.1 节给出 $|h_*|<0.001t,\ |v_*|<0.001t$。故
$$
0.9t\le h_0\le1.1t,\qquad 0.9t\le v\le1.2t,\qquad\ell=1 .
$$

正序有 $s/m=h<1/16$，从而 $n\ge17s-1\ge16(s+1)$，适用[对所有链长有效的低列引理](chains-finite.md)。逆序下 $h=q-h_0$，因此 $u\le1/9,\ R\le1/20,\ \Gamma^{-1}\le1/100$ 且 $T\ge104\cdot0.9/1.1>81$。

**逆序的中心弧。** 此时 $r,c\le t^q$。为了核实第 3 节中很小的导数修正，对函数用半径内 0 至 4 阶导数绝对值上确界除以阶乘后的总和作范数。乘积范数至多为范数的乘积。$b_c,q_c\ge0.99$，第 3.2 节给出两个中心化几何和的正阶部分之和小于 $0.06$，倒数范数至多 $1/(0.99-0.06)<1.08$。由 $(q+1)^4t^q<10^{-7}t$，带 $r,c$ 的相位范数均小于 $3\cdot10^{-7}t$。故 $\|r_z\|,\|1-d_z\|<4\cdot10^{-7}t$。由 $\epsilon_z=(\sqrt{1+4r_z}-1)/2$ 的级数或第 3.2 节的递推，
$$
\|\epsilon_z\|<8\cdot10^{-7}t,\quad
\|\log\Lambda_z\|<2\cdot10^{-6}t,\quad
\|J_z-1\|<2\cdot10^{-6}t.
$$
例如第一式用根式级数的绝对值和 $(1-\sqrt{1-4\|r_z\|})/2$ 即得。用第 3.1 节的 $U$ 和 $c_-$ 以及 $f_3$ 的几何级数界，足以取
$$
C_+=0.24,\qquad C_-=0.12,\qquad F=0.25.
$$
对振幅，$|f_b|\le1.042$，故 $E(f_b)/\mathcal Q$ 的一、二阶导数分别除以阶乘后至多 $1.12,0.65$，由第 3.2 节的倒数递推即可核实。模型 I 中 $x_1\le1,\ |f_1|\le0.042,\ x_2\le t^{q+1}$，正点振幅至少为 1。结合 $J_z,\Lambda_z$ 的上述界，四种振幅可共同取 $A=H=2$。

**逆序的弧外界。** 在 $|\theta|\ge0.58$，第 4.2 节几何级数法中的损失至少为 $0.326t$，由 $a^2-a^4/12>0.3269$ 和 $(1-t)^2+t(a^2-a^4/12)\le1$ 可得。又 $d\ge0.96$ 且 $(1+1/\sqrt{1+16r})/(2\Lambda)>0.99$，所以两种衰减率都可取 $0.12$。直接对整个圆周取界就够了，因为 $\ell=1$。取
$$
\mathcal E=30\sqrt T\,e^{-0.12(T-1)}.
$$
这覆盖 $3\sqrt{2\pi T}\,e^{-0.12(T-2R)}$。程序以 $T_0=81$ 和这些有理常数检查积分引理的 (E)、(F)。

## 6. 最终覆盖

[主程序](triple/chain_wide_bulk.py)使用[向外取整](triple/rigorous.py)的 $2^{-68}$ 网格。区间分割保留公共端点。上界失效、分母碰到零或根式无法判号都会触发细分，达到深度上限仍无法证明就报错。

- $0\le\omega\le32$ 时，$9\le q<32$ 分别取 $p=1/(q+1)$ 的包围区间，$q\ge32$ 则**整段**取 $0\le p\le1/33$。初始 $\omega$ 段为 $[0,4],[4,8],[8,16],[16,32]$。
- $\omega\ge32,\ t\ge1/25$ 时，只需在 $[1/25,1]$ 上按 $t$ 分割，用第 2.3 节的界处理所有 $q\ge9$。更小的 $t$ 已由第 5 节覆盖。

每块按 (2) 取 $T_0$。$T_0<88$ 时试用 $a=0.54$ 或 $0.50$，否则试用 $0.45$ 或 $0.51$。一个半径对整块有效才接受。结果如下。

| 表 | $\omega\ge32$ 的区间 | $9\le q<32$ 的有界 $\omega$ | $q\ge32$ 的有界 $\omega$ |
|---|---:|---:|---:|
| 正序 | 50 | 663 | 8131 |
| 逆序 | 12 | 536 | 214 |

合计 9,606 块。由[积分引理](chains-arc.md)在 (3) 的每个位置均有 $\widehat G>1$，这里 (3) 指[全长分类第 3.2 节](chains-uniform.md)的剩余区域。$\square$
