# 相邻系数的双曲余弦积分

本页证明[全长分类](chains-uniform.md)中使用的积分引理。目标是在一步位移 $1+h$ 与标准差 $\sqrt{mv}$ 的比值没有统一上界时，仍得到有效的相邻项估计。各假设在[链长和倾斜参数的区间估计](chains-bounds.md)中验证。计算对应 [chain_wide_integral.py](triple/chain_wide_integral.py)。

## 1. 从三个系数到同一个圆周

在全长分类的记号下，写 $U_i(y)=y^e S_i(y)$。在正半径 $y$ 附近，取主项 $\mathcal A(y)\lambda(y)^i$，其中 $\mathcal A(y),\lambda(y)>0$。其余项将单独估计。记 $D_y=y\partial_y$，取
$$
h=D_y\log\lambda=s/m,\qquad v=D_y h>0,\qquad
\ell=\max(1,\sqrt v),\quad R=\frac v{\ell^2},\quad T=mR.
$$
另记
$$
u=\frac{\ell}{1+h},\qquad
L=\frac{(1+h)^2}{2mv}=\frac1{2Tu^2},\qquad
\Gamma=\frac{h(1+h)^2}{v}=2sL.
$$
下文 $L$ 是位移参数。对 $d=-1,0,1$ 定义
$$
I_d=\sqrt{2\pi mv}\,\frac{y^{s+d}[Y^{s+d}]U_{m-d}(Y)}
{\mathcal A(y)\lambda(y)^{m-d}},\qquad
I=I_0,\quad J=I-(I_{-1}+I_1)/2 .
$$
这三个量 $I_d$ 非负，$I>0$。若 $J/I\ge z_0>0$，则 $z_0\le1$，由算术几何平均不等式
$$
\widehat G=(s+1)\left(1-\frac{I_{-1}I_1}{I^2}\right)
\ge(s+1)(2z_0-z_0^2). \tag{A}
$$

在 $Y=ye^{i\theta}$ 上用 Cauchy 系数积分。令 $z=\ell\theta,\ x=\sqrt{T}z$，归一化测度是 $dx/\sqrt{2\pi}$。在 $|z|\le a$ 的中心弧上，令
$$
Z=\mathcal A(Y)/\mathcal A(y),\qquad
\psi=\log(\lambda(Y)/\lambda(y))-ih\theta,\qquad X=\psi+iz/u.
$$
对数从正点延拓。$I$ 的主项被积函数为 $Ze^{m\psi}$，$I_d$ 多一个因子 $e^{-dX}$，故 $J$ 多一个因子 $1-\cosh X$。用恒等式
$$
1-\cosh X=
1-\cos(z/u)-i\sin(z/u)\sinh\psi
-\cos(z/u)(\cosh\psi-1). \tag{B}
$$
保留第一个三角函数的完整高斯积分，以下误差就只需处理 $\psi$ 的二阶及更小的项。

## 2. 所需的输入和矩

设中心弧上的界为
$$
-\frac{C_- Rz^4}2\le\Re\psi+\frac{Rz^2}2\le\frac{C_+ Rz^4}2,
\qquad |\Im\psi|\le F R|z|^3,
\qquad |Z-1-iA_1 z|\le H z^2,\quad A_1\in\mathbb R,\ |A_1|\le A .
\tag{C}
$$
所有上界非负。另设 $\mathcal E$ 同时控制每个 $I_d$ 在中心弧上的次项和外弧完整积分的绝对值之和，已含归一化因子。于是 $J$ 中相应的误差至多 $2\mathcal E$。

令
$$
b=1-C_+ a^2>0,\quad E=H+A^2/2,\quad
d_0=(1+C_-a^2)/2,\quad d_*=\sqrt{d_0^2+F^2a^2},
\qquad K_c=\frac1{1-(d_*Ra^2)^2/2}.
$$
要求最后一个分母为正。由 (C)
$$
|Z|\le 1+Ez^2,\quad |\Re\psi|\le d_0Rz^2,\quad
|\psi|\le d_*Rz^2,\quad
e^{m\Re\psi}\le W_T(x)=e^{-x^2/2+C_+x^4/(2T)} .
$$
又有
$$
e^{m\Re\psi}\ge e^{-x^2/2}(1-C_- x^4/(2T)).
$$

以 $P_j$ 表示中心弧上 $|x|^j W_T(x)$ 的积分上界，一律使用 $dx/\sqrt{2\pi}$。令 $\mu_0=1,\mu_1=4/5,\mu_j=(j-1)\mu_{j-2}$，这是标准高斯绝对矩的上界。将 $e^{C_+x^4/(2T)}$ 展开到余项阶数 $l$，余项仍乘该指数。因为 $|x|\le a\sqrt T$，可用 $e^{-b x^2/2}$ 控制余项连同原高斯因子。故可取
$$
P_j=\min_{0\le l\le3}
\left(\sum_{i<l}\frac{\mu_{j+4i}}{i!}
\left(\frac{C_+}{2T}\right)^i+
\frac{\mu_{j+4l}}{l!\, b^{(j+4l+1)/2}}
\left(\frac{C_+}{2T}\right)^l\right).
$$
对 $x_0=a\sqrt T\ge1$，中心弧外标准高斯的二阶矩及零阶矩均至多
$$
D_0=\frac45(x_0+1/x_0)e^{-x_0^2/2}
$$
（分部积分并用 $\int_{x_0}^\infty e^{-x^2/2}dx\le e^{-x_0^2/2}/x_0$）。最后由 $e^v-1\le v e^v$ 对 $v\ge0$ 成立，
$$
I\le I_*:=1+\frac{C_+P_4/2+EP_2}{T}+\mathcal E .
\tag{D}
$$

## 3. 小位移 $L\le9/20$

记 $\varphi=m\Im\psi$，$|\varphi|\le F T|z|^3$。则
$$
\begin{aligned}
\Re(Ze^{i\varphi})&\ge1-H z^2-\varphi^2/2-A|z\varphi|,\\
|\Im(Ze^{i\varphi})|&\le A|z|+Hz^2+|\varphi|.
\end{aligned}
$$
对 (B) 的首项，$0\le(1-\cos(z/u))/L\le x^2$，其全高斯积分为 $(1-e^{-L})/L\ge1-L/2$。在 $J/L$ 的下界里，截尾损失至多 $D_0$，其余损失至多
$$
D_1=\frac{15C_-/2+HP_4+F^2P_8/2+AF P_6}{T}.
$$
这里第一项来自高斯六阶矩，后三项分别来自上面的三个实部误差。

对正弦项要控制 $\Im(\sinh\psi\cdot Ze^{i\varphi})$。从双曲函数的实部、虚部公式和幂级数得到
$$
|\Re\sinh\psi|\le K_c d_0 Rz^2,\quad
|\Im\sinh\psi|\le K_c F R|z|^3,\quad
|\cosh\psi-1|\le K_c d_*^2R^2 z^4/2.
$$
这里 $K_c$ 同时控制 $\cosh(|\Re\psi|)$ 和 $\sinh(|\Re\psi|)/|\Re\psi|$，零点取连续值。将第一式乘 $|\Im(Ze^{i\varphi})|$，第二式乘 $|Z|$，再用 $|\sin(z/u)|/L\le2Tu|z|$。所以 (B) 的后两项在 $J/L$ 中的损失分别至多
$$
\begin{aligned}
D_2&=\frac{2R u K_c}{T}\left[
d_0\left(AP_4+\frac{H P_5}{\sqrt T}+F P_6\right)
+F\left(P_4+\frac{E P_6}T\right)\right],\\
D_3&=\frac{K_c d_*^2(Ru)^2}{T}\left(P_4+\frac{E P_6}T\right).
\end{aligned}
$$

若 $L\le L_*\le9/20$，由此可取
$$
B_*=\frac{1-L_*/2-D_0-D_1-D_2-D_3-4Tu^2\mathcal E}{I_*}.
$$
只需验证
$$
\boxed{B_*(1-L_*/2)>\Gamma^{-1}.} \tag{E}
$$
这保证 $0<B_*\le1$ 且 $J/I\ge L B_*$。在 (A) 取 $z_0=L B_*$，由 $\Gamma=2sL$ 就有 $\widehat G>1$。

## 4. 大位移 $L\ge9/20$

这里直接估计 $J$。首项的全高斯积分为 $1-e^{-L}\ge1-e^{-9/20}>9/25$。首项的因子 $1-\cos(z/u)$ 至多为 2。用 $|\sinh\psi|\le K_c d_*R z^2$ 和上节的 $\cosh$ 界即可，得到
$$
\begin{aligned}
D'_1&=\frac2T(3C_-/2+HP_2+F^2P_6/2+AF P_4),\\
D'_2&=\frac{K_c d_*R}T(P_2+EP_4/T),\\
D'_3&=\frac{K_c d_*^2R^2}{2T^2}(P_4+EP_6/T),\\
B'_*&=\frac{9/25-2D_0-D'_1-D'_2-D'_3-2\mathcal E}{I_*}.
\end{aligned}
$$
此时 $J/I\ge B'_*$ 只在分子为正时使用。因 $s\ge112$，只需验证
$$
\boxed{113 B'_* >1.} \tag{F}
$$
由 (A) 和 $2z_0-z_0^2\ge z_0$ 即得结论。

## 5. 为什么一个区间可以覆盖任意大的串长

实际核验给出 $T\ge T_0\ge20$，并检查 $a^2T_0\ge1$。$P_j,D_0$ 以及所有显式出现的 $1/T$ 或 $1/\sqrt T$ 都可在 $T_0$ 求上界。下页给出的 $\mathcal E$ 是若干个正倍数的 $\sqrt T\,e^{-c(T-r)}$ 之和，$cT_0\ge2$，其本身和乘 $T$ 后均随 $T$ 递减。每个区间内若 $1/(2T_0\inf(u)^2)\le9/20$ 就用它作 $L_*$，只查 (E)。否则取 $L_*=9/20$，同时查 (E)、(F)。这也允许区间下端 $\inf u=0$。$\square$

[返回全长分类](chains-uniform.md) · [验证积分引理的所有假设](chains-bounds.md)
