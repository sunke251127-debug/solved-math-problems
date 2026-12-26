# 两步模式在支撑端附近的角度积分

2026-12-21 · [子族结论](20-double.md) · [原双根表示](18-integrals.md) · [余项](20-error.md) · [节点](two_double.hpp) · [覆盖](two_double.cpp) · [复算结果](verification/two_double.txt)

设 $p=2,\ k\ge192,\ H\ge2,\ X=\exp(-H)\le.136,\ d=rX\ge16$。沿用[子族页](20-double.md)的 $e,\sigma=\operatorname{artanh}(e),\ y=(r+1)e$。本页重新取 $u=1/d,\ q=\sqrt u,\ v=1/r=uX$。

## 1　改换尺度

[小倾斜的反演](18-integrals.md)第 1 节的代数式仍然成立，积分变量改为
$$
 \theta=qh,\qquad 0\le h\le\pi/q,\quad
 \zeta=\mathrm i\theta,\quad A=\exp\zeta,\quad B_0=X/(1+X),\quad
 G_0=1/(1-X).
$$
这个 $h$ 与原积分变量只差公共正因子。定义
$$
 \begin{gathered}
 T=\frac{(1-X)A}{1-XA},\qquad
 \beta=\frac{\log T-G_0\zeta}{uX},\qquad U=1+B_0(A-1),\\
 C=(1+e^2(U^2-1))^{-1/2},\quad S=\operatorname{arsinh}(U\sinh\sigma),
 \quad Z=(S-\sigma)/e,\quad Z_c=\frac{Z-B_0\zeta}{uX},\\
 \nu=\frac{2\epsilon e}{X(1+X)(1+e)+2\epsilon e},\quad
 Y=re,\quad y_i=(r+1+i)e,\quad E_i=\exp(-2(r+1+i)\sigma).
 \end{gathered}
$$
把[原积分式 (1)](18-integrals.md)中的 $P_i$ 改为
$$
    P_i=\exp(\beta-YB_0\zeta)T^{\ell+i} A^i C,\qquad \ell=s+1-r ,
$$
并将两处 $\exp(-a\zeta_{\rm old})$ 都换成 $A^{-1}$。其他各因子照旧。于是三行仍为 $I_i^++(-1)^{r+i}E_i I_i^-$，共同比例及正等比因子消去。具体地，
$$
 \begin{aligned}
 J_0^+&=T^\ell C\exp(\beta+eZ_c)((1-\nu)\exp(eZ)+\nu/A),\\
 J_i^+&=J_0^+ R^i,\qquad R=TA\exp(eZ).
 \end{aligned}
$$
点号微分时相位 $Y B_0\zeta$ 固定，$\dot C/C,\dot\nu,D_1=(\dot S-\dot\sigma)/e$ 仍用原式 (3)。

## 2　两个计算区域

**主根。** 在全盒 $0\le X\le.136,\ 0\le u\le1/16,\ uX\le1/192,\ 0\le e,\nu\le1$ 上，程序核实
$$
          I_0^+>0,\qquad
          \int\Re\left(J_0^+\frac{2-R-R^{-1}}{2u}\right)\,dh
                       > XI_0^+/2+.001 .                           \tag{1}
$$
若 $e>.08$ 或 $y>40$，由[余项页](20-error.md)有 $d E_i|I_i^-|<.0001$。将主根行换成完整正行 $I_i$ 后仍有 $d(I_0-(I_{-1}+I_1)/2)>XI_0/2$。由算术几何平均得
$G>(k+1)(1-1/(4r))/r>Q_k$。

**双根。** 在其他情况下有 $25/16\le y\le40,\ e=yv/(1+v)\le.08$。用[原积分页](18-integrals.md)第 2 节的定义，所有差分外除数改用本页的 $u$，$Q_r=(1+v)/(1+2v)$。以横线表示乘 $X$ 后的间隙，式 (4) 变成
$$
 \begin{aligned}
 b_*&=X u(k+1)=1+v\mathbf1_{\{r=k\}},\\
 \overline G^+ &= b_*(2c-u(c^2-l^2)),\\
 \overline g &=\overline G^+-XQ_r+X(r-k)\alpha-(b_*-u\overline G^+)L .
 \end{aligned}
$$
因 $u$ 只改变差分定义，$L$ 和 $c_i$ 仍用原页的式子，连同点号导数一并代入。取偶行时原页式 (5) 同样改成
$$
 X(G-Q_r)\ge\overline G^+-XQ_r-
 (b_*-u\overline G^+)\frac{h_{-1}+h_1+2h_0+u h_{-1}h_1}{(1-u h_0)^2}.
$$
[记录](verification/two_double.txt)的第 1 至 4 组以 $y=25/16,2,4,10,40$ 为界。每组检验偶行右端及奇行的
$\overline g,\ (\mu(1-\alpha)-1/2)\overline g-\dot{\overline g}$
同时严格正。记录中的 margin 为三个区间下端和 1 的最小值，第 3、4 组还都超过 $.1$。较早的第 0 组为独立的主根估计 (1)。

## 3　实现细节

用[原算术与复数类型](18-kernel.md)。以 $S_0=\operatorname{sinc}^2(\theta/2),\ x=Xu h^2G_0^2 S_0$ 写出
$$
 \begin{aligned}
 \Re\beta&=-h^2G_0^2 S_0\log(1+x)/(2x),\\
 \Im\beta/q&=-h^3(G_0-1/2)G_0^2
     \int_0^1 \frac{w^2\operatorname{sinc}^2(w\theta/2)}
         {1+X u h^2 G_0^2 w^2\operatorname{sinc}^2(w\theta/2)}\,dw.
 \end{aligned}
$$
这是几何项原公式的变量替换。$V=U-1=B_0(A-1)$，提出 $B_0\zeta$ 后剩余的部分除以 $uX$ 用两个三角除差直接算。$C,Z$ 关于 $V$ 的展开仍用原递推。因 $|V|\le.24,\ |\Im V/q|\le1.64$，在提了 $V^2$ 或 $V^3$ 之后截至 $j=24$，实部及虚部除以 $q$ 的余项分别小于 $3\cdot10^{-14},3\cdot10^{-12}$，将 $\sum_{a\ge23}.24^a$ 及 $1.64\sum_{a\ge23}a\cdot.24^{a-1}$ 求和即可。把 $R$ 写为
$$
    R=\exp(u A_1+\mathrm i q B_1),\quad
    A_1=X\Re(\beta+eZ_c),\quad
    B_1=h(G_0+1)+\Im(u X\beta+e Z)/q ,
$$
其余差分与[原实现](18-kernel.md)相同。标记的除差使用
$\nu/(uy)=2/((1+v)(1+X)(1+e)+2yu)$，只在 $\epsilon=1$ 时出现。

每个积分用 $[0,12]$ 上步长 $1/12$ 的中点公式，绝对误差外加 $.00002$。负根差先乘 $E_i$ 再加误差。只在所有下界严格正时通过，无法判断时二分 $X,u$ 或 $e,y$ 中所用的坐标，深度越界即报错。初始区域包含 $X=0,u=0$ 的边界是为了包围全部正参数，无须将边界解释为实际中心。

~~~text
python -B -E -S -X utf8 verify.py two-double
~~~
