# 小倾斜下的双根积分

2026-12-21 · [接触定理](18-contact.md) · [反演](08-mid.md) · [求积误差](18-error.md) · [区间实现](18-kernel.md) · [计算记录](verification/two_shallow.txt)

## 1　把两根的实部积分分开

沿用[接触页](18-contact.md)的全部变量和范围 (2)。本页改记 $u=1/r,\ q=\sqrt u,\ \ell=s+1-r$，$m=r+1$，$y=me$。取
$$
 \begin{gathered}
 0\le h\le\pi/(qH),\qquad \zeta=\mathrm i qh,\qquad
 T=\frac{\exp H-1}{\exp(H(1-\zeta))-1},\qquad
 U=\frac1{pF}\sum_{i=1}^p\exp((-1+\zeta)X_i),\\
 S=\operatorname{arsinh}(U\sinh\sigma),\qquad
 C=\frac{\cosh\sigma}{\cosh S}=(1+e^2(U^2-1))^{-1/2},\qquad
 Z=\frac{S-\sigma}{e},\\
 w=\frac{2\exp(a)}{pF},\qquad \nu=\frac{\epsilon e w}{1+e+\epsilon e w},\qquad
 B=\frac{\log T-G_0\zeta}{u},\qquad Q=re.
 \end{gathered}
$$
其中 $\mathbb E X_i=-b$，均值按 $e^{-X_i}$ 归一化。复根沿实弧从零点连续选取，$|U|\le1$ 保证 $C,S$ 无分支歧义。对 $i=-1,0,1$ 写
$$
 \begin{gathered}
 y_i=(m+i)e,\quad E_i=\exp(-2(m+i)\sigma),\quad
 P_i=\exp(B+bQ\zeta)\,T^{\ell+i}\exp(i a\zeta) C,\\
 J_i^+=P_i\big((1-\nu)\exp(y_i Z)+\nu\exp(-a\zeta+(y_i-e)Z)\big),\\
 J_i^-=P_i\big((1-\nu)\exp(-y_i Z)-\nu\exp(2\sigma-a\zeta-(y_i-e)Z)\big).
 \end{gathered}                                                     \tag{1}
$$
$i$ 总是整数偏移，虚数单位另写作 $\mathrm i$。设 $I_i^\pm$ 为 $J_i^\pm$ 的实部对 $h$ 的积分。按[格点反演](09-long-roots.md)第 2 节，三行计数除以同一个正数及关于 $i$ 的正等比因子，恰为
$$
                        I_i^+ + (-1)^{r+i} E_i I_i^- .              \tag{2}
$$
确实原相位 $ra-tu_{\rm old}-H=ra-rM$，$u_{\rm old}=N/p$。本页已将次根的实半径衰减全部移到 $E_i$，余下的标记常数 $\nu/(1-\nu)$ 等于 $\epsilon e w/(1+e)$。式 (1) 中两个指数 $B+bQ\zeta$ 的和包含了原点处的相位平移。

**权重微分。** 点号仍指固定整数与 $t$ 的对数权重导数。特别地，$P_i$ 中的相位 $bQ\zeta$ 在微分时固定，这是因为 $H(N+1)$ 不动。其余量按下式微分。
$$
 \begin{gathered}
 \dot e=-e(1-e^2)/2,\quad
 \dot\nu=-(1-e)\nu(1-\nu)/2,\quad
 \dot C/C=(1-e^2)(1-C^2)/2,\\
 D_1=\frac{\dot S-\dot\sigma}{e}=(1-UC)/2,\qquad
 \dot E_i=y_i E_i .
 \end{gathered}                                                     \tag{3}
$$
所以 $y_i Z$ 的微分为 $y_i D_1$。取实半径时的等比归一化随权重变动，但在相邻行比中恒消去。

## 2　消去列号和小衰减

定义
$$
 R=T\exp(a\zeta+e Z),\qquad
 c=\frac{1}{I_0^+}\int\Re\left(J_0^+\frac{2-R-R^{-1}}{2u}\right)\,dh,\qquad
 l=\frac{1}{I_0^+}\int\Re\left(J_0^+\frac{R-R^{-1}}{2u}\right)\,dh.
$$
本页各处的积分范围均为第 1 节的正半弧。由 $J_i^+=J_0^+R^i$ 得
$$
 I_{\pm1}^+=I_0^+(1+u(\pm l-c)),\qquad
 G^+=u(k+1)(2c-u(c^2-l^2)).
$$
所有 $I_i^+>0$ 都在[区间计算](18-kernel.md)中检验。这里 $G^+$ 表示只取主根时的间隙。

再令
$$
 l_i=\frac{I_i^--I_i^+}{uyI_i^+},\qquad
 U_i=E_i(1+uy l_i),\qquad
 c_i=\frac{yE_i l_i}{1+\delta_i E_i},\qquad
 \delta_{-1}=\delta_1=1,\quad\delta_0=-1.
$$
$r$ 奇时 (2) 的相邻行比是主根行比乘以 $(1+U_{-1})(1+U_1)/(1-U_0)^2$。这里 $1-U_0>0$ 由正支撑保证，计算也独立检查。因为 $(1+E_{-1})(1+E_1)/(1-E_0)^2=1+A$，所以
$$
 \begin{gathered}
 L=\frac{c_{-1}+c_1+2c_0+u(c_{-1}c_1-c_0^2)}{(1-u c_0)^2},\\
 g=G^+-Q_r+\mathbf1_{\rm I}\alpha
                -u(k+1-G^+)L,\qquad \dot\alpha=\mu\alpha(1-\alpha).   \tag{4}
 \end{gathered}
$$
这里 $\mathbf1_{\rm I}$ 是方向 I 的指标，即 $r-k$。$E_i$ 很小时可直接把它并入 $l_i$ 的分子。$y$ 很小时用 $yE_0/(1-E_0)$ 在零点的延拓，无须将两个下溢的小数相除。更具体地，令 $\mathcal N_i=(I_i^--I_i^+)/(uy)$，记 $\mathcal N_i^{[1]}=(\dot I_i^--\dot I_i^+)/(uy)$，则
$$
 \dot c_i=\frac{yE_i}{1+\delta_i E_i}
 \left(\frac{\mathcal N_i^{[1]}}{I_i^+}-
        l_i\frac{\dot I_i^+}{I_i^+}+\frac{y_i l_i}{1+\delta_i E_i}\right).
$$
两个分子在区间计算中同乘 $E_i$ 时，右端前面的 $E_i$ 相应省去。

$r$ 偶时相邻行比的乘数为 $(1-U_{-1})(1-U_1)/(1+U_0)^2$。只须检验 $U_i\ge-u h_i$、$0\le u h_0<1$，再用 (2) 三行非负得到
$$
 G-Q_r\ge G^+-Q_r-u(k+1-G^+)
       \frac{h_{-1}+h_1+2h_0+u h_{-1}h_1}{(1-u h_0)^2}.           \tag{5}
$$

## 3　两个倾斜范围

取 $1/8\le t\le\min(6,2p)$。程序直接检验 (5) 右端、(4) 的 $g$ 严格正，在[接触页](18-contact.md)式 (3) 第一行的范围还检验该行。只要求在实际格点处识别为 $G$，计算域对 $u,y,t$ 采用实区间。

取 $0\le t\le1/8$。在已经形成 (3)、(4) 的值和权重导数后，才让 $t$ 变化，保持 $u,e$ 不动，同时令相位始终满足格距方程。这组积分对非整数的长度参数也给出光滑函数，参见[误差页](18-error.md)。程序检验三个 $U_i\ge0$，以及
$$
 (G^+)_t>0,\qquad g_t>0,\qquad
 \partial_t\big(\mu(1-\alpha)g-\dot g\big)>(5/8)y                   \tag{6}
$$
的前两式和在 $F<1,\ y>15/8$ 时的末式。对 $t\le1/8$，$F<1$ 的集合是从零开始的一个区间（不含零），因为 $F(0)=1,\ F'(0)=-1/(2p)$ 且 $F''>0$。因此可以从零积分。这里的 $U_i\ge0$ 只在偶数行的主根比较中使用。

**零点值。** 在 $t=0$，$T=1/(1-\zeta)$，$U=C=1$，$Z=0$。因此 $I_i^+$ 是 $(1-\mathrm i qh)^{-(s+1+i)}\exp(-\mathrm i rqh)$ 的正半弧实部积分。由整数阶 Gamma 密度的 Fourier 反演（也可直接留数积分），积分值为 $\pi e^{-r}r^{s+i}/(q(s+i)!)$。故
$$
 G^+(0)=c_*=\frac{k+1}{s+1}\ge Q_r .
$$
$r$ 奇时由 (2)，$I_i^-/I_i^+=1-\nu(1+\exp(2\sigma))$。等价地，写 $v=\epsilon/p$，$x=(2\sinh\sigma)^{-2}$，$C_h=C_h(1,x)$，$B=C_{r-1}/C_r$。标记行 $C_h+v C_{h-1}$ 的 Cassini 余项给出
$$
 g(0)=c_*-Q_r+\alpha\left(r-k+(k+1-c_*)\left(1-
            \frac{1-v(1+v)/x}{(1+v B)^2}\right)\right).              \tag{7}
$$
确实两个相邻标记行的乘积减中行平方为 $x^r(1-v(1+v)/x)$，且 $A=x^r/C_r^2$。括号中的量非负且随 $x$ 不增。这里 $x>38$，$B$ 随 $x$ 非增，因为 $\partial_{\log x}\log(C_h/C_{h-1})$ 从 $h=1$ 的零值递推，下一值为 $x C_{h-1}/C_{h+1}$ 乘以前一值的补数，始终在 $[0,1)$。在 $t=0$，(3) 所定义的微分就是对 $x$ 的对数导数，故
$$
       g(0)\ge0,\qquad \mu(1-\alpha)g(0)-\dot g(0)\ge0 .
$$
联合 (5)、(6) 便得本节的初段结论，完成[接触页](18-contact.md)式 (3) 的推导。
