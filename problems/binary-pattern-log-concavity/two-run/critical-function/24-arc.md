# 贴近支撑时的三行实积分

2026-12-21 · [结论](24-axis.md) · [参数与支撑](24-support.md) · [误差](24-error.md) · [积分核](two_cone.hpp) · [参数覆盖](two_cone.cpp)

## 1　去掉行偏移的半径

在[支撑页](24-support.md)的参数范围取 $p=3$ 或 $5\le p\le24$，并设 $\ell\ge46,\ H\ge2,\ z\in E_+$。这里 $H$ 满足[未平移的格距方程](23-belt.md)。令 $m=s+1-r$，在求积分半径时把右端目标 $n-\epsilon+1$ 减去 $m$。以下记得到的参数为 $\widehat H$，令
$$
 x=\exp(-\widehat H)<.136,\quad y=1-x,\quad S=\sum_{j=0}^{p-1}x^j,\qquad
 \Pr(J=j)=x^j/S .
$$
本页的 $x$ 只表示半径。记
$$
\begin{aligned}
 c&=(p-2)/2,\quad b=c-\mathbb E J,\quad v_0=\operatorname{Var}(J)/x,\quad F=S/(p x^c),\\
 e&=(1+4zx^{p-2}/S^2)^{-1/2},\quad o=1-e^2,\quad f=eo,\quad Y=re,\\
 \mu&=2+x/y+c(1-e)+e\mathbb E J,\qquad V=x/y^2+exv_0+fb^2,\\
 I&=V/\mu^2,\qquad h=1/\sqrt{rV},\qquad d=rx .
\end{aligned}                                                    \tag{1}
$$
即取 $n-\epsilon+1-m=r\mu,\ r(\mu-2)=\ell-\epsilon\ge45$。由于 $V=\partial_{\log x}\mu>0$，而 $x$ 趋于零时 $\mu$ 趋于 2，解存在唯一且 $\widehat H\ge H$，故所用的半径上界成立。程序使用
$$
 \mathbb E J/x=1/y-px^{p-1}/(1-x^p),\quad
 v_0=1/y^2-p^2x^{p-1}/(1-x^p)^2.
$$
有 $\mu\ge2,\ b\ge c-.158,\ f<.385,\ V<47,\ I<12$。

**尺度。** 由 $\lambda<R^2/4,\ R\le10^{18}$ 得 $e>10^{-19}$。先看 $5\le p\le24$。若 $e\le.1$，由 $Y=r\sqrt o F/(2\sqrt\lambda)$ 及[权重界](24-support.md)有
$$
\begin{array}{c|c|c}
 p& F\text{ 的下界}&Y\text{ 的下界}\\ \hline
 5,\ldots,7&1/(5\cdot .136^{3/2})&\sqrt{6o}\,F>9.7,\quad
 \sqrt o\,F(\log r)/2.4>1.64\log r\\
 8,\ldots,24&1/(8\cdot .136^3)&\sqrt o\,F>49 .
\end{array}
$$
这里用了 $(\log k)/k\ge(\log r)/r$。故 $0<h<.41$。具体说，$e\le.1$ 用 $rV\ge.99Y b^2$，$.1\le e\le.701$ 用 $rf>18$，$e\ge.69$ 用 $V\ge.4(\mu-2)$，末式由 $x/y^2\ge(x/y+e\mathbb E J)/2$ 及 $e(1+e)b^2>.4c$ 得出。

**$p=3$ 的尺度。** 有 $b>.342,\ V<.47,\ I<.12$。此时 $0<h<.72$。确实，$e\ge.69$ 时有 $V\ge.2(\mu-2)$，$.1\le e\le.701$ 仍有 $rf>18$。若 $e\le.1$，由 $\lambda<k^2/36$ 得 $Y\ge\sqrt{o/x}$。当 $x\ge.02$ 时仅 $rx$ 就足够，其余 $b>.479$，故 $rV\ge192x+.22/\sqrt x>3$，可对右端取极小值。

## 2　覆盖变量和比较目标

取下表两个坐标图，$w=x/A,\ g=1-w,\ W_0=V/A$。计算包含各极限面。

| 分支 | 条件 | $A$ | $f/A$ | 外包范围 |
|---|---|---|---|---|
| rot 1 | $e\le.7001$ | $x+e$ | $go$ | $0\le A\le.84$ |
| rot 0 | $o\le.524$ | $x+o$ | $ge$ | $0\le A\le.66$ |

两个条件有重叠。$w\in[0,1]$，$W_0=w(1/y^2+ev_0)+(f/A)b^2$ 严格正。程序把两个系数区间固定后还用 $w$ 的两端作线性包络。每盒反复交上 $x,e,o$ 的范围、$rVh^2=1,\ r\ge192,\ r(\mu-2)\ge45$。当 $o=Ag$ 时，用 $(1-e)/A=g/(1+e)$ 直接消元。

当 $p=3$ 时，有 $oS^2\le r^2 xe^2$。即在 rot 1 要求 $oS^2 h^4 W_0^2\le wAg^2$，在 rot 0 要求 $gA^2S^2 h^4 W_0^2\le we^2$。

以下 (2) 只用于 $p\ge5$。置 $L=p^2/6$ 当 $p\le7$，其余 $L=p^2$。由权重界 $oS^2\le Lr^2 x^{p-2}e^2$。令 $l_0=Lx^{p-5}/S^2,\ c_z=c^2l_0<160$，则
$$
 o h^4 W_0^2\le l_0w^3 e^2 A,\qquad
 h^{-2}\le3d+c_z d^3,\qquad d^2 l_0 e^2 x\ge o.                    \tag{2}
$$
第二式用 $1/y^2+ev_0<3,\ rfb^2\le c_zr^3 x^3$。第一、三式在 rot 0 消去 $A$。程序从 $d=w/(W_0h^2)$、后两式得 $d$ 下界。对第二式只采用经上端验证 $(3+c_z m^2)m h^2<1$ 的试值 $m$。

比较目标 $C$ 默认取 1。若 $z=oS^2/(4e^2x^{p-2})$ 在整个盒上达到下表阈值，则可取对应的 $C$。

| 阈值 | $p'$ | $t'$ | $C$ |
|---:|---:|---:|---:|
| $10^7$ | 71 | 16.0016 | .84 |
| $10^9$ | 114 | 20.2648 | .61 |
| $10^{12}$ | 197 | 26.7113 | .42 |
| $10^{15}$ | 303 | 33.2199 | .32 |

由[密度比较](22-integral.md)第 2 节，只须在阈值本身核实表中整数参数和半径 $\exp(-t'/p')$ 下的 $b'>0,\ (\mu')^2<C V'$。这是[有理程序](two_cone_limits.py)的 density 检查。由于 $z\in E_+$，得到 $D\le C$。若用二进制常数，表中四个数按各自的 binary64 值取，密度检验已向下减少 $10^{-12}$。

## 3　三行目标

取 $\theta=qh,\ v=\mathrm i\theta,\ E_a=\exp(av),\ E=E_1$，并置
$$
 U=y/(1-xE),\quad Q=\mathbb E E^J,\quad T=U,\quad Y_c=E_{-c}Q,
 \quad \delta_*=\frac{2\epsilon e}{2e+xS(1+e)} .
$$
以下的 $D_c$ 取两个符号各一份。令
$$
 D_c^2=e^2Q^2+oE_{2c},\quad G_*=(eQ+D_c)/(1+e),\quad
 \mathcal R=E^2 U G_*,\quad
 L_*=T^m\frac{(1-\delta_*)G_*+\delta_* E^{-1}}{D_c}.
$$
由[两根反演](03-window-high.md)式 (2) 取其中平移量为零，并从两根各提取 $E$。原来 $(EU)^m$ 中的 $E^m$ 已吸收进相位。去掉关于 $i$ 成正等比的归一因子，三行变为
$$
 I_i=\int_0^{\pi/h}\Re\sum_{\pm}L_*\mathcal R^{r+i}\exp(-r\mu v)\,dq,
                 \qquad i=-1,0,1.
$$
重根用整行延拓。四方向中 $(m,\epsilon)$ 为 $(0,1),(1,1),(1,0),(2,0)$。程序同时取四者下界。目标为
$$
        rI\left\{(2-1.01 C/r)I_0-I_{-1}-I_1\right\}>0.            \tag{3}
$$
因 $r\le k+1$，用算术几何平均得到
$$
     G>(k+1)(1.01 C/r)(1-1.01 C/(4r))> C .
$$
即使将两个乘积中的 1.01 分别放宽为 1.0099 和 1.0101 也成立。

定义 $R_1=(\mathcal R-1)/v,\ Z=(\log\mathcal R-\mu v)/(Av^2)$。在能分离一根处，将该根对 (3) 的贡献写成
$$
  \Re\left\{ L_*\exp(-q^2 Z/W_0)
      \left(q^2\frac{(R_1/\mu)^2}{\mathcal R}-1.01 C I\right)\right\}.
                                                                    \tag{4}
$$
这里用 $2-\mathcal R-\mathcal R^{-1}=-(\mathcal R-1)^2/\mathcal R$。指数还原只涉及整数次幂，取对数的分支不改变 (4)。

## 4　计算实弧上的除差

下面记录[积分核](two_cone.hpp)中避免近零相减的等式。写 $E_{a,1}=(E_a-1)/v,\ E_{a,2}=(E_{a,1}-a)/v$，$L_2(u)=(u-\log(1+u))/u^2$。沿用[原有级数](15-edge.md)第 4 节，包括 $|u/(2+u)|^2<.67$ 的判断及几何尾界。由
$$
 U=1+x v U_1,\quad U_1=E_{1,1}U/y=1/y+vU_2,\quad
 U_2=(E_{1,2}U+xU_1)/y
$$
及 $Q=U(1-x^p E_p)/(1-x^p)$，令 $J_i=-x^{p-1} E_{p,i}/(1-x^p)$，则
$$
 Q=1+xvQ_1,\qquad Q_1=U_1+U J_1=\mathbb E J/x+vQ_2,\qquad
 Q_2=U_2+J_2+x U_1J_1 .
$$
$\log U$ 对 $Z$ 的贡献为
$$
 Z_U=w\left(E_{1,2}/y+(x/y^2) E_{1,1}^2 L_2(-xvE_{1,1}/y)\right).
$$

**rot 1。** 置 $Y_c=1+v A_1=1-bv+v^2 A_2$，其除差由 $E_{-c}Q$ 的乘积式给出。取
$$
 D_0=\sqrt{1+e^2(Y_c^2-1)},\quad B=(eY_c+D_0)/(1+e)=1+ev g_1 .
$$
在能够证明平方根实部为正时，$D_c=E_cD_0,\ G_*=E_c B$。用
$$
 d_1=e A_1(1+Y_c)/(1+D_0),\quad
 d_2=e(2A_2+A_1^2+b e d_1)/(1+D_0)
$$
得到 $D_0=1+ev d_1,\ d_1=-eb+v d_2$。所以 $g_i=(A_i+d_i)/(1+e),\ g_1=-b+v g_2$。此时
$$
 \mathcal R=E_{c+2}UB,\qquad Z=Z_U+g\{g_2-e g_1^2 L_2(ev g_1)\}.
$$

**rot 0。** 记 $E_{2c}/Q^2=1+v F_1=1+2bv+v^2 F_2$。展开分子 $E_{2c}-Q^2$ 后消去 $v$，有
$$
 F_1=(E_{2c,1}-xQ_1(1+Q))/Q^2,\quad
 F_2=(E_{2c,2}-x(2Q_2+xQ_1^2)-2bxQ_1(1+Q))/Q^2.
$$
取 $D_0=\sqrt{1+ov F_1},\ B=(e+D_0)/(1+e)=1+ovg_1$，$D_c=QD_0,\ G_*=QB$。同样要求平方根实部为正。于是
$$
 d_1=oF_1/(1+D_0),\quad
 g_1=\frac{F_1}{(1+e)(1+D_0)}=\frac b{1+e}+v g_2,\qquad
 g_2=\frac{F_2-b d_1}{(1+e)(1+D_0)}
$$
且
$$
 Z=Z_U+w\{Q_2-xQ_1^2 L_2(xvQ_1)\}+g\{g_2-o g_1^2 L_2(ovg_1)\}.
$$

$R_1$ 由 $\mathcal R=U E_a B_*$ 的乘积直接展开，$(a,B_*)$ 取 $(c+2,B)$ 或 $(2,QB)$。写 $B_*=1+v C_1,\ C_1=C_1(0)+v C_2$，两种写法为
$$
 R_1=U(E_{a,1} B_*+C_1+x E_{1,1}/y)
 =U\{\mu+v(E_{a,2} B_*+a C_1+C_2+x E_{1,2}/y)\}.
$$
还用 $|B_*|^2=1+\theta^2(|C_1|^2-2\Re C_2)$。求交的各式都表示同一量，可以在每个频率小区间取更紧的包围。不能验证除法、平方根或对数的条件时，回退到[整行界](24-error.md)或细分。

还可先包围极坐标再取交。记 $\omega_*=\mu-A\theta\Im Z,\ \phi=\theta\omega_*,\ u=A\Re Z\ge0,\ a_*=\exp(-\theta^2u)$。于是 $\mathcal R=a_*\exp(\mathrm i\phi)$。当 $a_*$ 的下界为正，置 $d_*=(1-a_*)/\theta^2\in[a_*u,u]$，便有
$$
 \frac{R_1^2}{\mathcal R}
 =(a_*+a_*^{-1})\omega_*^2\frac{1-\cos\phi}{\phi^2}
 -\theta^2d_*^2/a_*+\mathrm i(1+a_*^{-1})\theta d_* \omega_*\operatorname{sinc}\phi .
$$
等式来自 $(2-\mathcal R-\mathcal R^{-1})/\theta^2$。这一步尤其减少小 $p$ 且 $h$ 较大时的区间放大。
