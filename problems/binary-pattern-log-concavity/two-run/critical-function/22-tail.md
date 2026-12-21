# 模式参数 25 至 54 的无界倾斜段

2026-12-21 · [结论](22-axis.md) · [有界倾斜](22-integral.md) · [原无界倾斜段](09-short.md) · [有理核验](two_outer_limits.py) · [记录](verification/two_outer_limits.txt)

沿用[四方向](03-window-full.md)和[格距方程](10-integral.md)式 (1)。设 $2\le P\le p,\ 25\le p\le54,\ k\ge\max(K,192)$，中心与两邻列都正，$u=(n-\epsilon)/p<r/2$。假定 $z\le W$ 且 $z\in E_+(P,K)$，此处 $W$ 为原起点的[长串端点](16-offset.md)。令
$$
   x=z/P^2,\quad \lambda=z/p^2,\quad D=D_K(x),\quad
   X=\exp(-H),\quad H=t/p,\quad H(n-\epsilon+1)=rM .
$$
有 $be>G_0-H/r\ge1$。本页取 $50\le\lambda\le100k^2$。

**结论。** 以下任一范围有 $G>D$。

* $t\ge50,\ r\le1600$。
* $t\ge64$，任意行号。

## 1　权重截断

若 $\lambda\ge k^2/4$，记 $j=K+\mathbf1_{2\mid K},\ m=j+1,\ \sigma=\operatorname{arsinh}(1/(2\sqrt x)),\ \xi=\tanh\sigma$。则 $\sigma\le1/k,\ m\sigma\le194/192$。由[一阶修正](08-tail.md)及 $z\le W$，
$$
 m\mu\frac{E}{1+E}\le P+1+2\xi,\quad
 E=\frac{\cosh^2\sigma}{\sinh^2(m\sigma)},\qquad
 \mu=m\xi\coth(m\sigma)-\xi^2>.9999 .
$$
末式用 $\tanh\sigma/\sigma\ge1-\sigma^2/3$。故 $m\le55.02\cosh^2(m\sigma)$，先得 $m\le140$，再把 $m\sigma$ 依次放宽到 $140/192,92/192,70/192$，得 $m\le92,70,64$。因此
$$
  -D\ge\frac{m^2 E}{m+1}-1
     \ge\frac{4x}{65}\left(\frac{1/3}{\sinh(1/3)}\right)^2-1
     >.058\lambda .
$$
这里 $1/\sigma^2\ge4x$。若又有 $\lambda\ge4000k$，由[高权重配对](09-pair.md)式 (1)
$$
   -G\le(k+1)(150+1.87\lambda/k^2)<.048\lambda .
$$
所以后面只需 $\lambda\le\max(k^2/4,4000k)$。本页小参数端点的指数可用 [Taylor 包围](two_structure_integral.py)的 exp_bounds，余下数值复核在[脚本](two_outer_limits.py)。

## 2　较小行号

除 $50\le t,\ r\le1600$ 外，本节处理
$$
       t\ge64,\qquad r\le R=40t^3/\omega=40t p^2(1-X)^2/X .
$$
后一情形 $R>16000$，可用 $\lambda\le R^2/4$。第一种情形保留 $\lambda\le100r^2$。由 $1-e\le2\lambda\eta/g^2$ 及
$$
 \eta/g^2=p^2(1-X)^2 X^{p-2}/(1-X^p)^2,\qquad
 M=2G_0-\alpha+b(1-e)
$$
得到
$$
 \rho=n/p\ge1.99 r/t,\quad
 (2G_0-\alpha)r/H-1\le n\le(2+.00001X)r/(1-X),\quad
 \rho<.094r .                                                       \tag{1}
$$
确实 $1.001p^3\lambda X^{p-3}<.00001$，在两个起点逐个 $p$ 检查。用 $R^2$ 时代入上式，$t^2(1-X)^4 X^{p-5}$ 递减，因为 $2/t+4X/(p(1-X))<(p-5)/p$。下界用 $G_0\ge1+H/2$。

在[二项式分解](08-short.md)第 2 节，置 $d=-1,0,1,\ L=r+s,\ L_d=L+2d$。以 $\binom n{L_d}$ 为单位，暂不加首边修正及单格上限，三行是
$$
 Z_d=\sum_l a_l(d),\qquad a_l(d)=\binom{r+d-l}{l}z^l
       \binom{n-pl}{L_d-2l}\bigg/\binom n{L_d}.
$$
只取合法项。邻行只用上界。中心首边修正损失占每项的比例至多 $l/(r-l)\le1.12l/r$。对超长单格使用并集界。具体地，置
$$
             q_0=\frac{(2-5/r)(1-X)}{2+.00001 X}.
$$
对 $l\ge1$ 的非零项，令 $y=n-p(l-1),\ w=L_d-2l$。有 $w>1.7r$，$q=w/(y-2)\ge(2r-5)/n\ge q_0$，因 $p(2r-5)>2n$。按[原无界段](09-short.md)式 (2)，
$$
         l\,a_l(d)/a_{l-1}(d)\le 1.1r z\,q^2(1-q)^{p-2}
                        \le1.1r z\,q_0^2(1-q_0)^{p-2}.            \tag{2}
$$
用了 $p q_0>2$。中心行内标记分拆后每项的单格上标再减 $p$ 即为相应坏项，其下标与上标之比仍至少为 $q_0$，故超长损失比例至多 $r(1-q_0)^p$。

**第一种范围或 $t\ge64,\ rX\le2000$。** 用 $1-q_0\le1.00001X+2.51/r$，得
$$
 110r^4p^2(1-q_0)^{p-2}<.01,\qquad r^2(1-q_0)^p<.0001 .
$$
第一种只需在 $X=\exp(-50/p)$ 取 $r=192,1600$，因上界是关于 $\log r$ 的凸函数。第二种取 $X_0=\exp(-64/p)$，$r\le2000/X_0$ 时同理取两个端点。其余用 $X\le2000/r$，所得界递减。脚本用 $X_0$ 的有理上界代替它，分界也相应改为 2000 除以该上界。由 (2) 得 $Z_d\le\exp(.01/r)<1+.011/r$，实际中心只取 $l=0$ 已至少 $1-.0001/r$。

**$t\ge64,\ rX>2000$。** 此时 $1-q_0<1.0013X$，(2) 右端至多为
$$
  A=(r/R)A_*,\qquad
  A_*=.30 R^3 p^2(1-X)^2 X^{p-2}<.024,\quad
  R^2(1.0013X)^p<.0001 .
$$
故 $a_l(d)\le A^l/l!$，中心两种损失合计至多 $(1.12A\exp(A)+.0001)/r<.031/r$。此时保留 $Z_0$。按[相邻行对数凹差](08-short.md)的下降幂表示，$\log a_l(d)$ 在各因子为正处凹，$l>0$ 时递减，因为正导数之和小于 $4l/r$，负项的模至少 $2(p-2)l/n$。当 $l\le\rho X/6$，由 (1) 和 $rX>2000$ 有 $n-L_d>.99nX$，故所有因子均正，零处对数导数的模至多 $3l/(\rho X)\le1/2$。用 $2(\cosh v-1)\le v^2\exp(|v|)$。当 $l>\rho X/6$，仍有 $a_l(1)\le a_l(0)$，只需保留 $a_l(-1)$。两种均给出
$$
  a_l(1)+a_l(-1)-2a_l(0)\le36(l/(\rho X))^2 A^l/l!.
$$
因此
$$
 \frac{Z_-+Z_+}2-Z_0
 \le40\,\frac{(A+A^2)\exp A}{\rho^2 X^2}<.01/r .
$$
脚本在 $t=64$ 逐个 $p$ 检查 $40(A_*+A_*^2)\exp(.024)t^2/(1.99^2 R X^2)<.01$。上述含 $R$ 的三项上界均随 $t$ 递减，代入 $R$ 后用 $3/t+8X/(p(1-X))+6/p<1$ 控制 $A_*$，对最后一式的一次项用 $4/t+6X/(p(1-X))+6/p<1$ 即可。

合并两种估计，用 $Z_0\ge1$ 和邻行的算术几何平均得
$$
 \frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\le
 \frac{L(L-1)}{(L+1)(L+2)}
 \left(\frac{1+.011/r}{1-.031/r}\right)^2
 <(1-1.9/r)(1+.10/r).
$$
因而 $G>1$。

## 3　较大行号的正根积分

以下 $t\ge64,\ r>R$。只需函数值。按照[原无界段第 3 节](09-short.md)取
$$
 \sigma_0=1/\sqrt{rV},\quad h=t\sigma_0,\quad c=M\sigma_0,\quad
 w=\mathrm i x_0/t,\quad y=x_0/h,\quad L_*=r\omega/t^2 .
$$
$x_0$ 是频率，积分测度为 $dy/\sqrt{2\pi}$。这里
$$
 L_*>40t,\quad h<.02,\quad G_0/t<.044,\quad
 .455t<b<t/2,\quad c<.545h,\quad \omega\le V\le tM .
$$
第三项在 $p=25,\ t=64$ 最大。$t\eta<10^{-19}\omega$ 用 $\omega\ge X$ 即可。

对 $|x_0|\le1/2$，用[实弧公式](08-short.md)第 3 节的 $\Psi=\log(TS_+),\ A,\ U=A\exp(r(\Psi-Mw))$。该页的判别式模大于 $.968$、$|E|\le1.02e,\ |F|\le1.055 f,\ |1-3E^2|\le2.1$ 只用单格支撑和 $|Q|\ge|T|\ge1/\sqrt{1+1/(4t^2)}$。仍有 $|b_w|\le1.001 b$，用 $|R_w-G_0|\le\omega|w|,\ |\alpha_w-\alpha|\le\eta|w|$。把 $|\omega_w'|\le2G_0\omega$ 代入同页的两个导数恒等式，得
$$
 |\Psi''|\le1.11V,\qquad |\Psi'''|\le1.4tV,\qquad
 |E-e|\le.53 f|x_0| .
$$
三阶导中不含 $F$ 的部分模除以 $t\omega$ 至多 $2\cdot.044\cdot2.02+10^{-17}$，含 $F$ 部分除以 $tb^2 f$ 至多 $3\cdot1.001^2\cdot1.055/(.455t^2)+1.001^3\cdot1.055\cdot2.1/2$。判别式倒平方根的偏差仍至多 $.53|x_0|$。利用 $|T|\le1,\ |T-1|\le G_0|w|$，得 $|A-1|<.62|x_0|$（零点用等号）。由指数线段积分有
$$
 |U-\exp(-y^2/2)|\le h(.62|y|+.25|y|^3)\exp(-.38 y^2).
$$
主根中央差的乘子为 $P_0=2(1-\cosh\Psi)/c^2$。由 $|\Psi-\mathrm i cy|\le.56 c h y^2,\ |\Psi|\le1.28c|y|\le.35$，有 $|P_0-y^2|\le1.4h|y|^3$，四阶余项用 $.085|\Psi|^4$。

**外弧及次根。** 按[原无界段的外弧估计](09-short.md)，当 $|\theta|=|x_0|/t\ge1/(2t)$，
$$
 |T|^{-2}\ge1+.4\omega\theta^2,\qquad
 |T|^{-2}\ge1+.999\omega/(4t^2).
$$
后式由最小角度和 $\operatorname{sinc}^2(1/(4p))>.999$。故 $|T|^{r-7}\le\exp(-.121L_*)$。对中心和中央差两项用整行界 $2|T|^{r-1}$，中央差另乘 $4/c^2\le4rt^2$，测度变换乘 $\sqrt{rV}\le\sqrt r\,t$。余下的积分由 $\int_0^\infty(1+.4\omega\theta^2)^{-3}d\theta<4/\sqrt\omega<r$ 控制，所以误差均小于 $r^9\exp(-.121L_*)<10^{-10}$。末式先取 $r=R$，用 $\log R\le\log(40t^3)+t/25<.30t$。主弧次根模比平方至多 $1-2e/3$，振幅模小于 3，$e>2/t$，故[同一估计](09-short.md)给次根误差小于 $r^{10}\exp(-r/(2t))<10^{-10}$。高斯项在 $|y|>1/(2h)$ 的零至二阶尾矩同样小于 $10^{-10}$。

沿用[高斯矩](07-short.md)的 $\mu_i,\nu_i$，即标准正态密度与 $\exp(-.38y^2)/\sqrt{2\pi}$ 乘 $|y|^i$ 的全轴积分。设
$$
 X_i=\mu_i+.02(.62\nu_{i+1}+.25\nu_{i+3}).
$$
因此[反演三项](08-short.md)的中心 $J$ 与中央差 $B$ 满足
$$
 |J-1|\le X_0-1+.0001<.028,\qquad
 |B-1|\le X_2-1+1.4\cdot.02 X_3+.0001<.161 .
$$
丢掉非负的一阶差平方后，
$$
         G\ge(k+1)c^2\big(B/J-c^2(B/J)^2/4\big)>.81 M^2/V .       \tag{3}
$$

## 4　用更长模式比较

若 $f\le24/t^2$，$V\le8$ 且 $M\ge2G_0-\alpha>3.4$，故 (3) 大于 1。否则
$$
       z=\frac{1-e^2}{e^2}\frac{\sinh^2(t/2)}{(\exp H-1)^2}
                    >5.9\exp(.92t)/t^2 .
$$
下表每行 $z_0$ 小于该段左端的下界，$p',s$ 给实际整数模式参数及倾斜。由[密度公式](12-uniform.md)，权重 $z_0$、半径 $\exp(-s/p')$ 的密度严格小于表中 $B_0$。该处 $b>0$，保持单格参数不变降低半径，即得更大权重下的同一上界。由于 $z\in E_+$，必有 $D<B_0$。

| $t$ | $z_0$ | $p'$ | $s$ | $B_0$ |
|---|---:|---:|---:|---:|
| 64 至 67 | $5\cdot10^{22}$ | 682 | 50.5 | .191 |
| 67 至 72 | $7\cdot10^{23}$ | 752 | 53.08 | .182 |
| 72 至 80 | $6\cdot10^{25}$ | 876 | 57.45 | .170 |
| 80 至 96 | $8\cdot10^{28}$ | 1095 | 64.52 | .150 |
| 自 96 起 | $10^{35}$ | 1608 | 78.35 | .120 |

对每段 $[l,u]$ 置 $a=1.999/(27(1-\exp(-u/54))-1+.001)$，无穷端点处指数取零。由 $\alpha<.001$ 得 $(2G_0-\alpha)/b\ge a$。令 $v=1-e$，用 $f\le2v(1-v)$。[脚本](two_outer_limits.py)检验
$$
    .81(a+v)^2-B_0(2/(.455 l)^2+2v(1-v))>0
$$
的二次项系数为正且判别式为负。于是 $.81M^2/V>B_0$，得证。
