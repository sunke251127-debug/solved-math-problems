# 无界倾斜参数下的格点短串

2026-12-21 · [有限倾斜参数](08-integral.md) · [连续极限](07-short.md) · [原有高列估计](03-recovery-short.md) · [有理常数](two_structure_tail.py) · [复算记录](verification/two_structure_tail.txt)

## 1　定理及无鞍点的边界

沿用[格点短串式 (1)](08-integral.md)。取 $p\ge10000,\ k\ge124,\ 0<\lambda=z/p^2\le100k^2$，四方向任意。写
$$
 N=n-\epsilon,\qquad m=s+1-r,\qquad
 G(n)=(k+1)(1-b_{n,k-1}b_{n,k+1}/b_{n,k}^2) .
$$
只对 $b_{n,k}>0$ 的中心讨论。$G_\lambda$ 固定整数 $p,k,n$ 及方向。

**倾斜方程。** 在 $b_{n,k+1}>0$ 时，必有 $n\ge r+s+2$。确实，按[格点反演](03-discrete-high.md)，右邻提取 $N+1$ 次系数，最低次数是 $s+2+r+1-\epsilon$。这用到双格耗时 $p>2$，因而全取单格可实现最低次数。于是
$$
             N+1\ge n\ge2r+m+1>2r .
$$
对固定 $p,\lambda$，$M/H$ 从无穷大严格减至 2。导数由 $tM_t=M-V,\ V=\omega+eW+b^2f>0$ 给出，$W$ 是单格的方差。右端极限用 $G_0/H\to1$ 及 $1-e\le2\lambda\eta/g^2\to0$，因 $p>2$。因此
$$
                          H(N+1)=rM                                 \tag{1}
$$
有唯一正解。若无解，右邻必为零，$G(n)=k+1$。

**定理。** 当 (1) 的解满足 $t\ge1000,\ be\ge1$ 时，
$$
    G(n)\le0.8914,\quad G(n+1)\ge G(n)
       \quad\Longrightarrow\quad \lambda G_\lambda(n)>-0.12 .       \tag{2}
$$
其中特别包括 $p\ge381289,\ H>0.01,\ (n-\epsilon)/p\le r/2$ 的全部短串。事实上后者给 $t>3812$，且 (1) 给 $be\ge G_0-H/r\ge1$。以下全程允许 $H$ 无上界。

记 $X=\exp(-H)$，则
$$
 \begin{gathered}
 H=t/p\le t/10000,\quad 1\le G_0\le1+H,\quad
 X\le g\le1,\quad X\le\omega\le1,\quad
 \eta\le2t^2\exp(-t),\\
 0.498t\le b\le t/2,\qquad e\ge2/t,\qquad
 1.99G_0\le M=2G_0-\alpha+b(1-e)\le0.502t,\\
              X\le V\le tM\le t^2 .
 \end{gathered}                                                     \tag{3}
$$
最后一行用 $b^2f\le2b^2(1-e)\le t(M-2G_0+\alpha)$。假设 $G(n)\le0.8914$ 时右邻必非零。

## 2　列号 $r\le\exp(t/10)$

此时实际比值与无双格、无单格上限的二项式比值很接近。记 $D=r+s,\ D_d=D+2d$，其中 $d=-1,0,1$。由
$$
 1-e\le2\lambda\eta/g^2\le400t^2\exp(-0.8t+2H),\qquad
 M\le2G_0+10^{-6}X
$$
及 (1) 有
$$
 \frac rH\le n\le\frac{(2+10^{-6}X)r}{1-X}.
$$
下界还用 $n\ge rM/H-1$ 及 $M\ge1.99G_0$。我们有
$$
                         1-D_d/n\le\sqrt X .                        \tag{4}
$$
若 $H\le6$，由 $D_d\ge2r-3$，左边至多 $X+0.013(1-X)$，且
$(\sqrt X-X)/(1-X)\ge1/(1+\exp(3))>0.013$。若 $H>6$，则
$2r+1\le n\le2r+2.01rX$，从而 $1-D_d/n\le(2.01rX+3)/(2r)<4.1X\le\sqrt X$。

在[行计数](03-discrete-high.md)中只取单格、去掉长度上限，并将首边标记的两项合并，恰得 $\binom n{D_d}$。恢复上限后，由可能超长的单格取并集界，损失至多
$(r+1)\binom{n-p}{D_d}$，按 (4) 相对损失至多 $(r+1)\exp(-t/2)$。另一方面，含 $l\ge1$ 个双格的项即使去掉单格上限，也至多为
$$
                 (r+1)^l z^l\binom{n-pl}{D_d-2l}.
$$
这是因为两种标记的组合数均不超过 $(r+1)^l$，剩下的二项式仍可按 Pascal 恒等式合并。对非零项有 $pl\le n$，按下降幂分解得
$$
 \begin{aligned}
 \frac{\binom{n-pl}{D_d-2l}}{\binom n{D_d}}
 &\le (D_d/n)^{2l}
   \left(\frac{n-D_d}{n-2l}\right)^{(p-2)l}\\
 &\le (3H)^{2l}\left(\frac{\sqrt X}{1-2/p}\right)^{(p-2)l}
 \le (3H)^{2l}\exp(-0.49tl).
 \end{aligned}
$$
最后用 $(1-2/p)^{-(p-2)}\le\exp(2)$。在 $z$ 中的 $p^2$ 与 $H^2$ 抵消，
$$
          (r+1)z(3H)^2\le1800r^3t^2\le\exp(0.322t).
$$
因此双格项的相对总和小于 $\exp(-0.16t)$。三个实际行与相应二项式的比都在 $1\pm\exp(-0.16t)$ 内。记 $\delta_0=\exp(-0.16t)$，则
$$
  R\le\frac{(1+\delta_0)^2}{(1-\delta_0)^2}
       \frac{D(D-1)}{(D+1)(D+2)}
   <(1+5\delta_0)(1-1.9/r)<1-1.8/r .
$$
用 $D\le2r+1,\ r\ge124,\ r\delta_0\le\exp(-0.06t)$ 即可。故 $G>1$，已经排除本段。

## 3　其余列的频率归一化

以下 $r>\exp(t/10)$。由 (3) 有
$$
 r>\exp(100),\qquad t\le r^{1/10},\qquad X\ge r^{-1/1000},
 \qquad \sigma=\frac1{\sqrt{rV}},\quad
 h=t\sigma<10^{-18},\quad c=M\sigma\le0.502h .                  \tag{5}
$$
例如 $h\le t\exp(-0.04995t)$。本节把频率写作 $x$，放
$\theta=x/t,\ \zeta=\mathrm i\theta,\ y=x/h$。微分时固定 $p,e,x$，点号表示 $t\partial_t$。在求导点将 $h,c$ **冻结**，即始终用同一 $y=x/h$ 及同一除数 $c$。

采用[格点反演](08-integral.md)第 2 节的 $T,Q,D,S_\pm,R_\pm,A_\pm$，其中 $D$ 在本节起表示判别式。设
$$
 F_d=T^m(A_+R_+^{r+d}-A_-R_-^{r+d})\exp(-rM\zeta),\qquad
 I_d(a)=\int_{|x|\le\pi p} F_d\exp(-\mathrm i a y)\,\frac{dy}{\sqrt{2\pi}} .
$$
积分按共轭对称取实值。积分区间和测度在微分时不变。定义
$$
 \begin{aligned}
 J&=I_0,\qquad B=(2I_0-I_{-1}-I_1)/c^2,\qquad L=(I_1-I_{-1})/(2c),\\
 \mathcal G(a)&=(k+1)c^2
 \left(\frac BJ-\frac{c^2}4\left(\frac BJ\right)^2+
                       \left(\frac LJ\right)^2\right).
 \end{aligned}
$$
于是 $\mathcal G(0)=G(n)$，$\mathcal G(H\sigma)=G(n+1)$。固定 $p,e$ 求导时，$\dot\lambda=2b\lambda$，$\dot{(M\zeta)}=-(\omega+eW)\zeta$。实际固定 $n$ 时，反演相位为 $-\mathrm i x(N+1)/p$，导数为零。用此相位代替 $-rM\zeta$ 时，对数导数增加 $-r(\omega+eW)\zeta$。故
$$
     2b\lambda G_\lambda(n)=
           \dot{\mathcal G}(0)+r\sigma(\omega+eW)\mathcal G'(0),   \tag{6}
$$
这里撇号为平移参数 $a$ 的导数。以下证明
$$
 \begin{array}{lll}
 |J(0)-1|<0.001,& |B(0)-1|<0.001,& |L(0)|<0.001,\\
 |\dot J(0)|<10G_0,&|\dot B(0)|<40G_0,&|\dot L(0)|<20G_0,\\
 |J^{(j)}(a)|<10,&|B^{(j)}(a)|<10,&|L^{(j)}(a)|<10
 \end{array}                                                       \tag{7}
$$
最后一行对 $j=1,2$ 及实 $a$ 成立。即使格距 $H$ 很大，一次长度移动在此坐标中的步长 $H\sigma=h/p$ 仍很小。

## 4　小频率的主根

给出所需解析界，便于核对[原有高列证明](03-recovery-short.md)中参数改变后的适用性。暂以撇号表示对 $\zeta$ 求导。置
$$
 G_\zeta=\frac{H}{1-X\exp(H\zeta)},\qquad
 \alpha_\zeta=\frac{t}{\exp(t(1-\zeta))-1},\qquad
 \eta_\zeta=\alpha_\zeta(t+\alpha_\zeta),\qquad
 b_\zeta=t/2-G_\zeta+\alpha_\zeta .
$$
下标 $\zeta$ 表示在移动点取值。对 $|\zeta|\le1/(8t)$，
$$
 \begin{gathered}
 |G_\zeta|\le1.001G_0,\quad |G_\zeta-H|\le1.001g,\quad
 |G_\zeta'|=|G_\zeta(G_\zeta-H)|\le1.003\omega,\\
 |\alpha_\zeta|\le1.2\alpha,\quad
 |\alpha_\zeta'|=|\eta_\zeta|\le1.21\eta,\quad |b_\zeta|\le1.01 b .
 \end{gathered}
$$
确实 $|H\zeta|\le1/80000$，且
$X|\exp(H\zeta)-1|/(1-X)\le1.001g|\zeta|<0.00013$。另有
$t\eta<10^{-100}\omega$。由 $(\log T)'=G_\zeta,\ (\log Q)'=G_\zeta-\alpha_\zeta$，
$$
       |T-1|,\ |Q-1|\le1.01G_0|\zeta|\le0.00014.
$$
取在原点为 1 的平方根。$D=e^2Q^2+(1-e^2)\exp(t\zeta)$ 满足 $|D-1|\le0.14$，从而 $|\sqrt D|>0.92$。写
$$
 \chi=eQ/\sqrt D,\qquad \Psi=\log(TS_+),\quad \Psi(0)=0 .
$$
则 $|\chi|\le1.1e,\ |1-\chi^2|\le1.33(1-e^2)$。由
$$
 \begin{aligned}
 \chi'&=-b_\zeta\chi(1-\chi^2),\qquad
 \Psi'=G_\zeta+t/2-b_\zeta\chi,\\
 \Psi''&=G_\zeta'+\chi(G_\zeta'-\eta_\zeta)+b_\zeta^2\chi(1-\chi^2)
 \end{aligned}
$$
得到 $|\chi-e|\le0.75t f|\zeta|,\ |\Psi''|\le4V$。其中 $\Psi'(0)=M,\ \Psi''(0)=V$。

以下取实 $\theta,\ |\theta|\le1/(100t)$，即 $h|y|\le0.01$。对 $\Psi''$ 作 Cauchy 系数估计并积分两次，得
$$
 |\Psi-M\zeta-V\zeta^2/2|\le8Vt|\zeta|^3,\qquad
 |\Psi-M\zeta|\le M|\zeta|\,h|y| .
$$
前式的常数可取 $4\cdot8/(6(1-0.08))<8$，后式用 $V\le t M$。因此
$$
 |\Psi|\le1.01 c |y|<0.006,\qquad
 |r(\Psi-M\zeta)+y^2/2|\le8h|y|^3,\quad
 \Re\,r(\Psi-M\zeta)\le-0.42 y^2 .
$$
记 $\phi(y)=\exp(-y^2/2),\ \psi(y)=\exp(-0.42y^2)$。主根对 $J$ 的被积式为
$$
         U=A\exp(r(\Psi-M\zeta)),\qquad
         A=T^m\frac{(1-\delta)S_++\delta}{\sqrt D},
$$
其中 $\delta\in[0,1]$ 是[有限格距振幅](08-integral.md)中的混合系数。这里 $|D-1|\le1.14t|\zeta|$，由根式得 $|S_+-1|\le t|\zeta|,\ |A-1|\le5t|\zeta|$。用指数线段积分，
$$
 |U|\le1.05\psi,\qquad
 |U-\phi|\le h(5|y|+8|y|^3)\psi .                                \tag{8}
$$

**主根的点导数。** 在固定 $x$ 下，令
$$
  D_T=\dot T/T=G_0-G_\zeta,\qquad D_Q=\dot Q/Q=D_T+\alpha_\zeta-\alpha .
$$
注意 $\exp(t\zeta)$ 不变。由 $G_\zeta''=G_\zeta'(2G_\zeta-H)$，$|2G_\zeta-H|\le1.001(G_0+g)$，及 $\eta_\zeta'=(t+2\alpha_\zeta)\eta_\zeta$，有
$$
 \begin{aligned}
 |D_T|&\le1.01\omega|\zeta|,& |D_T+\omega\zeta|&\le1.1G_0\omega|\zeta|^2,\\
 |D_Q|&\le1.02\omega|\zeta|,& |D_Q+W\zeta|&\le1.2G_0\omega|\zeta|^2 .
 \end{aligned}
$$
于是 $\dot\Psi=D_T+\chi D_Q$ 给出
$$
   |\dot\Psi|\le2.2M|\zeta|,\qquad
   |\dot\Psi-\dot{(M\zeta)}|\le3G_0V|\zeta|^2 .
$$
后式使用 $|\chi-e|\le0.75tf|\zeta|$ 和 $tf\le tV/b^2<0.005V$。又
$$
       \dot{\log S_\pm}=\pm\chi D_Q,\qquad
       \dot{\log\sqrt D}=\chi^2 D_Q,\qquad
       \dot\delta=\delta(1-\delta)(G_0-\alpha).
$$
故 $|\dot A|\le G_0$，其中 $\dot\delta$ 前的差为 $1-S_+$。合并有
$$
                 |\dot U|\le G_0(1+4y^2)\psi .                     \tag{9}
$$

主根对 $B,L$ 的被积式依次为 $UP,UZ$，其中
$$
             P=2(1-\cosh\Psi)/c^2,\qquad Z=\sinh\Psi/c .
$$
由 $|\Psi|<0.006,\ |\Psi-\mathrm i c y|\le c h y^2$，双曲函数级数给
$$
 \begin{aligned}
 |P|&\le1.1 y^2,& |Z|&\le1.1|y|,\\
 |P-y^2|&\le10h|y|^3,& |Z-\mathrm i y|&\le10h y^2,\\
 |\dot P|&\le6y^2,&|\dot Z|&\le3|y|.
 \end{aligned}                                                       \tag{10}
$$
具体可用 $|2(\cosh w-1)-w^2|\le0.085|w|^4,\ |\sinh w-w|\le0.17|w|^3$，点导数两式分别用 $2|\sinh\Psi|\,|\dot\Psi|/c^2$ 及 $|\cosh\Psi|\,|\dot\Psi|/c$。

## 5　次根和外弧

在第 4 节的小频率范围内，
$$
 1-|S_-/S_+|^2=\frac{4e\Re(\sqrt D\,\overline Q)}{|\sqrt D+eQ|^2}
          \ge2e/3 .
$$
又 $|TS_+|\le1$，故次根幂至多 $\exp(-(r-1)e/3)$。次根振幅 $T^mA_-$ 及其点导数的模分别不超过 3 和 $10G_0$，直接用上一节的两根点导数即可。相位导数为 $r(\omega+eW)\zeta$。用 $e\ge2/t$，即使计入三行组合的因子、两个平移矩和测度，小弧次根在 (7) 每项中的总贡献都小于
$$
                        r^{10}\exp(-r/(2t)) .
$$
这里 $c^{-2}\le rt^2,\ \sqrt{rV}\le\sqrt r\,t,\ |y|\le\sqrt r\,t$，各次根幂的对数导数模至多 $5rG_0$。用 (5) 即可吸收所有多项式因子。

当 $|\theta|\ge a_0=1/(100t)$，不分开两根。用[格点整行](08-integral.md)式 (4) 的非负系数，$\exp(\mathrm i x)$ 不动，$|Q|\le1$，且实频率下 $|D_T|\le2G_0,\ |D_Q|\le3G_0$。由 $|\theta H|\le\pi$ 及 $\omega\ge X$，
$$
  |F_d|+|\dot F_d|\le50r(G_0+|\theta|)|T|^{r-1},
  \qquad |T|^{-2}\ge1+0.4 X\theta^2 .
$$
取 $d_1=0.4X$。计入 $c^{-2}\le rt^2$、两个平移矩 $1+y^2\le1+rt^2\theta^2$ 和积分测度后，对 (7) 各量的外弧贡献至多
$$
 \begin{aligned}
 &r^{10}\int_{a_0}^\infty(1+\theta)^3
                    (1+d_1\theta^2)^{-(r-1)/2}\,d\theta\\
 &\qquad\le
 \frac{4r^{10}(100t+1/d_1)}{d_1(r-5)}
                 (1+d_1a_0^2)^{-(r-5)/2}
 \le r^{12}\exp(-\sqrt r).
 \end{aligned}
$$
第一步用 $(1+\theta)^3\le4(100t+1/d_1)\theta(1+d_1\theta^2)$。末步由
$$
 \frac{r-5}2\log(1+d_1a_0^2)\ge
     \frac{rX}{200000\,t^2}\ge\frac{r^{0.799}}{200000}\ge\sqrt r .
$$
这一步直接在 $\theta$ 上积分，不引入 $1/H$ 的上界。由 $r>\exp(100)$，两类误差均小于 $10^{-30}$。高斯近似在 $|y|>1/(100h)$ 外的 0 至 2 阶尾矩也小于 $10^{-30}$，可先提出 $\exp(-1/(40000 h^2))$。

## 6　积分和相邻长度误差

令 $\nu_j=\int_{\mathbb R}|y|^j\psi(y)\,dy/\sqrt{2\pi}$。由 $\nu_0=1/\sqrt{0.84}$，$\nu_1=2/(0.84\sqrt{2\pi})$ 和 $\nu_j=(j-1)\nu_{j-2}/0.84$，前六项依次小于
$$
                    1.1,\quad0.96,\quad1.31,\quad2.3,\quad4.7,\quad11 .
$$
由 (8)、(10)，对 $J,B,L$ 的主根分别用 $j=0,2,1$，与相应高斯项的积分差至多
$$
       h\big[1.1(5\nu_{j+1}+8\nu_{j+3})+10\nu_{j+1}\big]<150h .
$$
三个高斯项 $\phi,y^2\phi,\mathrm i y\phi$ 的全轴积分依次为 $1,1,0$。由 (9)、(10)，点导数的积分除以 $G_0$ 后，主根贡献分别至多
$$
  \nu_0+4\nu_2,\qquad
  1.1(\nu_2+4\nu_4)+6\cdot1.05\nu_2,\qquad
  1.1(\nu_1+4\nu_3)+3\cdot1.05\nu_1 .
$$
两个平移导数都只须将绝对值多乘 $|y|$ 或 $y^2$，主根积分均小于 6。加上第 5 节的误差即得 (7)。

在 $0\le a\le H\sigma$ 有 $J>0.998,\ |B|<1.01,\ |L|<0.002$。写 $b_1=B/J,\ l_1=L/J$，则 $|b_1|<1.02,\ |l_1|<0.003$。在 $a=0$ 还有
$$
 Z_0=b_1-c^2b_1^2/4+l_1^2>0.995,\qquad
 G(n)=(k+1)c^2 Z_0=\frac{k+1}r\frac{M^2}V Z_0>0 .
$$
这一步无须低值及相邻长度假设，定量下界见[格点短串第 7 节](08-integral.md)。下设 $G(n)\le0.8914$，于是 $(k+1)c^2<1$。对两个商直接求导并用 (7)，
$$
             |\dot{\mathcal G}(0)|<60G_0,\qquad
             |\mathcal G''(a)|<1000 .
$$
具体地 $|b_1'|<22,\ |l_1'|<11,\ |b_1''|<500,\ |l_1''|<250$，由 $B=J b_1,\ L=J l_1$ 逐阶求导即得。以上数值见[有理常数核验](two_structure_tail.py)。

若 $G(n+1)\ge G(n)$，由 Taylor 公式 $\mathcal G'(0)\ge-500H\sigma$。将此式代回 (6)，由 $r\sigma^2=1/V$ 及 $\omega+eW\le V$，
$$
       \lambda G_\lambda(n)>
       -\frac{60G_0+500H}{2b}\ge
       -\frac{60/t+560/p}{0.996}>-0.12 .
$$
这证明 (2)。

~~~sh
python -B -E -S -X utf8 two_structure_tail.py
~~~
