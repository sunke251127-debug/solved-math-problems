# 连续极限中无界倾斜参数的统一排除

2026-12-21 · [额外失效分支的必要条件](07-structure.md) · [大权重逐系数界](07-structure-pair.md) · [有理数检查](two_short.py)

## 1　结论

取[连续行](07-structure.md) $v=0$，四方向任意，$r=k$ 或 $k+1$，$s=r-1,r,r+1$，$m=s+1-r$。写 $G=G^0$，权重为 $\lambda$，并置
$$
 \alpha=\frac{t}{\exp t-1},\quad \eta=\alpha(t+\alpha),\quad
 e=(1+4\lambda\eta)^{-1/2},\quad b=t/2-1+\alpha,\quad f=e(1-e^2),
$$
$$
 M=1+t/2-be,\qquad V=1+e(1-\eta)+b^2 f,\qquad tu=rM.
$$
最后一个等式指定长度。点号表示固定 $e,r,s$，沿此式同时改变 $u,\lambda$，对 $\log t$ 求导。

**定理。** 若 $k\ge124,\ t\ge64,\ 0<\lambda\le100k^2,\ be\ge0.98$，则

* $r\le128t^3$ 时有 $G>1$。
* $r>128t^3$ 时有 $G>0$ 且 $|\dot G|<10G$。

第 7 节还证明 $G\le0.8914$ 时 $\dot G<0$。特别地，若 $G_u=0$ 且 $G\le0.8914$，则 $|\partial_tG|_e<0.14$，这里长度仍沿 $tu=rM$ 取值。又因 $\dot\lambda/\lambda=2b$，
$$
 G-\lambda G_\lambda \le G(1+10/(2b))<1.04.
$$
这与[新失效左端的斜率条件](07-structure.md)矛盾。全篇讨论连续行，不能直接代入有限 $p$ 的整数串长。

## 2　列号相对较小时的组合证明

设 $r\le128t^3$。由 $1-e\le2\lambda\eta$ 和 $M=2-\alpha+b(1-e)$，
$$
 1.9999<M<2.00001,\qquad u<r/31 .
$$
确实 $\eta<10^{-23}$，$t\lambda\eta\le100(128t^3)^2t^3 e^{-t}/(1-e^{-t})^2<10^{-5}$。此处及以下多项式乘负指数的界在 $t=64$ 检查，之后用对数导数递减。

令 $D=r+s$，在三行中暂时去掉单格长度为至多 1 的限制。将偏移 $d=-1,0,1$ 的行除以 $u^{D+2d}/(D+2d)!$，所得为 $Z_d=\sum_{0\le g<u} a_g(d)$，其中 $(q)_{\underline l}$ 表示下降幂，
$$
 a_g(d)=\binom{r+d-g}{g}(D+2d)_{\underline{2g}}
 (\lambda/u^2)^g(1-g/u)^{D+2d-2g}.
$$
这是[连续行积分](03-discrete-grid.md)去掉立方体上限后的单纯形体积。两邻行只需上界。中心的第 $g$ 项中，任一单格超过 1 的相对损失至多
$(1-1/(u-g))_+^{D-2g}\le\exp(-D/u)$，因为 $D>2u$。取并集界，实际中心归一后至少为 $(1-\epsilon)Z_0$，其中
$$
 \epsilon=r\exp(-0.99t),\qquad r\epsilon<10^{-12}.
$$

置 $A=130r^3t^2\exp(-0.977t)$。对 $1\le g<u$ 有
$$
 g a_g(d)\le A a_{g-1}(0),\qquad d=0,-1.                        \tag{1}
$$
两种二项式之比均至多 $r/g$。取 $x=(D+2d-2g)/(u-g+1)$，则 $x\ge(D-4)/u>0.977t$，$D+2d-2g>1.9r$。去掉二项式之比与 $\lambda$ 后，$d=0$ 时剩余至多
$(1+2/(1.9r))^2x^2\exp(-x)$。$d=-1$ 时阶乘比为
$(D-2g+2)_{\underline4}/(D(D-1))$，因而剩余至多
$$
 (1+4/(1.9r))^4 (u/(D-1))^2 x^4\exp(-x).
$$
用 $u/(D-1)\le 2.00001/((2-2/r)t)$ 与 $x^j e^{-x}$ 的递减性，两者都小于 $1.3t^2 e^{-0.977t}$，即得 (1)。逐次求和给
$$
 \sum_g g a_g(0)\le A Z_0,\qquad
 \sum_g g^2 a_g(d)\le (A+A^2)Z_0\quad(d=0,-1).
$$

对 $g>0$，将二项式写成乘积后，$\log a_g(d)$ 在 $[-1,1]$ 是凹函数。其在 0 的导数 $l_g$ 满足
$$
 2\log(1-g/u)\le l_g\le 4g/r+2\log(1-g/u)<0,
$$
因为来自两个下降幂的正项和至多 $(31/29+4/1.9)g/r$。若 $g\le u/2$，则 $|l_g|\le4g/u,\ e^{|l_g|}\le4$。故
$$
 a_g(-1)+a_g(1)-2a_g(0)\le 2a_g(0)(\cosh l_g-1)
                                  \le64(g/u)^2 a_g(0).
$$
若 $g>u/2$，只用 $a_g(1)\le a_g(0)$，差至多为 $4(g/u)^2a_g(-1)$。零项的差为零。相加得
$$
 \frac{Z_{-1}+Z_1}{2Z_0}\le1+\frac{34(A+A^2)}{u^2}<1+\frac{0.23}{r}.
$$
末项乘 $r$ 后的增量界随 $r$ 递增，代 $r=128t^3,\ t=64$ 即可。恢复各行尺度，由算术几何平均
$$
 R\le\frac{D(D-1)}{(D+1)(D+2)}
      \left(\frac{1+0.23/r}{1-\epsilon}\right)^2
 <(1-1.9/r)(1+0.49/r).
$$
由 $k+1\ge r$ 得第一项结论。

## 3　高列的积分与求导坐标

以下 $r>128t^3$。用[三行反演](03-window-high.md)在 $v=0$ 的连续版本。可直接对非负实轴的单格、自由格和双格取 Laplace 变换，依次为 $(1-\exp(-t))/t,\ 1/t,\ \lambda\exp(-t)$。三行有 $s+d+1$ 个自由格，铺砖行号 $r+d$，首边标记项在极限消失。除掉对 $d$ 成等比的正常数后，沿竖线的反演被积式如下。设 $x$ 为实积分变量，$w=\mathrm i x/t$，
$$
 T=(1-w)^{-1},\quad Q=T\frac{1-e^{-t+\mathrm i x}}{1-e^{-t}},\quad
 D=e^2Q^2+(1-e^2)e^{\mathrm i x},\quad S_\pm=\frac{e Q\pm\sqrt D}{1+e}.
$$
这里 $D$ 仅指根式。由二阶递推解得
$$
 F_d=T^m\frac{S_+(T S_+)^{r+d}-S_-(T S_-)^{r+d}}{\sqrt D}
                      \exp(-rMw).                                 \tag{2}
$$
根式为零时按整行多项式延拓。$F_d$ 的积分记 $I_d$，下文统一乘正归一常数。积分绝对收敛，$R=I_{-1}I_1/I_0^2$。

**求导时固定 $x$。** 在待估点取
$$
 h=\frac{t}{\sqrt{rV}}<1/90,\qquad y=x/h,\qquad c=\frac{M}{\sqrt{rV}}\le0.52h.
$$
积分测度是 $dy/\sqrt{2\pi}$。求导时冻结这一换元和 $c$，使它们只起常数作用。参数 $u,\lambda$ 随 $t$ 变化，$e$ 固定。定义
$$
 J=I_0,\quad B=(2I_0-I_{-1}-I_1)/c^2,\quad N=(I_1-I_{-1})/(2c).
$$
下面将证明
$$
 \begin{array}{lll}
 |J-1|<0.02,&|B-1|<0.09,&|N|<0.04,\\
 |\dot J|<1.2,&|\dot B|<6.2,&|\dot N|<3 .
 \end{array}                                                     \tag{3}
$$

## 4　主根在实积分弧的界

取 $|x|\le1/2$，从 0 处正根解析延拓。用
$$
 E=\frac{e Q}{\sqrt D},\quad F=E(1-E^2),\quad
 \Psi=\log(T S_+),\quad A=T^m\frac{1+E}{1+e},\quad
 U=A\exp(r(\Psi-Mw)).
$$
$Q$ 是截断指数分布的特征函数，故 $|Q|\le1$。又 $|Q|\ge|T|$。当 $x\ge0$ 时 $0\le\arg Q\le x$，所以 $Q^2$ 与 $\exp(\mathrm i x)$ 的夹角至多 $x$，负半轴由共轭给出。于是
$$
 |D|\ge\cos(1/4)/(1+1/128^2)>0.968,\quad
 |E|\le1.02e,\quad |F|\le1.055 f,\quad |1-3E^2|\le2.1 .
$$
最后一个界用 $|(1-e^2)e^{\mathrm i x}-2e^2 Q^2|\le1+e^2$。

撇号表示对 $w$ 微分，$\alpha_w=t/(\exp(t(1-w))-1),\ \eta_w=\alpha_w(t+\alpha_w),\ b_w=t/2-T+\alpha_w$。直接求导得
$$
 \begin{aligned}
 E'&=-b_w F,\qquad \Psi'=T+t/2-b_w E,\\
 \Psi''&=T^2+E(T^2-\eta_w)+b_w^2 F,\\
 \Psi'''&=2T^3(1+E)-E\eta_w'-3b_w(T^2-\eta_w)F-b_w^3 F(1-3E^2).
 \end{aligned}
$$
沿这段 $|\alpha_w|\le\alpha,\ |\eta_w|\le\eta<10^{-23},\ |\eta_w'|\le(t+2\alpha)\eta<10^{-20}$，$|b_w|\le1.001 b$。代入后得到
$$
 |\Psi''|\le1.11 V,\quad |\Psi'''|\le1.4tV,\quad
 |E-e|\le0.53|x|f,\qquad |A-1|\le |x|/4 .
$$
例如三阶项中无 $F$ 的部分至多 $0.07t(1+e(1-\eta))$，含 $F$ 部分除以 $tb^2 f$ 后上界为
$3\cdot1.001\cdot1.055(1+\eta)/(bt)+1.001^3\cdot1.055\cdot2.1/2$。又 $V\le tM$，因为 $f\le2(1-e)$ 且 $M=2-\alpha+b(1-e)$。利用 $\Psi(0)=0,\ \Psi'(0)=M,\ \Psi''(0)=V$，
$$
 |\Psi-Mw|\le0.56|x|M|w|,\qquad
 |r(\Psi-Mw)+y^2/2|\le0.24h|y|^3 .
$$
因 $h|y|\le1/2$，指数实部至多 $-0.38y^2$。沿指数线段积分，记 $\phi(y)=e^{-y^2/2}$，有
$$
                 |U-\phi|\le (h/4)(|y|+|y|^3)e^{-0.38y^2}.        \tag{4}
$$

固定 $x$ 求导有
$$
 \dot{\log T}=-wT,\quad L=\dot{\log Q}=-wT+\alpha_w-\alpha,\quad
 \dot\Psi=-wT+EL,\quad \dot E=FL,\quad \dot{(Mw)}=-(1+e-e\eta)w.
$$
因 $|\alpha_w-\alpha-\eta w|\le10^{-20}|w|^2$，有 $|\dot\Psi|\le1.02M|w|$ 及
$$
 |\dot\Psi-\dot{(Mw)}|
 \le (1+1.02 e+0.53t f+10^{-18})|w|^2\le1.10V|w|^2 .
$$
最后用 $0.53t\le1.10 b^2$。又 $|\dot A|\le3|w|$，故
$$
               |\dot U|\le1.10 y^2|U|+0.05h|y|e^{-0.38y^2}.       \tag{5}
$$

$J,B,N$ 的主根被积式依次为 $U,UP,UZ$，其中
$$
 P=2(1-\cosh\Psi)/c^2,\qquad Z=\sinh\Psi/c .
$$
有 $|\Psi|\le0.67|x|<0.34$。从双曲函数级数分别保留二次和一次项，余项至多为 $0.085|\Psi|^4$（对两倍余弦）及 $0.17|\Psi|^3$。代入上面的一阶近似，有
$$
 \begin{aligned}
 |P-y^2|&\le1.4h|y|^3,& |Z-\mathrm i y|&\le0.65h y^2,\\
 |\dot P|&\le2.04y^2(1+0.65h|y|),& |\dot Z|&\le1.1|y|.
 \end{aligned}                                                     \tag{6}
$$

## 5　次根与外弧

在 $|x|\le1/2$，$\Re E\ge(1-0.53/2)e$，故
$$
 1-\left|\frac{S_-}{S_+}\right|^2
       =\frac{4\Re E}{|1+E|^2}\ge2e/3 .
$$
$|T S_+|\le1$。次根的振幅为 $T^m(E-1)/(1+e)$，绝对值不超过 3。由 $S_-S_+=-(1-e)\exp(\mathrm i x)/(1+e)$ 得 $\dot S_-/S_-=-EL$，故三行次根及其点导数都不超过 $30r\exp(-(r-1)e/3)$。又 $be\ge0.98$ 蕴含 $e>1/t$。

在 $|x|\ge1/2$ 用整行，不分别微分两根。置 $\theta=x/t$，有 $|T|=(1+\theta^2)^{-1/2}$。在 (2) 中抽出 $T^{r+d+m}$ 及相位，余下是 $Q$ 和 $\exp(\mathrm i x)$ 的非负系数铺砖多项式。固定 $e$ 时系数不变，系数和为 $1-(-(1-e)/(1+e))^{r+d+1}\le2$，次数不超过 $r+1$。又 $|\dot T/T|\le1,\ |\dot Q|\le1.001$，后者用 $|\alpha_w|\le\alpha$。故
$$
           |F_d|+|\dot F_d|\le20r(1+|\theta|)|T|^{r-1}.
$$
同一估计在参数点的小邻域给出可积控制，准许对积分求导。取 $a=1/(2t)$，则
$$
 \int_a^\infty(1+\theta)(1+\theta^2)^{-(r-1)/2}\,d\theta
 \le\frac{1+1/a}{r-3}(1+a^2)^{-(r-3)/2}
 \le\frac{1+1/a}{r-3}\exp(-r/(9t^2)).
$$
使用 $V\le tM\le t^2,\ c^{-2}\le rt^2,\ dy=\sqrt{rV}\,d\theta$，把三行合并、测度和常数全部计入后，次根与外弧对 (3) 每个量的贡献分别至多 $r^8\exp(-r/(9t^2))$。确实次根区间的 $\theta$ 长度至多 $1/t$，次根指数也更小。令 $R_*=r/t^2\ge128t$，则 $\log r\le R_*/400$，在起点直接验算，以后先对 $r$、再沿 $r=128t^3$ 用导数比较。因此各项小于 $10^{-40}$。被截去的三个高斯主项的尾从 $|y|\ge45$ 起，同样小于 $10^{-40}$，可先提出 $\exp(-45^2/4)$。

## 6　把余量积分并还原相邻比

记 $\mu_i,\nu_i$ 为 $|y|^i$ 分别乘 $\phi(y)$ 和 $\exp(-0.38y^2)$ 后对 $dy/\sqrt{2\pi}$ 的全轴积分。用 $\mu_0=1,\ \mu_1<0.8,\ \nu_0<1.15,\ \nu_1<1.06$，以后各由前两阶乘 $i-1$ 或 $(i-1)/0.76$ 得到。记
$$
 \delta_i=(\nu_{i+1}+\nu_{i+3})/360,\quad
 X_i=\mu_i+\delta_i,\quad Y_i=1.10 X_{i+2}+0.05\nu_{i+1}/90 .
$$
由 (4)、(5) 得主弧上 $|U|,|\dot U|$ 的第 $i$ 阶绝对矩上界 $X_i,Y_i$。因此 (3) 中第一行左侧依次至多为
$$
 \delta_0,\qquad \delta_2+1.4X_3/90,\qquad
 \delta_1+0.65X_2/90
$$
再各加 $10^{-4}$，其中 $\mathrm i y\phi$ 的对称积分为零。第二行由 (6) 及乘积求导，依次用
$$
 Y_0,\qquad Y_2+1.4Y_3/90+2.04(X_2+0.65X_3/90),\qquad
 Y_1+0.65Y_2/90+1.1X_1
$$
并加相同余量。由[有理数复核](verification/two_short.txt)得到 (3)。

最后 $a=B/J,\ d=N/J$ 满足
$$
 G=(k+1)c^2 Z_0,\qquad Z_0=a-c^2a^2/4+d^2 .
$$
由 (3) 有 $Z_0>0.89$，$|\dot Z_0|\le|\dot a|+2|d||\dot d|<8.2$。这里 $c$ 在求导中冻结，恒等式对这一个固定缩放在整个邻域都成立。故 $|\dot G|/G<10$，定理得证。

## 7　低值驻点处权重导数严格为负

还有一个加强。若 $G\le0.8914$，则 $\dot G<0$，故在 $G_u=0$ 时 $\partial_\lambda G<0$。这个符号用于判断跨模式长度的竞争。

由第 2 节，只需考虑 $r>128t^3$。在第 6 节的恒等式中，$c^2=M^2/(rV)$，$k+1\ge r$。因此
$$
 M^2/V<1.002,\qquad M/V<0.502,\qquad V>3.99,\qquad h<1/180.
$$
以下写
$$
 A_0=1+e-e\eta,\quad L=A_0/M,\qquad
 B_0=(1+e-(1-\eta)bf-e(t+2\alpha)\eta/2)/V .
$$
于是 $B_0<0.503L,\ |B_0|<1.07L$。前者由 $M/V$ 的界，后者还用 $bf/V\le1/b,\ M/b\le1+2/31$。$\dot A$ 仍表示第 4 节中振幅的导数。

**保留导数的首项。** 在 $|x|\le1/2$ 上有
$$
 \left|\dot\Psi+A_0w+B_0 V w^2\right|\le 2.12 V |w|^3,\qquad
 \left|\dot\Psi+A_0w\right|\le0.17 A_0 |w|\,|x|.                 \tag{7}
$$
确实
$$
 \dot\Psi=-(1+E)wT+E(\alpha_w-\alpha),\quad
 \alpha_w=\alpha+\eta w+(t+2\alpha)\eta w^2/2+O(10^{-18}|w|^3).
$$
最后余项绝对常数可取 1，由 $\alpha_w'''=\eta_w((t+2\alpha_w)^2+2\eta_w)$ 在此弧的上界可得。由 $E'=-b_w F$ 有 $|E''|\le2.24 b^2 f$，故 $|E-e+bfw|\le1.12 b^2f |w|^2$。再用 $T=1+w+w^2T$，首式余项除以 $|w|^3$ 至多
$2.1+1.06bf+1.12b^2f\le2.12V$。第二式则用 $|E-e|\le0.53 f|x|$ 和 $f/(1+e)\le1/4$。

由于 $M/t\le0.516$，结合 (4) 及 $|A|\le1.11$，有
$$
 \big|\dot U-B_0y^2\phi\big|
 \le Lh(1.6|y|+1.6|y|^3+0.27|y|^5)\exp(-0.38y^2).
$$
这里指数导数的余项至多 $2.12(h/t)|y|^3$，振幅导数至多 $3(h/t)|y|$。利用 (6) 的双曲正弦估计及 (7)，得到
$$
          |\dot P+2Ly^2|\le1.76L h|y|^3,\qquad
          |\dot Z|\le1.16L|y|.
$$

**积分后保留符号。** 将第 6 节 $\delta_i$ 分母 360 换为 720，并以新 $\delta_i$ 定义 $X_i$。写
$$
 W_i=(1.6\nu_{i+1}+1.6\nu_{i+3}+0.27\nu_{i+5})/180,\qquad
 T_i=W_i+1.07\mu_{i+2}.
$$
第 5 节的尾部除以 $L$ 仍然小于 $10^{-4}$，因为 $1/L\le t<r$，把 $r^8$ 换成 $r^9$ 即可。归一误差
$$
 \frac{|\dot J-B_0|}{L},\qquad
 \frac{|\dot B-3B_0+2L|}{L},\qquad \frac{|\dot N|}{L}
$$
依次由以下三项再各加 $10^{-4}$ 控制，
$$
 W_0,\quad W_2+(1.4T_3+1.76X_3)/180+2\delta_2,\quad
 T_1+0.65T_2/180+1.16X_1 .
$$
它们分别小于 $0.057,0.46,2.8$。同理 $|J-1|<0.006,\ |B-1|<0.038,\ |N|<0.015$。写 $a=B/J,\ d=N/J$，有 $|a-1|<0.045,\ |d|<0.016$。故
$$
 \frac{J\dot a}L
 <2\cdot0.503-2+0.46+1.07\cdot0.045+1.045\cdot0.057,\qquad
 |\dot d|/L<2.84.
$$
因此 $\dot a/L<-0.41$。由 $1-c^2a/2>0.999$，得到 $\dot Z_0/L<-0.31$。与第 6 节相同地冻结 $c$，即得严格负号。[有理常数检验](two_short.py)也覆盖了本节。
