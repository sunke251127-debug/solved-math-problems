# 格点中段到第 34 列

2026-12-21 · [第 88 列起](09-mid.md) · [主次根公式](09-long-roots.md) · [高权重配对](09-pair.md) · [有理核验](mid_finite_34.py) · [记录](verification/mid_finite_34.txt)

**定理。** 取四方向任意合法中心。实际模式和权重满足
$$
 p\ge25,\qquad k\ge34,\qquad r/2\le u=(n-\epsilon)/p\le3r/4,\qquad
 \lambda=z/p^2\ge50 ,
$$
则 $G_{n,k}>D_k(\lambda)$。由单调性也严格高于 $P\le p,\ K\le k$ 的 $D_K(z/P^2)$。

[中段旧界](09-mid.md)及[高权重配对](09-pair.md)已经覆盖 $k\ge88$ 或 $\lambda\ge100 k^2$。下文只需
$$
                   34\le k\le87,\qquad 50\le\lambda\le100k^2.
$$

## 1　倾斜与比较

沿用[长串两根页](09-long-roots.md)的 $a=t/2,H=t/p,g,G_0,\omega,\phi,F,b,c,L,d,\sigma,e,y,M,V$，
$$
 \begin{gathered}
 g=H/(\exp H-1),\quad G_0=H+g,\quad \omega=gG_0,\quad
 \phi=\sinh(a)/a,\quad F=g\phi,\quad b=a\coth a-G_0,\quad c=\omega-\phi^{-2},\\
 L=b^2+c,\quad d=F/(2\sqrt\lambda)=\sinh\sigma,\quad
 e=\tanh\sigma,\quad y=re,\quad M=G_0+a-be,\quad
 V=\omega+e(L-b^2e^2).
 \end{gathered}
$$
此处将倾斜方程中的 $\mu_r$ 换为 $(r+1)e$，即
$$
                    2a(u-r/2)+(r+1)be=sG_0 .                     \tag{1}
$$
存在 $1.72<a<9.25$ 的解。左端点用 $e\le\phi/\sqrt{200}$ 和 $b\le a\coth a-1$，得左侧小于 $r-1$。右端点用 $\lambda\le(10\cdot88)^2$，$F$ 下界、$G_0$ 上界都在 $p=25$ 取值，给 $be>G_0$。取该区间内的一个解，故
$$
 be\le G_0,\quad H\le.74,\quad 34\le r\le88,\quad
 1/r\le20d/F,\quad 0<e<.41 .
$$
末式可用[中段旧界](09-mid.md)第 3 节的参数盒，$a\le1.76$ 用 $\phi/\sqrt{200}$。本次程序还重新检验末式。

写 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$。设
$$
 U=(r+2)d/F,\qquad E=\exp(-2U),\qquad \delta=.97(\coth U-1).
$$
由[连续页参考比较](07-derivative-middle.md)式 (3)，其中 $k\ge34$ 时两个常数可取 $.97$，
$$
 \sqrt{1-D_k(\lambda)/(k+1)}\ge
     \max\big(\sqrt{.97}\coth U,\ 1-.51/r+\delta\big).            \tag{2}
$$
只须证明 $\sqrt R$ 小于右侧。

## 2　$y\le1$ 时的下降幂核

此时 $e\le1/34,\ d\le1.001e,\ F\le20.02$。$a\le1.8$ 时用 $e\le1/34$ 可排除 (1)，$a=6$ 时 $g\phi>20.02$，因 $aF'/F=b>0$，故 $1.8<a<6$。采用[格点核](08-mid.md)第 3 节的 $K_q$。记 $\beta_q=(\log K_q)'(0)$。与该页的矩形和比较相同，令
$$
 B_0=H/\omega,\quad B_1=B_0+1/g,\quad \kappa=\frac{33/34}{(G_0+4/34)^2},
 \qquad \chi=\frac1{2\omega(1-\sqrt{2/34}/g)} .
$$
则 $0\le s\beta_0\le B_0,\ s|\beta_{\pm1}|\le B_1$。$|v|\le4$ 时 $(\log K_q)''\le-\kappa/s$，且 $B_1<4\kappa$，故
$$
 \|K_q\|_\infty\le\exp(B_1^2/(68\kappa)),\qquad
 K_0(v)\ge1+\beta_0v-\chi v^2/s .
$$
后式仍用 $\sum_{\nu=0}^{s-1}(sG_0-H\nu)^{-2}\le1/(s\omega)$ 和 $|v|\le\sqrt{2s}$ 的对数展开，其余范围右侧非正。

用 $C_i$ 表示单格质量 $F$ 的倾斜铺砖质量。令 $J$ 为中心行不计首边标记的核期望。此时 $v=(r+1)be+t(X-r/2)$，$X$ 是倾斜铺砖的耗时。均值与方差满足
$$
 \mathbb Ev=b((r+1)e-\mu_r),\qquad
 \operatorname{Var}v\le(c+2b^2)\mu_r.
$$
按[连续页第 2 节](07-derivative-middle.md)，单格数均值 $\mu_r$ 由两根给出，其中 $(r+1)\sigma\le34/33$，故 $\mu_r\le1.4$，$|\mu_r-(r+1)e|\le1.031$。用 $b_c=a\coth a-1,\ A=1.031 b_c$。在 $a\le2.52$ 时取
$$
          J\ge 1-\frac{B_0 A+\chi\big(1.4(1+2b_c^2)+A^2\big)}{34}.
$$

在 $a\ge2.52$ 时只保留最少单格数的贡献。若 $r$ 奇，恰有一个单格的概率为 $(r+1)\sinh\sigma\cosh\sigma/\sinh((r+1)\sigma)>.84$。这部分 $v$ 的方差为 $c$，均值的绝对值至多为 $b_c$。若 $r$ 偶，全为双格的概率为 $\cosh\sigma/\cosh((r+1)\sigma)>.63$，且 $v=(r+1)be\in[0,A]$。故
$$
 J\ge
 \begin{cases}
 .84(1-(B_0b_c+\chi(1+b_c^2))/34),&r\ \text{奇},\\
 .63(1-\chi A^2/34),&r\ \text{偶}.
 \end{cases}
$$

对 $i=r\pm1$ 有 $C_{i-1}/C_i\le(2d/F)\coth(i\sigma)$ 且 $d\coth(i\sigma)\le1.45/r$，后者用 $\coth^2 x\le1+x^{-2}$。故首边项将邻行质量放大至多
$$
 L_p=1+\frac{2(\exp H-1)}{1-\exp(-2a)}\frac{1.45}{34}.
$$
由[格点核展开](08-mid.md)式 (6)，前置因子的相邻比小于 1，$\sqrt{C_{r-1}C_{r+1}}/C_r$ 在奇行不超过 $1.001\coth y$、偶行不超过 1。因 $U\le1.06y/F,\ F>1.06$，$\coth y\tanh(1.06y/F)$ 对 $y$ 递增，故
$$
 \frac{\sqrt R\,\tanh U}{\sqrt{.97}}\le
 \frac{1.001 L_p\exp(B_1^2/(68\kappa))\tanh(1.06/F)}{\sqrt{.97} J}
 \begin{cases}
 1.314,&r\ \text{奇},\\
 1,&r\ \text{偶}
 \end{cases}
 <1 .
$$
最后一步将 $[1.8,6]$ 按 $1/25$ 分格。每格用 $a$ 的右端给 $b_c,H$ 上界、左端给 $\phi$ 下界，$H$ 上界用 $p=25$，从而 $g,\omega$ 下界和 $G_0$ 上界也得到。$a\le2.52$ 时两种奇偶都可用 $1.314$。将 $J$ 的下界减去其余因子，105 格的最小余量大于 $.056$。

## 3　$y\ge1$ 时的两根积分

取[长串两根页](09-long-roots.md)第 2 节的 $T,S,\Psi,\Psi_-,A,A^-,I_q$，$x=\theta\sqrt{rV},\ w=\theta\sqrt r,\ \ell=s+1-r$。这些反演公式对任意正倾斜都成立。仍有 $R=I_{-1}I_1/I_0^2$，且
$$
 Z=\int\Re A\,dx,\qquad
 \Delta_0=\frac{rV}{M^2}\int_0^{x_0}\Re(A(1-\cosh\Psi))\,dx ,
$$
其中 $x_0=3$ 或 4。设 $\mathcal B$ 是主根余弧 $\int_{x>x_0}|A|\exp(|\Re\Psi|)\,dx$ 的上界。设
$$
 \mathcal S=\max_{q=-1,0,1}\int|A^-\exp(q\Psi_-)|\,dx.
$$
下面给出 $\mathcal S\le.93E$ 和 $Z>1.04$。于是按 (2) 只需
$$
 \frac{M^2}V\Delta_0-.51Z+
       r\left(\frac{2E}{1-E}(.97Z-.93)-2\mathcal B\right)>0.      \tag{3}
$$
确实，$(1-.51/r+\delta)I_0-(I_{-1}+I_1)/2$ 乘 $r$ 后，主根中的余弧损失至多 $2r\mathcal B$，余下的 $\delta Z-(2+\delta)\mathcal S$ 至少为 $2E(.97Z-.93)/(1-E)$。再用算术几何平均即得结论。

## 4　相位和模的加强

令 $Y$ 为倾斜单格，$\mathbb EY=-b,\ \mathbb E Y^2=L,\ z_1=\mathbb E\exp(\mathrm i\theta Y)$，写
$$
 S=\operatorname{arsinh}(d z_1),\quad \gamma=\sigma-\Re S,\quad
 B=e/\sqrt{1-2e^2},\qquad D_a=a^3\exp(-a)/(pF).
$$
全弧上保留[中段第 3 节](09-mid.md)的界
$$
 e(1-d^2)(1-\Re z_1)\le\gamma\le B L\theta^2/2,\qquad
 \left|\frac{\cosh\sigma}{\cosh S}\right|\le
       \min((1-2e^2)^{-1/2},\exp(B^2L\theta^2)).
$$
在 $x\le x_0$ 上，程序检验 $a\theta\le\pi$，以下使用这一条件。

**单格三次矩。** 单格的第三中心矩为
$$
        \kappa_3=\omega(G_0+g)-2a\coth(a)/\phi^2 .
$$
将单格的有限等比和取对数后三次求导即得。$\kappa_3>0$，因为 $2a\coth(a)/\phi^2\le2(1+a^2/3)/(1+a^2/6)^2$，后者在 $1.72$ 已小于 $2\omega(.74)$，这里 $\omega(.74)$ 指 $H=.74$ 处的值。置
$$
             P_3=b^3+3bc-\kappa_3+D_a,\qquad P_-=(b^3+3bc-\omega(G_0+g))_+ .
$$
把耗时格点 $Y$ 与 $-Y$ 配对，剩下 $Y=a$。对每对正格点 $v$，负格点多出的质量是 $2\sinh(v)/(pF)$，乘 $v^3$ 求和恰为 $P_3$。故 $P_-\le P_3\le aL$。在 $0\le v\le a$ 用 $\sin(\theta v)\ge(v/a)\sin(\theta a)$，可得 $\Im z_1\le-(b/a)\sin(\theta a)\le0$。在每对上对 $w-\sin w$ 用三次上界及五次下界，余下单点的三次损失至多 $D_a\theta^3/6$，所以
$$
 (P_-(1-\pi^2/20)-D_a)\theta^3/6
       \le\Im z_1+b\theta\le P_3\theta^3/6.                        \tag{4}
$$

**相位。** 写 $S=u_1+\mathrm i v_1$。由 $\sin v_1=d\Im z_1/\cosh u_1$ 有 $v_1\le e\Im z_1$。因此
$$
 -C_a\theta^3\le\Im S+be\theta\le C_b\theta^3,\qquad
 \begin{aligned}
 6C_a={}&\big(eD_a+(3e^3+B^3+3B^5)L^{3/2}
                   -eP_-(1-\pi^2/20)\big)_+,\\
 6C_b={}&eP_3.
 \end{aligned}
$$
左界用[中段第 3 节](09-mid.md)中 $\operatorname{arsinh}$ 在 $z_1=1$ 的二次展开，将单格虚部替换成 (4)。

若 $L\theta^2\le2$，则 $\Re z_1\ge0$，$0\le u_1\le\sigma$。令 $m_3=(b-P_3\theta^2/6)_+$。因 $\tanh v\ge ev/\sigma$ 对 $0\le v\le\sigma$ 成立，
$$
 \log\frac{\cosh\sigma}{\cosh u_1}\ge e\gamma/2,\qquad
 -\Im z_1\ge m_3\theta .
$$
再用 $\arcsin z\ge z+z^3/6$（$0\le z<1$）和
$\gamma\ge e(1-d^2)L\theta^2(1-a^2\theta^2/12)/2$，可将 $C_b$ 减去下量后取正部，
$$
 e^3m_3\big((1-d^2)L(1-a^2\theta^2/12)/4+m_3^2/6\big).
$$
最后，对 $v=|\Re z_1|$ 有
$$
 |\arg\cosh S|\le\frac{d^2v|\Im z_1|}{1-d^2+2d^2v^2}
                   \le e^2\sqrt L\,\theta ,
$$
因为 $\cosh^2 S=1+d^2 z_1^2$，且 $d^2<1/3$ 使分式对 $v$ 递增。

**模。** 在 $L\theta^2\le2$ 时，
$$
 u_1=\operatorname{arsinh}(d\Re z_1/\cos v_1)
       \ge\operatorname{arsinh}(d\Re z_1)+
                 \tfrac12 e^3\Re z_1(\Im z_1)^2 .
$$
事实上自变量中的 $\Re z_1/\cos v_1\le1$，故对该变量求导至少为 $e$，并有 $1/\cos v_1-1\ge\sin^2 v_1/2$。第一项用凹性下界 $\sigma\Re z_1$，或在 1 处的 Taylor 下界，得到
$$
 \begin{aligned}
 \gamma&\le\frac{\theta^2}2
      \big(eL(1+\chi)-e^3(1-L\theta^2/2)m_3^2\big),\\
 \chi&=\min\big(e^2/(3(1-e^2)),\, d^3 L\theta^2/(4e)\big).
 \end{aligned}                                                     \tag{5}
$$
这里 $\sigma/e\le1+e^2/(3(1-e^2))$，Taylor 下界使用二阶导数模至多 $d^3$。

## 5　主弧核验

以下先写实际参数上的界。第 7 节说明参数盒及分组外包。记
$$
 q=1/r,\quad h=\sqrt{q/V},\quad
 X=\omega/V,\quad Y_*=eL/V,\quad D=ah,\quad
 J_*=\frac{1-d^2}{1-e^2b^2/L},\qquad L_*=(1-2e^2)^{-1/2}.
$$
仍令 $A_0,A_1$ 为 $A$ 两份各自的模下界与上界，$A_2$ 为各模乘 $\exp(|\Re\Psi|)$ 的上界。

**模的下界。** 用 $|T|\ge\exp(-\omega\theta^2/2)$ 及 $|\cosh\sigma/\cosh S|\ge1$，各模至少为
$|T|^{r+2}\exp(-(r+1)\gamma)$。取 $A_0=\exp(-X_1 x^2/2)$，其中
$$
 X_1=1+2q+(1+q)Y_* R_1,\qquad
 R_1=\begin{cases}
 \chi+e^2(1-(1-L\theta^2/2)m_3^2/b^2),&x\le2,\\
 e^2/(3(1-e^2))+e^2,&x>2,\ L\theta^2\le2,\\
 L_*-1+e^2,&\text{其余}.
 \end{cases}
$$
首行用 (5) 及 $L\theta^2\le2$（程序对 $x\le2$ 验证），并将 $P_3$ 放大为 $aL$。第二行用 $\gamma\le\sigma L\theta^2/2$。末行用 $\gamma\le BL\theta^2/2$。三行均由 $V=\omega+eL-e^3b^2$ 展开，第一行还用了 $b^2\le L$。

**模的上界。** 令
$$
 \begin{aligned}
 C&=\min\big(L_*,\exp(qeY_*L_*^2 x^2)\big),\\
 W(X)&=\frac{X(1-H^2h^2x^2/12)}{1+qX x^2/2}
                 +(1-X)J_*(1-D^2x^2/12),\\
 A_1&=C\exp(-W(X)x^2/2),\qquad A_2=C\exp(-(1-q)W(X)x^2/2).
 \end{aligned}
$$
$C$ 控制双曲函数比。其余部分由 $|\Re\Psi|=-\log|T|+\gamma$、$\log(1+v)\ge v/(1+v/2)$、$\operatorname{sinc}^2 v\ge1-v^2/3$ 和上节的 $\gamma$ 下界得到。$W$ 关于 $X$ 凹，区间下界可取两端的最小值。

**相位与积分。** 采用[长串两根页第 4 节](09-long-roots.md)的相位及积分公式。由于 (1)，该页式 (5) 的 $\mu_r-(r+1)e$ 在相位中正好替换为 0。取 $k_1=\omega(G_0+g)/6,\ k_5=G_0^3/5$，
$$
 \begin{aligned}
 P&=hx\left(g+e^2\sqrt L+
     \frac{x^2}{V}\left((1+q)C_b-(k_1-k_5\theta^2)_+\right)_+\right),\\
 P_j&=hx\left((j(a-be)-g+e^2\sqrt L)_+
     +\frac{x^2}V\big((1+2q)k_1+(1+q)C_a\big)\right),\qquad j=0,1,\\
 T_0&=1-h^2(k_1+C_a)x^2/M,\quad T_1=1+h^2C_b x^2/M,\quad d_m=Mh,\\
 d_\xi&=(1+(L'-1+e^2)Y_*)\sqrt{qV}/M .
 \end{aligned}
$$
在 $L\theta^2\le2$ 时取 $L'=1+e^2/(3(1-e^2))$，否则取 $L'=L_*$。这是因为 $|\Re\Psi|\le(\omega+eL'L)\theta^2/2$。上式给两份相位 $-P_j\le\zeta_j\le P$ 以及 $M\theta T_0\le\Im\Psi\le M\theta T_1$。以这些量代入该页的 $Z_0$ 和 $\Delta$ 被积函数下界。在 $[0,x_0]$ 按 $1/128$ 等分取区间下和，$Z$ 的主弧上界用 $A_1$ 上和。

## 6　主根余弧与次根

**主根余弧。** 记 $g_1(w)=(1+w^2/34)^{-16}$。先取 $a\theta\le3\pi/2$，则 $H\theta\le3\pi/25$，$|T|^{r-1}\le g_1(x\sqrt{.975X})$。若 $a\theta\le\pi$，则
$$
 1-\Re z_1\ge \tfrac12 L\theta^2\operatorname{sinc}^2(a\theta/2)
   \ge \tfrac12 L\theta^2 f(Dx),\qquad
 f(v)=
 \begin{cases}
 \max(.4,\,1-v^2/12+v^4/360-v^6/20160),&0\le v\le3.14,\\
 .4,&v>3.14 .
 \end{cases}
$$
这里 $f$ 非增，首式对每一个格点用 $\operatorname{sinc}$ 的单调性。若 $\pi\le a\theta\le3\pi/2$，则 $\Re z_1\le0$，见[中段旧界](09-mid.md)第 4 节的第 2 段，其中用 $9\pi^2/(2p^2)<3.44/(p+3.44)$ 即可。故 $\gamma\ge\sigma$。

因此在 $x\in[x_0,23]$、$a\theta\le3\pi/2$ 的部分，主根乘 $\exp(|\Re\Psi|)$ 的模至多为
$$
 L_* g_1(x\sqrt{.975X})\,
 \exp\big(-\tfrac12(1-q)J_*(1-X)x^2 f(Dx)\big).                 \tag{6}
$$
当 $Dx>3.14$ 时，还须与把末尾指数换为 $-(1-q)y$ 的式子取大。对 $X$ 取上界时，(6) 对 $X$ 的对数为凸函数，故用两个端点。按 $1/16$ 等分，$f$ 取右端，平方因子取左端。$x\ge23$ 的部分只用 $L_*g_1(x\sqrt{.975X})$。

再取 $a\theta\ge3\pi/2$。若 $H\theta\le1$，令 $v=.95\theta\sqrt{r\omega}$，下端至少为 $.95(3\pi/2)/\sqrt{A}$，其中 $A=a^2 q/\omega$。若 $H\theta>1$，令 $v=.63\theta\sqrt{r\omega}$，下端至少为 $.63(25/2)/\sqrt A$。两段都用 $|T|^{r-1}\le g_1(v)$，将 $L_*g_1$ 积分并乘 $dx/dv$。所有 $g_1$ 尾积分均用
$$
              \int_c^\infty g_1(v)\,dv\le\frac{34}{30c}(1+c^2/34)^{-15}.
$$
以上各段相加即为 $\mathcal B$，也控制 $Z$ 余弧绝对值。

**次根。** 用[中段旧界式 (3)](09-mid.md)，有
$$
 \frac{\mathcal S}{E}\le
 \left(1+\frac{2\nu e}{1-e}\right)L_*\sqrt V
 \int |T|^{r-1}\exp\big(2U-r(\sigma+\Re S)\big)\,dw .           \tag{7}
$$
在 $0\le w\le18$ 按 $1/8$ 分格，用
$$
 \begin{gathered}
 k=\max(.4,1-H^2 q w^2/12),\qquad
 |T|^{r-1}\le g_1(w\sqrt{\omega k}),\\
 c_0=\cos(\min(\pi,w\sqrt{Lq})),\qquad
 f_0=\max(0,1+\min(c_0,c_0 L_*),(1-d^2)(1+c_0)),\\
 2U-r(\sigma+\Re S)\le\min\left(\frac{2(r+2)}{\sqrt{200}},
                  y\left(\frac{2+4q}{F\sqrt{1-e^2}}-f_0\right)\right).
 \end{gathered}
$$
这里对 $\Re z_1$ 的余弦界和 $\sigma+\Re S\ge ef_0$ 见[中段旧界](09-mid.md)第 5 节，$w\sqrt{Lq}>\pi$ 时直接取 $c_0=-1$。余弦下界用[连续页脚本](two_derivative_middle.py)的十次多项式。$w\ge18$ 用 $k=.4$、$2U\le180/\sqrt{200}$ 及 $V\le1+.41(9.25)^2$，前因子中的 $\nu$ 放大到 1，积分 $g_1$ 即可。

## 7　参数外包和记录

[程序](mid_finite_34.py)用标准库有理数及[原有初等函数外包](two_derivative_middle.py)。下标 $-,+$ 表示一个盒内的下端和上端。

1. 主根对 $(a,1/p,e)$ 在 $[1.72,9.25]\times[0,.04]\times[0,.412]$ 上按 $1/25,1/100,1/250$ 分格，端格截到范围。由 $H=2a/p$，$g,\omega$ 递减，$G_0,\phi,a\coth a$ 递增，先夹住 $b,c,L,F$。$e$ 的上下端按下式缩小，$r_0=34,r_1=88$。
   $$
    \max\left(\frac1{r_1},\frac{F_-}{\sqrt{F_-^2+(20r_1)^2}}\right)
      \le e\le \min\left(\frac{G_{0,+}}{b_-},
                   \frac{F_+}{\sqrt{F_+^2+200}}\right),\qquad
    q\le\min(1/r_0,e_+,20d_+/F_-).
   $$
   右侧 $e$ 界在每个 $(a,1/p)$ 盒都小于 $.41$。空盒及 $q_+<1/r_1$ 的盒略去。用 $y\ge\max(1,e_-/q_+,F_-\sqrt{1-e_+^2}/20)$，又 $y\le e_+r_1$。$\nu$ 的上界将 $\epsilon=1$ 和 $a,1/p,e$ 的上端代入[两根页](09-long-roots.md)第 2 节。
2. $M$ 的下界用 $G_{0,-}+a_--\min(b_+e_+,G_{0,+})$，$V$ 的上下界用 $V=\omega+e(c+(1-e^2)b^2)$ 的正项相加。$X=\omega/(\omega+e(c+(1-e^2)b^2))$ 对 $e$ 递减。$Y_*$ 的上界用 $e_+L_+/(\omega_-+e_+(L_+-e_+^2 b_+^2))$，因为 $\omega>e^3b^2$，可先将 $L$ 放大，再放大 $b,e$。$J_*$ 的下界用 $(1-d_+^2)/(1-e_-^2 b_-^2/(b_-^2+c_+))$。
3. 主弧上 $P,P_0,P_1$ 各自取一次和三次系数的上界，$T_0,T_1$ 各取二次修正的绝对值上界。$C_b$ 的扣减仅在 $16h_+^2L_+\le2,\ 4a_+h_+\le3.14$ 时使用，扣减量取下界。$k_5\theta^2$ 中用 $\theta^2\le\min(16h_+^2,\pi^2/a_-^2)$。首两段的 $R_1$ 分别用 $x\le2$ 及 $Lh^2 x^2\le2$ 的保证。$L'$ 的较小值只在 $16h_+^2L_+\le2$ 时使用。
4. 共保留 36727 盒，依各盒 $e_+$ 跨过 $.05,.08,.12,.20,.28,.34,.38$ 的个数与 $a_+$ 跨过 $3.5,4.5,5.5,6.5$ 的个数组成两项编号，取等也计入，得到 32 组。若第一项至多 2 且第二项至少 3 则取 $x_0=3$，否则取 4。每组逐项取最宽的系数界，$X$ 取包住全组的区间。程序核验 $x_0D_+<3.14,\ T_0>0$。$E$ 下界为 $\exp(-180d_+/F_-)$ 的组内最小值。因 $.97Z>.93$，(3) 括号内可用 $E$ 下界。括号为负乘 88，否则乘 34。记录中 $Z$ 下界大于 $1.04$，$\Delta_0$ 下界大于 $.146$，(3) 最小余量大于 $.072$。
5. 次根独立按 $1/5,1/50,1/20$ 分格，$a$ 按 $1/5$ 的整数倍切分再截取，$e$ 上端同时截在 $.41$。$r$ 分界为 $34,44,58,73,88$，每段取自己的 $r_0,r_1$。式 (7) 的 $k,c_0$ 在 $w$ 格的右端给下界，$w\sqrt{\omega k}$ 的首因子用左端。指数中 $y$ 取使乘积上界最大的端点。1449 个盒的内段与外段分别小于 $.855,.00010$，故 $\mathcal S<.93E$。

由 (3) 和第 2 节，定理得证。

~~~sh
python -B -E -S -X utf8 mid_finite_34.py
~~~
