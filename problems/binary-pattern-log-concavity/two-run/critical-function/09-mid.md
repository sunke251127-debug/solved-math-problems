# 较小模式下的格点中段

2026-12-21 · [格点反演与记号](08-mid.md) · [连续三行](07-derivative-middle.md) · [高权重配对](09-pair.md) · [有理核验](mid_finite_small.py) · [记录](verification/mid_finite_small.txt)

**定理。** 四方向任意合法中心，实际参数满足
$$
 p\ge25,\qquad k\ge88,\qquad r/2\le u=(n-\epsilon)/p\le3r/4,
 \qquad \lambda=z/p^2\ge50 ,
$$
则 $G_{n,k}>D_k(\lambda)$。若 $p\ge P,k\ge K$，也严格高于 $D_K(z/P^2)$。

$\lambda\ge100 k^2$ 已由[逐系数比较](09-pair.md)覆盖。以下设 $50\le\lambda\le100 k^2$，用[格点反演](08-mid.md)第 2 至 5 节的 $a=t/2,\ H=2a/p,\ G_0,g,\omega,\phi,\phi_v,b,c,d,e,M,V,h$，其中
$$
 \begin{gathered}
 F=\phi_v=g\sinh(a)/a,\quad b=a\coth a-G_0,\quad c=\omega-\phi^{-2},\quad
 L=c+b^2,\quad d=F/(2\sqrt\lambda)=\sinh\sigma,\quad e=\tanh\sigma,\\
 M=G_0+a-be,\qquad V=\omega+e(L-b^2 e^2),\qquad
 2au=rM,\qquad h=r^{-1/2},\qquad y=re .
 \end{gathered}                                                     \tag{1}
$$
倾斜方程的唯一性由 $M/t$ 从无穷严格降至 $2/p$ 得到。$a=1.76$ 时用 $G_0\ge1,\ g\le1,\ \lambda\ge50$ 有 $M>1.5a$。于是
$$
 a>1.76,\qquad be\le G_0,\qquad h^2\le\min(1/88,20d/F).
$$
沿用[连续页式 (3)](07-derivative-middle.md)的参考比较，令
$$
 U=(r+2)d/F,\quad E=\exp(-2U),\quad\delta=.98(\coth U-1).
$$
因 $k\ge88$，该式的 $.99,.985$ 都可取 $.98$，即
$$
 \sqrt{1-D_k(\lambda)/(k+1)}
 \ge\max\big(\sqrt{.98}\coth U,\ 1-.51/r+\delta\big).             \tag{2}
$$

## 1　单格均值很小时直接比较

若 $y\le1$，则 $e\le1/88,\ d\le1.001e,\ F\le20.02$。故 $a<6$，因 $F\ge\exp(-.08a)\phi$ 的右侧在 $a\ge6$ 递增且已大于 20.02。于是
$$
 H<.48,\quad G_0<1.26,\quad g>.76,\quad\omega>.98 .
$$
用[格点反演第 3 节](08-mid.md)的下降幂核 $K_q(w)$，$\beta_q=(\log K_q)'(0)$。原矩形和给出
$$
 0\le\beta_0\le.49/s,\qquad |\beta_{\pm1}|\le1.81/s .
$$
$|w|\le4$ 时 $(\log K_q)''\le-(s-1)/(sG_0+4)^2<-.57/s$，由对数凹性有 $\|K_q\|_\infty<1.034$。又
$$
 K_0(w)\ge 1+\beta_0 w-.65w^2/s .
$$
确实，$\sum_{\nu=0}^{s-1}(sG_0-H\nu)^{-2}\le 1/(s\omega)$，只须与对应积分比较。在 $|w|\le\sqrt{2s}$ 逐项展开对数，二次损失系数乘 $s$ 后至多 $1/(2\omega(1-\sqrt{2/s}/g))<.65$，其余范围右侧非正。

写 $b_c=a\coth a-1$，$A_0=1.26+1.02 b_c$。由[连续页第 2 节](07-derivative-middle.md)，单格数均值 $\mu_r\le1.43,\ |\mu_r-y|\le1.02$。不含首边标记的中心核期望 $J$ 满足
$$
 J\ge1-\frac{.65(1.43(1+2b_c^2)+A_0^2)+.49A_0}{88}
     >1.07\coth(1)\tanh(1.025/F).
$$
第一步用核参数均值 $(s-r)G_0+b(y-\mu_r)$ 和方差上界 $(1+2b^2)\mu_r$。最后一步在 $[1.76,6]$ 按 $1/25$ 分段，$b_c$ 用右端，$F$ 用右端的 $g$ 下界乘左端 $\phi$，余量大于 $.07$。

对 $i=r\pm1$，两根式给 $C_{i-1}/C_i\le (2d/F)\coth(i\sigma)$，且 $e\coth(i\sigma)\le\sqrt{e^2+i^{-2}}<1.43/r$。故首边项至多将邻行质量放大
$1+\exp(a)C_{i-1}/(p C_i)<1.022$。按原核还原，$R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$ 满足
$$
 \sqrt R\le\frac{1.034\cdot1.022\cdot1.001\coth y}J
               <\sqrt{.98}\coth U .
$$
这里用 $U\le1.025y/F,\ F>1.025$ 以及 $\coth y\tanh(1.025y/F)$ 对 $y$ 递增。结合 (2) 得证。

## 2　三行反演与比较量

以下 $y\ge1$。原反演中 $x=\theta\sqrt{rV}$，$0\le H\theta\le\pi$，
$$
 T=\frac{\exp H-1}{\exp(H(1-\mathrm i\theta))-1},\qquad
 S=\operatorname{arsinh}(d z_1),\qquad
 \Psi=\log T+\mathrm i a\theta+S-\sigma=\xi+\mathrm i\tau .
$$
$z_1$ 是倾斜单格的 $Y=t(\text{耗时}-1/2)$ 的特征函数，$\mathbb EY=-b,\ \mathbb E Y^2=L,\ |Y|\le a$。下节给出 $e\le.41$，故 $d<1$，两根全弧可分。记 $\ell=s+1-r$，$\rho=\epsilon\exp(a)/(p\sqrt\lambda)$，
$$
 \nu=\frac{\rho\exp(-\sigma)}{1+\rho\exp(-\sigma)},\qquad
 \rho\exp(-\sigma)=\frac{2\epsilon(\exp H-1)e}{(1-\exp(-2a))(1+e)} .
$$
将[原反演第 4 节](08-mid.md)中的主根 $A$ 展为两份，
$$
 \begin{aligned}
 A&=\exp(r(\Psi-\mathrm i M\theta))\,T^\ell
  \exp(-\mathrm i H\theta)\frac{\cosh\sigma}{\cosh S}
   \left((1-\nu)\exp(S-\sigma)+\nu\exp(-\mathrm i a\theta)\right),\\
 I_q&=\int\Re\!\left(A\exp(q\Psi)+(-1)^{r+q} A^-_{r+q}\right)dx ,
        \qquad q=-1,0,1 .
 \end{aligned}
$$
积分都取原正半弧。由原式 $R=I_{-1}I_1/I_0^2$，次根有
$$
  |A^-_i|\le \frac{1+2\nu e/(1-e)}{\sqrt{1-2e^2}}\,
         |T|^{r-1}\exp(-r(\sigma+\Re S)).
                                                                    \tag{3}
$$
这是因为 $|P_-|\le1+\nu(\exp(2\sigma)-1)$。定义
$$
 Z=\int\Re A\,dx,\quad
 \Delta=\frac{rV}{M^2}\int\Re\big(A(1-\cosh\Psi)\big)\,dx,\quad
 \mathcal S=\max_i\int |A^-_i|\,dx .
$$
下文证明
$$
 1.09<Z<1.32,\quad
 \frac{M^2}{V}\Delta-.51 Z>.06,\qquad
 \mathcal S<.98E+.006/r .                                        \tag{4}
$$
这些界足够。由 $(2+\delta).98E\le\delta$，
$$
 \left(1-\frac{.51}r+\delta\right) I_0-\frac{I_{-1}+I_1}2
   \ge\frac{M^2\Delta/V-.51Z}{r}+\delta Z-(2+\delta)\mathcal S>0.
$$
结合算术几何平均和 (2) 得到定理。

## 3　主根的参数界

用 $B=e/\sqrt{1-2e^2}$，$\widetilde h=h/\sqrt V$。仍以 $Q,P_2,C_4$ 表示 $\Psi$ 一、二、四阶导数的模上界，按[格点导数界](08-mid.md)取
$$
 \begin{aligned}
 Q&=G_0+a+B\sqrt L,\qquad P_2=\omega+(B+B^3)L,\\
 C_4&=6\omega G_0^2+Ba^2L+4B^3aL^{3/2}+(9B^3+27B^5+15B^7)L^2 .
 \end{aligned}
$$
下面另外估计三次相位及实部上界。

**相位的两种贡献。** 置
$$
 \begin{aligned}
 K_3&=\omega(G_0+g),\qquad D_a=\exp(-a)a^3/(pF),\\
 C_3&=\max\big(K_3+eD_a+3e^3L^{3/2},\ (1+2e^2)eaL\big)
                  +(B^3+3B^5)L^{3/2}.
 \end{aligned}
$$
则 $|\tau-M\theta|\le C_3\theta^3/6$。事实上由 $\log T$ 的级数，$\arg T-G_0\theta$ 介于 $-K_3\theta^3/6$ 和 0 之间。对 $z_1$ 有
$$
 -D_a\theta^3/6\le\Im z_1+b\theta\le aL\theta^3/6 .
$$
上界用 $|\sin w-w|\le|w|^3/6$。下界按单格格点 $Y$ 配对 $Y,-Y$，负格点在倾斜后质量较大，一对对 $\sin(\theta Y)-\theta Y$ 的合计贡献非负。仅最右端 $Y=a$ 没有配对。对 $\operatorname{arsinh}(d z_1)$ 在 $z_1=1$ 展至二次，
$$
 \left|\Im S-e\Im z_1-e^3(1-\Re z_1)\Im z_1\right|
 \le (B^3+3B^5)L^{3/2}\theta^3/6 .
$$
负向估计用 $1-\Re z_1\le L\theta^2/2$，正向若 $\Im z_1>0$ 则用 $1-\Re z_1\le2$。合并即得所给的 $C_3$。

**实部。** 由[连续页式 (9)](07-derivative-middle.md)及同页第 6 节，
$$
 e(1-d^2)(1-\Re z_1)\le\sigma-\Re S\le B(1-\Re z_1).
$$
又 $|T|^{-2}=1+\omega\theta^2\operatorname{sinc}^2(H\theta/2)$。于是
$$
 \begin{gathered}
 |\xi|\le(\omega+BL)\theta^2/2,\qquad
 |\xi+V\theta^2/2|\le C_4\theta^4/24,\\
 \exp((r-1)\xi)\left|\frac{\cosh\sigma}{\cosh S}\right|
      \le\exp(-X_0x^2+X_1x^4),\\
 X_0=\frac{1-h^2}{2}\left(1-\frac{ed^2(c+e^2b^2)}V\right)-B^2 L\widetilde h^2,\qquad
 X_1=\left(\frac\omega2\left(\frac\omega2+\frac{H^2}{12}\right)
                +\frac{e(1-d^2)La^2}{24}\right)\frac{\widetilde h^2}V .
 \end{gathered}                                                    \tag{5}
$$
第二个绝对值式用 Taylor 定理。指数上界用 $\operatorname{sinc}^2 w\ge1-w^2/3$、$\log(1+w)\ge w-w^2/2$（$w\ge0$）及 $1-\Re z_1\ge L\theta^2/2-La^2\theta^4/24$。又 $\Re z_1^2\ge1-2L\theta^2$，由独立两份 $Y$ 的和可得。故双曲函数比的对数模至多 $-\frac12\log(1-2e^2\min(1,L\theta^2))\le B^2L\theta^2$，得到 (5)。

**振幅的相位。** 定义
$$
 \begin{aligned}
 D_0&=2G_0-H+(1+B)B\sqrt L,\qquad
 D_1=G_0+(1+B)B\sqrt L,\qquad D_2=a+H+B^2\sqrt L,\\
 D&=\max\big(D_0,\sqrt{(1-\nu)D_1^2+\nu D_2^2}\big).
 \end{aligned}
$$
把 $A$ 中括号里的两份分别看成复振幅，权数为 $1-\nu,\nu$。两者相位的加权均方根至多 $D\theta+r C_3\theta^3/6$。确实，$H\theta\le\arg T\le G_0\theta$，由 $\log T$ 的级数及分母的辐角可见。又 $|S'|\le B\sqrt L$，$|(\log\cosh S)'|\le B^2\sqrt L$。无首边标记时只需第一份，用 $D_0$。有标记时 $\ell=0,1$，两份分别用 $D_1,D_2$，再用均方根的三角不等式。

**参数表。** 定义下列符号，数值为上界，仅 $X_0$ 为下界。
$$
 \begin{aligned}
 d_0&=D\widetilde h,& d_3&=C_3\widetilde h/(6V),&
 d_4&=C_4\widetilde h^2/(24V),&
 d_t&=C_3\widetilde h^2/(6M),\\
 d_\xi&=(\omega+BL)\widetilde h/M,&
 d_m&=M\widetilde h,&
 d_s&=(\omega+P_2)\widetilde h^2/2 .
 \end{aligned}
$$

| 组 | $e$ | $d_0$ | $d_3$ | $d_4$ | $X_1$ | $d_t$ | $d_\xi$ | $d_m$ | $d_s$ | $X_0$ |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| I | $[0,.12]$ | .228 | .061 | .0085 | .0079 | .0019 | .044 | .694 | .012 | .492 |
| II | $[.12,.248]$ | .219 | .057 | .0056 | .0047 | .0023 | .055 | .371 | .011 | .487 |
| III | $[.248,.34]$ | .213 | .052 | .0066 | .0026 | .0027 | .068 | .276 | .010 | .478 |
| IV | $[.34,.41]$ | .233 | .0595 | .0096 | .0019 | .0033 | .077 | .238 | .0111 | .464 |

| 组 | $V/M^2$ | $Q/M$ | $A_1=a^2/(r\omega)$ | $J_1=L/(r\omega)$ | $A_2=a^2V/(r\omega^2)$ | $x_0$ | $c_0$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| I | .165 | 1.24 | .875 | .65 | 6.8 | 6 | .19 |
| II | .206 | 1.45 | .99 | .74 | 12.5 | 7 | .18 |
| III | .263 | 1.60 | .49 | .34 | 3.9 | 7 | .17 |
| IV | .285 | 1.71 | .261 | .162 | 1.4 | 7 | .158 |

末两列指定积分切点和尾部指数。**这些分组只由参数确定，与四方向无关。**

当 $1.76\le a\le18$，在 $(a,1/p,e)$ 上按 $1/25,1/100,1/250$ 分格。$g,\omega$ 对 $H$ 递减，$G_0$ 递增，$\phi,a\coth a$ 对 $a$ 递增。把 $e$ 上端收至
$\min(G_0/b,F/\sqrt{F^2+200})$ 的上界，已给 $e<.41$。各格上 $M$ 下界用 $1+a-\min(G_0,be)$ 的下界，程序保留 $G_0$ 的实际下界。$V$ 用 (1) 的正项直接夹取，$h^2$ 用 (1) 后的两项。$D$ 中使用 $\nu$ 的上界即可，因为 $D_1\le D_0$。共保留 69696 个盒，见[记录](verification/mid_finite_small.txt)，其中 $X_0$ 一栏记录 $-X_0$。

**无界 $a$。** 在 $a\ge18$ 上另用第 II 组常数。由 $G_0\le1+H,\ be\le G_0$，
$$
 \begin{gathered}
 G_0/a<.136,\quad b>.864a,\quad e<.16,\quad B<.165,\quad
 \omega+.72ea^2\le V\le1+e+aG_0<.14a^2,\\
 h^2\le\frac{20G_0}{g\phi\sqrt{b^2-G_0^2}}<48\exp(-.92a),\qquad
 A_1\le48a^2\exp(-.84a)<.0043,\qquad
 A_2\le.14\cdot48a^4\exp(-.76a)<1 .
 \end{gathered}
$$
这里用 $\omega\ge\exp(-H)$ 及 $\phi>.499\exp(a)/a$。在此段取原导数上界 $C_3=2\omega G_0+BaL+(4B^3+3B^5)L^{3/2}$ 代替相位估计。由 $B\le1.028e,\ L\le a^2$，
$$
 Q\le1.31a,\quad P_2\le1.5V,\quad C_3\le1.7aV,\quad
 C_4\le2a^2V,\quad D\le1.2a .
$$
直接代入得 $X_0>.49,\ X_1\le.07A_1$ 及所需表值，指数衰减的各项均只须代入 $a=18$。又 $F\ge.499\exp(.92a)/a$，故 $y\ge F\sqrt{1-e^2}/20>1000$。这个下界保证下文使用第 II 组时无需 $e\ge.12$。

## 4　主根积分

在 $0\le x\le x_0$ 用表中端点，令
$$
 \begin{aligned}
 a_0&=\exp(-(.5+d_s)x^2-d_4x^4),&
 a_1&=\exp(-X_0x^2+X_1x^4),\\
 W&=d_0x+d_3x^3,& U_1&=1+d_t x^2 .
 \end{aligned}
$$
此区间在有限反演弧内，因 $H/\sqrt{rV}\le.08\sqrt{A_1}$。每一份振幅的模至少为 $a_0$，乘 $\exp(|\xi|)$ 后至多为 $a_1$。上界即 (5)，下界用 $\ell\le2,\ |T|\ge\exp(-\omega\theta^2/2)$、$|\cosh\sigma/\cosh S|\ge1$ 和 $|\Re S-\sigma|\le(P_2-\omega)\theta^2/2$。令 $C$ 为 $\cos(\min(W,\pi))$ 的下界。两份相位的加权余弦至少为 $C$，因 $v\mapsto\cos(\min(\sqrt v,\pi))$ 凸且非增。对模 $l\in[a_0,a_1]$ 和相位 $\zeta$ 用
$2l\cos\zeta\ge a_0(1+\cos\zeta)-a_1(1-\cos\zeta)$，故
$$
 \Re A\ge B_0=\tfrac12(a_0(1+C)-a_1(1-C)),\qquad
 |\Im A|\exp(|\xi|)\le a_1\min(1,W).
$$
再按[连续页式 (8)](07-derivative-middle.md)的实虚部分解，$\Delta$ 的被积函数至少为
$$
 \frac{B_0x^2}2
 \begin{cases}
 (2-U_1)^2(1-(d_m xU_1)^2/12)_+,&B_0\ge0,\\
 U_1^2,&B_0<0
 \end{cases}
 -a_1\left(\frac{d_\xi^2x^4}8+\frac{d_\xi x^3}2U_1\min(1,W)\right).
$$
这里 $M\theta(2-U_1)\le\tau\le M\theta U_1$。取长度 $1/256$ 的区间下和，$a_1$ 的上界用两端最大值，$C$ 沿用连续页的十次下界。

**余弧。** 用 $g_1(w)=(1+w^2/88)^{-43}$，只要 $|T|^{-2}\ge1+w^2/r$，即有 $|T|^{r-1}\le g_1(w)$。按以下四段估计
$\int_{x\ge x_0} x^2\exp((r-1)\xi)\,dx$。

1. $a\theta\le\pi$ 时 $1-\Re z_1\ge2L\theta^2/\pi^2$，$\log|T|^{-2}\ge.4\omega\theta^2$。后一式用 $H\theta\le2\pi/25,\ \theta\le\pi/1.76$ 验算。由 (5) 前的单格比较，$(r-1)\xi\le-c_0x^2$。
2. $\pi\le a\theta\le3\pi/2$ 时 $\Re z_1\le0$。用原页 $z_1=T(\cos(a\theta)-\mathrm i\coth(a)\sin(a\theta))$，$\Im T\ge0$，$\cos(H\theta)\ge\exp(-H)$ 给 $\Re T\ge0$。末式由 $9\pi^2/(2p^2)<3.52/(p+3.52)$ 得。取 $w=.993\theta\sqrt{r\omega}$，则 $w\ge.993\pi/\sqrt{A_1}$，因 $H\theta\le3\pi/p$ 可用 $g_1$。换元所得额外因子为
   $$
       .993^{-3}(V/\omega)^{3/2}\exp(-(r-1)\sigma)
       \le .993^{-3}(1+J_1y)^{3/2}\exp(-87y/88) .
   $$
   后两个因子的积在第 I 组不超过 1，其余组由 $y\ge.12\cdot88$ 得小于 $.01$。
3. $a\theta\ge3\pi/2,\ H\theta\le1$ 时 $w=.95\theta\sqrt{r\omega}\ge.95(3\pi/2)/\sqrt{A_1}$，且 $x/w\le\sqrt{A_2}w/(.95^2(3\pi/2))$。
4. 剩余 $H\theta>1$ 时 $w=.63\theta\sqrt{r\omega}\ge.63(25/2)/\sqrt{A_1}$，且 $x/w\le\sqrt{A_2}w/(.63^2(25/2))$。

前两段分别积分 $x^2\exp(-c_0x^2),w^2 g_1(w)$，均将平方放大为立方除以下端点。后两段积分 $w^5g_1(w)$，三次换元因子取 $x/w$ 上界的立方。结果相加再除以 $\sqrt{1-2e^2}$，记此界为 $B_1$。于是 $Z,\Delta$ 的余弧误差至多 $B_1/x_0^2,\ B_1(Q/M)^2/2$。包含这些误差后，四组的 $M^2\Delta/V-.51 Z$ 依次大于 $.207,.377,.441,.065$，且均有 $1.09<Z<1.32$。

## 5　次根积分

先设 $a\le18$。$H\le1.44,\ \omega>.82,\ V\le1+e+aG_0<50$。在 $H\theta>1$ 上用第 4 段，则 $w>7.875,\ r<7w^2$。由 (3)，此段的次根模积分乘 $r$ 后不超过 $7\cdot40\int_{7.875}^\infty w^2g_1(w)\,dw<10^{-6}$。

在 $H\theta\le1$ 用 $w=.95\theta\sqrt{r\omega}$。对 $a,1/p,e$ 按 $.2,.02,.016$ 分格，边界截到实范围，仍用第 3 节方法缩小 $e$ 上端。每盒分别以 $F_-,e_-,e_+,\omega_-,L_+$ 等表示相应端点。置
$$
 \begin{aligned}
 r_0&=\max(88,F_-/(20d_+),1/e_+),&
 y_0&=\max(1,e_-r_0,F_-\sqrt{1-e_+^2}/20),\\
 K_0&=\frac{1+2\nu_+ e_+/(1-e_+)}{.95\sqrt{1-2e_+^2}}
          \sqrt{V_+/\omega_-},&
 A_0&=\frac{2}{F_-\sqrt{1-e_+^2}} .
 \end{aligned}
$$
则 $r\ge r_0,\ y\ge y_0,\ 2U\le A_0 e(r+2)$。在每盒选一个 $\alpha\in\{10/20,11/20,\ldots,51/20\}$ 作切点。若 $\theta\sqrt L\le\alpha$，由 Jensen 及[连续页第 5、6 节](07-derivative-middle.md)，
$$
 \sigma+\Re S\ge e f,\qquad
 f=\max\left(1+\min\left(C,\frac C{\sqrt{1-2e_+^2}}\right),
                  (1-d_+^2)(1+C)\right),
$$
其中 $C\le\cos\alpha$。第二项由单格比较应用于 $-z_1$ 得。因 $\int_0^\infty g_1\le\sqrt{88\pi/168}<1.29$，只须选 $f>A_0(1+2/r_0)$，内段模积分除以 $E$ 后至多
$$
      I=1.29 K_0\exp(-(f-A_0(1+2/r_0))y_0).
$$
其余部分从 $w(r)=.95\alpha\sqrt{r\omega_-/L_+}$ 起积分，上界为
$$
      H_1(r)=K_0\frac{88}{84w(r)}(1+w(r)^2/88)^{-42}.
$$
检验 $w(r_0)>1.1$，则 $rH_1(r)$ 递减。从 $r_0$ 起按 $1.05$ 倍递增取 $R$，直到 $RH_1(R)<.005$。在 $r\ge R$ 已有外段小于 $.005/r$。若 $R>r_0$，在 $r_0\le r\le R$，外段除以 $E$ 至多
$$
 H_1(r)\exp(A_0 e_+(r+2)).
$$
这个函数的对数为凸函数，故只须检验两个端点。程序逐盒确认 $I<.98$，且需要时上述两个端点各加 $I$ 后也小于 $.98$。共 1926 盒，最多放大 33 次。由此 $\mathcal S<.98 E+.006/r$。

**无界 $a$。** 改用 $w=.63\theta\sqrt{r\omega}$ 和 $\alpha=2$，对整段实弧有效。(3) 的前因子至多 $1.5$。内段 $f>.55,\ 2U/y<.001$，因 $V/\omega\le1+.0043y$ 且 $y>1000$，内段模积分除以 $E$ 小于 $.98$。外段从
$$
 w_0=1.26\sqrt{r\omega/L}\ge W=1.26\exp(.42a)/(\sqrt{48}a)>19
$$
起积分。用 $V<.14a^2,\ r\le a^2\exp(.08a)w_0^2/1.26^2$，外段模积分乘 $r$ 后小于
$$
       a^3\exp(.12a)W(1+W^2/88)^{-42}<.001 .
$$
末式在 $a=18$ 核验，其后对数导数小于 0。至此 (4) 得证。

[程序](mid_finite_small.py)仅用整数和有理数，初等函数外包见[连续中段脚本](two_derivative_middle.py)，运行命令如下。

~~~sh
python -B -E -S -X utf8 mid_finite_small.py
~~~
