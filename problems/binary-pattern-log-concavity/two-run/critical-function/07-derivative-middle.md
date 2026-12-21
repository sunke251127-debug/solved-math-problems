# 连续模型中 $r/2\le u\le3r/4$ 的三行比较

2026-12-21 · [必要条件](07-structure.md) · [后段长度](07-derivative.md) · [大权重](07-structure-pair.md) · [有理核验](two_derivative_middle.py) · [运行记录](verification/two_derivative_middle.txt)

**定理。** 取连续极限 $v=0$，四方向任取，$k\ge124$。在
$$
           \frac r2\le u\le\frac{3r}4,\qquad
                  200\le\lambda\le100k^2
$$
上，$G^0_k(u,\lambda)>D_k(\lambda)$。结合[后段长度](07-derivative.md)和[大权重比较](07-structure-pair.md)，这给出 **$u\ge r/2,\ \lambda\ge200$ 上的全部排除**。特别地，对于 $p=P$ 的左端检验，$G^0=D_K(\lambda)$ 在 $k\ge K\ge124$ 时已无可能。

本文用实际参考值和三行的严格不等式排除接触。结论限于连续行，未把严格余量直接移用到格点行。

## 1　参数与参考值

与[连续行](07-derivative.md)相同，$r=k$ 或 $k+1$，$s=k$ 或 $k+1$，$\ell=s+1-r\in\{0,1,2\}$。记 $F_{i,l}(u)=\int(u-X_i)_+^l/l!\,dH_i$，其中 $H_i$ 为 $i$ 格的铺砖测度，单格耗时为 $[0,1]$ 上均匀变量，双格耗时为 1、质量为 $\lambda$。写
$$
     R=\frac{F_{r-1,s-1}F_{r+1,s+1}}{F_{r,s}^2},\qquad
     G^0=(k+1)(1-R),\qquad T_*=\sqrt{1-D_k(\lambda)/(k+1)}.
$$
要证 $\sqrt R<T_*$。

用与[两根反演](03-return-saddle.md)相同的主根取倾斜参数，此处按 $tu=rM$ 选取。定义
$$
 \begin{gathered}
 a=t/2,\quad \phi=\sinh(a)/a,\quad b=a\coth a-1,\quad c=1-\phi^{-2},\\
 d=\sinh\sigma=\phi/(2\sqrt\lambda),\quad e=\tanh\sigma,\quad y=re,\\
 M=1+a-be,\quad L=b^2+c=a^2-2b,\quad
 V=1+e(L-b^2e^2),\qquad h=1/\sqrt r.
 \end{gathered}                                                     \tag{1}
$$
$M/t$ 从无穷大降到 0，因 $tM_t=M-V$ 而严格递减。由 $u/r\ge1/2$ 得 $be\le1$。在 $a=1.8$ 有 $be\le b\phi/\sqrt{800}<0.1$，故 $M/t>3/4$，所选的 $a>1.8$。在 $a\le4.3$ 用 $\lambda\ge200$，在 $a\ge4.3$ 用 $be\le1$ 可得 $e<0.31$。另有
$$
 h^2\le \min(1/124,20d/\phi),\qquad
 B:=\frac{e}{\sqrt{1-2e^2}}=\frac d{\sqrt{1-d^2}}\le1.12e.      \tag{2}
$$
第二个 $h^2$ 上界来自 $\lambda\le100k^2\le100r^2$。

写 $j=k+\mathbf1_{2\mid k}$，$\sigma_0=\operatorname{arsinh}(1/(2\sqrt\lambda))$，再记
$$
 U=(r+2)d/\phi,\qquad E=\exp(-2U),\qquad
 \delta=0.985(\coth U-1).
$$
由[单截断参考](03-single.md)，其奇行项中 $\lambda^j/C_j^2=\cosh^2\sigma_0/\sinh^2((j+1)\sigma_0)\ge1/\sinh^2 U$。因 $j+1\le r+2$，$(j+1)^2/((j+2)(k+1))\ge0.99$，
$$
 T_*\ \ge\ \sqrt{1-1/r+0.99/\sinh^2 U}
 \ \ge\ \max\{\sqrt{0.99}\coth U,\ 1-0.51/r+\delta\}.             \tag{3}
$$
后一项可对 $X=1/\sinh^2 U$ 积分比较，$\sqrt{1-1/r+0.99X}$ 的导数至少为 $0.99/(2\sqrt{1+X})$，零点处的值至少 $1-0.51/r$。

## 2　$y\le2$ 时的直接下界

给 $H_i$ 乘 $\exp(-t(X_i-i/2))$，归一前的质量记 $C_i(\phi)$，单格数均值记 $\mu_i$。单格对应的随机量 $Y=t(\text{单格耗时}-1/2)$ 在新测度下均值为 $-b$，方差为 $c$，二阶矩为 $L$。置
$$
 K_q(x)=\exp(x)(1-x/s)_+^{s+q},\quad
 J_q=\mathbb E K_q\big(s-t(u-X_{r+q})\big),\qquad q=-1,0,1 .
$$
[后段长度](07-derivative.md)式 (3) 的还原公式对任意正 $t$ 成立，
$$
 \sqrt R=\sqrt{\frac s{s+1}}\,
     \frac{\sqrt{C_{r-1}(\phi)C_{r+1}(\phi)}}{C_r(\phi)}
     \frac{\sqrt{J_{-1}J_1}}{J_0}.
$$
此处 $e\le1/62$，$d\le1.001 e$，$\phi\le20rd\le40.04$，故 $a<6.3$。由 $C_r(\phi)^2-C_{r-1}(\phi)C_{r+1}(\phi)=(-\lambda)^r$，中间因子至多 $\cosh\sigma\coth y\le1.001\coth y$。

写 $m=r+1$。由[单格数公式](07-derivative.md)及 $x\coth x\le\sqrt{1+x^2}$，
$$
 \mu_r\le\sqrt{1+(m\sigma)^2}<2.26,\qquad |\mu_r-y|\le1.02.
$$
这里 $m\sigma\le md<2.02$。第二式用 $x(\coth x-1)\le1,\ x(1-\tanh x)\le1$，代入 $\mu_r=me\coth(m\sigma)-e^2$ 或 $me\tanh(m\sigma)-e^2$。因 $tu=rM$，$J_0$ 的核自变量均值为 $s-r+b(y-\mu_r)$，方差至多 $(c+2b^2)\mu_r$。用[同页](07-derivative.md)的核上界 $s\|K_0''\|_\infty\le1.03$ 及 $\|K_{\pm1}\|_\infty\le1.005$ 得
$$
 J_0\ \ge\ 1-\frac{1.03}{248}\left(2.26(1+2b^2)+(1+1.02b)^2\right)
 \ >\ 1.012\coth(2)\tanh(2.036/\phi).                            \tag{4}
$$
末式在分点 $1.8,2.4,3,4,5,6.3$ 之间用右端 $b$ 与左端 $\phi$ 核验，最小差大于 $0.03$。

因 $U\le1.018y/\phi$ 且 $0<1.018/\phi<1$，$\coth y\tanh(1.018y/\phi)$ 随 $y$ 递增，取对数微分即得。由 $1.005\cdot1.001/\sqrt{0.99}<1.012$，(4) 给出 $\sqrt R<\sqrt{0.99}\coth U$，足够应用 (3)。

## 3　$y\ge2$ 时的两根反演

以下用 $\mathrm i$ 表示虚数单位。取 $x=\theta\sqrt{rV}$，写
$$
 \begin{aligned}
 z(\theta)&=\mathbb E\exp(\mathrm i\theta Y)
    =\frac{\cos(a\theta)-\mathrm i\coth(a)\sin(a\theta)}{1-\mathrm i\theta},&
 S&=\operatorname{arsinh}(d z(\theta)),\\
 T&=(1-\mathrm i\theta)^{-1},&
 \Psi&=\log T+\mathrm i a\theta+S-\sigma,\\
 A&=\exp(r(\Psi-\mathrm i M\theta))\,
         T^\ell\exp(S-\sigma)\,\frac{\cosh\sigma}{\cosh S}.&&
 \end{aligned}
$$
取在 $\theta=0$ 取实值的连续分支。由 $|z|\le1,\ d<1$，$S$ 在整个实轴上有定义。令 $i=r+q$，定义
$$
 \begin{aligned}
 A^-_i&=T^{i+\ell}\frac{\cosh\sigma}{\cosh S}
   \exp\!\left(\mathrm i(ia-tu)\theta-(i+1)(S+\sigma)\right),\\
 Z&=\int_0^\infty\Re A\,dx,\qquad
 I_q=\int_0^\infty\Re\!\left(A\exp(q\Psi)+(-1)^i A^-_i\right)dx .
 \end{aligned}
$$
系数 $ia$ 中的 $i$ 为行号。由 Gamma 核反演得
$$
 F_{i,s+q}(u)=
 \frac{\exp(tu-ti/2)\lambda^{i/2}\exp((i+1)\sigma)}
      {2\pi t^{s+q}\cosh\sigma\sqrt{rV}}\, I_q,\qquad
                  R=I_{-1}I_1/I_0^2.                             \tag{5}
$$
确实，反演 $(u-X)_+^l/l!$ 时积分因子为 $\exp(t(1-\mathrm i\theta)(u-X))T^{l+1}/(2\pi t^l)$，沿整条实轴积分。铺砖特征多项式的两根展开为
$$
        C_i(\phi z)=\lambda^{i/2}
             \frac{\exp((i+1)S)+(-1)^i\exp(-(i+1)S)}{2\cosh S}.
$$
合并正负半轴，使用 $tu=rM$ 即得 (5)。

后文证明三项估计
$$
 \begin{aligned}
  1.12<Z<1.45,\qquad
  \Delta&:=\frac{rV}{M^2}\int_0^\infty\Re\left(A(1-\cosh\Psi)\right)dx>0.26,\\
  \mathcal S&:=\max_{i=r-1,r,r+1}\int_0^\infty|A^-_i|\,dx
            \le1.10E+0.10/r.
 \end{aligned}                                                   \tag{6}
$$
这里奇偶振荡保留在次根中。由 (6) 即可完成证明。事实上
$$
 \frac{\delta}{2+\delta}=\frac{0.985E}{1-0.015E},\qquad
 \frac{1}{2+\delta}=\frac{1-E}{2(1-0.015E)} ,
$$
所以 $(2+\delta)\mathcal S\le1.12\delta+0.25/r$，用到 $1.12\cdot0.985-1.10>0.125/124$。因此用下节的 $V/M^2\le0.25$，
$$
 \begin{aligned}
 (1-0.51/r+\delta) I_0-\frac{I_{-1}+I_1}2
 &\ge\frac{M^2}{rV}\Delta-\frac{0.51}r Z+\delta Z-(2+\delta)\mathcal S\\
 &> \frac{4\cdot0.26-0.51\cdot1.45-0.25}{r}=\frac{0.0505}r .
 \end{aligned}
$$
三个 $I_q$ 均由正行还原，故其几何平均比较和 (3) 给出 $\sqrt R<T_*$。

## 4　主根参数的统一上界

因 $|Y|\le a$，$|z'|\le\sqrt L$，$|z^{(q)}|\le a^{q-2}L$ 对 $q\ge2$ 成立。对 $f(z)=\operatorname{arsinh}(d z)$，在 $|z|\le1$ 上前四阶导数的模依次至多
$$
           B,\quad B^3,\quad B^3+3B^5,\quad 9B^5+15B^7.
$$
在实 $\theta$ 轴上，$\Psi$ 前四阶导数的模因此至多
$$
 \begin{aligned}
 Q&=1+a+B\sqrt L,\qquad P=1+(B+B^3)L,\\
 C_3&=2+BaL+(4B^3+3B^5)L^{3/2},\\
 C_4&=6+Ba^2L+4B^3aL^{3/2}+(9B^3+27B^5+15B^7)L^2 .
 \end{aligned}
$$
这里 $\log T$ 的各阶贡献为 $1,1,2,6$。四阶合成中 $4z'z'''+3(z'')^2$ 乘 $f''$，$6(z')^2 z''$ 乘 $f'''$，其余两项各乘 $f'$ 和 $f^{(4)}$。

本页共用以下十二个上界。
$$
\begin{array}{c|rc|r}
 (2+(1+B)B\sqrt L)h/\sqrt V & .20 & C_3h/(6 V^{3/2}) & .055\\
 C_3h^2/(6VM) & .0023 & C_4h^2/(24V^2)& .0055\\
 Ph/(\sqrt V M)& .060 & Mh/\sqrt V& .58\\
 (1+P)h^2/(2V)& .010 & Q/M & 1.60\\
 V/M^2& .25 & a^2/r & .64\\
 L/r & .50 & a^2V/r & 6.2
\end{array}                                                        \tag{7}
$$

**有限区间。** 在 $1.8\le a\le12,\ 0\le e\le0.31$，按 $1/25,\ 1/250$ 的步长分格。每格额外把 $e$ 的上界缩至 $\min(1/b,\phi/\sqrt{\phi^2+800})$ 的上界，$h$ 用 (2)。$b,c,L,\phi$ 均随 $a$ 递增，$L-b^2e^2=c+b^2(1-e^2)$ 对 $a$ 递增、对 $e$ 递减，所以 $V$ 可在端点上外包。$M$ 的下界用 $1+a_{\min}-\min(1,b_{\max}e_{\max})$。其余按正项分别放大分子、缩小分母。[程序](two_derivative_middle.py)的 grid 检验了保留的 9868 个盒，按表从左到右逐行的上界乘 $10^6$ 向上取整见[输出](verification/two_derivative_middle.txt)。

**无界区间。** 对 $a\ge12$，
$$
 \begin{gathered}
 e\le1/(a-1)\le1/11,\quad
 h^2\le\frac{20}{\phi\sqrt{b^2-1}}\le46\exp(-a),\qquad
 1+0.8ea^2\le V\le 1.2a, \\
 M\ge a,\quad B\le1.02e,\quad Q\le1.2a,\quad
 P\le1.30V,\quad C_3\le1.4aV,\quad C_4\le1.5a^2 V .
 \end{gathered}
$$
用 $a-1\le b,\ L\le a^2$ 直接代入即可。这里 $\phi\ge0.499\exp(a)/a$，$\sqrt{b^2-1}\ge0.91a$。第一项的括号 $2+(1+B)B\sqrt L$ 小于 $3.3$。代入 (7) 只需在 $a=12$ 检查，各个 $a^q\exp(-a)$ 的幂次均不超过 3，均已递减。

## 5　主根中心与二阶差

写 $\xi=\Re\Psi,\ \tau=\Im\Psi$。由 $\Psi(0)=0,\ \Psi'(0)=\mathrm iM,\ \Psi''(0)=-V$，实部偶、虚部奇，Taylor 定理给出
$$
 |\xi+V\theta^2/2|\le C_4\theta^4/24,\qquad
 |\xi|\le P\theta^2/2,\qquad
 |\tau-M\theta|\le C_3\theta^3/6.
$$
又因 $\sinh S=dz$，$|\sinh(\Re S)|\le|\sinh S|\le d$，故 $|\Re S|\le\sigma,\ \xi\le0$。另有
$$
  1\le\left|\frac{\cosh\sigma}{\cosh S}\right|\le1.12,\qquad
                      |\tanh S|\le B .
$$
这来自 $\cosh^2 S=1+d^2z^2$ 及 (2)。

### $0\le x\le7$

利用 (7) 和以上 Taylor 界，记
$$
 \begin{aligned}
 G_0(x)&=\exp(-0.51x^2-0.0055x^4),&
 G_1(x)&=1.12\exp(-0.495x^2+0.0055x^4),\\
 W(x)&=0.20x+0.055x^3,&
 D(x)&=1+0.0023x^2 .
 \end{aligned}
$$
则
$$
  |A|\ge G_0,\quad |A|\exp(|\xi|)\le G_1,\quad
  |\arg A|\le W,\quad M\theta(2-D)\le\tau\le M\theta D.
$$
确实，下界中 $\ell\le2$ 且 $|\Re S-\sigma|\le(P-1)\theta^2/2$，故额外损失至多 $(1+P)\theta^2/2$ 的指数。上界对应 $\exp((r-1)\xi)$，$(r-1)/(2r)>0.495$。相位取从 0 出发的连续值，$\log(T^\ell\exp(S-\sigma)\cosh\sigma/\cosh S)$ 的导数模至多 $2+(1+B)B\sqrt L$。再用 (7) 即得。

令 $C$ 是 $\cos(\arg A)$ 的下界，$C\in[-1,1]$。可在 $W\le3$ 时取 $\max(-1,\sum_{i=0}^5(-1)^iW^{2i}/(2i)!)$，其余取 $-1$。由
$$
 \Re(1-\cosh\Psi)=1-\cos\tau-(\cosh\xi-1)\cos\tau,\qquad
 \Im(1-\cosh\Psi)=-\sinh\xi\sin\tau ,
$$
$\Delta$ 的被积函数下界为
$$
 \frac{x^2}2 C
 \begin{cases}
 G_0 (2-D)^2\big(1-(0.58xD)^2/12\big)_+,& C\ge0,\\
 G_1 D^2,& C<0
 \end{cases}
 -G_1\left(\frac{0.060^2 x^4}{8}
       +\frac{0.060 x^3}2D\min(1,W)\right).                     \tag{8}
$$
这里用 $1-\cos\tau\ge\tau^2(1-\tau^2/12)_+/2$，$\cosh\xi-1\le\xi^2\exp(|\xi|)/2$ 和 $|\sinh\xi|\le|\xi|\exp(|\xi|)$。$Z$ 的被积函数下界为 $C\ge0$ 时的 $CG_0$ 或 $C<0$ 时的 $CG_1$，上界均为 $G_1$。

[有理积分核验](two_derivative_middle.py)中每段长 $1/200$，(8) 的各因子都直接用端点放宽。$G_1$ 在每段的上界取两端较大者，因为指数至多有一个内部极小点。所得 $[0,7]$ 上的中心积分在 $1.14456$ 与 $1.44032$ 之间，差积分大于 $0.29291$。

### $x\ge7$

先证
$$
      \sigma-\Re S\ge e(1-d^2)(1-\Re z).                         \tag{9}
$$
当 $w=\Re z\ge0$ 时，$\sinh(\Re S)=dw/\cos(\Im S)$，而 $|\sin(\Im S)|\le d\sqrt{1-w^2}$。故 $\sinh(\Re S)\le d\,w/\sqrt{1-d^2+d^2 w^2}$。后一个分式去掉 $d$ 后的导数至少为 $1-d^2$，在 1 的值为 1。再对 $\operatorname{arsinh}$ 用区间 $[0,d]$ 上的最小导数即得。$w<0$ 时 $\Re S\le\operatorname{arsinh}(dw)\le\sigma w$，同样成立。这里 $\cos(\Im S)>0$ 来自所取分支及 $d<1$。

用 $w=\theta\sqrt r=x/\sqrt V$ 作新的积分变量，$g(w)=(1+w^2/124)^{-61}$。$(1+w^2/r)^{-(r-1)/2}\le g(w)$，由 $(1+w^2/r)^r$ 递增可知。为同时控制两种被积函数，估计
$$
  \int_7^\infty x^2 |A|\exp(|\xi|)\,dx
           \le 1.12 \int_7^\infty x^2 \exp((r-1)\xi)\,dx .
$$
将右端积分分为三段。

1. 若 $a\theta\le\pi$，则 $1-\Re z\ge2L\theta^2/\pi^2$，由 $|Y|\le a$ 逐点可知。又 $\log(1+\theta^2)\ge0.4\theta^2$，只需在 $\theta=\pi/1.8$ 检查。因 $1-d^2>0.89$，(9) 和 $V\le1+eL$ 给出 $(r-1)\xi\le-0.17x^2$。这一段至多 $\int_7^\infty x^2\exp(-0.17x^2)dx$。
2. 若 $\pi\le a\theta\le3\pi/2$，由 $z$ 的显式式子得 $\Re z\le0$，故 $\Re S\le0$。又 $V\le1+eL\le1+y/2$，所以 $V^{3/2}\exp(-(r-1)\sigma)\le1$。由 $a^2/r\le0.64$ 得 $w\ge3.9$，这段至多 $\int_{3.9}^\infty w^2 g(w)dw$。
3. 若 $a\theta\ge3\pi/2$，由 (7) 得 $w\ge5.85$ 且 $w\ge1.8\sqrt V$，所以这段至多 $1.8^{-3}\int_{5.85}^\infty w^5g(w)dw$。

三项之和小于 $0.010$。第一项分部积分后用高斯尾上界，第二项把 $w^2$ 放大为 $w^3/3.9$，最后两项再令 $u=1+w^2/124$ 直接积分即可。因此 $Z$ 的余弧模小于 $1.12\cdot0.010/49$。由 $|1-\cosh\Psi|\le|\Psi|^2\exp(|\xi|)/2$ 及 $|\Psi|\le Q\theta$，$\Delta$ 的余弧模小于 $1.12\cdot1.6^2\cdot0.010/2$。这证明 (6) 的前两项。

## 6　次根与奇行参考的比较

仍用 $w=\theta\sqrt r$。由 $i+1\ge r,\ i+\ell\ge r-1,\ \sigma+\Re S\ge0$，
$$
     |A^-_i|\le1.12\,g(w)\,\exp(-r(\sigma+\Re S)).
$$
选取下表中的 $\alpha$，把积分按 $\theta\sqrt L\le\alpha$ 与否分开。在前一段，
$$
 \Re z=\mathbb E\cos(\theta Y)\ge\cos(\theta\sqrt L)\ge\cos\alpha .
$$
这是 Jensen 不等式，函数 $\cos(\min(\sqrt x,\pi))$ 在 $x\ge0$ 上凸且非增，并且不大于 $\cos\sqrt x$。

若 $\Re z\ge0$，有 $\Re S\ge\operatorname{arsinh}(d\Re z)\ge\sigma\Re z$。若 $\Re z<0$，则 $\Re S\ge B\Re z$，只要用 $\cos(\Im S)\ge\sqrt{1-d^2}$ 及负半轴上 $\operatorname{arsinh} t\ge t$ 即得。故 $\sigma+\Re S\ge e f$，其中
$$
 f=1+\min(\cos\alpha,1.12\cos\alpha).
$$
用 $\int_0^\infty g(w)dw\le\sqrt{124\pi/240}<1.28$，有
$$
  1.12\sqrt V\int_0^\infty g(w)\exp(-fy)\,dw
       \le 1.12\cdot1.28\sqrt{1+y/2}\exp(-fy)\le E .
$$
积分界用 Beta 积分和 $\Gamma(60.5)^2\le\Gamma(60)\Gamma(61)$。末步用 $2U\le2.14y/\phi$，以及 $f-2.14/\phi>0.36$，后者只需在每段 $a$ 的左端核验。$1.12\cdot1.28\sqrt{1+y/2}\exp(-0.36y)$ 从 $y=2$ 起递减且小于 1。

后一段从 $w_0=\alpha\sqrt{r/L}$ 开始，贡献至多
$$
 H(w_0,V)=1.12\sqrt V\,\frac{124}{120w_0}
               (1+w_0^2/124)^{-60}.                              \tag{10}
$$
这是把 $g(w)$ 乘以 $w/w_0$ 后积分。给定 $a\in[A_1,A_2]$，写 $L_*=(A_2-1)^2+1\ge L$，$V_* =12.5\ge V$（当 $a\le12$，由 $V\le1+e+b$ 且 $b=a-1+2a/(\exp(2a)-1)<a-1+0.12$）。按下表选参。

| $a$ 的区间 | $\alpha$ | $R_0$ |
|---|---:|---:|
| $[1.8,2.5]$ | 0.8 | 124 |
| $[2.5,3]$ | 1.25 | 124 |
| $[3,4]$ | 1.5 | 124 |
| $[4,5]$ | 1.8 | 124 |
| $[5,6]$ | 2 | 124 |
| $[6,7],[7,8],[8,9],[9,10],[10,12]$ | 2.1 | $4.6L_*$ |

* 若 $r\ge R_0$，置 $W=\alpha\sqrt{R_0/L_*}>4$。则 $rH(w_0,V)\le R_0H(W,V_*)<0.10$，因为 $w(1+w^2/124)^{-60}$ 在 $w\ge4$ 递减。
* 若 $r<R_0$，必有 $A_1\ge6$。置 $r_0=124$，在 $A_1\ge9$ 时改取 $\max(124,\exp(A_1)/46)$。由 (2) 及 $e\le1/b$ 得 $r\ge r_0$，因为 $a\ge9$ 时 $\sqrt{b^2-1}\ge\sqrt{7/9}\,a$，$\phi\ge0.499\exp(a)/a$。此时
  $$
  H(w_0,V) / E
  \le H(\alpha\sqrt{r_0/L_*},V_*)\,
       \exp\!\left(\frac{2(R_0+2)}{\phi(A_1)\sqrt{(A_1-1)^2-1}}\right)<0.10 .
  $$
  这里 $\phi(A_1)=\sinh(A_1)/A_1$。

表中两组核验的最大上界分别小于 $0.058,0.044$，见[运行记录](verification/two_derivative_middle.txt)。对 $a\ge12$，取 $\alpha=2.1$。同样 $f-2.14/\phi>0.36$，用 $r_0=\exp(a)/46,\ W=2.1\sqrt{r_0}/a>10$，得 $rH(w_0,V)\le r_0 H(W,1.2a)<0.10$。右端在 12 处已小于目标，其对数导数为
$$
        \frac12+\frac{3}{2a}-60\frac{W^2}{124+W^2}(1-2/a)<0 .
$$

综上，次根各行的模积分至多 $E+\max(0.10E,0.10/r)$，给出 (6) 最后一项。证明至此完成。

## 7　复算

~~~sh
python -B -E -S -X utf8 two_derivative_middle.py
~~~

[程序](two_derivative_middle.py)只用标准库的整数和有理数。根号用整数平方根在 $10^{-16}$ 网格上向外取界。算指数先把非负参数除以 64，求到 18 阶，尾部从第 19 项起用等比上界，再外包平方六次，负参数取倒数。余弦下界用到 10 阶的交错展开。无需导入数值积分包。本文的比较沿用[后段长度](07-derivative.md)第 3 节已经核验的 Gamma 核常数。

**补充交叉检查。** [另一程序](two_derivative_cross.py)使用 python-flint 0.9 的 112 位 Arb 区间算术，没有调用上面的有理数程序。它对 $a\le12$ 的参数区域自适应二分，直接以 $L=b^2+c$ 和四阶复合求导式检验 (7)。主弧改用 4096 个等宽区间直接包住指数与余弦，第一段高斯尾改用 $x^2\le x^3/7$。包括尾部后仍有 $1.146<Z<1.439,\ \Delta>0.281$。

交叉检查还把 (10) 中的切点改为依赖 $a$ 区间左端 $A_1$ 的值。令 $q=2(126/124)/(\sqrt{1-0.31^2}\,\phi(A_1))$，$v=q+0.36-1$，取 $\alpha=\arccos(\max(v,v/1.12))$，则 $f=q+0.36$。在 $x=1/r$ 上直接估计 (10)，其中 $(1+w_0^2/124)^{-1}=x/(x+\alpha^2/(124L))$，因此可把 $x=0$ 作为端点参与检验。结果见[第二份记录](verification/two_derivative_cross.txt)。这次交叉检查限于有限 $a$ 区间和积分常数，无界段仍按正文解析估计。

~~~sh
python -B -E -S -X utf8 two_derivative_cross.py /path/to/python-flint-parent
~~~

末项为包含 flint 包的目录。仅复算主证明时可省略整个补充检查。
