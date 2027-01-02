# 长串按单格均值分段的主、次根比较

2026-12-21 · [格点反演](08-mid.md) · [长串的倾斜方程](08-long.md) · [更远的长串](09-tail.md) · [有理核验](mid_finite_low_t.py) · [记录](verification/mid_finite_low_t.txt)

**定理。** 对四方向，设 $p\ge P,\ p\ge25,\ k\ge K\ge34$，记 $u=(n-\epsilon)/p,\ \lambda=z/p^2,\ \Lambda=z/P^2$。设
$$
 3r/4\le u\le3r+4,\qquad \lambda\ge50.
$$
按下述方程 (1) 取 $t\in[.36,4.6]$。若 $re\ge2.5$，并且 $F\ge1$、$p>P$ 或[远端条件](09-tail.md) (1) 三者至少有一条成立，则
$$
                           G_{n,k}>D_K(\Lambda).
$$
当 $F\ge1$ 时可直接取 $P=p,K=k$。$p\ge34$ 自动有 $F\ge1$。当 $p=P<34$ 时，远端条件在每个全局安全点都成立。

## 1　倾斜方程与参考值

沿用[格点中段](08-mid.md)式 (2) 的量，记
$$
 \begin{gathered}
 a=t/2,\quad H=t/p,\quad g=H/(\exp H-1),\quad G_0=H+g,\quad\omega=gG_0,\quad
 \phi=\sinh(a)/a,\quad F=g\phi,\\
 b=a\coth a-G_0,\quad c=\omega-\phi^{-2},\quad L=b^2+c,\quad
 d=F/(2\sqrt\lambda)=\sinh\sigma,\quad e=\tanh\sigma,\quad y=re,\\
 M=G_0+a-be,\qquad V=\omega+e(L-b^2e^2).
 \end{gathered}
$$
取[长串方程](08-long.md) (1)，$\mu_r$ 是未标记铺砖行在单格质量 $F$、双格质量 $\lambda$ 时的单格数均值，
$$
 t(u-r/2)+b\mu_r=sG_0,\qquad
 \mu_r=(r+1)e
 \begin{cases}
 \coth((r+1)\sigma),& r\ \text{奇},\\
 \tanh((r+1)\sigma),& r\ \text{偶}
 \end{cases}
 -e^2 .                                                         \tag{1}
$$
在 $.18\le a\le2.3$ 有 $0\le b\le a^2/3$，用 $a\coth a\ge1+a^2/(3+a^2)$ 及 $G_0\le1+H/2+H^2/12$。$t=.36$ 时左侧至多 $.36(2.5r+4)+.18^2 r/3<r-1$，$t=4.6$ 时左侧至少 $1.15r>(r+1)G_0$，故有解。$0<t\le.36$ 同样由左端的上界排除。这里只要求使用同一个解。

有
$$
 \log F\ge a^2/(6+a^2)-a/p-a^2/(6p^2),\qquad
 \log F\ge-1.52/p^2,\qquad F>.997 .
$$
第一式用 $\log(1+a^2/6)\ge a^2/(6+a^2)$ 和 $\log(\sinh x/x)\le x^2/6$，后者积分 $x\coth x-1\le x^2/3$。$a\ge.25$ 或 $p\ge34$ 时第一式右侧非负，因 $a/(6+a^2)$ 在该段递增。$a\le.25$ 用 $6+.25^2$ 代入分母再配方。

令 $j$ 为首个不小于 $K$ 的奇数，置
$$
 \begin{aligned}
 m&=j+1,\qquad N=r+1+\mathbf1_{2\mid r},\qquad
 \sigma_*=\operatorname{arsinh}(1/(2\sqrt\Lambda)),\qquad
 \eta=\sqrt{(m+1)/(N+1)}\,\sigma_*,\\
 E&=\exp(-2(r+1)\sigma),\quad E_N=\exp(-2N\sigma),\quad
 E_*=\exp(-2N\max(\sigma,\eta)),\qquad
 J=(1-1/(2r))\frac{1+E_*}{1-E_*}.
 \end{aligned}
$$
则 $0<E_*\le E_N\le E\le\exp(-2y)<.007$，$.985<J<1.02$，且
$$
                         J\le\sqrt{1-D_K(\Lambda)/(k+1)}.         \tag{2}
$$
确实，$m\le k+2,\ m\le N,\ k+1\ge r$。按[奇列基准](03-single.md)，右端的平方至少为
$$
 1-\frac m{(m+1)(k+1)}+
 \frac{m^2\cosh^2\sigma_*}{(m+1)(k+1)\sinh^2(m\sigma_*)}.
$$
头两项之和至少为 $1-(r+1)/(r(r+2))>(1-1/(2r))^2$。由 $N\eta\ge m\sigma_*$ 和 $\sinh x/x$ 递增，末项至少为 $N^2/((N+1)(k+1)\sinh^2(N\eta))$，其分子系数 $N^2/((N+1)(k+1))\ge(r+1)/(r+2)>(1-1/(2r))^2$。相加得到 (2)。

## 2　三行的比较式

用[格点反演](08-mid.md)第 4 节，区别在于 (1) 替换了 $tu=rM$。在 $0\le H\theta\le\pi$ 写
$$
 \begin{gathered}
 x=\theta\sqrt{rV},\qquad w=\theta\sqrt r,\qquad
 T=\frac{\exp H-1}{\exp(H(1-\mathrm i\theta))-1},\qquad
 S=\operatorname{arsinh}(d z_1),\\
 \Psi=\log T+\mathrm i a\theta+S-\sigma=\xi+\mathrm i\tau,\qquad
 \Psi_-=\log T+\mathrm i a\theta-S-\sigma .
 \end{gathered}
$$
$z_1$ 是倾斜单格 $Y$ 的特征函数，$\mathbb E Y=-b,\ \mathbb E Y^2=L,\ |Y|\le a$。由 $\lambda\ge50,\ F\le\phi$ 得 $e<.151,\ d<1$，可以全弧分两根。设 $\ell=s+1-r\in\{0,1,2\}$ 及
$$
 \frac{\nu}{1-\nu}=\frac{2\epsilon(\exp H-1)e}{(1-\exp(-2a))(1+e)},\qquad
 A_c=T^{r+\ell}\frac{\cosh\sigma}{\cosh S}
        \exp(\mathrm i(ra-tu-H)\theta).
$$
两根的中心振幅分别为
$$
 \begin{aligned}
 A&=A_c\exp(r(S-\sigma))\left((1-\nu)\exp(S-\sigma)+\nu\exp(-\mathrm i a\theta)\right),\\
 A^-&=A_c\exp(-(r+1)(S+\sigma))
    \left((1-\nu)-\nu\exp(S+\sigma-\mathrm i a\theta)\right).
 \end{aligned}
$$
三行的正半弧积分
$$
 I_q=\int\Re\!\left(A\exp(q\Psi)+(-1)^{r+q}A^-\exp(q\Psi_-)\right)dx,
 \qquad q=-1,0,1,
$$
等于实际行乘以关于 $q$ 成正等比的因子。设
$$
 \begin{aligned}
 Z&=\int\Re A\,dx,\qquad
 \Delta=\frac{rV}{M^2}\int\Re\big(A(1-\cosh\Psi)\big)\,dx,\qquad
 D=\frac{M^2}V\Delta-.504 Z,\\
 X&=\int\Re A^-\,dx,\qquad \bar X=\int\Re(A^-\cosh\Psi_-)\,dx .
 \end{aligned}
$$
因 $(J-1)-(J+1)E_*=-(1+E_*)/(2r)$，直接展开得
$$
 r\left(J I_0-\frac{I_{-1}+I_1}2\right)
 \ge D-r\left((-1)^{r+1}(JX+\bar X)-(J+1)E_N Z\right)
       -r(J+1)(E_N-E_*)Z.                                        \tag{3}
$$
下面三列分别给出 $D$ 的下界及两个扣除量的上界。每行第一项严格大于其余两项之和。结合算术几何平均和 (2) 即为所求。

| $a$ | $r$ | 主根 | 次根 | 参考修正 |
|---|---:|---:|---:|---:|
| $[.18,.28]$ | $[34,50]$ | .050 | .030 | .012 |
| 同上 | $[50,100]$ | .110 | .030 | .022 |
| 同上 | $[100,\infty)$ | .166 | .030 | .102 |
| $[.28,.45]$ | $\ge34$ | .078 | .034 | 0 |
| $[.45,.70]$ | $\ge34$ | .27 | .131 | 0 |
| $[.70,1]$ | $\ge34$ | .57 | .146 | 0 |
| $[1,1.5]$ | $\ge34$ | .82 | .194 | 0 |
| $[1.5,1.9]$ | $\ge34$ | 1.25 | .281 | 0 |
| $[1.9,2.3]$ | $\ge34$ | .84 | .613 | 0 |

## 3　主根相位的抵消

设 $B=e/\sqrt{1-2e^2},\ \gamma=\sigma-\Re S$。按[中段估计](09-mid.md)第 3 节及其记号 $D_a=\exp(-a)a^3/(pF)$，
$$
 \begin{aligned}
 e(1-d^2)(1-\Re z_1)&\le \gamma\le B L\theta^2/2,\qquad
 |S'|\le B\sqrt L,\qquad |(\log\cosh S)'|\le B^2\sqrt L,\\
 -k_1\theta^3 &\le\arg T-G_0\theta
       \le-\max(0,k_1-k_5\theta^2)\theta^3,\qquad
 k_1=\omega(G_0+g)/6,\quad k_5=G_0^3/5,\\
 -c_a\theta^3&\le\Im S+be\theta\le c_b\theta^3,\\
 6c_a&=eD_a+(3e^3+B^3+3B^5)L^{3/2},\\
 6c_b&=(1+2e^2)eaL+(B^3+3B^5)L^{3/2}.
 \end{aligned}                                                     \tag{4}
$$
几何相角的五次改进用 $\arg T=H\theta+\sum_{m\ge1}\exp(-mH)\sin(mH\theta)/m$ 和 $\sin x\le x-x^3/6+x^5/120$（$x\ge0$）。其中 $H^5\sum_{m\ge1}m^4\exp(-mH)\le24\omega G_0^3$。

将 $A$ 的括号两项分别记为第 $j=0,1$ 份，权重为 $1-\nu,\nu$，相位为 $\zeta_j$。关键是先按 (1) 合并其线性相位。确切地，
$$
 \begin{aligned}
 \zeta_j={}&\big(g+b(\mu_r-(r+1)e)-j(a-be)\big)\theta-\arg\cosh S\\
   &+(r+\ell)(\arg T-G_0\theta)+(r+1-j)(\Im S+be\theta).
 \end{aligned}                                                     \tag{5}
$$
由 (1)，$|\mu_r-(r+1)e|\le e^2+2y/(\exp(2y)-1)< e^2+.034$。

**统一取值规则。** 在表中各段 $a\in[a_-,a_+]$，凡下文正项需上界时，对 $H,G_0,\omega,\phi,b,L,e,V,\nu$ 顺次使用
$$
 \begin{gathered}
 H_+=2a_+/25,\quad G_+=1+H_+/2+H_+^2/12,\quad
 \omega\le1,\quad \phi_+=\sinh(a_+)/a_+,\quad b_+=a_+\coth a_+-1,\\
 L_+=1-\phi_+^{-2}+b_+^2,\qquad e_+=\phi_+/\sqrt{\phi_+^2+200},\quad
 V_+=1+e_+L_+ .
 \end{gathered}
$$
$\nu_+$ 将 $\epsilon,a,e,p$ 代为 $1,a_+,e_+,25$，因 $(\exp(2a/p)-1)/(1-\exp(-2a))$ 递增。下界用
$$
 o=1-H_+^2/12\le\omega\le V,\quad g_-=1-H_+/2\le g,\qquad
 m_0=1+a_--b_+e_+\le M .
$$
$k_1$ 的上下界为 $k_+=(G_++1)/6$、$k_-=o(1+g_-)/6$。其余 $k_5,B,d,L,c_a,c_b,e,\nu$ 在数值上界中用各自上界，$D_a$ 用 $\exp(-a_-)a_+^3/(25\cdot.997)$。记 $q_0$ 为 $1/r$ 的上界，置
$$
 \begin{aligned}
 D_*&=b_+(.034+e^2)+B^2\sqrt L,\qquad d_0=1+D_*,\quad d_1=g_--D_*,\\
 d_3&=(1+2q_0)k_++(1+q_0)c_a,\qquad
 d_+(v)=\max(0,k_--k_5 v)-(1+q_0)c_b.
 \end{aligned}
$$
则 (4)、(5) 与 $0\le a-be\le a$ 给
$$
 (d_1-j a_+-d_3 w^2)\theta\le\zeta_j\le
                   (d_0-d_+(\theta^2)w^2)\theta .                \tag{6}
$$

## 4　主根积分的有理下和

在 $0\le x\le5$，$H\theta<\pi$。置 $h=\sqrt{q_0/o}$，$\theta\le hx$，$x^2/V_+\le w^2\le x^2/o$。以 $A_0,A_1$ 夹住 $A$ 两份各自的模，不计权重。另以 $A_2$ 控制各模乘 $\exp(|\xi|)$。以下给出脚本所用的公式。

**首三行。** 若表中 $r\in[R_0,R_1]$，则
$$
 \begin{aligned}
 A_0&=\min_{R=R_0,R_1}(1+x^2/R)^{-(R+2)/2}
                 \exp(-(1+q_0)BLx^2/(2o)),\\
 A_1&=(1+\kappa x^2/R_0)^{-R_0/2}\exp(B^2Lh^2x^2),\qquad
 \kappa=o(1-25 H_+^2 h^2/12)/V_+,\\
 A_2&=A_1\exp(q_0(1+BL)x^2/(2o)).
 \end{aligned}
$$
$R=\infty$ 的因子用 $\exp(-x^2/2)$。确实 $|T|^{-2}=1+\omega\theta^2\operatorname{sinc}^2(H\theta/2)$，而
$1\le|\cosh\sigma/\cosh S|\le\exp(B^2 L\theta^2)$，见[中段](09-mid.md)式 (5)。下界只须在两个端点比较 $(r+2)\log(1+x^2/r)$。令 $z=x^2/r$，该式作为 $z$ 的函数，其导数符号为
$$
             2-x^2\frac{(1+z)\log(1+z)-z}{z^2}.
$$
分式等于 $\int_0^1(1-v)/(1+vz)\,dv$，故最大值在端点。上界用 $(1+\kappa x^2/r)^r$ 递增和 $|\xi|\le(1+BL)\theta^2/2$。

**其余各行。** 用
$$
 \begin{aligned}
 X_0&=(1-ed^2L/o)/2-B^2Lh^2,&
 X_1&=(1/4+H_+^2/24+eLa_+^2/24)h^2/o,\\
 X_2&=(1+2q_0+(1+q_0)(B-e+e^3)L/o)/2,\\
 A_0&=\exp(-X_2x^2),&
 A_1&=\exp(-X_0x^2+X_1x^4),\qquad A_2=A_1\exp(q_0x^2/2).
 \end{aligned}
$$
下界用 $|T|^{r+2}\exp(-(r+1)BL\theta^2/2)$ 和 $V=\omega+e(L-e^2b^2)$，其中 $B-e+e^3$ 对 $e$ 递增。上界为[中段](09-mid.md)式 (5) 对 $\exp(r\xi)$ 和 $\exp((r-1)\xi)$ 的结果。

**相位与二阶差。** 用 (6) 给出
$$
 \begin{aligned}
 P&=hx\left(d_0-d_+(h^2x^2)
   \begin{cases}
    x^2/V_+,&d_+(h^2x^2)\ge0,\\
    x^2/o,&d_+(h^2x^2)<0
   \end{cases}\right)_+,\\
 P_j&=hx(d_3x^2/o+j a_+-d_1)_+,\qquad
 C_j=\cos(\min(\pi,\max(P,P_j))).
 \end{aligned}
$$
于是 $-P_j\le\zeta_j\le P$。取 $C=(1-\nu_+)C_0+\nu_+C_1$，则
$$
                  \Re A\ge Z_0=(A_0(1+C)-A_1(1-C))/2,\qquad
                  \Re A\le A_1.
$$
这里用 $C_1\le C_0$ 和[中段第 4 节](09-mid.md)的复振幅界。置
$$
 \begin{gathered}
 T_0=1-q_0(k_++c_a)x^2/(o m_0),\qquad
 T_1=1+q_0 c_b x^2/(o m_0),\\
 d_m=(G_++a_+)h,\qquad d_\xi=(1+BL)h/m_0 .
 \end{gathered}
$$
由 (4) 有 $0\le M\theta T_0\le\tau\le M\theta T_1$。若 $d_m xT_1\le\pi$，令 $W$ 是两份的加权上界，每份在 $P_j\le\pi$ 时取 $\min(1,P)$，其余取 1，权重仍按 $\nu_+$。若 $d_m xT_1>\pi$ 则一律取 $W=1$。因 $\xi\le0$，当 $0\le\tau\le\pi$ 时 $\Im A\sinh\xi\sin\tau$ 的损失只在 $\Im A$ 为正时出现。按实、虚部分解，$\Delta$ 的被积函数至少为
$$
 \frac{Z_0x^2}2
 \begin{cases}
 T_0^2(1-(d_m xT_1)^2/12)_+,& Z_0\ge0,\\
 T_1^2,& Z_0<0
 \end{cases}
 -A_2\left(d_\xi^2x^4/8+d_\xi x^3 T_1 W/2\right).
$$
这用了 $\cosh\xi-1\le\xi^2\exp(|\xi|)/2$、$|\sinh\xi|\le|\xi|\exp(|\xi|)$、$|\sin\tau|\le\tau$ 及 $|\xi|\le(1+BL)\theta^2/2$。

**余弧。** 在 $H\theta\le.25,\ .25<H\theta\le1,\ 1<H\theta\le\pi$ 三段，分别取 $c=.99,.90,.40$，则
$$
 |T|^{r-1}\le (1+cw^2/r)^{-(r-1)/2}\le g_c(w)=(1+cw^2/34)^{-16}.
$$
前两段用 $\operatorname{sinc}^2 v\ge1-v^2/3$，第三段用 $\operatorname{sinc}v\ge2/\pi$。当 $x\ge5$ 时三段起点至少为 $w_0=5/\sqrt{V_+},1.35\sqrt{34},5.43\sqrt{34}$。将各段 $\int_{w_0}^\infty w^2 g_c(w)\,dw$ 之和乘 $V_+^{3/2}/\sqrt{1-2e^2}$，称为 $B_1$，积分时将平方上放为立方除以下端点。因 $|\Psi'|\le G_++a_++B\sqrt L$ 及 $|1-\cosh\Psi|\le|\Psi|^2\exp(|\xi|)/2$，$Z,\Delta$ 的余弧绝对值依次至多
$$
             B_1/25,\qquad B_1(G_++a_++B\sqrt L)^2/(2m_0^2).
$$

[脚本](mid_finite_low_t.py)在 $[0,5]$ 按 $1/256$ 等分，以相应端点取区间包围，$-X_0x^2+X_1x^4$ 的上界取两端最大值。$C_j$ 取[连续页脚本](two_derivative_middle.py)的十次下界。加入余弧后 $1.16<Z<1.32$，首三行更有 $Z<1.29$。$\Delta$ 的下界乘 $m_0^2/V_+$ 再扣 $.504 Z$ 得表中第一列界。

## 5　次根的共有项

本节只须按 $a$ 的七段取值，令 $q_0=1/34$。记
$$
 f=|A_c|,\qquad \alpha=(r+1)\gamma,\qquad
 \zeta=2\nu e/(1-e),\qquad C_*=\sqrt{V_+/(1-2e_+^2)}.
$$
把 $E\Re A$ 视为中心与两邻平均的共有项。由第 2 节有
$$
 \begin{aligned}
 \Re A&\ge f\left(\exp(-\alpha)
               -\tfrac12\big((1-\nu)\zeta_0^2+\nu\zeta_1^2\big)\right),\\
 |A^-|&\le f E\exp(\alpha)(1+\zeta),\\
 |\cosh\Psi_-|&\le1+\frac12(\theta^2/2+2\sigma)^2
                              |T|^{-1}\exp(2\sigma).
 \end{aligned}                                                     \tag{7}
$$
首行用 $\cos\zeta_j\ge1-\zeta_j^2/2$，两份的相对模各在 $[\exp(-\alpha),1]$ 中。次行用 $\exp(2\sigma)=(1+e)/(1-e)$，末行用 $|\Re\Psi_-|\le-\log|T|+2\sigma$。

**外段。** 对 $\theta\ge1$，在上节三个 $H\theta$ 范围使用相同的 $g_c$，起点分别改为 $w\ge l\sqrt r,\ l=1,1.35,5.43$。由 $\sigma+\Re S\ge0$，在外段对 $X,\bar X$ 及 $EZ$ 取模，两项相加并乘 $r$ 后的成本至多
$$
 C_*(1+\zeta+.007)\sum_{c,l}\frac{34\sqrt r}{30cl}
              (1+cl^2r/34)^{-15}<.00030.                          \tag{8}
$$
这里以 $w/(l\sqrt r)$ 放大被积函数，然后代入 $r=34$。

**内段。** 在 $\theta\le1$，令
$$
 \begin{aligned}
 g_1(w)&=\min(g_{.99}(w),\exp(-.332w^2)),\\
 g_2(w)&=g_1(w)\exp((1+q_0)BLw^2/2).
 \end{aligned}
$$
由 $\log(1+.99\theta^2)\ge\theta^2\log 1.99$，分别控制 $|T|^{r-1}$ 和 $|T|^{r-1}\exp(\alpha)$。为简便以 $B,L,e,\nu,\zeta$ 表示本段盒内的上界，$B/e$ 也在 $e_+$ 取值。由 (6) 取
$$
 \begin{aligned}
 D_j&=\max\big(0,\ d_0-d_+(\min(1,q_0 w^2))w^2,\ d_3 w^2-d_1+j a_+\big),\\
 P&=w^2((1-\nu)D_0^2+\nu D_1^2)/2,\\
 Y_0&=2.5,\qquad L_1=(1+q_0)Y_0(B/e)L w^2/2,\\
 L_2&=q_0w^4/8+1.02e w^2+2\cdot1.02^2 e Y_0 .
 \end{aligned}
$$
因 $|\zeta_j|\le D_j\theta$，$r$ 乘相位损失不超过 $P$。先将上面 $Y_0$ 取为实际 $y$，则 $r\alpha\le L_1$，$r(\theta^2/2+2\sigma)^2/2\le L_2$，后一式用 $\sigma\le1.02e$。由
$\exp(\alpha)-\exp(-\alpha)\le\alpha(1+\exp\alpha)$ 及 $E\exp(2\sigma)\le\exp(-2y)$，代入 (7)、(8) 得
$$
 \begin{aligned}
 r\big(\max(|X|,|\bar X|)-EZ\big)&\le.00030+
                    (y/Y_0)\exp(-2y)\,\mathcal U,\\
 \mathcal U&=C_*\int_0^\infty
 \left(P g_1+L_1(g_1+g_2)+
            \left(\frac{2\nu Y_0}{1-e}+(1+\zeta)L_2\right)g_2\right)dw .
 \end{aligned}                                                     \tag{9}
$$
右侧已恢复 $Y_0=2.5$，因每一项对 $y$ 至多一次且系数非负。

**偶数行。** 奇数行直接有 $E_N=E$。偶数行若 $a\ge.45$，由 $r(E-E_N)\le2y\exp(-2y)$，把 (9) 乘 $J+1$ 后再加 $.09$ 足够。在 $a\le.45,\ y\ge4$ 时，此项至多 $.0072$，且 $(y/Y_0)\exp(-2y)\le.08\exp(-5)$。

余下 $a\le.45,\ y\le4$。偶行中心的次根以前面的正号出现。将 $A^-$ 中无首边项的相位写作 $\zeta_0-2(r+1)\Im S$，其绝对值不超过 $(D_0+8(1+q_0)(B/e)\sqrt L)\theta$。用 $\cos v\ge-v^2/2$，首边项取模，得到
$$
 -X\le.00030/r+E\,\mathcal T,\qquad
 \mathcal T=C_*\int_0^\infty\left(
 \frac{q_0 w^2}2\left(D_0+8(1+q_0)(B/e)\sqrt L\right)^2
                 +\nu\frac{1+e}{1-e}\right)g_2\,dw<.28.
$$
故 $\mathcal T<.25 Z$，又 $E_N/E=\exp(-2\sigma)>.85$，$.25J+1<.85(J+1)$。中心用这一单边界，两邻平均用 (9)，足以取消 $E-E_N$ 的代价。

**核验。** 在 $0\le w\le14$ 按 $1/64$ 等分。$g_2$ 上界可再与 $\exp(-(.332-(1+q_0)BL/2)w^2)$ 取小。$.332-(1+q_0)BL/2>.12$，而 $w\ge14$ 时两个积分在 $C_*$ 以内的被积函数都小于 $10w^6\exp(-.12w^2)$。这直接用 $d_3<1,\ d_0<2,\ d_1>0,\ (1+q_0)c_b<1,\ 8(1+q_0)(B/e)\sqrt L<16$ 及盒端点可得。将六次幂上放为七次幂除以 14，尾积分小于 $.01$。沿第 2 节表中的七个 $a$ 区间，$2.02(.00030+\exp(-5)\mathcal U)$ 依次小于
$$
                   .030,\ .034,\ .041,\ .056,\ .104,\ .191,\ .523.
$$
首两段的 $\mathcal T$ 分别小于 $.161,.273$。结合上述偶数行的估计，即得表中次根一列。

## 6　最短模式的参考修正

若 $F\ge1$ 或 $p>P$，则 $pF\ge P$，后一种情形用 $F\ge1-1.52/p^2$。此时 $\sigma\ge\sigma_*\ge\eta$，故 $E_N=E_*$。以下设 $\eta>\sigma$，只有 $a<.25,\ p=P,\ \Lambda=\lambda$，且有[远端条件](09-tail.md)
$$
                  d_j(P,\Lambda)\ge0,\qquad
       \big(\Lambda\le10^{26}\ \text{或}\ D_K(\Lambda)\le.2\big) .
$$
记 $x_*=\tanh\sigma_*<.071,\ \delta=-\log F\le1.52/p^2$。对 $\operatorname{arsinh}$ 的自变量取对数后求导得
$$
 \sigma\ge F\sigma_*,\quad \sigma_*-\sigma\le\delta x_*,
 \quad x_*\le e/F,\qquad E_N-E_*\le 2N\delta x_* E_N .
$$
于是 $r\le50$ 或 $r\le100$ 时，(3) 末项各自至多
$$
 2.02\cdot1.29\cdot\frac{2\cdot1.52}{625}\,
        \frac{r+2}{.997}\,y\exp(-2y)<.012\quad\text{或}\quad .022.
$$

对更大的 $r$，$\eta>\sigma$ 还给 $N+1<(m+1)\exp(2\delta)$，故 $N<1.009m$，$m\sigma_*\ge y/1.009>2.47$。按[远端第 2 节](09-tail.md)及[前页式 (8)](08-tail.md)，写
$$
 \mu_j^*=m x_*\coth(m\sigma_*)-x_*^2,\qquad
 T_j=\frac{\mu_j^*}{1+(1-x_*^2)\sinh^2(m\sigma_*)}.
$$
一阶条件给 $mT_j\le p+1.086$，且 $D_K(\Lambda)\le.2$ 时 $\mu_j^*\le1.35p$。若 $\mu_j^*>1.35p$，则 $\Lambda\le10^{26}$，因此 $1/\sigma<3\cdot10^{13}$，$N\sigma\ge Fm\sigma_*>32$，这里用 $\mu_j^*\le1+m\sigma_*$。所以 $rE_N<10^{-11}$。

若 $\mu_j^*\le1.35p$，则 $mx_*\le\mu_j^*+x_*^2<1.351p$。于是
$$
 E_N\le \exp(2m\delta x_*)\exp(-2m\sigma_*)\le1.18\exp(-2m\sigma_*),
 \qquad
 mT_j\ge\frac{4\cdot.998}{1.008^2}m^2x_*\exp(-2m\sigma_*).
$$
末式用了 $\mu_j^*\ge.998mx_*$ 和 $\exp(-2m\sigma_*)<.008$。故
$$
 r(J+1)(E_N-E_*)Z\le
 2.02\cdot1.29\cdot\frac{1.52}{2p^2}
 \frac{1.009^2\cdot1.18\cdot1.008^2}{.998}(p+1.086)<.102 .
$$
这就证明了表中最后一列，完成 (3) 的比较。

[脚本](mid_finite_low_t.py)只使用 Python 标准库，双曲函数、平方根和指数用[中段的有理外包](two_derivative_middle.py)。运行命令如下。

~~~sh
python -B -E -S -X utf8 mid_finite_low_t.py
~~~
