# $p\ge55$ 的短串正性与接触斜率

2026-12-21 · [记号和原格距比较](09-integral.md) · [精确反演](08-integral.md) · [独立驱动](two_structure_10.cpp) · [公共区间核](two_structure_lattice.hpp) · [有理常数](two_structure_10_bounds.py) · [覆盖程序](two_structure_10.py)

## 1　结论

沿用[原格距比较式 (1)](09-integral.md)的四方向、$N=n-\epsilon,\ q=1/\sqrt r,\ m=s+1-r$ 及下列参数
$$
 \begin{gathered}
 H=t/p,\quad G_0=H/(1-\exp(-H)),\quad g=G_0-H,\quad
 \omega=gG_0,\quad \alpha=t/(\exp t-1),\quad\eta=\alpha(t+\alpha),\\
 W=\omega-\eta,\quad b=t/2-G_0+\alpha,\quad
 e=(1+4\lambda\eta/g^2)^{-1/2},\quad f=e(1-e^2),\\
 M=G_0+t/2-be,\qquad V=\omega+eW+b^2 f,\qquad H(N+1)=rM .
 \end{gathered}                                                    \tag{1}
$$
$G(n)=(k+1)(1-R)$，$R$ 为两邻列系数之积除以中心系数平方。只对中心列非零的情形讨论。$G_\lambda$ 的微分固定实际整数 $n,p,k$ 和方向。

**定理。** 取 $p\ge55,\ k\ge124$，$0<\lambda=z/p^2\le100k^2$。若 (1) 的解满足 $t\le64,\ be\ge1$，则
$$
                             G(n)>0.01 .                            \tag{2}
$$
若另有 $\lambda\le k^2/36,\ G(n)\le1$，则
$$
 \begin{aligned}
 G(n+1)\ge G(n)&\quad\Longrightarrow\quad \lambda G_\lambda(n)>-0.25,\\
 G(n-1)\ge G(n)&\quad\Longrightarrow\quad \lambda G_\lambda(n)<-0.001 .
 \end{aligned}                                                       \tag{3}
$$
在 (3) 的假设下再要求 $\lambda\le2000$ 时，必有 $8<t<20$，并且
$$
           G(n-1)\ge G(n)\quad\Longrightarrow\quad
                      \lambda G_\lambda(n)<-0.03 .                  \tag{4}
$$
(2) 不用任何相邻长度比较。两侧斜率也分别只需一侧的长度比较。与[原格距比较第 1 节](09-integral.md)相同，$u=(n-\epsilon)/p\le r/2$ 给 $be\ge1$。若 (1) 无正解，则右邻列为零，$G(n)=k+1$，该边界只需 $p>2$。

**为什么只在 $\lambda\le k^2/36$ 检验斜率。** 令 $j$ 为从 $k$ 起首个奇数，$m_0=j+1$，$\sigma_0=\operatorname{arsinh}(1/(2\sqrt\lambda))$。奇行铺砖多项式的闭式给
$$
 C_j(1,\lambda)=\lambda^{j/2}
               \frac{\sinh(m_0\sigma_0)}{\cosh\sigma_0}.
$$
若 $\lambda\ge k^2/36$，则 $m_0\sigma_0\le3(1+2/k)<3.049$。因此
$$
 \sinh^2(m_0\sigma_0)<\exp(2\cdot3.049)/4<112<m_0 .
$$
从而 $D_k(\lambda)\le O_j(\lambda)<0$。所以在 (2) 的范围内，若 $G(n)\le D_k(\lambda)$，必有 $\lambda< k^2/36$ 及 $G(n)<1$，可直接使用 (3)。定理没有对 $k^2/36<\lambda\le100k^2$ 的任意局部极小点断言 (3)。

### 预备界

因 $b\le(t/2)\coth(t/2)-1$，在 $be\ge1$ 下必有 $t>3.5$。以下取 $3.5\le t\le64$，于是
$$
 0<H\le H_*=64/55,\quad 1+H/2\le G_0\le1+H/2+H^2/12<1.70,\quad
 1-H^2/12\le\omega\le1,\quad e>1/32 .
$$
由 $V\ge\omega+W$ 以及 $\eta(t)$ 递减，有
$$
 \begin{array}{c|cccc}
  & b & W & V & 1.1/\sqrt{124V}\\\hline
 3.5\le t\le8 &\ge1 &>0.60 &>1.60 &<0.08\\
 8\le t\le64 &>2.92 &>0.865 &>1.752 &<0.075
 \end{array}                                                        \tag{5}
$$
第一行还用了 $H\le8/55$。第二行的 $b$ 用 $tb'=b+W$ 在 $t=8$ 核对。

## 2　二阶余项的中心值与变化量

采用[精确反演第 2、3 节](08-integral.md)的变量 $h,\zeta=\mathrm i qh$ 与
$$
 \begin{gathered}
 T=\frac{\exp H-1}{\exp(H(1-\zeta))-1},\quad T_0=(1-\zeta)^{-1},\quad
 X=T/T_0,\quad d=G_0-1,\quad d_2=d-H/2,\\
 \beta=(1+W/b)/t,\qquad
 \mathcal D=\partial_t|_{p,e}-\beta\zeta\partial_\zeta ,\\
 X=1+d\zeta+\zeta^2 B_2,\qquad
 \log X=d\zeta+\zeta^2 P_2,\qquad P_{2*}=(\mathcal D-2\beta)P_2 .
 \end{gathered}
$$
$X$ 在 $\zeta=1$ 作可去延拓，单独涉及 $T,T_0$ 时排除此点。为了在 $H$ 接近 1 时保持精度，先准确保留三个中心值
$$
 P_2(0)=\frac{\omega-1}2,\qquad
 B_2(0)=\frac{\omega-1+d^2}2,\qquad
 P_{2*}(0)=\frac{(1+W/b)(1-\omega)-\omega d_2}{t}.                   \tag{6}
$$
前两式来自 $\partial_\zeta\log T(0)=G_0,\ \partial_\zeta^2\log T(0)=\omega$。末式用 $t\partial_t\omega=-2\omega d_2$。

记 $R_0\ge1$ 满足 $|1-s\zeta|\le R_0$ 于 $0\le s\le1$。只取 $R_0\le2.9$。下面证明若
$$
 \begin{aligned}
 C(R_0)&=\frac{R_0}{180}
    +\frac{80H_*^2R_0^3}{6.28^6\big(1-\tfrac{14}5(H_*R_0/6.28)^2\big)},\\
 U&=C(R_0)H^4|\zeta|,
 \end{aligned}
$$
则
$$
 \left|B_2-B_2(0)\right|\le U/g,\qquad
 \left|P_2-P_2(0)\right|\le U/4,\qquad
 \left|P_{2*}-P_{2*}(0)\right|\le U/t .                              \tag{7}
$$

**级数系数。** 写 $L(x)=\log(\sinh(x/2)/(x/2))=\sum_{n\ge2} A_n x^n$，在 0 处取 0。仅偶数项非零，$A_2=1/24,\ A_4=-1/2880$。对 $n=2j$，有
$$
  A_n=\frac{(-1)^{j+1}}{j(2\pi)^n}\sum_{a=1}^{\infty}a^{-n},
  \qquad n|A_n|<4/6.28^n .
$$
为直接验证，取整数 $m'\ge2$。比较根和常数项有
$$
 \frac{(1+x/(2m'))^{m'}-(1-x/(2m'))^{m'}}{x}
  =\prod_{a=1}^{\lfloor(m'-1)/2\rfloor}
       \left(1+\frac{x^2}{4m'^2\tan^2(a\pi/m')}\right).
$$
由 $m'\tan(a\pi/m')\ge a\pi$，可在 $|x|<2\pi$ 的任一紧圆盘对右侧取对数并逐项令 $m'\to\infty$。再展开对数即可，系数界用 $\sum a^{-2}<2$。

**除差。** 记
$$
 U_n=\frac{1-(1-\zeta)^n}{\zeta},\qquad
 W_n=\frac{(1-\zeta)^n-1+n\zeta}{\zeta^2} .
$$
把 $g$ 写成函数 $g(x)=x/(\exp x-1)=1-x/2+x L'(x)$。由
$$
 X=g(H(1-\zeta))/g(H),\qquad
 \log X=H\zeta/2+L(H)-L(H(1-\zeta))
$$
有
$$
 \begin{aligned}
 gB_2&=\sum n A_n H^n W_n,\qquad P_2=-\sum A_n H^n W_n,\\
 tP_{2*}&=-\sum n A_n H^n\big(W_{n-1}-(W/b)U_{n-1}\big).
 \end{aligned}
$$
末式用 $\zeta W_n'+2W_n=n U_{n-1}$ 和 $W_n-W_{n-1}=U_{n-1}$。级数及其导数在 $H R_0\le H_*\,2.9<6.28$ 下绝对收敛。减去零点值后，三式都从 $n=4$ 起算。Taylor 积分余项给
$$
 |W_n(\zeta)-W_n(0)|\le\binom n3 R_0^{n-3}|\zeta|,\qquad
 |U_{n-1}(\zeta)-U_{n-1}(0)|\le\binom{n-1}2 R_0^{n-3}|\zeta|.
$$
因 $0<W/b\le1$ 且 $\binom{n-1}3+\binom{n-1}2=\binom n3$，最后一行括号的变化量也由第一个上界控制。对 $n=4$ 取精确系数，$n\ge6$ 时用上述通用系数界。相邻偶数项上界之比至多 $\tfrac{14}5(H_*R_0/6.28)^2<1$，因为 $\binom{n+2}3/\binom n3\le14/5$。等比求和得 (7)。

在实频率 $y=qh\ge0$ 的节点，以下各列给出 $y$ 的上限、可取的 $R_0$ 及 $C(R_0)$ 的严格上界。
$$
 \begin{array}{c|rrrrrr}
 y &0.1&0.5&1&1.5&2&2.68\\
 R_0&1.005&1.12&1.42&1.81&2.25&2.9\\
 C(R_0)&0.008&0.010&0.015&0.026&0.053&0.25
 \end{array}
$$
这些有理比较见[常数程序](two_structure_10_bounds.py)。

## 3　反演误差

用[格点反演第 2 节](08-integral.md)的三行 $F_d$（行偏移 $d=-1,0,1$，与上节的 $d=G_0-1$ 分开）、三个被积函数 $\mathcal I,\mathcal C,\mathcal S$ 及平移积分 $I(x),C(x),S(x)$。令 $B_{\max}=\pi/(Hq)$。需要估计的是
$$
 \mathcal J,\qquad\mathcal D\mathcal J,\qquad
 (-\mathrm i h)^j\exp(-\mathrm i xh)\mathcal J,\quad
 \mathcal J\in\{\mathcal I,\mathcal C,\mathcal S\},
 \quad j=1,2,\quad |x|\le Hq .
$$
在 $t\le8$ 的面板只用第一项。以下说明把[原格距比较第 3 节](09-integral.md)的实轴截断从 22 延长到 29 时，复矩形和尾部仍有足够的余量。

### 3.1　解析包围

写 $h=x_1+\mathrm i v_1$，限于
$$
      |v_1|\le A=1.1/\sqrt V,\quad |q x_1|\le2.68,\qquad \sigma=\Re\zeta .
$$
本节各函数在此解析，且均满足
$$
             |F(h)|\le 10^{15}(1+|x_1|)^4\Phi(x_1),
             \qquad \Phi(x_1)=(1+x_1^2/415)^{-61}.                 \tag{8}
$$
解析性来自[整行式 (4)](08-integral.md)及 $|\sigma|<0.08$。下文在近零处估计差分时才使用分根表示。

**实移线。** 实轴上取正根，写 $K(\sigma)=\log R_+(\sigma)$。如[原格距比较第 3.2 节](09-integral.md)，
$$
 K(0)=0,\qquad K'(0)=M,\qquad
 K''(\sigma)=V(t(1-\sigma),p,\lambda)/(1-\sigma)^2 .
$$
沿 $t'=t(1-s\sigma)$，$0\le s\le1$，$e$ 和 $f$ 的变化倍率至多 $\exp(st|\sigma|)$，用 $|\partial_{t'}\log(\eta/g^2)|=2b(t')/t'<1$ 即得。又 $b(t')/b(t)\le1+t|\sigma|/(2b(t))$。由 (5) 和 $t/(2b)\le1+G_0/b$，
$$
 \frac{K''(s\sigma)}{V}\le
 \begin{cases}
 2.1\exp(0.64s),&t\le8,\\
 1.5\exp(4.8s),&t\ge8.
 \end{cases}
$$
两行用到的 $t/(2b)$ 上界依次为 $2.08,1.59$。积分得 $0\le r(K(\sigma)-M\sigma)<10$。

**频率衰减与整行质量。** 因 $2.68H_*<\pi$，在本矩形由 $\operatorname{sinc}^2(H q x_1/2)\ge4/\pi^2$ 得
$$
 \begin{aligned}
 |T(\zeta)/T(\sigma)|^{-2}
 &=1+\omega(H(1-\sigma))\operatorname{sinc}^2(H q x_1/2)
                          \frac{q^2x_1^2}{(1-\sigma)^2},\\
 \omega(H(1-\sigma))\operatorname{sinc}^2(H q x_1/2)
 &\ge(1-(1.08H_*)^2/12)\frac4{\pi^2}>0.351 .
 \end{aligned}
$$
故 $|T(\zeta)/T(\sigma)|^{r-1}\le\Phi(x_1)$，这里用 $1.08^2\cdot124/0.35<415$ 及 $r\log(1+c/r)$ 递增。由
$\partial_\sigma\log T(\sigma)=G_0(H(1-\sigma))/(1-\sigma)$
得 $T(\sigma)<1.17$。又 $M<32.7$，所以 $S_+(\sigma)^{-1}\le T(\sigma)\exp(-M\sigma)<17$。

如[原格距比较第 3.2 节](09-integral.md)，把首边标记的两份铺砖多项式分别取模。两份在不乘混合系数时，各自的项模之和均小于
$$
   2\cdot17\cdot1.17^2\exp(10+32.7\cdot0.08+10/124)\Phi(x_1)
                       <2\cdot10^7\Phi(x_1).
$$
混合系数为 $1-\delta,\delta$。由[原格距比较第 3.1 节](09-integral.md)的精确公式，
$$
 0\le\delta\le \frac H{g(1-\exp(-t))+H}
 \le\frac H{1-\exp(-3.5)}<1.04H,\qquad
 |\partial_t\delta|_{p,e}=\delta(1-\delta)(G_0-\alpha)/t<0.033 .
$$
第二个不等式用 $g+H=G_0\ge1,\ g\le1$。

**缩放导数。** 以下涉及 $\mathcal D$ 时取 $t\ge8$。在本矩形 $|\zeta|<2.69$，可取 $R_0=2.9$。由 (6)、(7) 及 $d_2,1-\omega\le H^2/12$，
$$
 |P_{2*}|\le
        \frac{H_*}{55}\frac{2+1/2.92}{12}
             +\frac{H_*^3}{55}\,2.69\cdot0.25 <0.024 .
$$
沿用[格点反演第 3 节](08-integral.md)的 $Z_*,\tau,L_*,d_0$，有
$$
 \beta<0.168,\quad |\tau|<0.20,\quad |d_0|<0.372,\quad
 |Z_*|<0.21,\quad |L_*|<0.25 .
$$
前四个界直接用 (5) 及 $Z_*=-\beta T_0+P_{2*}$。末界用 $a=1/(\exp t-1)$、$|E_j|\le t^j\exp(0.075t)/j!$ 及 $|C_0|\ge1-a\exp(0.075t)>0.999$。此处 $a t^j\exp(0.075t)$ 在 $t\ge8,\ j=0,1,2$ 时递减，故 $|L_*|\le0.026+0.168\cdot1.13+0.024<0.25$。

由[格点反演式 (8)](08-integral.md)，除去混合系数后，各项的 $\mathcal D$ 对数导数模至多 $0.5r|\zeta|^2+1.1|\zeta|$。这是因为
$$
 (0.21+0.25)(1+1/124)+0.92/124<0.5,\qquad
 0.372+2\cdot0.20+1/(2\cdot2.92)<1.1 .
$$
再计入两份混合系数的导数，故每行及其导数的模均小于 $4\cdot2\cdot10^7(1+|x_1|)^2\Phi(x_1)$。

**三行合并。** 当 $r\le10^6(1+|x_1|)^2$，三行差分至多再乘 $2r$。对平移的两个矩，从未求导的整行质量界出发，只需乘 $2r$ 及 $1.12(1+|x_1|)^2$，因为 $|\exp(-\mathrm i xh)|\le\exp(0.09H_*)<1.12$。这已经给出 (8) 的四次幂。

否则 $|\zeta|<0.001$。$Q$ 对应的单格均值是 $G_0-\alpha$，故 $|Q-1|\le1.70\exp(0.064)|\zeta|$，
$$
 |Q\exp(-t\zeta/2)-1|<0.035,\qquad |D-1|\le69|\zeta| .
$$
于是[原格距比较第 3.2 节](09-integral.md)中的 $|R_+-1|\le80|\zeta|,\ |R_-/R_+|\le\exp(-e)$ 及两份振幅模小于 2 的界均不变。每份分根项的模可用上面的 $2\cdot10^7\Phi$，因两根模不超过实移线处的正根。用[格点反演式 (9)](08-integral.md)，除混合系数外各份分根项的对数导数模小于 $3(1+|x_1|)^2$。次根合并用 $2r\exp(-(r-1)e)<100$。主根合并时，两个乘子和其导数模仍小于 $4000(1+|x_1|)^2$，由 $|\mathcal D\log R_+|\le|\zeta|$ 及上面的 $|R_+-1|$ 界即得。因此取 $2\cdot10^7\cdot10\cdot4000\cdot4<10^{15}$ 也涵盖导数、平移及矩。此证只在原点附近用分根，不在判别式为零处选支。

### 3.2　截尾和求积

取 $0<\Delta\le0.11/\sqrt V$，正整数 $L_0$ 满足
$$
    L_0\Delta\ge29,\qquad B_1=(L_0+1/2)\Delta,\qquad qB_1<2.68 .
$$
由 $2.68H_*<\pi$ 有 $B_1<B_{\max}$。用 $0,\Delta,\ldots,L_0\Delta$ 各节点实部的和乘 $\Delta$，零点取半权。在半宽 $B_1$ 的矩形用[格点反演第 4.2 节](08-integral.md)的留数公式，取 $p_*=415$。由 $(1+x)^4\le16(1+x^5)$ 和 $\int_0^\infty (1+x)^4\Phi(x)\,dx<5700$，两水平边、竖边和从 $B_1$ 到 $2.68/q$ 的实轴尾部误差之和至多
$$
 \frac{4\cdot5700\cdot10^{15}}{\exp(20\pi)-1}
 +4\cdot10^{15}\cdot30^4\Phi(29)
 +10^{15}(30/29)^4\frac{p_*^3}{58^2}(1+29^2/p_*)^{-58}
 <10^{-7}.
$$
最后一项把被积函数的四次幂增为 $x^5/29$ 后积分。

对 $2.68\le y=qh\le\pi/H$，有 $h\ge29$，$|T|^{-2}\ge1+0.35y^2$。在需要导数时，$G_0\le1.70,\ b>2.92,\ t\ge8$，所以[原尾部证明](08-integral.md)中的 $|\mathcal D\log T|\le1+y$ 及 $|\mathcal D\log C_0|\le0.001(1+y)$ 保持成立。用 $r\le h^2/(2.68)^2$ 和 $124/0.35<355$，各量可统一用
$$
                     10^4(1+h)^6(1+h^2/355)^{-61}
$$
控制。此界从 29 到无穷的积分与其在 29 的值乘 29 之和小于 $10^{-12}$。故每个积分的求积误差小于 $10^{-6}$，其中计入了[固定长度求导](08-integral.md)的端点修正。


## 4　节点与相位导数

实频率节点满足 $y=qh<2.68$。将[原格距比较第 4 节](09-integral.md)的 $c_0$ 换成
$$
            c_0=\max\{0.35,\ \inf\big[\omega\big(1-(1.35H)^2/6\big)^2\big]\},
$$
其中下确界项在代码中取相应区间下端。前一项由 $|\operatorname{sinc}(Hy/2)|\ge2/\pi$，后一项由 $|\operatorname{sinc}(Hy/2)|\ge1-(1.35H)^2/6$ 得出。故
$$
 |T|^{-2}\ge1+c_0 y^2,\qquad |Q|^2\le(1+\eta y^2)|T|^2 .
$$
这里 $c_0>\eta$。确实 $t\le8$ 时由 $H\le8/55$ 有 $c_0>0.98$，其余用 $\eta<0.022$。与原格距比较相同，所有数值常量均有余量，$0.35$ 的双精度取值也小于 $0.351$。

沿用该节的 $p_0,p_1,E_j^\#,D_0$ 及三组整行界，只把
$$
           \gamma=0.6h^2+2y+0.08
$$
代入，并在重根导数上界把 $h^2+y+0.02$ 换成 $h^2+y+0.08$。第 3 节已验证整行对数导数的二次和一次系数上界分别为 $0.5,1.1$。分根后同样的界再除以 $D_0$，混合系数导数至多另付 $2\cdot0.033<0.08$，故该节的估计仍成立。在 $ty\le1$ 的小频率段，$|T-1|,|Q-1|\le1.70y$ 且 $2\cdot1.70<t$，所以 $|D-1|\le ty$，$|R_+-1|\le2ty$。对主根、次根及频率整段的其余上界也与该节相同。

零频率仍有 $re>13$。当 $t\le20$ 时由 $b\le9+20/(\exp(20)-1)$ 得到。当 $t\ge20$ 时，用 $g\ge1-H/2$ 有
$$
       q^4(1-e^2)\le400 e^2\eta/g^2\le2300e^2\eta ,
$$
代 $r=124,\ t=20$ 便足够。因此零点半权误差仍可取 $10^{-7}$，包含导数在内。

两个根表示、首边标记、相位导数和曲率采用[原格距比较第 4、5 节](09-integral.md)的公式。三个格距余项用 (6)、(7) 计算。代码里以 $v=55/p$ 覆盖 $0\le v\le1$，对 $H=tv/55$ 的两个端点分别包围 $d,d_2,\omega,g$。$d$、$d_2$ 递增，$\omega$、$g$ 递减，后两者由 $\omega=\phi(H)^{-2}$ 和 $g=\exp(-H/2)/\phi(H)$ 可见，其中 $\phi(w)=\sinh(w/2)/(w/2)$。当端点小于 $10^{-4}$ 时用 $H/2\le d\le H/2+H^2/12$。标记系数 $\delta$ 取第 3 节首个上界，在 $H$ 和 $\exp(-t)$ 取上端、$g$ 取下端。

程序先试[原格距比较](09-integral.md)的相位对齐步长。若无法验证 $q(L_0+1/2)\Delta<2.68$，则回到公共步长 $\Delta_0=0.11/\sqrt{\sup V}$，仍由代码验算全部端点条件。将步长放大比 $\Delta_0/\Delta\in[1,1.21]$ 同时用于所有积分，误差取 $2\cdot10^{-6}$。

具体地，放 $c=C/I,\ l=S/I,\ \kappa=(k+1)/r$，则
$$
 \mathcal G(x)=\kappa(2c-q^2 c^2+l^2),\qquad
 \mathcal G(0)=G(n),\qquad\mathcal G(\pm Hq)=G(n\pm1).
$$
对 $|x|\le Hq$，由[有符号相位估计](09-integral.md)式 (9) 取得 $I',C',S',I'',C'',S''$ 的区间，先验证 $I(x)>0$，再用商的导数计算 $\mathcal G''(x)$ 的上界 $B\ge0$。把 (1) 中的参数代入[固定长度的导数式](09-integral.md)式 (5)、(6)，有
$$
 \begin{aligned}
 G(n+1)\ge G(n)&\ \Longrightarrow\
         \frac{2b}t\lambda G_\lambda(n)\ge G_*-\mathcal E,\\
 G(n-1)\ge G(n)&\ \Longrightarrow\
         \frac{2b}t\lambda G_\lambda(n)\le G_*+\mathcal E,\qquad
 \mathcal E=\frac{H(\omega+eW)}{2t}B\le B/55 .
 \end{aligned}                                                       \tag{9}
$$
这里 $G_*$ 是对三行积分施加 $\mathcal D$、计入端点修正后按复合函数求导得到的量。相位导数只在需要检验斜率且 $t\ge8$ 的盒中使用。

## 5　参数覆盖与复算

从 $3.5\le t\le64,\ 0\le e\le1,\ 0\le q\le0.09,\ 0\le v\le1$ 开始，剔除使下列条件中至少一条经区间判假的盒
$$
              be\ge1,\qquad q^2\le1/124,\qquad
              q^4(1-e^2)\le400e^2\eta/g^2 .
$$
末式来自 $\lambda\le100k^2$ 和 $k\le r$。当 $q$ 的下端至少为 $0.02$ 时，按[原格距比较第 6 节](09-integral.md)用 $1/q^2\in\mathbb Z$ 收紧行号区间。类似地，当 $v$ 的下端大于 $0.1$，用 $55/v\in\mathbb Z$ 收紧 $p$ 的区间。只保留所需的整数，均未对 $p,r$ 设上界。

以两条区间筛选决定需要核验的范围。第一条未被判假的盒称为斜率候选，第二条未被判假的盒称为低权重候选
$$
    9q^4(1-e^2)g^2\le e^2\eta,\qquad
    (1-e^2)g^2\le8000e^2\eta .
$$
由 (1)，$\lambda\le k^2/36$ 蕴含第一条，$\lambda\le2000$ 蕴含第二条。程序对 $m=0,1,2$ 分别核验，首边标记由 $\delta$ 的范围统一包围。

* 先验 $I(0)>0$。由两邻列系数非负得 $q^2 c(0)\le1$，故 $c(0)\ge0.51$ 时 $G(n)\ge1.02-0.51^2/124>1$。余下限制到 $c(0)\le0.51$，直接计算 $G(n)$ 的区间。
* 在 $t\le8$ 的面板及 $t\ge20$ 且同时属于两类候选的面板内，直接要求 $G(n)>1$。面板在 8、20 处分开并各自包含端点。其余盒均要求 $G(n)>0.01$。这给出 (2) 和 (4) 所需的 $8<t<20$。
* 剩下的斜率候选若未证 $G(n)>1$，还要验证
  $$
       G_*-\mathcal E+\frac{2b}{4t}>0,\qquad
      -G_*-\mathcal E-\frac{2b}t\,\theta>0 .
  $$
  低权重候选取 $\theta=0.03$，其余取 $\theta=0.001$。式 (9) 遂给 (3)、(4)。

[独立驱动](two_structure_10.cpp)选取 $p_{\min}=55$，调用[公共区间核](two_structure_lattice.hpp)的中心值分支。该核复用[原有的区间算术](two_structure_integral.cpp)，每个盒的接受条件均为严格的区间比较。分割至递归上限仍无结论时程序以失败退出。运行命令如下。

~~~sh
python -B -E -S -X utf8 two_structure_10_bounds.py
python -B -E -S -X utf8 two_structure_10.py 4
~~~


[有理常数日志](verification/two_structure_10_bounds.txt)记录四组界。[覆盖日志](verification/two_structure_10.txt)逐面板列出接受数、尝试数、预先剔除数与最小验算余量。共 37 个面板、1,992,709 个接受盒。本机首次用四线程复算约需 15 分 17 秒。
