# 格点短串中 $8\le t\le64$ 的斜率比较

2026-12-21 · [连续行证书](07-structure-integral.md) · [有限格距反演](03-discrete-high.md) · [区间核](two_structure_lattice.cpp) · [复算](two_structure_lattice.py) · [记录](verification/two_structure_lattice.txt)

## 1　结论

沿用[四方向表](03-window-full.md)，写 $N=n-\epsilon,\ u=N/p,\ m=s+1-r,\ \lambda=z/p^2$。本页的 $\lambda G_\lambda$ 始终固定实际的 $n,p,k$ 及方向。为避免与权重混淆，以下把复频率写作 $\zeta$。取
$$
\begin{aligned}
 H&=t/p,\qquad G_0=H/(1-\exp(-H)),\qquad g=G_0-H,\qquad \omega=G_0g,\\
 a&=1/(\exp t-1),\qquad \alpha=ta,\qquad \eta=\alpha(t+\alpha),\qquad W=\omega-\eta,\\
 b&=t/2-G_0+\alpha,\qquad e=(1+4\lambda\eta/g^2)^{-1/2},\qquad f=e(1-e^2),\\
 M&=G_0+t/2-be,\qquad V=\omega+eW+b^2 f,\qquad H(N+1)=rM .
\end{aligned}                                                       \tag{1}
$$

**定理。** 在
$$
 p\ge10000,\quad k\ge124,\quad 200\le\lambda\le100k^2,\quad
 8\le t\le64,\quad be\ge1
$$
上，四方向均有 **$G(n)>0.08$**。这一正性结论不对相邻长度作任何假设。此外，
$$
 G(n)\le0.8914,\quad G(n+1)\ge G(n)
 \quad\Longrightarrow\quad
 \lambda G_\lambda(n)>-0.415,\qquad
 G(n)-\lambda G_\lambda(n)<1.3064 .                               \tag{2}
$$
另一侧比较给出定量的严格下降式
$$
      G(n)\le0.8914,\quad G(n-1)\ge G(n)
         \quad\Longrightarrow\quad \lambda G_\lambda(n)<-0.001 .    \tag{2a}
$$
这里 $G(n)$ 表示该长度的 $(k+1)(1-R)$，$R$ 是左右邻列系数之积除以中心系数平方。两个结论各自只用一个相邻长度，无需该邻居也是局部极小值。

命题的倾斜参数约定是 (1) 的末式。若 $u\le r/2$，该式给 $be\ge G_0-H/r\ge1$。当 $\lambda\ge200$ 时，$t\le8$ 不能满足 $be\ge1$，因 $G_0\ge1,\ g\le1$，可直接用[连续比较第 1 节](07-structure-integral.md)。以下只处理 (1) 有解且 $8\le t\le64$ 的范围。

由[有限步长的双曲函数界](03-discrete-high.md)有
$$
 0<H\le0.0064,\quad 1+H/2\le G_0\le1+H/2+H^2/12,\quad
 1-H^2\le\omega\le1 .
$$
在本范围内 $3<b<32$，下界在 $t=8$ 用 $H\le0.0008$ 验算，之后用 $\alpha'>-0.003,\ G_0'<0.0001$。又 $\eta<0.022,\ W>0.977,\ e>1/32,\ V>1.97$。取 $q=1/\sqrt r$。核验实际包围整个 $0\le H\le t/10000$，以
$$
 0\le q\le0.09,\qquad q^2\le1/124,\quad
 e^2(1+800\eta)\le1,\quad q^4(1-e^2)\le403e^2\eta              \tag{3}
$$
及 $be\ge1$ 限制参数盒。最后一式来自 $400/g^2<403$ 及 $k\le r$。

## 2　三个积分与相邻长度

放 $y=qh,\ \zeta=\mathrm i y,\ B_{\max}=\pi/(Hq)$，并记
$$
\begin{aligned}
 T&=\frac{\exp H-1}{\exp(H(1-\zeta))-1},\qquad E=\exp(t\zeta),\quad
 C_0=1-a(E-1),\quad Q=T C_0,\\
 D&=e^2 Q^2+(1-e^2)E,\qquad
 S_\pm=\frac{eQ\pm\sqrt D}{1+e},\qquad R_\pm=T S_\pm,\\
 \xi&=\frac{(1+e)g(1-\exp(-t))}{2eH},\qquad
 \delta=\epsilon/(\xi+\epsilon),\qquad A_\pm=\frac{(1-\delta)S_\pm+\delta}{\sqrt D}.
\end{aligned}
$$
对于偏移 $d=-1,0,1$，写 $i=r+d$，取
$$
 F_d=T^m(A_+R_+^i-A_-R_-^i)\exp(-rM\zeta).
$$
由[格点系数反演](03-discrete-high.md)第 1 节，三行在同一次数 $N+1$ 提取系数。除去对 $d$ 呈正等比的因子，得到 $\langle F_d\rangle=\int_0^{B_{\max}}\Re F_d(h)\,dh$。在根合并时用整行式
$$
 \begin{split}
 H_j &=\sum_l\binom{j-l}{l}
       \left(\frac{2eQ}{1+e}\right)^{j-2l}
       \left(\frac{1-e}{1+e}E\right)^l,\\
 F_d&=\frac{2}{1+e}T^{i+m}\big((1-\delta)H_i+\delta H_{i-1}\big)\exp(-rM\zeta).
 \end{split}                                                       \tag{4}
$$

定义 $\mathcal I,\mathcal C,\mathcal S$ 为 $F_0,\ r(F_0-(F_{-1}+F_1)/2),\ \sqrt r(F_1-F_{-1})/2$。将它们各自乘 $\exp(-\mathrm i xh)$ 后的积分记为 $I(x),C(x),S(x)$，取
$$
 c(x)=C(x)/I(x),\qquad l(x)=S(x)/I(x),\qquad
 \mathcal G(x)=\kappa(2c(x)-q^2c(x)^2+l(x)^2),\quad
 \kappa=(k+1)/r.
$$
直接平移取系数次数，得到
$$
        \mathcal G(0)=G(n),\qquad \mathcal G(Hq)=G(n+1).
$$
中间的实数 $x$ 只用于微分和积分估计。程序在需要比较导数的盒上验证 $I(x)>0$，见第 6 节。

**将固定长度的导数拆开。** 令撇号为保持 $p,e$ 不变对 $t$ 求导，定义
$$
       \beta=b'/b=(1+W/b)/t,\qquad
       \mathcal D=\partial_t\big|_{p,e}-\beta h\partial_h .
$$
在 (4) 中 $\mathcal D$ 连同相位 $rM$ 一起求导。对 $J=I,C,S$，相应的被积函数为 $\mathcal J=\mathcal I,\mathcal C,\mathcal S$。放
$$
 J_*=\langle\mathcal D\mathcal J\rangle
          +(\beta-1/t)B_{\max}\Re\mathcal J(B_{\max}).
$$
省略 $x=0$ 的自变量，记
$$
 c_*=(C_*-c I_*)/I,\qquad l_*=(S_*-l I_*)/I,\qquad
 G_*=2\kappa\big((1-q^2 c)c_*+l l_*\big).
$$
则
$$
 \boxed{\quad \frac{2b}{t}\lambda G_\lambda(n)
        =G_*+\frac{\omega+eW}{tq}\mathcal G'(0) .\quad}            \tag{5}
$$
这里 $\mathcal G'(0)$ 表示对平移坐标 $x$ 求导。确实，保持 $e$ 时 $t\lambda'/\lambda=2b$。固定 $n$ 的相位为 $H(N+1)$，在求导点与 $rM$ 相等，但导数不同。把 $rM$ 改成 $H(N+1)$ 给被积函数的对数导数增加
$$
      r(M'-M/t)\zeta=\frac{\omega+eW}{tq}(-\mathrm i h),
$$
其中 $tG_0'=G_0-\omega,\ tb'=b+W$。这正给出 (5) 最后一项。分部积分将 $\beta h\partial_h$ 变成公共项 $-\beta J$ 和边界项 $\beta B_{\max}\Re\mathcal J(B_{\max})$，再用 $B_{\max}'=-B_{\max}/t$。公共项在两个比值中相消，得到 (5)。

因此若 $|\mathcal G''(x)|\le B$ 对 $0\le x\le Hq$ 成立，由 $G(n+1)\ge G(n)$ 及 Taylor 公式，
$$
      \mathcal G'(0)\ge-Hq B/2,\qquad
      \frac{2b}t\lambda G_\lambda(n)\ge G_*-B/p .                  \tag{6}
$$
最后一步用 $\omega+eW\le2$。若另有 $G(n-1)\ge G(n)$，由 $\mathcal G(-Hq)=G(n-1)$ 及 $[-Hq,0]$ 上相同的二阶导数界，再得
$$
         \mathcal G'(0)\le Hq B/2,\qquad
         \frac{2b}t\lambda G_\lambda(n)\le G_*+B/p .
$$
这里保留了格距造成的一阶误差。

## 3　保留线性消去的有限格距公式

为避免对 $H$ 或 $q$ 量级的小量作相减，记 $T_0=(1-\zeta)^{-1}$，$X=T/T_0$，$d_H=G_0-1$。将 $X$ 在 $\zeta=1$ 处按可去奇点延拓。在 $|\zeta|\le4$ 上有下式，其中含 $T$ 或 $T_0$ 的 $\mathcal D\log T$ 及 $Z_*$ 两式限于 $\zeta\ne1$。
$$
 \begin{aligned}
 \log X&=d_H\zeta+\zeta^2 P_2,\qquad
 X=1+\zeta X_1=1+d_H\zeta+\zeta^2 B_2,\\
 \mathcal D\log T&=\tau\zeta+\zeta^2 Z_*,\qquad
 \tau=-\frac{\omega+G_0W/b}{t},\qquad Z_*=-\beta T_0+P_{2*},\\
 |P_2|,\ |B_2|,\ |P_{2*}|&\le H^2 .
 \end{aligned}                                                      \tag{7}
$$
设 $L(x)=\log(\sinh(x/2)/(x/2))$，在 0 取 0。用正项级数及 $\sum_{j\ge1}|x|^{2j}/(2^{2j}(2j+1)!)\le1/(24(1-1/80))$ 可得 $|L|<0.05$ 于单位圆盘。Cauchy 估计在 $|x|\le0.032$ 给 $|L''|<0.11,\ |L'''|<0.34$。由
$$
 \log X=H\zeta/2+L(H)-L(H(1-\zeta)),\qquad
 P_2=-H^2\int_0^1(1-s)L''(H(1-s\zeta))\,ds
$$
即得 $|P_2|\le0.055 H^2$，再由 $|\log X|<0.013$ 取指数可得 $|B_2|\le H^2$。用 $|\mathcal D(H(1-s\zeta))|\le3H/t$，$0<\beta\le1/6$，得
$|P_{2*}|=|(\mathcal D-2\beta)P_2|\le H^2$。另外 $G_0'-\beta G_0=\tau$，证毕。

仍用 $E_1=(E-1)/\zeta,\ E_2=(E_1-t)/\zeta$。置
$$
 L_*=\frac{a((1+a)E_2-(1+\alpha')E_1)}{C_0}
          +\frac{\beta t a(1+a) E_1}{C_0}+Z_*,
 \qquad d_0=\tau-W/(2b).
$$
因 $b'=\beta b$，单格和半个双格之间的一次项完全消去
$$
 \mathcal D\log(Q/\sqrt E)=\zeta^2 L_*,\qquad
 \mathcal D\log(T\sqrt E)=d_0\zeta+\zeta^2 Z_* .
$$
因此 (4) 中选 $H_{i-j}$（$j=0,1$）和双格数 $l$ 后，除去混合系数 $1-\delta,\delta$，该项的对数导数恰为
$$
 \zeta^2\big[i Z_*+(i-j-2l)L_*\big]
       +d d_0\zeta+m\mathcal D\log T+j\frac W{2b}\zeta .           \tag{8}
$$
混合系数满足
$$
 0\le\delta\le1.005H,\qquad \delta'=\delta(1-\delta)(G_0-\alpha)/t .
$$
分根时用 $\chi=\pm eQ/\sqrt D$，有
$$
 \begin{aligned}
 P_*&=\chi L_*+Z_*,\quad U_*=d_0+\zeta P_*,\quad
 \mathcal D\log R_\pm=\zeta U_*,\\
 D_S&=\mathcal D\log S_\pm=\zeta\left(-W/(2b)+\zeta\chi L_*\right),\\
 \mathcal D\log A_\pm
 &=\zeta^2\chi(1-\chi)L_*+
       \frac{\delta'(1-S_\pm)-\delta D_S}{(1-\delta)S_\pm+\delta} .
 \end{aligned}                                                      \tag{9}
$$
最后一式只在分母有非零下界时使用。单独估计两份混合项时，$S_\pm/\sqrt D$ 的对数导数是 (9) 末行第一项，$1/\sqrt D$ 的对数导数则为
$\zeta W/(2b)-\zeta^2\chi^2 L_*$。

## 4　有限反演区间上的求积误差

对 $\mathcal J=\mathcal I,\mathcal C,\mathcal S$，所需复函数为
$$
          \mathcal J,\qquad \mathcal D\mathcal J,\qquad
          (-\mathrm i h)^j\exp(-\mathrm i xh)\mathcal J
           \quad(j=1,2,\ |x|\le Hq).
$$
本节证明以下统一误差结论。取 $0<\Delta\le0.11/\sqrt V$，整数 $L$ 满足
$$
       22\le L\Delta,\qquad B_1=(L+1/2)\Delta<27 .
$$
用 $\Delta$ 倍的实部节点和 $h=0,\Delta,\ldots,L\Delta$ 代替各积分（零点取半权），误差均小于 $10^{-6}$。对 $\mathcal D\mathcal J$，该误差已包括 (5) 中端点项的模。

### 4.1　复矩形

写 $h=u_1+\mathrm i v_1,\ \sigma=\Re\zeta$，限于 $|v_1|\le A=1.1/\sqrt V,\ |qu_1|\le3$。这些函数解析，且均有上界
$$
       10^{16}(1+|u_1|)^6\Phi(u_1),\qquad
       \Phi(u_1)=(1+u_1^2/p_*)^{-61},\quad p_*=1.15\cdot124.       \tag{10}
$$
下面说明[连续证书第 3 节](07-structure-integral.md)的复带论证在此矩形中的每一处改动。

* 有 $|\sigma|<0.071,\ t|\sigma|<4.55$。在 $K(\sigma)=\log R_+(\sigma)$ 中沿实轴取正根，$K'(0)=M$，$K''(\sigma)=V(t(1-\sigma),p,\lambda)/(1-\sigma)^2$。这是对固定 $\lambda,p$ 的实倾斜求导。由 $(\log(\eta/g^2))'=-2b/t$，在 $t(1-s\sigma)$ 上该对数导数的模小于 1。又 $b'\le1/2,\ \omega\ge1-H^2,\ W>0.977$，故 $K''(s\sigma)\le1.5V\exp(4.55s)$，仍有 $0\le r(K(\sigma)-M\sigma)<8$。
* 令 $T(\sigma)$ 表示 $\zeta=\sigma$ 处的值。实轴移线后
  $$
   \left|\frac{T(\zeta)}{T(\sigma)}\right|^{-2}
      =1+\omega(H(1-\sigma))\frac{q^2u_1^2}{(1-\sigma)^2}
                    \operatorname{sinc}^2(Hqu_1/2).
  $$
  这里 $\omega(w)=(w/(2\sinh(w/2)))^2$。$\omega\operatorname{sinc}^2>0.9999$ 且 $(1-\sigma)^2/0.9998<1.15$，故 $|T(\zeta)/T(\sigma)|^{r-1}\le\Phi(u_1)$。
* $|Q(\zeta)|\le Q(\sigma),\ |E(\zeta)|=E(\sigma)$。取模后 $|H_j|\le S_+(\sigma)^j$，混合的第二项只多出 $S_+(\sigma)^{-1}\le T(\sigma)\exp(-M\sigma)<12$。这里 $M\le33.01,\ T(\sigma)<1.078$，后者也由 (7) 得出。因 $1+11\delta<1.08$，(4) 中各项模之和仍小于 $10^5\Phi(u_1)$。在 (8) 中 $|L_*|<1/4,\ |Z_*|<0.19,\ |\tau|<0.17,\ |d_0|<0.34$，因 (7) 只给连续证书中 $L_*$ 的界增加 $H^2$。所以 (8) 的模至多 $2(1+|u_1|)^2$。对混合系数求导时，把两部分分开，各自仍受 $12\cdot10^5\Phi(u_1)$ 控制，再乘 $|\delta'|<0.00011$。
* 若 $r\le10^6(1+|u_1|)^2$，用三行直接相加即可。若 $r$ 更大，则 $|\zeta|\le0.001$。由 (7) 仍有 $|Q-1|\le1.1|\zeta|$，故连续证书给出的 $|R_+-1|\le80|\zeta|,\ |R_-/R_+|\le\exp(-e)$ 保持成立。两份振幅 $S_\pm/\sqrt D,\ 1/\sqrt D$ 的模均小于 2，各自与 $T^mR_\pm^i\exp(-rM\zeta)$ 相乘后，对数导数的模小于 $3(1+|u_1|)^2$，直接用 (9) 即得。估计第二根时至多要用 $2r\exp(-(r-1)e)<100$，估计第一根时用 $|\mathcal D\log R_+|<|\zeta|$ 及连续证书中的两个主根乘子界。两者在 $\zeta=0$ 处均按连续性解释。
* 最后 $|h|\le1+|u_1|$，$|\exp(-\mathrm i xh)|\le1.001$，故多出的平移和两个矩仍在 (10) 之内。根式在某些点可能合并，解析性直接由整行多项式 (4) 保证。

### 4.2　竖边与尾部

记 $F$ 为本节开头列出的任一函数。在半宽 $B_1$ 的矩形用留数定理积分
$$
                \frac{F(h)}{1-\exp(-2\pi\mathrm i h/\Delta)} .
$$
所得为 $\Delta\sum_{j=-L}^{L}F(j\Delta)$（积分取逆时针方向）。从下半矩形边界扣去实轴积分后，上边核的模、下边核减 1 的模都不超过 $(\exp(2\pi A/\Delta)-1)^{-1}$，而两竖边因 $B_1$ 是半整数倍步长，核及核减 1 的模都不超过 1。用 $F(-h)=\overline{F(h)}$（实 $h$）取半轴。以
$\int_0^\infty(1+u_1)^6\Phi(u_1)\,du_1<7000$
计，上下边及两竖边总误差至多
$$
 \frac{4\cdot7000\cdot10^{16}}{\exp(20\pi)-1}
      +4\cdot10^{16}\cdot23^6\Phi(22).
$$
矩界用 $(1+u_1)^6\le64(1+u_1^7)$。在 $B_1\le h\le3/q$ 的实轴尾段，(10) 的积分至多
$$
       10^{16}(23/22)^6\frac{p_*^4}{44\cdot57}
                        (1+22^2/p_*)^{-57}.
$$
以上之和小于 $5\cdot10^{-7}$。

若 $3\le y\le\pi/H$，有 $h\ge33$，$|T|^{-2}\ge1+0.4y^2$，并且
$$
 \mathcal D\log T
 =\frac{G_0-H(1+(\beta t-1)\zeta)/(1-\exp(-H(1-\zeta)))}t .
$$
其模至多 $1+y$，用 $|1-\exp(-H(1-\zeta))|\ge1-\exp(-H)$ 即可。又 $|\mathcal D\log C_0|\le0.001(1+y)$。故由 (4) 逐项求导，$|F_d|\le2|T|^{r-1},\ |\mathcal D F_d|\le10r(1+y)|T|^{r-1}$。用 $r\le h^2/9$，本节所有函数在此段均受
$$
              10^4(1+h)^6(1+h^2/310)^{-61}
$$
控制。其从 33 到无穷的积分与在 33 处的值乘 33 之和小于 $10^{-12}$。该界乘 $h$ 仍递减，故也控制 $B_{\max}$ 处的端点项。所有常数由[有理计算](two_structure_lattice.py)核对。

## 5　格点核在实频率节点上的计算

区间核沿用[连续证书第 4、5 节](07-structure-integral.md)的两种根表示、复数区间和对数级数。下文列出全部变化。节点均有 $0\le y\le3$。设 $w=y^2,\ Y=Q\exp(-t\zeta/2)$，取 $c_0=0.9998$，则
$$
    |T|^{-2}\ge1+c_0w,\qquad |Q|^2\le(1+\eta w)|T|^2 .
$$
第二式由 $C_0$ 的模直接得到。仍有 $Q$ 为支撑在 $[0,t]$、均值 $G_0-\alpha$、方差 $W$ 的特征函数，故 $|\Im Y|/y\ge[b(1-b^2w/6)-y/2]_+$。

**粗界。** 用
$$
 \begin{aligned}
 p_0&=\frac{c_0}{2+c_0w}+\frac{e(c_0-\eta)}{2(1+c_0w)},\qquad
 p_1=p_0+\frac{f}{2w}(\Im Y)^2,\\
 E_j^\#&=\exp[-p_jh^2(1-2/r_0)],\quad D_0=|D|,\quad
 \gamma=0.6 h^2+2y+0.01,\quad 124\le r_0\le r .
 \end{aligned}
$$
这里使用 $r-2$ 次幂的衰减，因为混合项 $H_{i-1}$ 最少只有 $r-2$ 格。由 (8)、(9) 得到每行与其导数的下列绝对上界。

| 方法 | $\lvert F_d\rvert$ | $\lvert\mathcal D F_d\rvert$ |
|---|---:|---:|
| 按双格数取模 | $2E_0^\#$ | $2\gamma E_0^\#$ |
| 分根 | $2E_1^\#/\sqrt{D_0}$ | $2\gamma E_1^\#/D_0^{3/2}$ |
| 允许重根 | $3r E_1^\#$ | $4r^2(h^2+y+0.01)E_1^\#$ |

确实，(8) 的模不超过 $0.5h^2+1.1y$，这里也可以把 $m\mathcal D\log T$ 拆成 $m\tau\zeta+m\zeta^2 Z_*$。每个分根项先分成 $S_\pm/\sqrt D$、$1/\sqrt D$ 两份，由 $|\chi|\le1/\sqrt{D_0}$ 及 (9) 知各自的对数导数模至多 $(0.5h^2+1.1y)/D_0$。对混合系数的导数另付 $2|\delta'|<0.001$。允许重根时照[连续界](07-structure-integral.md)对 $j=i,i-1$ 用 $|H_j|\le(j+1)s_*^j$ 及 $|A\partial_AH_j|\le\binom{j+2}3 s_*^{j-1}$，其中
$$
 A=2eQ/(1+e),\qquad
 s_*=\exp[-e(c_0-\eta)w/(2(1+c_0w))-f(\Im Y)^2/2]\ge\exp(-1).
$$
分母为零时不使用分根界。第二根的单独估计照连续证书第 4 节末式，将 $h^2(1-1/r_0)/(2+w)$ 改成 $c_0 h^2(1-2/r_0)/(2+c_0w)$，导数使用本节的 $\gamma$。

整段频率及 $q$ 下端很小时，六个被积函数仍都可用 $10^4 t^2(1+h)^4 E_0^\#$，若 $ty\le1$ 则改用 $E_1^\#$。为核实这个常数，$ty>1$ 时直接用 $r<t^2h^2$。$ty\le1$ 时，连续证明中的 $|S_-|\le s_*\exp(-3e/4)$ 及 $D_0\ge1/2$ 不变。$|T-1|\le G_0y$ 仍给 $|R_+-1|\le2ty$，且 $|\mathcal D\log R_+|\le y$。先分别估计主根的两份混合项和它们的导数，再计入 $2|\delta'|$，对应的中心基线界为 $2E_1^\#$ 和 $4\gamma E_1^\#$。结合[连续证书式 (11)](07-structure-integral.md)中两个乘子及其导数的界，即得所需常数。

**主根除差。** 以下 $Z,B$ 是[连续证书第 5 节](07-structure-integral.md)的辅助函数，$B^{[1]},B^{[2]}$ 表示该页的 $B_1,B_2$，与 (7) 中的 $B_2$ 分开。用 $\mathcal L(v)=(v-\log(1+v))/v^2$，取 $R=R_+,\ L=(R-1)/\zeta,\ P=(\log R-M\zeta)/\zeta^2$。

1. 对第一种根表示，置 $C_X=X C_0,\ C_1=X_1 C_0-aE_1,\ C_2=B_2 C_0-d_HaE_1-aE_2$，把连续证书的 $W$ 记作 $W_X$。更新
   $$
   \begin{aligned}
    W_X&=E(1-\zeta)^2/C_X^2,\\
    C_X^2 W_{X,1}&=E_1(1-\zeta)^2-2+\zeta-C_1(1+C_X),\\
    C_X^2 W_{X,2}&=E_2-2E_1+E-2C_2-C_1^2-2b C_1(1+C_X),\\
    L&=T_0^2(2-\zeta+X_1C_X+C_1+X C_XB^{[1]}),\\
    P&=2(\mathcal L(-\zeta)+P_2)-aE_2-a^2E_1^2\mathcal L(C_0-1)
             +B^{[2]}-(B^{[1]})^2\mathcal L(\zeta B^{[1]}).
   \end{aligned}
   $$
2. 对旋转表示，令 $X_0=\exp(t\zeta/2),\ K=(1+a)X_0^{-1}-aX_0$。用
   $$
   \begin{aligned}
     Y_1&=T_0(1+X_1 K+K_1),\qquad
     Y_2=T_0(B_2 K+d_H K_1+K_2-b),\\
     L&=T_0(1+X_1 S_++X_{0,1}+X_0 B^{[1]}),\\
     P&=\mathcal L(-\zeta)+P_2+B^{[2]}-(B^{[1]})^2\mathcal L(\zeta B^{[1]}).
   \end{aligned}
   $$

两种表示的 $Z$、$B$ 及其除差在这些替换后仍由连续公式得到。取 $J=T^m A_+\exp(-h^2 P)$，用
$$
 D_*=\mathcal D\log A_+-h^2P_*+m\mathcal D\log T .
$$
于是六项仍恰好是[连续证书式 (12)](07-structure-integral.md)，其中 $U_*$ 按 (9) 计算。代码中的 **complete** 恢复混合振幅及导数。

## 6　绝对矩和参数覆盖

先估计 $I,C,S$ 各自的平移导数。对 $\mathcal J=\mathcal I,\mathcal C,\mathcal S$，在每个非零节点把 (12) 中相应主根的实虚部绝对值上界相加，计入第二根误差，再与整行绝对上界取小。所得 $B_j$ 满足 $|\mathcal J(j\Delta)|\le B_j$。在实轴上相位平移的模为 1，故第 4 节的求积误差给出
$$
 |J^{(d)}(x)|\le U_{J,d}
     :=\Delta\sum_{j=1}^L(j\Delta)^d B_j+10^{-6},
      \qquad d=1,2,\quad |x|\le Hq .
$$
这一步只对解析被积函数求积，再将节点和取绝对值上界。若一段节点以第 5 节的整段估计同时处理，两个矩都可用该估计再乘 $(1+h_{\max})^2$。

记 $I_{\min}=I(0)-Hq U_{I,1}$，检验其有正下界。对 $J=C,S$ 和 $w_J=J/I$，在 $|x|\le Hq$ 上用
$$
 B_{J,0}=\frac{|J(0)|+Hq U_{J,1}}{I_{\min}},\quad
 B_{J,1}=\frac{U_{J,1}+B_{J,0}U_{I,1}}{I_{\min}},\quad
 B_{J,2}=\frac{U_{J,2}+B_{J,0}U_{I,2}+2 B_{J,1}U_{I,1}}{I_{\min}} .
$$
由 $J=I w_J$ 的一、二次导数，有 $|w_J^{(d)}|\le B_{J,d}$。因此 (6) 中可取
$$
 B=2\kappa\big((1+q^2B_{C,0})B_{C,2}+q^2 B_{C,1}^2
                        +B_{S,1}^2+B_{S,0} B_{S,2}\big).
$$

求积步长和同时放大各积分的约定见[连续证书第 6 节](07-structure-integral.md)。这里仍有 $1\le\Delta_0/\Delta\le1.21$，对原积分和两个矩一起乘 $\Delta_0/\Delta$，把误差增为 $2\cdot10^{-6}$。零频率由 (4) 直接计半权，在 $1/2,0,0$ 及三个零导数各加入 $10^{-7}$ 误差。确实 $re>13$，在 $t\le20$ 由 $be\ge1$ 得到，在 $t\ge20$ 用 (3) 取 $r=124$。令 $\rho=(1-e)/(1+e)$，零点的次根振幅的模至多为 1，导数模至多为 $2|\delta'|$，所以半权误差至多 $r\rho^{r-1}\le32\cdot13\exp(-24)<10^{-7}$。两个矩在零点都为零。

[数值核](two_structure_lattice.cpp)沿用[连续核](two_structure_integral.cpp)的区间初等函数和取交规则。除 (3) 或 $be\ge1$ 经区间判假而排除的盒外，对三个 $m$ 都先检验 $I(0)>0$。令 $I_\pm=\langle F_{\pm1}\rangle$。由实际行系数非负有 $I_\pm\ge0$，故
$$
 q^2c(0)=1-\frac{I_-+I_+}{2I(0)}\le1 .
$$
若 $c(0)\ge0.45$，则 $2c-q^2c^2$ 在 $[0.45,1/q^2]$ 上递增，故
$$
            G(n)\ge 2\cdot0.45-0.45^2/124>0.892 .
$$
否则限制到 $c(0)\le0.45$，直接检验 $\kappa(2c-q^2c^2+l^2)>0.08$。这两种情形都只用长度 $n$。若还不能用三行直接验证 $G>0.892$，则检验
$$
                G_* - B/10000 + 0.83 b/t>0 .
$$
这与 (6) 给出 (2)。分割到递归上限仍无结论的盒使程序以失败退出。

在严格下降检验中，另要求
$$
              -G_* - B/10000 - b/(500t)>0 .
$$
若左邻长度不优，即由 (6) 后的反向界得到 (2a)。

在本目录运行

~~~sh
python -B -E -S -X utf8 two_structure_lattice.py 4
python -B -E -S -X utf8 two_structure_lattice.py 4 negative
~~~

[驱动](two_structure_lattice.py)先核验有理常数，再对 $[8,64]$ 的 32 段逐段检查。[第一份记录](verification/two_structure_lattice.txt)有 32,668 个成功盒，验证正性及 (2) 所需的导数下界。[第二份记录](verification/two_structure_lattice_negative.txt)有 157,307 个成功盒，另验证 (2a) 所需的上界。两次复算对 $G>0.08$ 的检验均独立于长度比较。

## 7　推论，$t\ge64$ 的正性

取与第 1 节相同的 $p,k,\lambda$ 范围和 $be\ge1$，将倾斜范围换成 $t\ge64$。此时无须对 $G$ 的大小或相邻长度另加假设，就有
$$
                         G(n)>6.6\,G_0/t\ge6.6/p .
$$
证明分成 [中段](08-short.md)的 $64\le t\le1000$ 与 [无界段](08-integral-tail.md)的 $t\ge1000$。右邻列系数为零时 $G=k+1$。在两个区间中，各自第 2 节的小列估计直接给 $G>1$。这已足够，因为 $G_0\le1+H$，所以 $6.6G_0/t\le6.6(1/64+1/p)<1$。

在余下的列，沿用这两页的 $c=M/\sqrt{rV}$ 和积分 $J,B,L$，此处的 $c$ 有别于本页第 2 节的比值。相邻比恒等式为
$$
 Z_0=\frac B J-\frac{c^2}4\left(\frac B J\right)^2+
                      \left(\frac L J\right)^2,\qquad
 G(n)=(k+1)c^2Z_0=\frac{k+1}{r}\frac{M^2}V Z_0 .
$$
这里所有积分在零平移处取值。由[中段第 4 节](08-short.md)有 $Z_0>0.85$，由[无界段第 6 节](08-integral-tail.md)有 $Z_0>0.995$。这两个下界都在引入低值及相邻长度假设之前成立。由于 $0<b\le t/2,\ f\le2(1-e)$，
$$
 V\le2+t b(1-e)=t(M-A),\qquad
 A=2G_0-\alpha-2/t>1.96G_0 .
$$
其中 $\alpha+2/t<0.04$，且 $G_0\ge1$。再用 $(M-2A)^2\ge0$，得
$$
       \frac{M^2}{V}\ge\frac{M^2}{t(M-A)}\ge\frac{4A}t
                        >\frac{7.84G_0}t .
$$
结合 $k+1\ge r$ 及 $0.85\cdot7.84>6.6$ 即得结论。
