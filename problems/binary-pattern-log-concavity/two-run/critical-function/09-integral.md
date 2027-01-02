# $p\ge250$ 的格点短串，低权重与全权重两侧的斜率

2026-12-21 · [格点反演与导数](08-integral.md) · [无鞍点边界](08-integral-tail.md) · [独立驱动](two_structure_09.cpp) · [公共区间核](two_structure_lattice.hpp) · [有理常数](two_structure_09_bounds.py) · [格点复核](two_structure_09.py)

## 1　适用范围

沿用[四方向](03-window-full.md)的 $r,s,\epsilon$ 和[格点反演](08-integral.md)式 (1)，写
$$
 \begin{gathered}
 N=n-\epsilon,\quad u=N/p,\quad m=s+1-r,\quad q=1/\sqrt r,\quad
 \lambda=z/p^2,\quad H=t/p,\\
 G_0=H/(1-\exp(-H)),\quad g=G_0-H,\quad\omega=gG_0,\quad
 a=1/(\exp t-1),\quad\alpha=ta,\quad\eta=\alpha(t+\alpha),\\
 W=\omega-\eta,\quad b=t/2-G_0+\alpha,\quad
 e=(1+4\lambda\eta/g^2)^{-1/2},\quad f=e(1-e^2),\\
 M=G_0+t/2-be,\qquad V=\omega+eW+b^2f,\qquad H(N+1)=rM .
 \end{gathered}                                                    \tag{1}
$$
令 $G(n)=(k+1)(1-R)$，$R$ 为同一长度两邻列系数的积与中心列系数平方之比。只考虑中心列系数为正的情形。导数 $G_\lambda(n)$ 固定实际整数 $n,p,k$ 及方向。

**定理。** 取整数 $p\ge250,\ k\ge124$，四方向任一。设 $0<\lambda\le100k^2$，且 (1) 有正解 $t\le64$ 满足 $be\ge1$。则 $G(n)>0.08$。在 $G(n)\le1$ 时有
$$
 \begin{aligned}
 G(n+1)\ge G(n)&\quad\Longrightarrow\quad \lambda G_\lambda(n)>-0.20,\\
 G(n-1)\ge G(n)&\quad\Longrightarrow\quad \lambda G_\lambda(n)<-0.001 .
 \end{aligned}                                                      \tag{2}
$$
若再有 $\lambda\le118$，则 $8<t<16$，且
$$
 G(n-1)\ge G(n)\quad\Longrightarrow\quad\lambda G_\lambda(n)<-0.06 .
                                                                    \tag{3}
$$
式 (2)、(3) 各自只用所列的一侧长度比较。正性结论不使用长度比较。

若 $u\le r/2$，由 (1) 有 $be\ge G_0-H/r\ge1$。若右邻列非零，则 $n\ge r+s+2$，故 $N+1\ge2r+1$。此时 $M/H$ 从无穷大严格减至 2，(1) 的正解唯一。这里用到 $tM_t|_\lambda=M-V$、$\omega>0$、$W\ge0$ 及 $p>2$，详见[无鞍点边界](08-integral-tail.md)第 1 节，该段论证只需 $p>2$。无正解时右邻列必为零，$G(n)=k+1$。

### 基本界

由 $G_0\ge1$，$b$ 不大于递增函数 $(t/2)\coth(t/2)-1$，该函数在 $t=3.5$ 小于 1。故 $t>3.5$。在 $3.5\le t\le64$ 有
$$
 \begin{aligned}
 &0<H\le0.256,\quad
 1+H/2\le G_0\le1+H/2+H^2/12<1.134,\quad g\ge1-H/2\ge0.872,\\
 &1-H^2/12\le\omega\le1,\qquad
 \eta<0.394,\quad W>0.600,\quad
 1\le b<32,\quad e>1/32,\quad V>1.59 .
 \end{aligned}                                                       \tag{4}
$$
前两行的双曲函数界由级数比较得到。特别地
$\phi(x)^2=2(\cosh x-1)/x^2\le(1-x^2/12)^{-1}$ 对 $0\le x<\sqrt{12}$ 成立，其中 $\phi(x)=\sinh(x/2)/(x/2)$。因 $be\ge1$，
$$
 V\ge\omega+eW+(1-e^2)/e\ge\omega+W .
$$
当 $t\ge8$ 时还有
$$
        b>2.98,\quad \eta<0.022,\quad W>0.972,\quad V>1.967.
$$
这里 $\eta$ 递减，$tb'=b+W$，用 $H(8)\le8/250$ 即得 $b$ 的界。

## 2　反演和两侧长度

本页使用[格点反演](08-integral.md)第 2 节的 $h,\ \zeta=\mathrm i qh,\ T,Q,E,D,S_\pm,R_\pm,A_\pm,F_d$，以及 $\mathcal I,\mathcal C,\mathcal S$ 与其平移积分 $I,C,S$。具体地，对 $J=I,C,S$ 分别写 $\mathcal J=\mathcal I,\mathcal C,\mathcal S$，
$$
 \begin{gathered}
 \mathcal I=F_0,\quad \mathcal C=r(F_0-(F_-+F_+)/2),\quad
 \mathcal S=\sqrt r(F_+-F_-)/2,\qquad B_{\max}=\pi/(Hq),\\
 J(x)=\int_0^{B_{\max}}\Re\left(\exp(-\mathrm i xh)\mathcal J(h)\right)dh,\qquad
 c=C/I,\quad l=S/I,\quad \kappa=(k+1)/r,\\
 \mathcal G(x)=\kappa(2c-q^2c^2+l^2),\qquad
 \mathcal G(0)=G(n),\qquad \mathcal G(\pm Hq)=G(n\pm1).
 \end{gathered}
$$
精确的整行表达式是[格点反演式 (4)](08-integral.md)。它由二阶递推和同一次数 $N+1$ 的系数提取得到，适用于这里的全部 $p$。

令 $\mathcal D=\partial_t|_{p,e}-\beta h\partial_h$，$\beta=(1+W/b)/t$。按[格点反演式 (5)](08-integral.md)把 $J(0)$ 的被积函数换成 $\mathcal D\mathcal J$，加端点项 $(\beta-1/t) B_{\max}\Re\mathcal J(B_{\max})$，再按商与复合函数的求导法则计算 $G_*$。则
$$
 \frac{2b}t\lambda G_\lambda(n)=G_*+\frac{\omega+eW}{tq}\mathcal G'(0).
                                                                    \tag{5}
$$
此处撇号对平移坐标求导。该式仅用 $t\partial_t\log\lambda|_{p,e}=2b$、相位 $rM$ 与固定长度相位 $H(N+1)$ 的导数之差及分部积分。

取实数 $B\ge0$ 满足 $\mathcal G''(x)\le B$ 于 $|x|\le Hq$。由 Taylor 公式，两侧的比较分别给出
$$
 \begin{aligned}
 G(n+1)\ge G(n)&\ \Longrightarrow\
 \frac{2b}t\lambda G_\lambda(n)\ge G_*-\mathcal E,\\
 G(n-1)\ge G(n)&\ \Longrightarrow\
 \frac{2b}t\lambda G_\lambda(n)\le G_*+\mathcal E,\qquad
 \mathcal E=\frac{H(\omega+eW)}{2t}B\le B/250 .
 \end{aligned}                                                       \tag{6}
$$
两式都只需二阶导数的上界。第 5 节用有符号积分保留其中的相消。

## 3　较大格距的积分估计

仅在 $8\le t\le64$ 使用 $\mathcal D$ 导数和非零平移的界。在 $3.5\le t\le8$ 直接检验 $G(n)>1$，只需未平移的三行值。

### 3.1　格距余项

置 $T_0=(1-\zeta)^{-1}$、$X=T/T_0$、$d_H=G_0-1$。沿用[格点反演式 (7)](08-integral.md)，即
$$
 \log X=d_H\zeta+\zeta^2P_2,\quad X=1+d_H\zeta+\zeta^2 B_2,\quad
 \mathcal D\log T=\tau\zeta+\zeta^2 Z_*,\quad
 Z_*=-\beta T_0+P_{2*},\quad \tau=-(\omega+G_0 W/b)/t .
$$
在 $|\zeta|\le4$ 上有下列新界。$X$ 在 $\zeta=1$ 作可去延拓，含 $T_0$ 或 $\mathcal D\log T$ 的式子限于 $\zeta\ne1$。
$$
       |P_2|\le0.065H^2,\qquad |B_2|\le0.4H^2,\qquad
       |P_{2*}|\le0.2H^2/t .                                      \tag{7}
$$
确实，令 $L=\log\phi$，在 0 取 0。对 $|w|\le x=1.28$，由 $\phi(w)=\sum_{j\ge0} w^{2j}/(4^j(2j+1)!)$ 逐项比较，
$$
 \begin{aligned}
 |\phi(w)-1|&\le\frac{x^2}{24(1-x^2/80)},&
 |\phi'(w)|&\le\frac{x}{12(1-x^2/40)},\\
 |\phi''(w)|&\le\frac1{12(1-3x^2/40)},&
 |\phi'''(w)|&\le\frac{x}{80(1-5x^2/168)} .
 \end{aligned}
$$
每式都用首项及其后递减的相邻项比。代入对数导数得 $|L''|<0.13,\ |L'''|<0.08$。于是由
$$
 P_2=-H^2\int_0^1 (1-s)L''(H(1-s\zeta))\,ds,\qquad
 P_{2*}=(\mathcal D-2\beta)P_2
$$
得首尾两界。末界用 $|\mathcal D(H(1-s\zeta))|\le5H/t$ 及 $|\beta-1/t|\le1/t$。又 $d_H/H\le1/2+H/12$，故 $|\log X|\le m_0H|\zeta|<0.604$，其中 $m_0=1/2+H/12+4\cdot0.065H$。再用 $|B_2|/H^2\le0.065+m_0^2\exp(0.604)/2$ 即得中间一界。

首边标记的混合系数 $\delta$ 满足
$$
 0\le\delta\le \frac{H}{(1-H/2)(1-\exp(-t))+H}\le1.19H,\qquad
 \partial_t\delta\big|_{p,e}=\delta(1-\delta)(G_0-\alpha)/t<0.0055 .
$$
这里用 $\xi=(1+e)g(1-\exp(-t))/(2eH)$、$\delta=\epsilon/(\xi+\epsilon)$。首个上界在固定 $t$ 时对 $H$ 递增。

### 3.2　复矩形上的共同界

沿用[格点反演第 4 节](08-integral.md)的求积法。写 $h=x_1+\mathrm iv_1,\ \sigma=\Re\zeta$，取 $|v_1|\le A=1.1/\sqrt V,\ |qx_1|\le3$。对
$$
 \mathcal J,\qquad \mathcal D\mathcal J,\qquad
 (-\mathrm i h)^j\exp(-\mathrm i xh)\mathcal J\quad
 (j=1,2,\ |x|\le Hq)
$$
仍有统一解析上界
$$
 10^{16}(1+|x_1|)^6\Phi(x_1),\qquad
 \Phi(x_1)=(1+x_1^2/p_*)^{-61},\qquad p_*=1.24\cdot124 .           \tag{8}
$$
以下列出证明所需的常数变化。

**移线。** (4) 给 $|\sigma|<0.08$，在 $t\ge8$ 时 $|\sigma|<0.071$。记 $K(\sigma)=\log R_+(\sigma)$，沿实轴取正根。固定 $p,\lambda$ 后有
$$
       K(0)=0,\qquad K'(0)=M,\qquad
       K''(\sigma)=V(t(1-\sigma),p,\lambda)/(1-\sigma)^2 .
$$
沿 $t'=t(1-s\sigma)$，$0\le s\le1$，由 $0<b(t')<t'/2$ 有
$|\partial_{t'}\log(\eta/g^2)|=2b(t')/t'<1$。$e$ 和 $f$ 对 $\eta/g^2$ 的对数导数模均至多 1。因此 $e(t')/e(t), f(t')/f(t)$ 至多为 $\exp(st|\sigma|)$。又 $0<b'(t')\le1/2$，所以
$$
       \frac{b(t')}{b(t)}\le1+\frac{t}{2b(t)}|\sigma| .
$$
当 $t\le8$ 时，用 $t/(2b)\le1+G_0/b<2.14$ 及 $W>0.600$ 得 $K''(s\sigma)\le2.1 V\exp(0.64s)$。当 $t\ge8$ 时，用 $t/(2b)<1.39,\ W>0.972$ 得 $K''(s\sigma)\le1.5 V\exp(4.55s)$。两种估计均给
$$
                       0\le r(K(\sigma)-M\sigma)<8 .
$$

**自由格及整行。** 由 (4)、(7)，
$$
 \begin{aligned}
 |T(\zeta)/T(\sigma)|^{-2}
 &=1+\omega(H(1-\sigma))\frac{q^2 x_1^2}{(1-\sigma)^2}
                    \operatorname{sinc}^2(H q x_1/2),\\
 \omega(H(1-\sigma))\operatorname{sinc}^2(H q x_1/2)
 &\ge(1-(1.08H)^2/12)(1-(3H)^2/24)^2>0.945 .
 \end{aligned}
$$
故 $|T(\zeta)/T(\sigma)|^{r-1}\le\Phi(x_1)$，这里用 $r\log(1+c/r)$ 对 $r$ 递增。又 $M<32.14,\ T(\sigma)<1.1$，所以 $S_+(\sigma)^{-1}\le T(\sigma)\exp(-M\sigma)<15$。由 $|Q(\zeta)|\le Q(\sigma),\ |E(\zeta)|=E(\sigma)$，整行按非负系数取模后用 $|H_i(\zeta)|\le S_+(\sigma)^i$，标记项至多多出 $1+14\delta<5.3$ 倍。三行中每行的各项模之和至多
$$
          2\cdot5.3\cdot1.1^2\exp(8+32.14\cdot0.08+8/124)\Phi(x_1)
                        <6\cdot10^5\Phi(x_1).
$$
此处 $H_i$ 为[格点反演式 (4)](08-integral.md)中的铺砖多项式。

**导数及三行合并。** $t\ge8$ 时，沿用[格点反演式 (8)、(9)](08-integral.md)的 $L_*,Z_*,d_0$。由 $b>2.98$、(7) 及[连续证书第 3 节](07-structure-integral.md)对 $E_1,E_2$ 的界，
$$
 \beta<0.167,\quad |\tau|<0.173,\quad |d_0|<0.342,\quad
 |Z_*|<0.19,\quad
 |L_*|\le0.026+0.167\cdot1.13+0.2H^2/t<1/4 .
$$
因此整行各项除去混合系数后，$\mathcal D$ 对数导数的模仍至多 $2(1+|x_1|)^2$。对两份混合系数求导另乘 $|\delta'|<0.0055$，各份估计可放宽至 $15\cdot6\cdot10^5\Phi$。若 $r\le10^6(1+|x_1|)^2$，三行合并至多多出 $2r$ 即足够。

若 $r$ 更大，则 $|\zeta|<0.001$。由 $Q$ 是支撑于 $[0,t]$ 的特征函数，均值 $G_0-\alpha$，有 $|Q-1|\le1.134\exp(0.064)|\zeta|<1.22|\zeta|$。因此 $|Q\exp(-t\zeta/2)-1|<0.035$，同时 $|D-1|\le69|\zeta|$。与[连续证书第 3 节](07-structure-integral.md)相同，得 $|R_+-1|\le80|\zeta|$ 和 $|R_-/R_+|\le\exp(-e)$。两份振幅 $S_\pm/\sqrt D,\ 1/\sqrt D$ 的模均小于 2。逐份应用[格点反演式 (9)](08-integral.md)，连同 $T^mR_\pm^i\exp(-rM\zeta)$ 在内的对数导数模至多 $3(1+|x_1|)^2$。次根用 $2r\exp(-(r-1)e)<100$。主根用
$$
             -\frac{r(R_+-1)^2}{2R_+},\qquad
             \frac{\sqrt r}{2}(R_+-R_+^{-1})
$$
作为中心项的两个乘子。由 $|R_+-1|\le80|\zeta|$ 及 $|\mathcal D\log R_+|\le|\zeta|$，两乘子和其导数的模均至多 $4000(1+|x_1|)^2$。最后 $|h|\le1+|x_1|$ 且 $|\exp(-\mathrm i xh)|\le1.024$，这给出 (8)。解析性由整行多项式保证，无须在根相合处选支。

### 3.3　求积与尾部

取 $0<\Delta\le0.11/\sqrt V$ 及正整数 $L$，满足 $22\le L\Delta$、$(L+1/2)\Delta<27$。应用[格点反演第 4.2 节](08-integral.md)的矩形留数公式，用 $0,\Delta,\ldots,L\Delta$ 处的实部节点和乘 $\Delta$，零点取半权。现在
$\int_0^\infty(1+x_1)^6\Phi(x_1)\,dx_1<9400$，仍用 $(1+x_1)^6\le64(1+x_1^7)$ 即可。两条水平边、竖边及从半宽到 $3/q$ 的实轴尾部误差之和至多
$$
 \frac{4\cdot9400\cdot10^{16}}{\exp(20\pi)-1}
 +4\cdot10^{16}23^6\Phi(22)
 +10^{16}(23/22)^6\frac{p_*^4}{44\cdot57}(1+22^2/p_*)^{-57}
 <5\cdot10^{-7}.
$$
对 $3\le y=qh\le\pi/H$，仍有 $|T|^{-2}\ge1+0.4y^2$，因 $4\omega/\pi^2>0.4$。需要导数时 $t\ge8$，故 $|\mathcal D\log T|\le1+y$ 及 $|\mathcal D\log C_0|\le0.001(1+y)$ 不变。用 $r\le h^2/9$，此段所有量仍受 $10^4(1+h)^6(1+h^2/310)^{-61}$ 控制。其在 $[33,\infty)$ 的积分与端点项合计小于 $10^{-12}$。故本节每个积分的误差均小于 $10^{-6}$，其中已计入 (5) 所需的端点修正。

## 4　实频率节点

沿用[格点反演第 5 节](08-integral.md)的两种根表示和消去一次项的除差。代码 **regular**、**rotated** 的公式不变，其中 $P_2,B_2,P_{2*}$ 的区间取自 (7)。对混合振幅，在 **complete** 中把 $S=S_+$、$D_S=\mathcal D\log S$ 和原来的 $A=S/\sqrt D$ 换成
$$
 \begin{aligned}
 A_{\rm new}&=A\big(1+\delta(1-S)/S\big),\\
 \mathcal D\log A_{\rm new}
 &=\mathcal D\log A+
 \frac{\delta\big((1-\delta)(G_0-\alpha)(1-S)/t-D_S\big)}
      {1+(1-\delta)(S-1)} .
 \end{aligned}
$$
这是[格点反演式 (9)](08-integral.md)的等价写法，$S$ 靠近 1 时可缩小区间。分根或对数公式仅在分母和级数收敛条件可验证时使用。

**根和整行界。** 设 $w=y^2,\ Y=Q\exp(-\mathrm i ty/2),\ D_0=|D|$。节点满足 $0\le y\le3$。取 $c_0$ 为代码中 $0.943$ 的双精度值，$0.9429<c_0<0.945$。由第 3 节，
$$
 |T|^{-2}\ge1+c_0 w,\qquad |Q|^2\le(1+\eta w)|T|^2,\qquad c_0>\eta .
$$
因此[格点反演第 5 节](08-integral.md)的式子仍可用
$$
 \begin{aligned}
 p_0&=\frac{c_0}{2+c_0w}+\frac{e(c_0-\eta)}{2(1+c_0w)},&
 p_1&=p_0+\frac f{2w}(\Im Y)^2,\\
 E_j^\#&=\exp(-p_jh^2(1-2/r_0)),&
 \gamma&=0.6h^2+2y+0.02,\qquad 124\le r_0\le r .
 \end{aligned}
$$
$w=0$ 处按极限解释。$Q$ 对应的单格方差为 $W\le1$，故旧下界 $|\Im Y|/y\ge[b(1-b^2w/6)-y/2]_+$ 也保持成立。由[两根角度估计](03-window-arcs.md)第 1 节，
$$
 |S_\pm|\le s_*=
 \exp\big(-e(c_0-\eta)w/(2(1+c_0w))-f(\Im Y)^2/2\big),\qquad s_*\ge\exp(-1) .
$$
采用下表的三组实频率界。导数列只在 $t\ge8$ 使用。

| 方法 | $\lvert F_d\rvert$ | $\lvert\mathcal D F_d\rvert$ |
|---|---:|---:|
| 整行按双格数 | $2E_0^\#$ | $2\gamma E_0^\#$ |
| 两根分开 | $2E_1^\#/\sqrt{D_0}$ | $2\gamma E_1^\#/D_0^{3/2}$ |
| 允许重根 | $3r E_1^\#$ | $4r^2(h^2+y+0.02) E_1^\#$ |

为核查导数常数，除去混合系数的各项对数导数用[格点反演式 (8)](08-integral.md)，分根后两份振幅的对数导数用该页式 (9)。由第 3 节，
$$
 \begin{aligned}
 (1+1/124)(0.19+0.25)+0.88/124&<0.5,\\
 0.342+2\cdot0.173+1/(2\cdot2.98)&<1.1 .
 \end{aligned}
$$
故这两类界分别不超过 $0.5h^2+1.1y$ 和 $(0.5h^2+1.1y)/D_0$，混合系数导数另加 $2|\delta'|<0.011$。允许重根时，对 $j=i,i-1$ 用 $|H_j|\le(j+1)s_*^j$ 及
$|A\partial_A H_j|\le\binom{j+2}3s_*^{j-1}$，其中 $A=2eQ/(1+e)$。由 $s_*^{-1}<3$、$j\le r+1$ 得第三行。三组界均在 $i=r+d$ 下保留至少 $r-2$ 次幂的衰减。

成段处理频率或 $q$ 的下端很小时，仍用 $10^4 t^2(1+h)^4 E_0^\#$ 作为 $\mathcal I,\mathcal C,\mathcal S$ 和所需导数的上界。若 $ty>1$，用 $r<t^2h^2$。若 $ty\le1$，将 $E_0^\#$ 换成 $E_1^\#$，此时 $\Re Y\ge7/8,\ |\Im Y|\le ty/2,\ D_0\ge1/2$。因
$$
         -\log s_*\le e(w/2+(ty)^2/8)\le e(1/(2\cdot3.5^2)+1/8)<e/4 ,
$$
[连续证书第 4 节](07-structure-integral.md)的 $|S_-|\le s_*\exp(-3e/4)$ 保持成立。又 $|T-1|,|Q-1|\le1.134y$，故 $|D-1|\le ty$，$\Re\sqrt D>0$ 给 $|S_+-1|\le ty$，于是 $|R_+-1|\le2ty$。需要导数时仍有 $|\mathcal D\log R_+|\le y$。将这些界代入该节式 (11) 的两个乘子计算即可。单独估计第二根时按[格点反演第 5 节](08-integral.md)的第二根界，换成这里的 $c_0,\gamma$。

**零节点。** 有 $re>13$。在 $t\le20$ 由 $b\le9+20/(\exp(20)-1)$ 得出，在 $t\ge20$ 由
$$
       q^4(1-e^2)\le400e^2\eta/(1-H/2)^2\le528e^2\eta
$$
取 $r=124$ 的下界即可。故半权节点在 $1/2,0,0$ 和三个零导数上各加 $10^{-7}$ 误差仍足够。确实次根比的模为 $\rho=(1-e)/(1+e)$，零点的次根振幅的模至多 1，点导数模至多 $2|\delta'|$，半权误差至多 $r\rho^{r-1}\le32\cdot13\exp(-24)$。

## 5　保留正负号的相位导数

第 3 节的求积界直接用于平移后的一、二阶导数。对 $\mathcal J=\mathcal I,\mathcal C,\mathcal S$，令 $R_j,Y_j$ 分别包围节点 $h_j=j\Delta$ 处 $\mathcal J$ 的实部、虚部，$B_j$ 包围其模的上界。把主根的复数区间加第二根的绝对误差，再同第 4 节的整行界取交，得到 $R_j,Y_j$。$B_j$ 可取主根实、虚部模之和加第二根误差，并同整行绝对上界取小。

因 $|\exp(-\mathrm i x h_j)-1|\le Hq h_j$ 于 $|x|\le Hq$，放 $P_j=[-Hq h_j B_j,Hq h_j B_j]$。在该平移区间有
$$
 \begin{aligned}
 J'(x)&\in\Delta\sum_{j=1}^{L} h_j(Y_j+P_j)+[-10^{-6},10^{-6}],\\
 J''(x)&\in-\Delta\sum_{j=1}^{L} h_j^2(R_j+P_j)+[-10^{-6},10^{-6}] .
 \end{aligned}                                                       \tag{9}
$$
这里 $(\exp(-\mathrm i xh))'=-\mathrm ih\exp(-\mathrm i xh)$ 决定了第一式的正号。若仅用绝对界，则节点贡献只需 $[-B_j,B_j]$ 乘 $h_j$ 或 $h_j^2$。采用[连续证书第 6 节](07-structure-integral.md)的步长调整时，所有积分同时乘 $\Delta_0/\Delta\in[1,1.21]$，统一把误差增为 $2\cdot10^{-6}$。

对每个 $J$，由 (9) 的第一个区间及中值定理得 $J(x)\in J(0)+[-Hq,Hq]J'([-Hq,Hq])$ 的区间包围。先检验 $I(x)>0$，再用 $w=J/I$ 的求导式
$$
 w'=(J'-w I')/I,\qquad w''=(J''-w I''-2w'I')/I
$$
分别处理 $c,l$。于是取
$$
            2\kappa\left((1-q^2c)c''-q^2(c')^2+(l')^2+l l''\right)
$$
所得区间上端与 0 的较大值作为 (6) 中的 $B$。这里直接保留商的各导数和二阶导数表达式中的正负号。

## 6　参数覆盖及复算

[独立驱动](two_structure_09.cpp)选取 $p_{\min}=250$，调用[公共区间核](two_structure_lattice.hpp)中按 $H^2$ 控制余项的分支。该核通过[连续核](two_structure_integral.cpp)复用 [window_high.cpp](window_high.cpp) 的向外包围算术、指数和三角级数。覆盖变量为
$$
      3.5\le t\le64,\qquad 0\le e\le1,\qquad
      0\le q\le0.09,\qquad 0\le v_{250}=250/p\le1 .
$$
取 $H=t v_{250}/250$。若能判定
$$
            be\ge1,\quad q^2\le1/124,\quad
            q^4(1-e^2)\le400e^2\eta/(1-H/2)^2
$$
三式中有一式不成立，就排除该盒。第三式由 $\lambda\le100k^2,\ k\le r,\ g\ge1-H/2$ 得出。当 $q$ 的下端至少为 $0.02$，还可把 $1/q^2$ 的区间下端向上取整、上端向下取整并限制在 $[124,\infty)$。若整数区间为空则排除，否则用新的行号区间反推 $q$ 并取交。这一步保留每个实际的整数 $r$。当 $q$ 更小时无需给 $r$ 设置上界。

将
$$
                  (1-e^2)(1-H/2)^2\le472 e^2\eta                   \tag{10}
$$
未被判假的盒标为低权重候选。因为 $472=4\cdot118$，所有 $\lambda\le118$ 都在这些候选盒内。程序对每个保留的盒逐一检验 $m=0,1,2$，两种首边标记由 $\delta$ 的区间统一处理。

**直接比较。** 先要求 $I(0)>0$。如[格点反演第 6 节](08-integral.md)，两邻列系数非负给 $q^2 c(0)\le1$。因此 $c(0)\ge0.51$ 时
$$
               G(n)\ge1.02-0.51^2/124>1 .
$$
其余限制到 $c(0)\le0.51$，按第 2 节计算 $G(n)$。对 $t\le8$ 的面板及 $t\ge16$ 的低权重候选，要求 $G(n)>1$。面板在 8、16 处截开并包含两侧端点。这给出 $\lambda\le118$ 且 $G(n)\le1$ 时的 $8<t<16$。

**斜率。** 其余情形均先要求 $G(n)>0.08$。若不能直接得到 $G(n)>1$，则用第 5 节的 $B$ 及 (6) 中 $\mathcal E$ 的上界，验证
$$
      G_*-\mathcal E+\frac{2b}{5t}>0,\qquad
      -G_*-\mathcal E-\frac{2b}t\,\theta>0 ,
      \qquad
      \theta=\begin{cases}
       0.06 &\text{低权重候选},\\
       0.001&\text{其余}.
      \end{cases}
$$
由 (6) 分别得到 (2)、(3)。以上比较都由区间严格不等式判定。递归达到深度上限仍未判定的盒会使程序失败。日志中的 margin 是判别式的最小正余量，仅用于复核判定结果。

在本目录运行

~~~sh
python -B -E -S -X utf8 two_structure_09_bounds.py
python -B -E -S -X utf8 two_structure_09.py 4
~~~

[有理检查记录](verification/two_structure_09_bounds.txt)覆盖 (4)、(7)、(8) 和求积常数。[参数覆盖记录](verification/two_structure_09.txt)共 37 段、1,103,450 个成功盒，覆盖 $[3.5,64]$ 的每一段。驱动把参数 3 解释为首段从 $3.5$ 开始，按计算量优先核验 $t$ 在 12、25 附近的段。 本次使用 4 个工作线程，参数覆盖用时约 7 分半，实际用时随机器和负载变化。
