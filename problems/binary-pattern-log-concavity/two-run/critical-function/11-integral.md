# $34\le k\le123$ 的短串与接触斜率

2026-12-21 · [格距参数](10-integral.md) · [格点反演](08-integral.md) · [独立驱动](two_structure_11.cpp) · [公共区间核](two_structure_lattice.hpp) · [有理常数](two_structure_11_bounds.py) · [参数覆盖](two_structure_11.py)

## 1　结论和权重切分

取[四方向表](03-window-full.md)之一。沿用[格距参数式 (1)](10-integral.md)的记号
$$
 \begin{gathered}
 N=n-\epsilon,\quad m=s+1-r,\quad q=1/\sqrt r,\quad
 \lambda=z/p^2,\quad H=t/p,\qquad
 G_0=H/(1-\exp(-H)),\quad g=G_0-H,\\
 \omega=gG_0,\quad \alpha=t/(\exp t-1),\quad\eta=\alpha(t+\alpha),\quad
 W=\omega-\eta,\quad b=t/2-G_0+\alpha,\quad
 e=(1+4\lambda\eta/g^2)^{-1/2},\\
 f=e(1-e^2),\quad M=G_0+t/2-be,\qquad V=\omega+eW+b^2 f,\qquad
 H(N+1)=rM .
 \end{gathered}                                                     \tag{1}
$$
记 $B_d=b_{n,k+d}$，$d=-1,0,1$，在 $B_0>0$ 时放
$$
 G(n)=(k+1)(1-R),\qquad R=B_{-1}B_1/B_0^2.
$$
$G_\lambda(n)$ 固定 $n,p,k$ 及方向。

**定理。** 设 $p\ge55,\ 34\le k\le123,\ 0<\lambda\le100k^2$，且 (1) 的正解满足 $be\ge1$。则
$$
 \begin{aligned}
 &G(n)>-2,\\
 &\big(k\ge88\ \text{或}\ \lambda\le k^2/10\big)\quad
                  \Longrightarrow\quad G(n)>0 .
 \end{aligned}                                                       \tag{2}
$$
若 $\lambda\le k^2/20,\ G(n)\le1$，则 $8<t<20$，并有
$$
 \begin{aligned}
 G(n+1)\ge G(n)&\quad\Longrightarrow\quad \lambda G_\lambda(n)>-0.26,\\
 G(n-1)\ge G(n)&\quad\Longrightarrow\quad \lambda G_\lambda(n)<-0.025 .
 \end{aligned}                                                       \tag{3}
$$
每个斜率结论只用所列的一侧长度。另有 $t\ge36\Rightarrow G(n)>1$，这一步无需 $be\ge1$。
与[大列情形](10-integral.md)相同，$u=N/p\le r/2$ 时 $be\ge G_0-H/r\ge1$。若无正解，必有右邻列为零，直接取 $G(n)=k+1$，见[无鞍点边界](08-integral-tail.md)第 1 节。

**接触必在小权重侧。** 记 $j$ 为从 $k$ 起的第一个奇数，$m_0=j+1$，$\sigma_0=\operatorname{arsinh}(1/(2\sqrt\lambda))$。由[奇行闭式](10-integral.md)，
$$
 D_k(\lambda)\le O_j(\lambda)=Q_j\left(
                 1-\frac{m_0\cosh^2\sigma_0}{\sinh^2(m_0\sigma_0)}
                                  \right).
$$
当 $\lambda\ge k^2/d$ 时，
$m_0\sigma_0\le(1+2/k)\sqrt d/2\le36\sqrt d/68$。对 $d=20,10$，该上界分别小于 $2.37,1.68$。代入 $Q_j\ge35/36,\ m_0\ge35$ 及 $\sinh^2 x<\exp(2x)/4$ 得
$$
 \lambda\ge k^2/20\ \Longrightarrow\ D_k(\lambda)<0,\qquad
 \lambda\ge k^2/10\ \Longrightarrow\ D_k(\lambda)<-2 .
$$
两式与 (2) 合用，说明 $G(n)\le D_k(\lambda)$ 必有 $\lambda<k^2/20$ 和 $G(n)<1$。这时可以直接使用 (3)。

## 2　$t\ge36$ 的二项式比较

本节允许 $H$ 任意大。取 $34\le r\le124$。因 $g=H\exp(-H)/(1-\exp(-H))$，有
$$
 1-e\le2\lambda\eta/g^2
      \le\frac{2\lambda t^2\exp(-(1-2/p)t)}{(1-\exp(-t))^2}.
$$
由 $M=2G_0-\alpha+b(1-e)$ 和 $b\le t/2$，
$$
 \frac{M}{2G_0}\le1+\frac{100\cdot124^2t^3\exp(-53t/55)}
                              {2(1-\exp(-t))^2}<1.0001 .
$$
末式只需在 $t=36$ 验算，因为增量随 $t$ 递减。于是
$$
            n\le N+1=\frac{rM}{H}
                    \le\frac{2r\cdot1.0001}{1-\exp(-H)} .            \tag{4}
$$

**自由行比较。** 令 $L=r+s=2r+m-1,\ L_d=L+2d$。若 $B_{-1}B_1=0$ 则结论已成立。以下假定它们均为正，所以 $n\ge L+2$。由[铺砖行计数](01-zeta2.md)，以非法二项式为零，有
$$
 \begin{aligned}
 B_0 &\ge \binom nL-r\binom{n-p}L,\\
 B_d &\le\sum_{\ell=0}^{\lfloor(r+d)/2\rfloor}
             \binom{r+d-\ell}{\ell} z^\ell
             \binom{n-p\ell}{L_d-2\ell}.
 \end{aligned}                                                       \tag{5}
$$
第一行仅保留零双格项，先把单格长度限制去掉，再扣除任一单格超长的计数之和。第二行去掉全部单格上界。具体地，按[三行同次提取](03-discrete-high.md)取 $N+1$ 次项，首边标记为 $a=0$ 或 $1$，且 $a\le\epsilon$。去掉限制后，给定 $\ell,a$ 的两个二项因子为
$$
       \binom{r+d-a-\ell}{\ell}
       \binom{N-p\ell}{L_d-a-2\ell}.
$$
第一个按 $a=0$ 放大，第二个对 $a$ 求和得 (5) 中的最后一个因子。$\ell=0$ 时放大为等式，单格数至多 $r$，故第一行也适用于两种首边。

**增加一个双格。** 按下表选常数
$$
 \begin{array}{c|c|c}
 [r_0,r_1]& A=(1-5/(2r_0))/1.0001 & c\\\hline
 [34,87]  &(1-5/68)/1.0001  &0.899\\
 [88,124] &(1-5/176)/1.0001 &0.959
 \end{array}
$$
置 $a_0=A(1-\exp(-36/p))$。由 (4) 和 $L_d-2\ge2r-5$，
$$
          \frac{L_d-2}{n-2}\ge a_0,\qquad
          22<p a_0\le36,\qquad 1-a_0\le\exp(-36c/p).              \tag{6}
$$
中式用 $1-\exp(-x)\ge x-x^2/2$。末式用
$-\log(1-A+A\exp(-x))$ 关于 $x\ge0$ 凹并在 0 取零，只需在 $x=36/55$ 验证其值大于 $cx$。

考察 (5) 第二行末个二项式在 $\ell$ 与 $\ell+1$ 的比。写 $x=n-p\ell,\ l=L_d-2\ell$。若下一项非零，必有 $x\ge p,\ l\ge2$，且前项非零。令 $a=(l-2)/(x-2)$。由 (6) 有 $a\ge a_0$，因为从 $n-2,L_d-2$ 起分别减去 $p\ell,2\ell$ 后，第二量与第一量之比只增不减。于是
$$
 \begin{aligned}
 p^2\frac{\binom{x-p}{l-2}}{\binom xl}
  &=\frac{p^2l(l-1)}{x(x-1)}
       \prod_{i=0}^{p-3}\left(1-\frac{l-2}{x-2-i}\right)\\
  &\le (2+pa)^2(1-a)^{p-2}
   \le 38^2\exp(-36c\cdot53/55).
 \end{aligned}
$$
前一个不等式用 $pl/x\le pa+2$。函数 $(2+pa)^2(1-a)^{p-2}$ 在 $p^2a>4$ 后递减，故代入 $a_0$ 得末式。

又 $\binom{r+d-\ell}{\ell}\le(r+1)^\ell/\ell!$，所以
$$
 B_d\le\binom n{L_d}\exp\big((r+1)\lambda 38^2
                  \exp(-36c\cdot53/55)\big)
       \le\binom n{L_d}\exp(0.25/r).
$$
最后一步在各段取 $r=r_1,\lambda=100r_1^2$ 验算。另一方面，$L/n\ge a_0$，故
$\binom{n-p}L/\binom nL\le(1-a_0)^p\le\exp(-36c)$，由 (5) 得
$B_0\ge(1-10^{-9}/r)\binom nL$。合并得
$$
 R\le \frac{L(L-1)}{(L+1)(L+2)}
        \frac{\exp(0.5/r)}{(1-10^{-9}/r)^2}
    <(1-1.9/r)(1+0.51/r)<1-1/r .
$$
这里第一因子在 $L=2r+1$ 最大，两项比较对 $34\le r\le124$ 在[常数程序](two_structure_11_bounds.py)中逐个核验。由 $r\le k+1$ 即得 $G(n)>1$。

## 3　$3.5\le t\le36$ 的有限反演

由 $be\ge1$ 必有 $t>3.5$，见[格距参数第 1 节](10-integral.md)。本节保留 $34\le r\le124$，随之有
$$
 \begin{gathered}
 0<H\le H_*=36/55,\quad G_0<1.37,\quad \omega>0.964,\quad M<18.4,\quad
 q<0.172,\qquad V\ge\omega+W>1.60,\\
 t\ge8\quad\Longrightarrow\quad
 b>2.92,\quad\eta<0.022,\quad V>1.90 .
 \end{gathered}                                                       \tag{7}
$$
前一行的 $V$ 在 $t\le8$ 用 $H\le8/55,\ \eta<0.394$。采用[格点反演第 2 节](08-integral.md)的变量
$$
  \zeta=\mathrm i qh,\quad
  T=\frac{\exp H-1}{\exp(H(1-\zeta))-1},\quad E=\exp(t\zeta),
  \quad C_0=1-a(E-1),\quad a=1/(\exp t-1),\quad Q=TC_0.
$$
仍用该页整行式 (4) 中的 $F_d$、三种组合
$$
 \mathcal I=F_0,\qquad\mathcal C=r(F_0-(F_{-1}+F_1)/2),\qquad
 \mathcal S=\sqrt r(F_1-F_{-1})/2 ,
$$
以及三个平移积分
$$
 J(x)=\int_0^{B_{\max}}\Re\big(\exp(-\mathrm i xh)\mathcal J(h)\big)\,dh,
 \qquad J=I,C,S,\qquad B_{\max}=\pi/(Hq).
$$
置 $\beta=(1+W/b)/t,\ \mathcal D=\partial_t|_{p,e}-\beta h\partial_h$。所需的被积函数为
$$
 \mathcal J,\qquad \mathcal D\mathcal J,\qquad
 (-\mathrm ih)^j\exp(-\mathrm i xh)\mathcal J
                \quad(j=1,2,\ |x|\le Hq).
$$
$t\le8$ 的面板只用第一项。按[固定长度求导](08-integral.md)，对 $\mathcal D\mathcal J$ 的积分还须加
$(\beta-1/t)B_{\max}\Re\mathcal J(B_{\max})$。

### 3.1　复矩形

写 $h=x_1+\mathrm i v_1,\ \sigma=\Re\zeta$。在矩形
$$
       |v_1|\le A_0=0.5/\sqrt V,\qquad |qx_1|\le4.65
$$
中，上述每个函数都解析，并且模不超过
$$
       20000(1+|x_1|)^2\Phi(x_1),\qquad
              \Phi(x_1)=(1+x_1^2/101)^{-16}.                       \tag{8}
$$

**实轴移动。** 由 (7) 有 $|\sigma|<0.068$，当 $t\ge8$ 时还小于 $0.063$。沿用[大列移线](10-integral.md)第 3.1 节中的 $K(\sigma)=\log R_+(\sigma)$。在 $0\le s\le1$ 时由同一证明，
$$
 \frac{K''(s\sigma)}{V}\le
 \begin{cases}
  2.1\exp(0.544s),&t\le8,\\
  1.5\exp(2.268s),&t\ge8 .
 \end{cases}
$$
因此 $0\le r(K(\sigma)-M\sigma)<0.48$。由
$\partial_\sigma\log T(\sigma)=G_0(H(1-\sigma))/(1-\sigma)$ 及
$S_+(\sigma)^{-1}\le T(\sigma)\exp(-M\sigma)$，
$$
        T(\sigma)<1.11,\qquad S_+(\sigma)^{-1}<3.9 .
$$
因 $4.65H_*<\pi$，对矩形中的复频率，
$$
 |T(\zeta)/T(\sigma)|^{-2}
 =1+\frac{q^2 x_1^2}{(1-\sigma)^2}
          \omega(H(1-\sigma))\operatorname{sinc}^2(H q x_1/2)
 \ \ge\ 1+\frac{0.388}{1.068^2}q^2 x_1^2 .
$$
这里用 $\omega(w)\ge1-w^2/12$ 和 $|\operatorname{sinc}(Hy/2)|\ge2/\pi$ 于 $|Hy|\le\pi$。因为 $34\cdot1.068^2/0.388<101$，且 $(r-1)\log(1+c/r)$ 随 $r$ 递增，故 $|T(\zeta)/T(\sigma)|^{r-1}\le\Phi(x_1)$。

跟[大列证明](10-integral.md)相同，按标记首边与否分成两份。整行式每一份在不乘混合系数 $1-\delta,\delta$ 时，各项模之和不超过
$$
 2\cdot3.9\cdot1.11^2\exp(0.48\cdot35/34+18.4\cdot0.068)
                  \Phi(x_1)<56\Phi(x_1) .
$$
这里使用 $|Q(\zeta)|\le Q(\sigma)$、$|E(\zeta)|=E(\sigma)$ 和正系数铺砖递推。

**复导数。** 仅取 $t\ge8$。使用[格点反演式 (7) 至 (9)](08-integral.md)的 $P_{2*},\tau,d_0,Z_*,L_*$。本矩形有 $|\zeta|<4.66,\ |1-s\zeta|<4.8$，$0\le s\le1$。在[余项变化式 (7)](10-integral.md)取本页的 $H_*=36/55$ 及 $R_0=4.8$，仍有
$$
             \tfrac{14}5(H_*R_0/6.28)^2<1,\qquad C(R_0)<0.25 .
$$
所以
$$
 |P_{2*}|\le \frac{H_*}{55}\frac{2+1/2.92}{12}
                       +\frac{H_*^3}{55}\frac{4.66}{4}<0.0083 .
$$
配合 $\beta<0.168,\ |\tau|<0.20,\ |d_0|<0.372$ 以及[大列导数估计](10-integral.md)第 3.1 节里的 $E_1,E_2$ 界，有
$$
 |Z_*|\le0.168/0.932+0.0083<0.19,\qquad
 |L_*|\le0.026+0.168\cdot1.13+0.0083<0.225 .
$$
在整行式中每项去掉混合系数后的对数导数模至多
$0.5r|\zeta|^2+1.1|\zeta|$，因为
$$
       (0.19+0.225)(1+1/34)+0.84/34<0.5,\qquad
             0.372+2\cdot0.20+1/(2\cdot2.92)<1.1 .
$$
由 $|\delta'|<0.033$，再计入两份混合系数导数时可用
$(0.5+1.1q+0.066)(1+|x_1|)^2<0.8(1+|x_1|)^2$。对平移矩另用
$|\exp(-\mathrm i xh)|\le\exp(H_*\cdot0.068)<1.05$。
因 $2r\le248$，直接把三行相加便有 (8)，这里不必分别选根。解析性由整行多项式和 $|\sigma|<1$ 得到。

### 3.2　实轴尾部和求积

若 $26.5\le h\le B_{\max}$，则 $y=qh\ge2.37$。现在
$|T|^{-2}\ge1+0.39 y^2$，因为 $4(1-H_*^2/12)/\pi^2>0.39$。
仿照上节，每份整行的各项模之和至多
$2(1+h^2/88)^{-16}$，其中 $34/0.39<88$。

求 $\mathcal D$ 导数时 $t\ge8$。直接微分有
$$
 \mathcal D\log T=\frac{G_0}{t}
          -\frac{H(1+(W/b)\zeta)}{t(1-\exp(-H(1-\zeta)))},\qquad
 \mathcal D C_0=a(1+a)(E-1)+(W/b)a\zeta E .
$$
由 $|C_0|\ge1$ 得两对数导数的模分别至多
$0.343+0.059 y,\ 0.001(1+y)$。整行式中 $T,C_0,E$ 的次数分别至多 $2r+4,r+1,(r+1)/2$。又 $|\mathcal D\log E|\le y/2.92$，相位 $\exp(-rM\zeta)$ 的对数导数为 $-r d_0\zeta$。合并得每项去掉混合系数后的对数导数模至多
$$
                  r(0.74+0.68 y)<h^2/2 .
$$
因此三行合并、两份混合系数微分及平移至二阶矩均可用
$$
                1000(1+h)^2(1+h^2/88)^{-16}
$$
控制。

取步长 $0<\Delta\le0.10/\sqrt V$ 及正整数 $L_0$，满足
$$
    L_0\Delta\ge26.5,\qquad B_1=(L_0+1/2)\Delta,\qquad qB_1<4.65 .
$$
则 $B_1<B_{\max}$。在 $0,\Delta,\ldots,L_0\Delta$ 取实部和乘 $\Delta$，零点用半权。应用[矩形留数估计](08-integral.md)第 4.2 节。由 $(1+x)^2\le4(1+x^3)$ 及
$\int_0^\infty(1+x)^2\Phi(x)\,dx<115$，两水平边与两竖边的总误差不超过
$$
 \frac{4\cdot115\cdot20000}{\exp(10\pi)-1}
              +4\cdot20000(1+h_0)^2\Phi(h_0),\qquad h_0=26.5 .
$$
从 $B_1$ 至 $B_{\max}$ 的实轴尾部与端点修正的总误差不超过
$$
     1000\frac{(1+1/h_0)^2}{h_0}\frac{88^2}{28}
                    (1+h_0^2/88)^{-14}
        +1000h_0(1+h_0)^2(1+h_0^2/88)^{-16}.
$$
首项用 $h^2\le h^3/h_0$，次项用 $|\beta-1/t|<1$ 与该上界随 $h_0$ 递减。相加后每个积分的总误差小于 $10^{-6}$，详见[有理比较](two_structure_11_bounds.py)。

## 4　实轴节点和长度导数

**零点。** $h=0$ 时两根为 $1,-\rho$，其中 $\rho=(1-e)/(1+e)$。次根振幅为 $\delta-(1-\delta)\rho$，其模至多 1，$\mathcal D$ 导数模至多 $2|\delta'|<0.066$。故令 $r_*\le r$ 为行号下界，
$$
             Z=\exp(-2e(r_*-1))\ge \rho^{r-1}.
$$
每行零点实部的半权用 $1/2\pm Z/2$，相应导数用 $0\pm0.04Z$。再各乘 $1,2r,\sqrt r$ 就是三个积分的误差。两个平移矩在零点均为零。

**单个正节点。** 记 $y=qh,\ w=y^2,\ Y=Q\exp(-\mathrm i ty/2)$。使用[大列第 2 节](10-integral.md)的三个中心值及其变化上界。$y\le2$ 沿用该节表格，$2<y\le4.65$ 由本页第 3.1 节取 $C(R_0)<0.25$。放
$$
 c_0=\max\{0.38,\ \inf[\omega(1-H^2y^2/24)^2]\},
$$
方括号表示对节点盒取区间包围。由第 3 节的正弦估计，
$$
 |T|^{-2}\ge1+c_0w,\qquad |Q|^2\le(1+\eta w)|T|^2,\qquad c_0>\eta.
$$
末式在 $t\le8$ 用 $H\le8/55,\ c_0>0.95$，在 $t\ge8$ 用 $\eta<0.022$。

采用[实频率三组界](09-integral.md)第 4 节及[大列修正](10-integral.md)第 4 节的公式。即取
$$
 \begin{aligned}
 p_0&=\frac{c_0}{2+c_0w}+\frac{e(c_0-\eta)}{2(1+c_0w)},&
 p_1&=p_0+\frac{f}{2w}(\Im Y)^2,\\
 E_j^\#&=\exp(-p_jh^2(1-2/r_*)),&
 \gamma&=0.6h^2+2y+0.08,\qquad D_0=|e^2 Q^2+(1-e^2)E| .
 \end{aligned}
$$
本页 $34\le r_*\le r$。每个 $F_d$ 的模及导数模分别有三组上界
$$
 \begin{array}{c|cc}
           &|F_d|&|\mathcal D F_d|\\\hline
 \text{整行}&2E_0^\#&2\gamma E_0^\#\\
 \text{分根}&2E_1^\#/\sqrt{D_0}&2\gamma E_1^\#/D_0^{3/2}\\
 \text{允许重根}&3rE_1^\#&4r^2(h^2+y+0.08)E_1^\# .
 \end{array}                                                       \tag{9}
$$
中间一行只在 $D_0$ 有正下界时使用。第一行由第 3.1 节的整行对数导数及 $Q$、$T$ 的实频率界得到。第二行用[根的角度界](03-window-arcs.md)第 1 节及 $|\chi|\le1/\sqrt{D_0}$，其中 $\chi=\pm eQ/\sqrt{e^2Q^2+(1-e^2)E}$。由 $D_0\le1$，第 3.1 节的导数系数除以 $D_0$ 后仍适用。确实 $m\mathcal D\log T$ 的二次系数至多 $2\cdot0.19$，两份振幅的对数导数二次系数至多 $2\cdot0.225/D_0$，故总和至多 $0.84/D_0$。$\delta'$ 两项的总损失仍小于 $0.08$。

为验算第三行，写 $i=r+d,\ j=i$ 或 $i-1$，$H_j$ 为[铺砖多项式](08-integral.md)式 (4)。设 $s_*$ 为[实频率三组界](09-integral.md)中的根模上界，故 $s_*^{-1}<3$，$\lvert T\rvert^{i+m}s_*^j\le E_1^\#$。按二次分母展开及对单格变量 $A=2eQ/(1+e)$ 求导有
$$
 |H_j|\le(j+1)s_*^j,\qquad
 |A\partial_A H_j|\le\binom{j+2}3s_*^{j-1}.
$$
将[格点反演式 (8)](08-integral.md)中乘 $L_*$ 的 $j-2\ell$ 因子交给 $A\partial_A$。其余项和混合系数导数用第 3.1 节的粗界。故第三行导数模除以 $E_1^\#$ 至多
$$
   2(r+2)(0.5h^2+1.1y+0.08)
       +6\binom{r+3}3\cdot0.225\,h^2/r
   <4r^2(h^2+y+0.08).
$$
当两根分开并直接计算主项时，另一根的估计同[格点反演第 5 节](08-integral.md)，使用本页 $r_*,c_0,\gamma$。实频率核只在可验证分母及对数级数条件时计算主项。未通过时仍可使用 (9)。

**成段包围。** 对后段节点，程序也可整段使用 (9) 第一行。为提高衰减精度，令 $v_0=c_0w/(2+c_0w)$，以
$$
      \frac{c_0}{2+c_0 w}\sum_{j=0}^{6}\frac{v_0^{2j}}{2j+1}
                  \le \frac{\log(1+c_0w)}{2w}
$$
代替 $p_0$ 第一项。这是 $\operatorname{artanh}(v_0)$ 的正项级数。第二项不变。具体地，把铺砖多项式按项取模后有 $|H_j|\le s_+(|Q|)^j$，其中
$$
 s_+(u)=\frac{eu+\sqrt{e^2u^2+1-e^2}}{1+e}.
$$
由 $(\log s_+)'(u)\ge e$ 于 $0<u\le1$，
$$
 \log s_+(|Q|)\le-e(1-|Q|)
        \le-\frac{e(c_0-\eta)w}{2(1+c_0w)}.
$$
单独保留的 $T$ 至少有 $r-2$ 次幂，故改进后的整行界成立。三个被积函数的模同用 $4rE_0^\#$，导数再乘 $\gamma$，矩再乘 $h$ 或 $h^2$。程序把整段上界乘节点数加入误差。

**相位与格距。** 放 $c=C/I,\ l=S/I,\ \kappa=(k+1)/r$。则
$$
 \mathcal G(x)=\kappa(2c-q^2 c^2+l^2),\quad
 \mathcal G(0)=G(n),\quad\mathcal G(\pm Hq)=G(n\pm1).
$$
按[有符号相位导数](09-integral.md)第 5 节，在 $|x|\le Hq$ 求 $\mathcal G''(x)$ 的上界 $B\ge0$。其中对 $I(x)>0$ 单独检验。以第 3 节的导数积分与端点修正计算 $G_*$，由[两邻长度比较式 (9)](10-integral.md) 得
$$
 \begin{aligned}
 G(n+1)\ge G(n)&\ \Longrightarrow\
        (2b/t)\lambda G_\lambda(n)\ge G_*-\mathcal E,\\
 G(n-1)\ge G(n)&\ \Longrightarrow\
        (2b/t)\lambda G_\lambda(n)\le G_*+\mathcal E,\qquad
 \mathcal E=\frac{H(\omega+eW)}{2t}B\le B/55 .
 \end{aligned}                                                      \tag{10}
$$
步长先试[相位对齐](10-integral.md)第 4 节的调整，若无法验证 $qB_1<4.65$，则改用固定步长 $\Delta_0=0.10/\sqrt{\sup V}$。程序验证所有步长和端点条件。按统一因子 $\Delta_0/\Delta\le1.21$ 放大全部积分后，每一项的误差取 $2\cdot10^{-6}$。

## 5　参数盒和复算

[独立驱动](two_structure_11.cpp)选取 $p_{\min}=55$ 及有限行号分支，使用[公共区间核](two_structure_lattice.hpp)和[向外包围算术](window_high.cpp)。面板为 $[3.5,4]$ 及 $[i,i+1]$，$i=4,\ldots,35$，并对 $r\in[34,87]$ 与 $r\in[88,124]$ 分别覆盖。每个面板从
$$
      0\le e\le1,\qquad 1/\sqrt{r_1}\le q\le1/\sqrt{r_0},\qquad
      0\le v=55/p\le1
$$
出发，$H=tv/55$。由 $1/q^2\in\mathbb Z$ 收紧行号区间，$v$ 的下端大于 $0.1$ 时再用 $55/v\in\mathbb Z$ 收紧 $p$ 的范围，均按[大列覆盖法](10-integral.md)第 5 节进行。剔除使下列必要条件中至少一条被判假的盒
$$
       be\ge1,\qquad q^2\le1/34,\qquad q^4(1-e^2)g^2\le400e^2\eta .
$$
最后一项来自 $k\le r$ 及 $\lambda\le100k^2$。对余下的盒分别判定以下条件是否可能
$$
 \begin{aligned}
 (\mathrm a)\quad &5q^4(1-e^2)g^2\le e^2\eta ,\\
 (\mathrm b)\quad &5q^4(1-e^2)g^2\le2e^2\eta
                        \quad\text{或}\quad 88q^2\le1 .
 \end{aligned}
$$
若 $\lambda\le k^2/20$ 则必有 (a)，若 $\lambda\le k^2/10$ 或 $k\ge88$ 则必有 (b)。这些筛选只用必要性。

在 $m=0,1,2$ 三个分支上分别核验，首边标记由 $\delta$ 的区间统一包围。先证 $I(0)>0$。由两邻列系数非负，$q^2c(0)\le1$，因此 $c(0)\ge0.51$ 给
$G(n)\ge1.02-0.51^2/34>1$。若未能直接判定，限制 $c(0)\le0.51$，计算 $G(n)$ 的区间。

* 对 (a) 仍可能的盒，若所在面板满足 $t\le8$ 或 $t\ge20$，直接要求 $G(n)>1$。两端面板都含端点。
* 其余情形若 (b) 仍可能则要求 $G(n)>0$，否则要求 $G(n)>-2$。
* 对 (a) 仍可能而未得到 $G(n)>1$ 的盒，再按 (10) 要求
  $$
   G_*-\mathcal E+\frac{2b}t\cdot0.26>0,\qquad
  -G_*-\mathcal E-\frac{2b}t\cdot0.025>0 .
  $$

全部比较都用严格的区间界。未判定的盒递归二分，到深度上限仍未判定时程序失败。这给出第 1 节的全部结论。复算命令为

~~~sh
python -B -E -S -X utf8 two_structure_11_bounds.py
python -B -E -S -X utf8 two_structure_11.py 4
~~~

单独复核其中一段时，可在第二条命令后附加 `high`（行号 88 至 124）或 `low`（行号 34 至 87）。单独运行仅验证所选行号。

[有理比较记录](verification/two_structure_11_bounds.txt)与[格点记录](verification/two_structure_11.txt)给出 66 个面板，共 3,135,484 个通过的末盒。四线程试算中，行号 34 至 87 用约 51 分钟，行号 88 至 124 用约 4 分钟。较小列号的进一步逐列排除见[奇列切线比较](11-integral-low.md)。
