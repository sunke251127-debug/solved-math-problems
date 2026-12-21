# 连续短串中 $8\le t\le64$ 的斜率比较

2026-12-21 · [新失效左端的必要条件](07-structure.md) · [大权重](07-structure-pair.md) · [无界倾斜参数](07-short.md) · [较长的串](07-derivative-middle.md) · [区间核](two_structure_integral.cpp) · [复算](two_structure_integral.py) · [输出](verification/two_structure_integral.txt)

## 1　结论与分段

在连续行 $v=0$ 上，取四方向之一，写 $G=G^0$，$r=k$ 或 $k+1$，$s=k$ 或 $k+1$，$m=s+1-r\in\{0,1,2\}$。用[无界段](07-short.md)的记号
$$
\begin{gathered}
 a=\frac1{\exp t-1},\qquad \alpha=ta,\qquad \eta=\alpha(t+\alpha),\qquad
 b=t/2-1+\alpha,\qquad e=(1+4\lambda\eta)^{-1/2},\\
 f=e(1-e^2),\qquad M=1+t/2-be,\qquad V=1+e(1-\eta)+b^2f,\qquad tu=rM.
\end{gathered}                                                     \tag{1}
$$
对给定的 $u,\lambda>0$，末式唯一确定 $t>0$。固定 $\lambda$ 时 $tM_t=M-V$，所以 $M/t$ 从无穷大严格减至 0。以下 $G_t|_e$ 表示沿 (1) 保持 $e$ 不变、让 $u,\lambda$ 一同变化时对 $t$ 求导。

**定理。** 对 $k\ge124,\ 200\le\lambda\le100k^2,\ be\ge1,\ 8\le t\le64$，有
$$
      G>0.8914 \qquad\text{或}\qquad
      -0.415 < \frac{t}{2b}\,G_t\big|_e < 0 .                    \tag{2}
$$
因此 $G_u=0,\ G\le0.8914$ 时，由 $t(\log\lambda)_t|_e=2b$ 得 $-0.415<\lambda G_\lambda<0$，特别地
$$
                G-\lambda G_\lambda < 0.8914+0.415 < 1.313 .
$$
这排除了[左端检验](07-structure.md)式 (8)。检验时 $p=P$，故 $\lambda=\Lambda$。排除额外失效左端只用 (2) 的导数下界，上界给出连续行在驻点的严格下降性。本页只证明连续极限的排除式。

短串 $u\le r/2$ 等价于 $be\ge1$。在 $\lambda\ge200$ 时，由 $b=(t/2)\coth(t/2)-1$ 递增、$\eta=(t/(2\sinh(t/2)))^2$ 递减，$t\le8$ 给 $be\le b(8)/\sqrt{1+800\eta(8)}<1$。其余短串由本页、[无界段](07-short.md)及[大权重比较](07-structure-pair.md)覆盖。下文只考虑定理的范围，特别地
$$
  3<b<32,\quad e>1/32,\quad \eta<0.022,\quad
  V\ge1+0.978e+3(1-e^2)>1.97 .
$$

## 2　三行及缩放导数

引入频率 $h$，令 $q=1/\sqrt r,\ y=qh,\ z=\mathrm i y$。此处的 $z$ 只表示复变量，权重已归一为 $\lambda$。设
$$
 \begin{gathered}
 T=(1-z)^{-1},\quad E=\exp(tz),\quad C_0=1-a(E-1),\quad Q=T C_0,\quad
 D=e^2Q^2+(1-e^2)E,\\
 S_\pm=\frac{eQ\pm\sqrt D}{1+e},\qquad R_\pm=T S_\pm,\qquad
 A_\pm=S_\pm/\sqrt D,\qquad \rho=(1-e)/(1+e).
 \end{gathered}
$$
对偏移 $d=-1,0,1$，放 $n=r+d$。除去对 $d$ 呈正等比的因子，三行分别正比于下式实部在 $[0,\infty)$ 上的积分
$$
       F_d=T^m(A_+R_+^{n}-A_-R_-^{n})\exp(-rMz).                \tag{3}
$$
确实，单格 $[0,1]$ 均匀测度和质量 $\lambda$ 的双格在实参数 $t$ 的 Laplace 变换为 $U=(1-\exp(-t))/t$、$\lambda\exp(-t)$，转到 $t(1-z)$ 时分别乘上 $Q,E$。设 $\xi$ 为 $X^2-UX-\lambda\exp(-t)=0$ 的正根，则 $U/\xi=2e/(1+e)$，$\lambda\exp(-t)/\xi^2=\rho$。归一化铺砖多项式是
$$
 H_n=\sum_g\binom{n-g}{g}
        \left(\frac{2eQ}{1+e}\right)^{n-2g}(\rho E)^g,
 \qquad
 F_d=\frac2{1+e}T^{n+m}H_n\exp(-rMz).
$$
其中 $n+m=s+d+1$ 来自连续行中截断幂的 Laplace 变换。沿竖线反演即得 (3)，因 $|T|^{n+m}$ 可积，反演绝对收敛。判别式为零时以多项式式子为准。

写 $\langle F\rangle=\int_0^\infty\Re F(h)\,dh$，并用
$$
 \mathcal I=F_0,\qquad
 \mathcal C=r(F_0-(F_{-1}+F_1)/2),\qquad
 \mathcal S=\sqrt r(F_1-F_{-1})/2 .
$$
分别记其积分为 $I,C,S$。令 $c=C/I,\ l=S/I,\ \kappa=(k+1)/r$。直接展开三行比值得
$$
 G=\kappa(2c-q^2c^2+l^2),\qquad
 G_t|_e=2\kappa\big((1-q^2c)c_t+l l_t\big).                    \tag{4}
$$
当 $m=0$ 时 $\kappa=1$，当 $m=1,2$ 时 $\kappa=1+q^2$。因 $I,\langle F_{\pm1}\rangle>0$，有 $c<r$。只要 $c\ge0.45$，便有 $G\ge0.9-0.45^2/124>0.892$。

**在求导前先缩放频率。** 取
$$
 \alpha'=a(1-t-\alpha),\quad \beta=b'/b=(1/2+\alpha')/b,\quad
 d_0=1/2-\beta(1+t/2),\qquad
 \mathcal D=\partial_t\big|_e-\beta h\partial_h .
$$
即保持 $bh$ 不变对 $t$ 求导。分部积分给
$\langle\mathcal D F\rangle=\partial_t\langle F\rangle|_e+\beta\langle F\rangle$，公共项在比值中消去。因此
$$
 c_t=(\langle\mathcal D\mathcal C\rangle-c\langle\mathcal D\mathcal I\rangle)/I,\qquad
 l_t=(\langle\mathcal D\mathcal S\rangle-l\langle\mathcal D\mathcal I\rangle)/I .
$$
以下给出的衰减界也保证微分和分部积分合法。

置 $E_1=(E-1)/z,\ E_2=(E_1-t)/z$，并写
$$
 L_*=\frac{a((1+a)E_2-(1+\alpha')E_1)}{C_0}
        +\beta\left(-T+\frac{ta(1+a)E_1}{C_0}\right).
$$
计算 $\mathcal D\log(Q/\sqrt E)$ 时，$z$ 的一次项系数正是 $-b'+\beta b=0$。展开即得
$$
 \mathcal D\log(Q/\sqrt E)=z^2 L_*,\qquad
 \mathcal D\log(T\sqrt E)=d_0z-\beta Tz^2 .
$$
故 $F_d$ 中固定双格数 $g$ 的项的对数导数为
$$
 z^2\big[-n\beta T+(n-2g)L_*\big]+d d_0 z-m\beta zT .          \tag{5}
$$
这一消去避免了逐项估计中的 $r|z|$。分根时取所用根的符号，令
$\chi=\pm eQ/\sqrt D$，则
$$
 \mathcal D\log R_\pm=zU_*,\quad U_*=d_0+zP_*,\quad P_*=\chi L_*-\beta T,\qquad
 \mathcal D\log A_\pm=A_*=z^2\chi(1-\chi)L_* .                 \tag{6}
$$
这些式子由 $S_\pm/\sqrt E$ 对 $Q/\sqrt E$ 的对数导数为 $\chi$ 得到。分根只在分母非零时使用。

## 3　无穷梯形求积与截尾

六个被积函数为 $\mathcal I,\mathcal C,\mathcal S$ 及其 $\mathcal D$ 导数。本节证明对任一个 $F$，只要 $0<\Delta\le0.11/\sqrt V$ 且 $N\Delta\ge17$，就有
$$
 \left|\langle F\rangle-\Delta\left(\tfrac12\Re F(0)
             +\sum_{j=1}^N\Re F(j\Delta)\right)\right|<10^{-6}.       \tag{7}
$$

**复带上一致的可积界。** 令 $h=x+\mathrm i v,\ |v|\le1.1/\sqrt V,\ \sigma=\Re z=-qv$。则
$|\sigma|<0.071,\ t|\sigma|<4.55,\ (1-\sigma)^2<1.15$。写
$$
              p_*=1.15\cdot124,\qquad \Phi(x)=(1+x^2/p_*)^{-61}.
$$
六个函数在此带解析，且满足
$$
                         |F(h)|\le10^{16}(1+|x|)^4\Phi(x).            \tag{8}
$$
先看正实根的 $K(\sigma)=\log R_+(\sigma)$，这里括号里的自变量为 $z$，取 $K(0)=0$。直接微分或在 $t'=t(1-\sigma)$ 处用 (1) 得
$$
          K'(0)=M,\qquad K''(\sigma)=V(t',\lambda)/(1-\sigma)^2 .
$$
这次只改变反演线，$V(t',\lambda)$ 的 $\lambda$ 固定。沿 $0\le s\le1$，$\log\eta$ 的导数模不超过 1，$e$ 与 $f$ 对 $\eta$ 的对数导数模也不超过 1。$b(t(1-s\sigma))/b(t)\le1+4|\sigma|/3$，因为 $0<b'<1/2$。由 $\eta(t)<0.022$，
$$
 K''(s\sigma)\le1.5 V\exp(4.55s),\qquad
 0\le r(K(\sigma)-M\sigma)
 \le1.1^2\cdot1.5\int_0^1(1-s)\exp(4.55s)\,ds<8 .             \tag{9}
$$
在 $\sigma$ 作实倾斜后，$Q,E$ 的模不超过各自在 $\sigma$ 的值。用 $H_n$ 的正系数递推得 $|H_n(z)|\le S_+(\sigma)^n$。又
$$
 \left(\frac{|T(z)|}{T(\sigma)}\right)^{r-1}
   =\left(1+\frac{x^2}{r(1-\sigma)^2}\right)^{-(r-1)/2}\le\Phi(x).
$$
最后一步用 $r\log(1+c/r)$ 递增。因 $M\le33$，式 (9) 给出 $F_d$ 按 $g$ 逐项取模的和至多
$$
               \frac{2\exp(8+33\cdot0.071+8/124)}{(1-0.071)^2}\Phi(x)
               <10^5\Phi(x).
$$
还有 $0<\beta<1/6,\ |d_0|\le1/3$，后者用
$d_0=(-1+\alpha/2-\alpha'(1+t/2))/b$。由
$|E_i|\le t^i\exp(0.071t)/i!$（$i=1,2$）及 $|C_0|\ge1-a\exp(0.071t)>0.999$，$L_*$ 的两部分分别不超过 $0.026$ 和 $1.13/6$，故 $|L_*|<1/4$。这些常数均只须在 $t=8$ 检验，因 $a t^j\exp(0.071t)$ 在 $j=0,1,2$ 时递减。于是 (5) 的模至多 $(1+|x|)^2$。当 $r\le10^6(1+|x|)^2$，将三行估计乘以至多 $2r$ 即得 (8)。

余下 $|z|\le0.001$。取在原点等于 1 的平方根，写 $Y=Q\exp(-tz/2)$，$Z^2=1+e^2(Y^2-1)$，$B=(eY+Z)/(1+e)$。由 $|E-1|\le69|z|,\ |Q-1|\le1.1|z|$，
$$
 |Y-1|<0.035,\quad |Z-1|<0.04e^2,\quad |B-1|<0.04 e,\quad
 |R_+-1|\le80|z|.
$$
最后一式也可直接用 $|D-1|\le69|z|$，$|\sqrt D-1|\le36|z|$。有 $S_+=\exp(tz/2)B$，故
$$
                  |R_-/R_+|=\rho/|B|^2\le\exp(-e).
$$
两个 $A_\pm$ 的模均小于 2。根方程给 $|S_\pm(z)|\le S_+(\sigma)$，所以每行主根项的模仍至多 $10^5\Phi(x)$。次根项和主根项的模比为 $|R_-/R_+|^{n+1}$，乘以 $2r$ 仍小于 100，因 $e>1/32$。由 (6) 每项的 $\mathcal D$ 对数导数模小于 $2(1+|x|)^2$，且 $|U_*|<1$。对主根，$\mathcal C,\mathcal S$ 相对中心项的乘子为
$$
        -\frac{r(R_+-1)^2}{2R_+},\qquad
        \frac{\sqrt r(R_+-1)(1+1/R_+)}2 .
$$
由 $|R_+-1|\le80|z|,\ |R_+|>0.9,\ |\mathcal D\log R_+|\le|z|$，两乘子及其 $\mathcal D$ 导数的模均小于 $10^4(1+|x|)^2$。这证明了 (8)。

**从复带到求积误差。** 由于 $F(-x)=\overline{F(x)}$，可先在整条实轴求积再除以 2。将 $\Delta\sum_{j\in\mathbb Z}F(x+j\Delta)$ 作 Fourier 展开，第 $n$ 个系数为 $\int_{\mathbb R} F(x)\exp(-2\pi\mathrm i n x/\Delta)\,dx$。非零频率向使指数衰减的一侧平移 $1.1/\sqrt V$，由 (8) 可逐个平移且 Fourier 级数绝对收敛。取 $x=0$，非零频率的误差至多
$$
 \frac{4\cdot10^{16}}{\exp(20\pi)-1}\int_0^\infty(1+x)^4\Phi(x)\,dx .
$$
用 $(1+x)^4\le16(1+x^5)$，该积分至多
$16(1+p_*/120+p_*^3/(60\cdot59\cdot58))<261$。梯形和在末节点后的尾项由递减函数的积分控制，至多
$$
 10^{16}\int_{17}^\infty (1+x)^4\Phi(x)\,dx
 \le 10^{16}\left(\frac{18}{17}\right)^4\frac{p_*^3}{17\cdot2\cdot58}
               (1+17^2/p_*)^{-58} .
$$
这里用 $(1+x)^4\le(18/17)^4x^5/17$。两项之和小于 $10^{-6}$，如 (7) 所求。[有理检查](two_structure_integral.py)用 $\pi>3.14$ 及指数级数前 201 项加几何余项核对以上常数。

## 4　实频率上的整行与次根上界

这里只用 $h\ge0$。设 $w=y^2,\ Y=Q\exp(-\mathrm i t y/2)$，并取
$$
\begin{aligned}
 p_0&=\frac1{2+w}+\frac{e(1-\eta)}{2(1+w)},\\
 p_1&=p_0+\frac f{2w}(\Im Y)^2,\qquad
 E_j^\#=\exp[-p_j h^2(1-1/r_0)]\quad(j=0,1),
\end{aligned}
$$
其中 $124\le r_0\le r$，$w=0$ 用极限。只使用 $p_1$ 的下界，程序把分母 $w$ 增大为 $w+10^{-20}$，也用下式加强
$$
        |\Im Y|/y\ \ge\ [b(1-b^2w/6)-y/2]_+ .
$$
确实，$Q$ 是支撑在 $[0,t]$、均值 $1-\alpha$、方差 $1-\eta$ 的特征函数，中心化后距 1 不超过 $w/2$。由[两根角度估计](03-window-arcs.md)第 1 节取 $\kappa=1$，有
$$
 |T|\le\exp[-w/(2+w)],\quad
 |S_\pm|\le s_*=\exp\left[-\frac{e(1-\eta)w}{2(1+w)}-\frac f2(\Im Y)^2\right],
 \quad |R_\pm|^{r-1}\le E_1^\# .                               \tag{10}
$$
整行按 $g$ 各项取模可用 $|Q|^2\le(1+\eta w)/(1+w)$，从而有 $|F_d|\le2E_0^\#$。

写 $\gamma=h^2/2+y,\ D_0=|D|\le1$。由 (5)，每项的 $\mathcal D$ 对数导数模至多 $\gamma$。由 (6)，每个分根项的 $\mathcal D$ 对数导数模至多 $\gamma/D_0$。后者在 $D_0>0$ 时由 $|\chi|\le1/\sqrt{D_0}$ 及
$$
        (1+1/r)(1/6+1/4)+2/(4r)<1/2,\qquad
        |d_0|+2\beta<1
$$
得到。因此对每行和每行的导数，区间核的函数 **crude** 可取以下三组绝对上界的交，第二组只在 $D_0$ 有严格正下界时使用。

| 方法 | $\lvert F_d\rvert$ | $\lvert\mathcal D F_d\rvert$ |
|---|---:|---:|
| 按双格数取模 | $2E_0^\#$ | $2\gamma E_0^\#$ |
| 逐根取模 | $2E_1^\#/\sqrt{D_0}$ | $2\gamma E_1^\#/D_0^{3/2}$ |
| 允许重根 | $3r E_1^\#$ | $3r^2(h^2+y)E_1^\#$ |

为证第三组，写 $A=2eQ/(1+e)$。恒等式
$$
 H_n=\sum_{i=0}^n S_+^i S_-^{n-i},\qquad
 A\partial_AH_n=A\sum_{j=0}^{n-1}H_j H_{n-1-j}
$$
来自幂级数 $(1-Ax-\rho E x^2)^{-1}$。故 $|H_n|\le(n+1)s_*^n$，
$|A\partial_A H_n|\le\binom{n+2}3s_*^{n-1}$。在 (5) 中，含 $n-2g$ 的项用后一式，其余用前一式。用 $s_*\ge\exp(-1)>1/3$ 以及 $n\le r+1$ 即得表中第三组。由行界转为 $\mathcal I,\mathcal C,\mathcal S$ 界时分别乘 $1,2r,\sqrt r$，导数同理。

**对 $r$ 没有上界的整段估计。** 当 $q$ 的下端很小，或同时处理一整段频率时，六个量都可用
$$
        10^4 t^2(1+h)^4 E_0^\#                                  \tag{11}
$$
作界，$ty\le1$ 时其中 $E_0^\#$ 还能改成 $E_1^\#$。若 $ty>1$，直接用 $r<t^2h^2$ 即可。若 $ty\le1$，有 $\Re Y\ge7/8,\ |\Im Y|\le ty/2$，故 $D_0\ge1/2$。沿用第 3 节的 $Z,B$，取 $\Re Z>0$。由
$$
 \frac{2e\Re Y}{1+e}=(1-\rho/|B|^2)\Re B\le |B|-\rho/|B|
$$
得到
$$
 |S_-|\le\frac{1-e}{e(7/8)+\sqrt{1-e^2+e^2(7/8)^2}}
 \le1-e\le s_*\exp(-3e/4).
$$
最后一步用 $-\log s_*\le e(w/2+(ty)^2/8)<e/4$。因此次根各项即使乘以 $2r$，也只需使用 $r\exp(-3(r-1)/128)<64$。主根满足
$|Y-1|\le ty/2,\ |Z-1|\le2e^2|Y-1|$，从而 $|R_+-1|\le2ty$。设其中心项为 $J$，则 $|J R_+^d|\le2E_1^\#$。第 3 节末给出的两个主根乘子与 $J$ 的乘积分别至多 $4t^2h^2E_1^\#,\ 4th E_1^\#$。求导时 $J$ 的对数导数模至多 $2\gamma$。两个乘子的导数乘上 $J$，由 $|\mathcal D\log R_+|\le y$ 分别至多 $4th^2 E_1^\#,\ 2h E_1^\#$。这证明 (11)。

**给定根编号后估计另一根。** 下节把所用的第一根记为 $S_+$。若 $\rho/|S_+|$ 的上界 $s_0$ 满足 $\delta=1-s_0>0,\ r_0\delta>2$，则每行第二根项至多
$$
  B_0=\frac{\exp[-\delta(r_0-1)-h^2(1-1/r_0)/(2+w)]}{\sqrt{D_0}} .
$$
第二根组合的三个上界为 $B_0,2r_0 B_0,\sqrt{r_0}B_0$，因 $r\exp[-\delta(r-1)]$ 从 $r_0$ 起递减。导数再乘 $\gamma/D_0$。不能用这一步时可回到整行界。

## 5　节点处的除差

本节说明区间核中 **regular**、**rotated** 及 **full** 的计算。记 $R=R_+$，设
$$
 L=\frac{R-1}z,\quad P=\frac{\log R-Mz}{z^2},\quad
 J=T^m A_+\exp(-h^2P),\quad
 D_* = A_*-h^2P_*-m\beta z T .
$$
则 $\mathcal D J=JD_*$，且六项主根的被积函数依次为 $J$ 乘以
$$
\begin{gathered}
 1,\quad C_*=\tfrac12h^2 L^2/R,\quad S_*=\tfrac12\mathrm i h L(1+1/R),\\
 D_*,\qquad C_*D_*+\tfrac12h^2 L U_*(1+1/R),\qquad
 S_*D_*+\tfrac12\mathrm i h U_*(R+1/R).
\end{gathered}                                                    \tag{12}
$$
这里 $U_*,P_*,A_*$ 来自 (6)。由 (10) 还可用 $\Re P\ge p_1$。两种根编号都可用，取对数时增加 $2\pi\mathrm i$ 的整数倍也无影响，因为 $r$ 为整数。

对解析表达式 $X$，下标 $1,2$ 表示 $(X-X(0))/z,\ (X_1-X_1(0))/z$，$C_0$ 例外。使用
$$
 \mathcal L(v)=\frac{v-\log(1+v)}{v^2}
  =\frac1{2+v}-\frac{2u}{(2+v)^2}\sum_{j\ge0}\frac{u^{2j}}{2j+3},
 \qquad u=\frac{v}{2+v}.
$$
程序要求 $|u|^2<0.67$。保留 $n$ 项后，级数余项的模至多
$|u|^{2n}/((2n+3)(1-|u|^2))$。在 Horner 算法的最高次项先放入相应的对称区间即可。

**第一种根表示。** 写
$$
 W=E(1-z)^2/C_0^2,\quad Z^2=1+(1-e^2)(W-1),\quad
 B=(e+Z)/(1+e),\quad S_+=QB,\quad A_+=B/Z .
$$
用 $\Re Z>0$ 的根，有 $\chi=e/Z$。由 $W_1(0)=2b$，
$$
\begin{aligned}
 C_0^2 W_1&=E_1(1-z)^2-2+z+aE_1(1+C_0),\\
 C_0^2 W_2&=E_2-2E_1+E+a(2E_2-aE_1^2)+2baE_1(1+C_0),\\
 Z_1&=(1-e^2)W_1/(1+Z),\qquad B_1=Z_1/(1+e),\\
 B_2&=(1-e)(W_2-b Z_1)/(1+Z),\\
 L&=T^2(2-z-aE_1+C_0 B_1),\\
 P&=2\mathcal L(-z)-aE_2-a^2 E_1^2\mathcal L(C_0-1)
           +B_2-B_1^2\mathcal L(zB_1).
\end{aligned}
$$

**旋转后的根表示。** 记 $X=\exp(tz/2)$，$K=(1+a)X^{-1}-aX$，则
$$
 Y=TK,\quad Z^2=1+e^2(Y^2-1),\quad B=(eY+Z)/(1+e),\quad
 S_+=XB,\quad A_+=B/Z .
$$
此时仍取 $\Re Z>0$，有 $\chi=eY/Z$，并且
$$
\begin{aligned}
 Y_1&=T(1+K_1),\qquad Y_2=T(K_2-b),\\
 Z_1&=e^2Y_1(1+Y)/(Z+1),\qquad Z_2=e^2(2Y_2+Y_1^2+bZ_1)/(1+Z),\\
 B_j&=(eY_j+Z_j)/(1+e)\quad(j=1,2),\\
 L&=T(1+X_1+XB_1),\qquad P=\mathcal L(-z)+B_2-B_1^2\mathcal L(zB_1).
\end{aligned}
$$
$X,K,E$ 的除差由 $\operatorname{sinc}x,\ (1-\cos x)/x^2,\ (\operatorname{sinc}x-1)/x^2$ 直接计算。例如 $E_1=t\operatorname{sinc}(ty)+\mathrm i y t^2(1-\cos(ty))/(ty)^2$。$y$ 有正下界时可与直接商取交。两种根表示所用的 $D_0$ 分别等于 $|Z|^2|Q|^2$ 与 $|Z|^2$。某一表示不能验证分母、平方根支或余项时，程序尝试另一表示，仍不行就使用第 4 节的整行界。

## 6　参数覆盖和复算

初始盒取
$$
           8\le t\le64,\qquad 0\le e\le1,\qquad 0\le q\le0.09.
$$
由 $r\ge124,\ \lambda\le100k^2\le100r^2$，所需点必满足
$$
 be\ge1,\quad e^2(1+800\eta)\le1,\quad
 q^4(1-e^2)\le400e^2\eta,\quad q^2\le1/124 .                      \tag{13}
$$
只在区间算术证实四式中至少一式不成立时丢弃整盒。$q=0$ 是处理列号无上界所用的闭包端点，程序无需用它作除数。$r_0$ 取由 $q$ 上端推出的下界与 124 的较大者，再与 4096 取小。每个未丢弃的盒要么得到 (2)，要么在某一坐标中点分成相接两盒。分割顺序只影响运行时间。达到递归上限仍未判定时以失败退出。

求积初始步长 $\Delta_0=0.11/\sqrt{\sup V}$ 使用 $V$ 的区间上端。可直接以此为步长，也可取 $\Delta=\Delta_0 t_{\min}q_{\min}/(tq)$ 使每个节点的 $ty$ 固定。第二种只在乘积有正下界时使用，核实 $1\le\Delta_0/\Delta\le1.21$ 及 $N\Delta\ge17$。把整组积分同时乘 $\Delta_0/\Delta$ 不改变 (4) 的比值或导数公式，故可对节点和统一乘 $\Delta_0$，并把 (7) 的误差放大到 $2\cdot10^{-6}$。变步长只用于已经得到的六个被积函数的求积，不对节点位置再求导。

零频率单独计半权。此处
$$
       F_d(0)=1-(-\rho)^{r+d+1},\qquad \mathcal D F_d(0)=0.
$$
有 $re>13$。在 $t\le20$ 用 $e\ge1/b\ge1/(9+\alpha(8))$，在 $t\ge20$ 用
$r e\ge r/\sqrt{1+400r^2\eta(20)}$ 并取 $r=124$。又 $r<32re$，所以三个半权的次根误差都不超过 $r\exp(-2re)<10^{-8}$。程序给 $1/2,0,0$ 各加这一对称区间，导数取零。

实数区间的外扩、平方根复核和三角函数沿用[已有区间核](window_high.cpp)及[说明](03-window-arcs.md)，复数使用实虚部各自的区间。对 $\exp(-x)$ 在 $x>60$ 时允许上界 $10^{-25}$。当一整段节点可用 (11) 忽略具体相位时，仍把该段界乘节点数计入误差。所有成功的盒都对三个 $m$ 验证了 $I>0$。若 $c\ge0.45$ 已可结束，否则把待查范围限制到 $c\le0.45$。检验先用 (4) 计算 $G$ 的下界，若不能证明 $G>0.892$，就按下列两种模式检验导数。

在本目录运行

~~~sh
python -B -E -S -X utf8 two_structure_integral.py 4
python -B -E -S -X utf8 two_structure_integral.py 4 negative
~~~

[驱动](two_structure_integral.py)先以有理数检查常数，再用 [grid_checks.py](grid_checks.py) 的编译选项运行 [C++ 核](two_structure_integral.cpp)。两次检查的 32 段都恰好覆盖 $[8,64]$。

| 模式 | 所需导数判据 | 成功盒数 |
|---|---|---:|
| [左端检验](verification/two_structure_integral.txt) | $G_t\vert_e+0.83 b/t>0$ | 18,683 |
| [严格下降检验](verification/two_structure_negative.txt) | $-0.83 b/t<G_t\vert_e<0$ | 120,228 |

第二次检查单独给出完整的 (2)。为减少次根误差，第二次检查在 $ty$ 上端达到 3 后先尝试第 5 节第一种根表示。两次记录中的 **margin** 是程序所用各项充分判据的最小正余量。几种判据的归一不同，不能把这个数直接当成 $G-0.8914$ 的下界。
