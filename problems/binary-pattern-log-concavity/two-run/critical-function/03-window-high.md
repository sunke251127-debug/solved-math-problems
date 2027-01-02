# 中小参数的高列证明

[四方向记号](01-zeta2.md) · [短串边缘](03-window-short.md) · [反演的格距](03-discrete-high.md) · [节点计算](03-window-arcs.md) · [有理数界](window_bounds.py)

本页给出高列比较的解析部分，并说明如何用有限个区间覆盖无穷多列。具体取值见[主程序](window_high.cpp)、[小弧级数](window_series.hpp)、[参数分组](check_window_high.py)和[过渡分组](check_window_bridge.py)。所有证明在原始**有限整数格**上进行。

## 1　覆盖的参数

记 $v=1/p,\ \lambda=z/p^2,\ N=n-\epsilon,\ u=N/p,\ m=s+1-r$。本页都要求 $u\le3r+4$，使用[有限表权重上限](03-log-grid.md) $C(p)$ 及 $0\le z\le C(p)$。记 $L(p)$、$J(p)$ 为 [limit](check_window_wide.py)、[limit_peak](check_window_peak.py) 的整数。约定 $w=N/(pr)$，$I=[0.16,0.27]$。下面各段只需在**下列短串之外**证明。

- $8\le p<30,\ 161\le k<800$ 先排除 $n/k\le2.6$。当 $k\ge800$ 时，$8\le p\le16$ 先排除 $n/k\le2.04$，$17\le p<30$ 先排除 $n/k\le2.26$。
- $p\ge30$ 先排除 $n/k\le2.6$。过渡段另排除 $n/k\le p/17$，见[中间列第 1 节](03-window-grid.md)。

**结论。** 在以下范围，$R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2<Q_k=(k+1)/(k+2)$。表中各行取并集，有限直接比较仍覆盖其中一些边界。

| 实际 $p$ | 列 | 附加范围 |
|---|---:|---|
| $15\ldots83$ | $k\ge161$ | $\lambda\le165$ |
| $8\ldots46$ | $k>L(p)$ | 全部 |
| $47\ldots250$ | $k>L(p)$ | $z\le0.94 C(p)$ 或 $w\notin I$ 或 $k>J(p)$ |
| $251\ldots2624$ | $k\ge240$ | 全部 |
| $251\ldots2622$，过渡段 | $96\le k<240$ | $z\le0.90 C(p)$ 或 $w\notin I$ |

前三段和第四段共用主程序。最后一段由[同一源码的过渡配置](window_bridge.cpp)检验。其余有限位置见[直接比较](03-log-grid.md)和[中间列](03-window-grid.md)。

## 2　选取积分半径

使用[格距反演](03-discrete-high.md)的记号，将 $G_0,g_0$ 简写为 $G,g$，它们都不表示统计量 $G_{n,k}$。在 $t>0,\ H=t/p,\ x=\exp(-H)$ 下，
$$
\begin{aligned}
 G&=H/(1-x),&g&=G-H,&\omega&=Gg,\\
 \alpha&=t/(\exp(t)-1),& \eta&=\alpha(t+\alpha),&e&=(1+4\lambda\eta/g^2)^{-1/2},\\
 a&=G-\alpha,&b&=t/2-a,&W&=\omega-\eta,\qquad f=e(1-e^2),\\
 M&=G+t/2-be,& V&=\omega+eW+b^2 f .
\end{aligned}
$$
令 $c=7/4+\min(5/4,3H)$。取 $t\ge0.35$ 使
$$
 t(N+1)/p=rM+m-c.                                             \tag{1}
$$
在左端 $M\ge1+\min(t/2,1-\alpha)>1.16$，而 $(N+1)/p\le3r+5$，所以右边较大。给出右端时用
$$
 M/H\le 2/(1-\exp(-H))+\lambda\,t\eta/(H g^2).
$$
这是因为 $a$ 为 $U=x+\cdots+x^p$ 下 $H$ 乘指数下标的均值，$0\le a\le G$，$1-e\le2\lambda\eta/g^2$。同时 $W$ 是该量的方差。用 $r/k\le1+1/k$，在 $H\ge2$ 时 $m-c<0$，得到下表。过渡段用 $m-c\le1/4$，直接比较 $M/t$。左边至少 $tn/p$，由连续性可选到满足 (1) 的参数。

| 范围 | 右端取值 | $(rM+m-c)/(kH)$ 的严格上界 |
|---|---:|---:|
| 普通段，已排除 $n/k\le2.6$ | $H=2$ | $2.6$ |
| $k\ge800,\ p=8,\ldots,16$ | $H=4$ | $2.04$ |
| $k\ge800,\ p=17,\ldots,29$ | $t=64$ | $2.26$ |
| 过渡段 | $t=64$ | $p/17$ |

前两行按 $p=8,9,\ge10$ 或 $p\ge8$ 放大，用 $\lambda\le68,101,1006$ 或 $\lambda\le1006$，固定 $H$ 后 $t\eta$ 在 $t\ge16$ 递减。第三行用 $64/29\le H\le4$，最后一行 $H<0.26,\lambda<97$。相关严格数值由[有理数程序](window_bounds.py)检验。

还有 $\eta/g^2\le1.06$。对 $t\le3$ 用 $\eta\le(1+t^2/24)^{-2},\ g\ge1-t/16$，按 $1/100$ 分格，前者取左端，后者取右端。对 $t\ge3$ 比值的对数导数小于 $-1+2/8+2/t<0$。故主程序的实际参数都有 $e>0.015,\ re>5$，过渡段有 $e>0.048,\ re>4.7$，由 $C(p)/p^2$、表列下标或 $\lambda\le165$ 逐项验得。

## 3　整行和两根

取复变量 $s_*= \mathrm i h/\sqrt r=\mathrm i y$，用撇号表示 $t'=t(1-s_*)$ 处的值。记 $L=x/(1-x)$，$\xi_\pm$ 为 $X^2-U X-zx^p=0$ 的两根，
$$
 T=L'/L,\quad Q=U'/U,\quad
 D=e^2 Q^2+(1-e^2)\exp(ts_*),\quad
 S_\pm=\frac{eQ\pm\sqrt D}{1+e},\qquad
 \delta=\epsilon/(\xi_++\epsilon).
$$
定义 $\mathcal A_\pm=((1-\delta)S_\pm+\delta)/\sqrt D,\ \mathcal R_\pm=T S_\pm$。去掉关于 $j$ 成正等比的归一因子后，三行 $j=-1,0,1$ 是
$$
 F_j=T^m(\mathcal A_+\mathcal R_+^{r+j}
            -\mathcal A_-\mathcal R_-^{r+j})\exp[-s_*(rM+m-c)]       \tag{2}
$$
的实部在 $0\le h\le\pi\sqrt r/H$ 的积分 $I_j$。此式在判别式为零处按整行延拓。由根公式或取原始行多项式可知 (2) 与根的编号无关。

令 $q=1/r,\ d=0.119$（$m=0$）或 $0.609$（$m=1,2$），$B=1+q(1/2-qd)$。因 $k=r-1$ 或 $k=r$，展开即得 $B^2\ge1+1/(k+1)$。算术几何平均表明，只需证明
$$
 r[I_0-B(I_{-1}+I_1)/2]>0.                                    \tag{3}
$$
写 $\mathcal F=r(F_0-B(F_{-1}+F_1)/2)$，扣除 $P(h)=\exp(-Vh^2/2)(M^2h^2-1)/2$。$P$ 在整个正半轴上的积分是
$$
 A_*=\sqrt{\pi/2}\,(M^2-V)/(2V\sqrt V).
$$
程序把 $\int_0^A(\Re\mathcal F-P)$ 的下界加回 $A_*$，再减去第 5 节所列余量。[节点计算](03-window-arcs.md)说明每个节点下界的获得方式。

## 4　积分尾部

在 $y$ 实且 $|Hy|\le\pi$ 时有
$$
 |T|^{-2}=1+\omega y^2\operatorname{sinc}^2(Hy/2),\qquad
 |Q|\le1,\quad |Q|^2\le(1+\eta y^2)|T|^2.
$$
记 $\phi(d)=(ed+\sqrt{1-e^2+e^2 d^2})/(1+e)$。用三角不等式在根方程中比较，$|S_\pm|\le\phi(|Q|)$。递推的整行在取绝对值后也可把单格质量改为 $U|Q|$、双格质量不变，因而在 $0\le h\le A$ 有
$$
 |\mathcal F|\le4.1r\{ |T|\phi(|Q|)\}^{r-1}.                  \tag{4}
$$
事实上新单格质量下第 $i$ 行的模至多 $(\phi\xi_+)^i$，含附加前缀时再加 $\epsilon(\phi\xi_+)^{i-1}$。原归一因子中 $(\xi_++\epsilon)/(\xi_+-\xi_-)$ 使上界至多多出 2。这里前缀可能让 $\phi$ 的指数再少 1。更精确地，用 $H_i'=U'H_{i-1}'+z(x')^p H_{i-2}'$ 或前缀分拆可得
$$
 \left|\frac{H_i'+\epsilon H_{i-1}'}{\xi_+^i(\xi_++\epsilon)/(\xi_+-\xi_-)}\right|
 \le(1+\rho)\phi^{i-1}((1-\delta)\phi+\delta),\quad
 \rho=(1-e)/(1+e).
$$
对 $h\le A$ 有 $y^2\le1.5,\ |Q|\ge |T|\ge(1+y^2)^{-1/2}$，第一个模比较来自 $|1-\exp(-t+\mathrm ity)|\ge1-\exp(-t)$。又 $d(\log\phi)/d(\log d)\le e$ 在 $0<d\le1$ 成立，所以 $1/\phi\le |Q|^{-e}\le(1+y^2)^{e/2}\le1+e$。因此即使 $i=r-1$，系数也至多 $(1+\rho)(1+e)=2$，得到 (4)。对**整个**积分区间只用 $|\mathcal F|\le4.1r|T|^{r-1}$，将上式中的 $\phi$ 全换成 1 即得。

为了使 (4) 在 $r$ 无上界时也有用，将 $4.1r$ 换成 $250000(1+h^2)$，也可令 $\phi=1$ 用于全弧。若 $|y|\ge0.005$，这是因为 $r\le40000h^2$。若 $|y|\le0.005$，用下节的两根消去估计 (6)。

按下表取 $|T|^{-2}\ge1+C y^2$（$y\le1$）和 $|T|^{-2}\ge1+C' y^2$（全弧）。这是 $\omega$ 的单调性、$\sin u/u\ge1-u^2/6$ 和 $\sin u/u\ge2/\pi$（$0\le u\le\pi/2$）的直接结果。右端 $\pi\sqrt r/H>A$。对第一段自 $h=A$ 开始，用
$$
 250000(1+h^2)(1+C h^2/r)^{-(r-1)/2}.
$$
此界随 $r$ 递减，因为 $r\log(1+b/r)$ 递增而 $\log(1+b/r)$ 递减。用 $r_0$ 代 $r$ 并放大到 $[A,\infty)$。由 $1+h^2\le(1+A^{-2})h^3/A$，置 $\mu=\lfloor(r_0-1)/2\rfloor,\ z_0=1+C A^2/r_0$，该段积分至多
$$
 \frac{250000(1+A^{-2})}A\frac{r_0^2 z_0^{1-\mu}}{2C^2(\mu-2)}
 \left(z_0-1+\frac1{\mu-1}\right).
$$
在 $y\ge1$ 上用 $4.1r|T|^{r-1}$，改回 $y$，乘 $y$ 再积分，得到
$$
 \frac{4.1r^{3/2}}{(r-3)C'}(1+C')^{-(r-3)/2}.
$$
它从 $r_0$ 起递减。两段放大后允许重叠。高斯余尾用 $V>0.30,\ M<16$ 及 $129h^2 e^{-0.15h^2}$，自 $A$ 起乘 $h/A$ 后积分。

| 配置 | $r_0$ | $H$ 上界 | $A$ | $C$ | $C'$ | 求积阶数 $n_0$ | 椭圆参数 $\mathfrak r$ | 含求积的总预算 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 普通段 | 160 | 2 | 12 | 0.50 | 0.29 | 512 | 1.085 | 0.000008 |
| 扩大的 $H$ 段 | 800 | 4 | 20 | 0.12 | 0.12 | 848 | 1.05 | 0.10 |
| 过渡段 | 96 | 0.26 | 12 | 0.90 | 0.39 | 512 | 1.085 | 0.00004 |

## 5　复域和 Gauss–Legendre 误差

对 $[-A,A]$ 上偶解析函数
$$
 (\mathcal F(h)+\mathcal F(-h))/2-P(h)
$$
使用 $n_0$ 点 Gauss–Legendre 公式，然后取一半。这是 $\Re\mathcal F-P$ 的实积分。考虑 $h=A(w+w^{-1})/2,\ |w|=\mathfrak r$ 的椭圆及内部。其上 $|\Im h|\le1,\ |h|<21$，所以 $u_*=\Re s_*$ 满足 $|u_*|<0.103$，整行的生成函数仍在收敛圆内。下面证明模小于 $10^{25}$，常数给出较大余地。

在实参数 $t'=t(1-u_*), H'=H(1-u_*)$ 处，$H'\le4.5,\ G<4.57,\ g>0.05,\ M<16,\ V<49$。若 $t'\le22$ 用 $M\le G+\max(G,t'/2),\ |b|\le t'/2,\ f<0.385$。若 $t'\ge22$ 用
$$
 2(1-e),\, f\ \le\ 4\cdot1006\,\eta(t')/0.05^2
$$
及 $t'^2\eta(t')$ 递减。这里 $\lambda$ 不变，$V>0.30$ 只在原参数 $H\le4$ 使用。对数 $\log\mathcal R_+(u_*)$ 在零点导数为 $M$，二阶导数 $V(t')/(1-u_*)^2<61$，所以
$$
 r\big(\log\mathcal R_+(u_*)-M u_*\big)\le30.5,\quad
 |\log\mathcal R_+(u_*)|<1.85,\quad |m\log T(u_*)|<1.05 .        \tag{5}
$$
由整行的正系数和实轴递推，模至多由 $u_*$ 处各行控制。前缀因子及归一化额外至多 $2\exp(1.85)$，因 $\log(\xi_+'/\xi_+)$ 的实轴导数介于 0 与 $\log\mathcal R_+$ 的实轴导数之间。合入 $|m-c||u_*|\le3\cdot0.103$，得到 $|\mathcal F|\le 4.1r\exp(35.6)$。当 $|s_*|\ge0.005$ 时 $r\le40000|h|^2$ 已足够。高斯项至多 $(128\cdot21^2+1)\exp(24.5)$。

**小复参数的消去。** 当 $|s_*|\le0.005$，取靠近 1 的平方根。由非负系数和 (5) 中同样的导数界，$|T-1|,\ |Q-1|\le0.024$，两式都可再乘 $|s_*|/0.005$。若 $t\le32$ 用 $|\exp(ts_*)-1|\le0.174 |s_*|/0.005$。若 $t>32$，用
$$
 (1-e^2)t\exp(0.005t)
 \le 4\cdot1006\cdot32\eta(32)\exp(0.16)/0.07^2 < 32\cdot0.000014.
$$
所以 $|D-1|\le0.175 |s_*|/0.005$，$|\sqrt D-1|\le0.092 |s_*|/0.005$。由此
$$
 |\mathcal R_+-1|\le24|s_*|,\quad
 |\mathcal A_\pm|\le1.25,\qquad
 \left|\frac{S_-}{S_+}\right|\le0.995 .
$$
最后一式把模比平方从 1 中减去，用分子 $4e\Re(\sqrt D\overline Q)$、分母 $|\sqrt D+eQ|^2$ 及 $e\ge0.015$。主根组合满足
$$
 r\left|1-\tfrac B2(\mathcal R_++\mathcal R_+^{-1})\right|
 \le\tfrac12+\frac{rB|\mathcal R_+-1|^2}{2|\mathcal R_+|}\le\tfrac12+340|h|^2 .
$$
另一根只用 $r(0.995)^{r-1}\le200$，三项各与相同幂次的主根模比较，两个偏移幂的额外因子不超过 $1/0.88$。根方程给 $|\mathcal R_+(s_*)|\le\mathcal R_+(u_*)$。故椭圆上可取 $10000(1+|h|^2)\exp(35.6)$。在实 $h$ 时，主根模还可用 $|T|\phi(|Q|)$，得
$$
 |\mathcal F|\le 2000(1+h^2)(|T|\phi(|Q|))^{r-1}
 \qquad (|y|\le0.005).                                       \tag{6}
$$

**求积。** 对上述椭圆将函数拉回 $w$ 的 Laurent 级数。用 Cauchy 系数界并合并 $w^j,w^{-j}$，到次数 $2n_0-1$ 的 Chebyshev 多项式一致误差至多 $2\cdot10^{25}\mathfrak r^{1-2n_0}/(\mathfrak r-1)$。由求积权重为正、权重和及多项式精确性，取半积分后的误差至多
$$
 4A\cdot10^{25}\mathfrak r^{1-2n_0}/(\mathfrak r-1).
$$
[有理数程序](window_bounds.py)将它与第 4 节三项相加，严格小于表内总预算。[记录](verification/window_bounds.txt)各项以 $10^{-10}$ 为单位向上取整。程序只在预算扣除后仍严格为正时放行。

[节点生成与检验](window_gauss.py)用有理数区间递推 Legendre 多项式。每个正根两端严格异号，区间互不相交，数目恰足。以 $t_i$ 表示根，权重 $2(1-t_i^2)/(n_0 P_{n_0-1}(t_i))^2$，$P_j$ 此处指 $P_j(1)=1$ 的 Legendre 多项式。在根区间上以 $|P_j'|\le j^2$ 放大端点误差，然后逐项检查生成的十六进制双精度端点。该导数界可由 $P'_{j+1}-P'_{j-1}=(2j+1)P_j$、$|P_j|\le1$ 得出，后者由 $((1-x^2)(P'_j)^2+j(j+1)P_j^2)'=2x(P'_j)^2$ 得出。求积精确性也可由多项式除以 $P_{n_0}$ 后的正交性及插值直接得到。具体权重由 Christoffel–Darboux 核在 $t_i$ 的对角值取倒数，再用 $(1-t_i^2)P'_{n_0}(t_i)=n_0P_{n_0-1}(t_i)$ 得到。三项递推乘积相减并望远镜求和即为该核公式。余弦和 Newton 迭代仅用来找种子。
