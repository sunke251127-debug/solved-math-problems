# 在返回根附近确定模式、方向、列和整数长度

2026-12-20 · [主定理](03-return.md) · [模式长度的第一阶定位](03-return-count.md) · [首次失效处的鞍点修正公式](03-corner.md)

写 $j=K+\mathbf1_{2\mid K},\ m=j+1,\ L=\log(4m)$。假设 $P,K\to\infty,\ h=L+O(1)$，权重 $z=z(h)$ 由[主定理](03-return.md)给出。令 $p_*=\max(P,L^2)$。以下比较的是 $F=F_{P,K}$，即 $n-\epsilon\le4pr$ 内的下确界。在实际返回时 $V\le W$，这正是需要和参考值比较的一类中心。

**定理。** 对充分大的参数，$F$ 由有限位置达到。每个最优位置都具有以下特征。

1. 方向 I，恰为 $k=K$。模式参数 $p/p_*\to1$，长度 $n\sim 2pK/L$。
2. 若 $P>2L^2$，则 $p=P$。否则设 $p_c=p_c(z)$ 为第 2 节实密度最小值关于实模式参数的驻点，$p_c\sim L^2$。只需取 $\max(P,p_c)$ 两侧至多两个相邻整数。这里允许完整比较时只选中其中一个。
3. 对每个剩下的 $p$，只需考察一个实数长度的向上、向下取整。也可在第 3 节的凸性带内直接用原始相邻长度差确定最小值。

因此返回时的模式数与串长同时离散化后，至多保留四个位置，等价的模式拆分另计。第 1 节使用的是[第二阶定位](03-return-count.md)第 1、2 节，其证明只需第一阶的统一反演，不使用本页的结论。

## 1　真实参数上的行展开

沿用[有限密度参数](03-return-saddle.md)。本页取
$$
 y=\frac n{pk}=\frac Mt,\quad w=\frac{V}{t^2},\quad
 {\cal H}=\frac{M^2}{V}=\frac{y^2}w,\quad
 Y=(t/2-G_0+\alpha)(1-e),\quad H=t/p.
$$
取 $y=M/t$ 为中心参数，$dy/dt=-w$。与此前稍作偏置的反演点相差 $O(L/k)$，因为在有关邻域 $w\asymp1/L$，$y$ 偏差为 $O(1/k)$。由已证定位，所有可能接近 $F$ 到 $o(L^{-2})$ 的中心都有 $p/p_*\to1,\ t\sim 2L,\ Y\to2$。可在 $p$ 为 $p_*$ 的固定倍数、$|Y-2|<c_1$ 的小固定邻域展开。此时 $H=O(1/L)$，$e=1-O(1/L)$，$\log\lambda=2L+O(\log L)$。第 2 节也会使用 $P\le2L^2$ 时 $L^2/2\le p\le2L^2$ 的实延拓，满足相同估计。

**带微分的展开。** 对方向 $\delta$，有
$$
 G_\delta={\cal H}+\frac{{\cal C}_\delta}{k}
               +\frac{{\cal E}_\delta}{k^2}+O(L^C/k^3),\qquad
 {\cal C}_\delta={\cal H}-{\cal H}^2/2-({\cal D}-1){\cal D}\ell_\delta,
                                                                        \tag{1}
$$
$$
 \ell_\delta=\log A_\delta-\tfrac12\log(w/y),\qquad
 {\cal D}=-y\partial_y=(y/w)\partial_t.
$$
$A_\delta$ 为以下振幅。系数及预先指定的任意有限阶参数导数仅有 $L$ 的多项式增长，余项在同样阶数下仍有给出的界，允许 $C$ 增大。参数可用 $t,\log p,\log z$ 或 $Y,\log p,\log z$。

说明[已有的列展开第 3、4 节](03-corner.md)为何适用于此处变化的鞍点。令 $v=1/p,\ a=t+\mathrm i q,\ x_a=\exp(-av),\ L_v(a)=v/(\exp(av)-1),\ U_v=(1-\exp(-a))L_v$，取 $\xi_\pm$ 为方程 $X^2-U_vX-\lambda\exp(-a)=0$ 的两根，并置
$$
 {\cal R}=L_v\xi_+,\qquad
 A_\delta=\frac{v x_a^\epsilon}{1-x_a}L_v^{s-k}\xi_+^{r-k}
             \frac{\xi_++\epsilon v}{\xi_+-\xi_-}.
$$
用原行的 Fourier 积分，将 $n,p$ 延拓成实数，积分区间 $|q|\le\pi p$，相位因子为 $\exp(aky)$，在小弧的主根项乘 $A_\delta{\cal R}^k$，其他地方保持两根合成的多项式。这里 $k$ 固定为整数。实点 $-\partial_t\log{\cal R}=y,\ \partial_t^2\log{\cal R}=w$。

即使实数 $p$，该范围仍有
$$
 |L_v(a)/L_v(t)|^{-2}\ge1+c_2 q^2/t^2,\qquad
 |U_v(a)/U_v(t)|\le1,
$$
因为第二个模比的平方在第一个模比平方上多乘 $1+4\exp(-t)\sin^2(q/2)/(1-\exp(-t))^2\le1+\eta q^2/t^2$，$\eta\to0$。全弧用铺砖的非负系数展开，去掉实点规模后，模受 $O(1)(1+c_2q^2/t^2)^{-(k-1)/2}$ 控制。固定阶微分仅损失 $(1+|q|)^C k^C L^C$。事实上 $U_v(t),L_v(t),\xi_+(t)\asymp1/t$，$\lambda\exp(-t)=O(t^{-3})$，$v/(1-x_a)$ 可用 $v/(1-x_t)$ 控制。微分非负展开时，每次标出至多一个部件，未标出的按绝对值原样求和。几何项除差用 $|1-x_a|\ge1-x_t$，对 $\log p$ 求导只增加 $|a|/p$ 一类的因子，变端点项在 $|q|=\pi p$ 被同一高次幂吸收。故 $|q|\ge k^{-2/5}$ 的部分连同固定阶导数均比 $k$ 的任意负幂小。

在 $|a-t|\le1/10$，$\lambda\exp(-a)/U_v(a)^2=O(1/t)$。主根对数的正阶导数与归一振幅的固定阶导数至多多项式增长，次根比为 $O(1/t)$。用 $q=b/\sqrt{kw}$，对 $|b|\le\log k$ 作任意固定阶 Taylor 展开，留出足够多的额外阶，积分奇项消失。余量用多项式乘 $\exp(-b^2/3)$ 估计，$w^{-1}=O(L)$，$L=O(\log k)$。外段至 $k^{-2/5}$ 同一高斯界适用。故可按[列展开公式 (5)](03-corner.md)取三行对数差，保留到 $k^{-4}$ 及所需导数。特别地首项为 $k(\log{\cal R}+ty)$，次项为 $\log A_\delta-\frac12\log(kw)$。因 $ky=n/p$ 在三行之间不变，后者可用 $\ell_\delta$ 代替。在固定 $ky$ 下对 $k^a f(y)$ 求导即 $k^{a-1}({\cal D}+a)f$。这给 (1)，无需假定对未展开余项作差能够自动降阶。

## 2　连续密度的局部最小值

在本页区域以 $Y$ 代替 $t$。由 $e=1-Y/b,\ b=t/2-G_0+\alpha$ 和权重的显式表达，
$$
 t=\log z-2\log p+3\log t-\log Y+O(1/t).
$$
余项在以 $1/t,H,Y,\exp(-t)$ 为坐标时有常规光滑展开，指数小的项允许乘 $t$ 的固定次幂。具体地取对数前为
$$
 \frac{z}{p^2}=\frac{Y}{b}\frac{2-Y/b}{4(1-Y/b)^2}
      \frac{g^2(1-\exp(-t))^2\exp(t)}{t^2}.
$$
故 $Y$ 给出唯一局部 $t$，$t_Y=-1/Y+O(1/t),\ t_{\log p}=-2+O(1/t),\ t_{\log z}=1+O(1/t)$，后两项固定 $Y$。有
$$
 {\cal H}=\frac{(2+Y)^2}{tY}+\frac{2(2+Y)}{pY}
 +\frac{(2+Y)^2(2Y+3Y^2-2)}{t^2Y^2}+O(t^{-3}).                   \tag{2}
$$
各式来自[第二阶展开 (3)](03-return-count.md)，在 $H=O(1/t)$ 时对 $Y,\log p,\log z$ 作任意指定的固定阶导数仍成立，因上述光滑函数的泰勒展开可进一步逐项微分。$Y$ 邻域取小到首项严格凸，存在唯一实极小 $Y_0=2+O(1/t)$，记相应点为 $t_0$，实极小值为 $J(p,z)$。在该点
$$
 {\cal H}_{tt}\sim4/t_0,\qquad w\sim2/t_0 .
$$
由 (2) 取极小值后，令 $q=\log p$，得
$$
 J_q=16/t_0^2-4/p+O(t_0^{-3}),\quad
 J_{qq}=4/p+O(t_0^{-3}),\quad J_{\log z}=-8/t_0^2+O(t_0^{-3}).       \tag{3}
$$
这里 $Y_0$ 对 $q,\log z$ 的导数是 $O(1/t_0)$，由极值方程求导。若 $P\le2L^2$，在 $[L^2/2,2L^2]$ 有 $J_{qq}>0$，两端 $J_q$ 异号。由此给出唯一的 $p_c$，且 $p_c\sim L^2$。

## 3　方向与分数为何不会并列

在 $t_0$ 处，由 $\mathcal H_t=0$、$y_t=-w$ 得 $(y/w)'=1$，故 $({\cal D}-1){\cal D}$ 等于 $(y/w)^2\partial_t^2$。写
$$
 \ell_\delta=\log A_\delta+\tfrac12\log{\cal H}-\tfrac12\log y.
$$
于是
$$
 ({\cal D}-1){\cal D}\ell_\delta
 =\frac{\mathcal H}w(\log A_\delta)_{tt}
  +\frac{{\cal H}_{tt}}{2w}-\frac12 .
$$
四方向均有 $(\log A_\delta)_{tt}=O(1/t_0)$。可用 $(\log L_v)_{tt}=gG_0/t_0^2$，$(\log\xi_+)_{tt}=w-gG_0/t_0^2$，$\xi_+/(\xi_+-\xi_-)=(1+e)/2$，$e_t=be(1-e^2)/t$ 核对。更精确地
$$
 \frac{A_{\rm I}}{A_{\rm II}}=\xi_+,\qquad
 \frac{A_{\rm I}}{A_{\rm III}}=x_t(\xi_++v),\qquad
 \frac{A_{\rm I}}{A_{\rm IV}}=x_t(\xi_++v)/L_v .
$$
三个比值的对数二阶导数都为 $(2+o(1))/t_0$，因为 $v/\xi_+=O(1/t_0)$ 且 $(\log\xi_+)_t=O(1/t_0)$。所以
$$
 {\cal C}_\delta(t_0)=-1/2+o(1),\qquad
 {\cal C}_\delta(t_0)-{\cal C}_{\rm I}(t_0)
      \sim 8/t_0\quad(\delta\ne{\rm I}).                           \tag{4}
$$

对固定方向和整数列，在小邻域内由 (1) 的两阶导数界和 $\mathcal H_{YY}\asymp1/L$，实长度的局部极小唯一。极小点的 $Y$ 位移为 $O(L^C/k)$。实极小值是
$$
 J+\frac{\mathcal C_\delta(t_0)}k+\frac{E_\delta(p,z)}{k^2}
       +O(L^C/k^3),                                               \tag{5}
$$
其中 $E_\delta=\mathcal E_\delta-\mathcal C_{\delta,t}^2/(2\mathcal H_{tt})$，右边取在 $t_0$。展开在 $q,\log z$ 的一阶导数下仍适用。对 $y$ 的二阶导数在较小但固定的 $Y$ 邻域为正且 $O(L)$。这由链式法则、$|dy/dt|\asymp1/L$和 $\mathcal H_t(t_0)=0$ 得到，缩小邻域后成立，因为各归一导数有一致上界。故在整数长度中只需实最小点两侧取整，损失
$$
 O(L/(p^2 k^2))=o(k^{-2}).
$$
这些长度满足 $u<4r$ 且在正支撑内。由 (4)、(5)，对每个方向及 $p$，整数最小值从 $k$ 到 $k+1$ 的增量是 $(1/2+o(1))/k^2$，而在同一列三个其他方向比方向 I 高 $(8+o(1))/(t_0 k)$。所以恰取方向 I、第 $K$ 列。

这些局部比较可用于全局下确界。否则可取一列 $P,K$ 和在局部带外却任意逼近 $F$ 的位置，违反[第二阶定位](03-return-count.md)。在带内每个位置可依次换到同 $p$ 的最佳整数长度、方向 I 和 $K$，模式参数只剩 $p_*$ 的有限倍数范围内的整数。故 $F$ 在此达到，且带内的上述比较均严格。

## 4　模式参数的取整

若 $P>2L^2$，只需 $p/P\to1$。由 (3)、(5)，对数参数导数严格大于 $c/L^2$，相邻整数的实极小值差至少 $c'/(p L^2)$，大于 $O(L/(p^2 K^2))$ 的取整损失。此处用到 (5) 的光滑余项，因为 $p$ 可以大于 $K$ 的任何幂。故最优 $p=P$。

若 $P\le2L^2$，只需 $p\asymp L^2$。取 $q=\log p$，在含有关点的固定倍数范围内 $J_{qq}\asymp1/L^2$。对 $p_0=\max(P,p_c)$，不在 $\lfloor p_0\rfloor,\lceil p_0\rceil$ 内的允许整数，和同侧较近候选比较，$J$ 的损失至少 $c L^{-6}$。对边界 $p_0=P$ 也如此，因 $J_q(P)\ge0$。而 (5) 从 $J$ 起的全部余项为 $O(L^C/K)$，指数小于该损失。结论成立。
