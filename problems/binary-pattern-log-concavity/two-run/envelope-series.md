# 小间隙的最坏长度与整数振荡

本页接续[实长度定理](envelope-shape.md)，保持该页的记号。固定整数 $P\ge1$。一切 $O$ 界指 $M=8/\eta\to\infty$，因此存在哪个最短允许长度最终不影响本页的系数。

## 1. 结果

设
$$
 p_0=\frac{M^2}4+\frac{13M}3-\frac{67}{36}.
$$
连续最优点为 $p_c=p_0+O(M^{-1})$，任一取到 $B_P(M)$ 的整数 $p$ 满足 $|p-p_0|\le1/2+O(M^{-1})$。对权重本身，
$$
\begin{aligned}
 \log B_P(M)
 ={}&M+\log(M/8)+9-\frac{161}{3M}+\frac{13735}{18M^2}
       -\frac{6170834}{405M^3}\\
   &+\frac{1}{M^4}\left(\frac{560792471}{1620}
       +16\,\mathrm{dist}(p_0,\mathbb Z)^2\right)+O(M^{-5}). \tag{1}
\end{aligned}
$$
整数长度的影响在四阶出现。对每个 $p=p_0+\xi$，$|\xi|\le C$，将 (1) 的距离平方改成 $\xi^2$ 就给出 $l(p,M)$。该长度的触点还满足
$$
 \mu=M+\frac73+\frac{419/9+4\xi}{M}+O(M^{-2}). \tag{2}
$$
特别地，随 $m\to\infty$，整数 $m,m+1$ 的交叉发生在 $p_0=m+1/2+O(M^{-1})$。

## 2. 确定全局最小点的尺度

在实长度最小点有 $0.45<t<1,\ 0.1<v<1,\ 0<r<0.22$。因 $d=rM$ 在这个长方体上有界，$r\to0$。用[导数公式](envelope-shape.md)第 3 节，在 $r=0$ 有
$$
 d=\frac{8v}{(1+v)^2},\qquad \alpha=-2,\quad C=d,\quad
 q=0,\quad\beta=2t-2 .
$$
各式在闭盒上连续延拓。任一聚点都满足 $\mathcal T=\mathcal U=0$，前者迫使 $d_v=0$ 即 $v=1$，后者迫使 $t=1$。故 $r\sim 2/M$，$p_c\sim M^2/4$。这一步将全局最小点带入下面的局部展开。

置
$$
 w=1/M,\quad Y=4p/M^2,\quad g=2B_0/M=2w/r,\qquad
 x=1-4w(g+2w)/Y,\quad u=4vw/g .
$$
在 $(g,v,Y)$ 的 $(1,1,1)$ 邻域，$x^p=\exp(-g/w+O(1))$。它和乘上任意固定次 $w^{-1}$ 的各阶偏导都在 $w=0^+$ 消失，可用零延拓至 $w\le0$。下面以 $\flat$ 表示这类光滑平坦余项。将 $m^2=8wj$ 写成
$$
 (2+2v)^2=8(2-u)(xw+gv(1-u))+\flat.
$$
令 $A(v)=(1+v)^2/(4v)$，得
$$
 g=A(v)+w(6v-x/v)-2w^2(4v^2-x)/g+\flat. \tag{3}
$$
隐函数定理唯一解出 $g=g(v,Y,w)$。再由[权重式](envelope-shape.md) (1)，令
$$
\begin{aligned}
 \mathcal L(v,Y,w)
 &=w\big(\log z-\log(M/8)\big)\\
 &=w\log\left[\frac vg\frac{1-2vw/g}{(1-4vw/g)^2}
       \left(\frac{xY}{g+2w}\right)^2\right]
       -\frac{Y}{4w}\log x+\flat\\
 &=A+w\left(6v-1/v+2+2A^2/Y+\log v-3\log A+2\log Y\right)+O(w^2).
\end{aligned} \tag{4}
$$
$\mathcal L$ 光滑，$\mathcal L_{vv}(1,1,0)=1/2$。固定 $Y$ 在 1 附近，解 $\mathcal L_v=0$ 得光滑的 $v_*(Y,w)$，且 $v_*(Y,0)=1$。这是该长度的触点。事实上 (3) 参数化了整条局部水平曲线，故驻点满足 $H_x=0$，由[密度页](density-shape.md)第 5 节有全局唯一性。$\mathcal L_Y/w$ 也光滑，代入 $v_*$ 后在 $w=0$ 成为 $2/Y-2/Y^2$，对 $Y$ 的导数在 1 处为 2。这样又唯一解出 $Y_c(w)$。第 2 节开头的聚点论证保证它对应 $p_c$。

## 3. 展开、取整与分离

联立 $\mathcal L_v=\mathcal L_Y/w=0$ 得
$$
 v_c=1-16w+318w^2+O(w^3),\quad
 Y_c=1+\frac{52}3 w-\frac{67}9 w^2+O(w^3),\quad
 g_c=1+5w-50w^2+O(w^3).
$$
这些系数以及 (1)、(2) 的有理数计算可用[独立幂级数脚本](verify_envelope_series.py)逐项复核。具体操作如下。

1. 将 $v_c,Y_c$ 的二阶多项式代入 (3) 上方的水平等式，逐阶消去 $g$。等式右边减左边，$w^i$ 项中 $g_i$ 的系数恒为 16。
2. 用 (4) 的第二行计算至 $w^8$。在 $v$ 和 $Y$ 上分别作 $\pm w^4$ 对称扰动，半差至此阶分别为 $w^4\mathcal L_v,w^4\mathcal L_Y$。它们在次数小于 7、8 时的系数分别全为零，验证所列二阶多项式。由驻点性质，这两处 $O(w^3)$ 误差对 $\mathcal L$ 合起来只影响 $O(w^6)$。无需知道三阶驻点位置即可算出 (1) 中连续部分。
3. 在 $Y_c$ 附近，先代入 $v_*$，关于 $Y$ 的二阶导数为 $2w+O(w^2)$。改 $p$ 为 $p_0+\xi$，$Y-Y_c=4w^2\xi+O(w^3)$，故 $\log z$ 的增量为 $16w^4\xi^2+O(w^5)$。由 $\partial_Y v_*=O(w)$、$\partial_Y g(v_*,Y,w)=O(w)$ 和 $w\mu=Y(1+v)/(2(g+2w))+\flat$ 得 (2)。
4. 实长度定理只留下 $p_c$ 两侧相邻的整数。与离 $p_0$ 最近的整数比较，得 (1) 及 $|p-p_0|\le1/2+O(w)$。相邻整数等价时，两个距离的平方差为 $O(w)$，即得交叉位置。

下面三条一致估计还会用于有限长度证明。

* 在 $Y$ 的固定小邻域，
$$
 l(p,M)=M+\log(M/8)+7+2/Y+2\log Y+O(M^{-1}). \tag{5}
$$
余项关于 $w,Y$ 光滑，因此在该区域 $l_M=1+O(1/M)$（固定 $p$）。$\log B_P$ 各光滑段也满足这个界。若 $l(p,M)\le\log B_P(M)+o(1)$，则 $Y\to1$。要排除任何邻域之外的 $p$，只需在该邻域左右端用 (5)，再用全局单调性。
* $Y$ 接近 1 时 $\partial_{\log p}^2 l=2/Y+O(1/M)$，$\partial_{\log(1/M)}\partial_{\log p}l=4/Y+O(1/M)$。对所有 $p\notin\mathcal I_P(M)$ 的允许整数，有 $l(p,M)-\log B_P(M)\gg M^{-4}$。只需比较外侧最近的整数，它们离 $p_c$ 至少 1，而最近整数至多为 $1/2$。在 $p_c$ 附近的相邻两整数，差值 $l(m+1,M)-l(m,M)$ 关于 $M$ 的导数为 $-(16+o(1))/M^3$。
* 在 $v,Y$ 接近 1 的水平曲线上，
$$
 \log z-l(p,M)\gg M\,|v-v_*(Y,w)|^2 . \tag{6}
$$
这由 $\mathcal L_{vv}>1/4$ 得到。

## 4. 近最优点也不能离开此区域

考虑任何 $H=8/M$ 的点，$M\to\infty$，整数 $p\ge P$，且 $\log z\le\log B_P(M)+o(1)$。这时无须预先假设 $H_x=0$。因 $l(p,M)\le\log z$，已得 $p\sim M^2/4$。由[归一化公式](envelope-shape.md)有
$$
 M=\frac{8j}{m^2}
 \le \frac{16}{(2-y_0)^2}+\frac{4B}{2-y_0}\le\sigma+3 .
$$
第一步用 $j\le2+2B^2u$ 及 $a/(c+a)^2\le1/(4c)$，第二步用 $y_0<0.001,\ \sigma y_0<0.005$。再用同页 (2) 和 (1) 的首项，有 $\sigma-4\log\sigma\le M+O(\log M)$。所以 $\sigma\sim M,\ T\sim M/4,\ g\to1$。最后
$$
 \frac{M}{\sigma}\le \frac{4v}{(1+v)^2}+O(1/\sigma)
$$
在 $v\ge0$ 一致成立，将 $Bu=2v+y_0u$ 代入上面的 $j$ 上界即可。因左端趋于 1，得 $v\to1$。故 (3) 至 (6) 对所有这些近最优点适用。
