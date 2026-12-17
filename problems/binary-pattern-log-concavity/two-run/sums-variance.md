# 方差在两个端点之间的严格损失

本页补充[独立和的解析估计](sums-analytic.md)，用于[固定组合](sums-fixed.md)和[任意多条第二类串](sums-even.md)。四种方向、任意固定 $p\ge1,\ 0<z\le1$ 均适用。记 $e=1$ 对应 IV，其他为 0。$d>0>f$ 是 $\lambda^2=p\lambda+z$ 的两个根。$W$、均值 $u$、方差 $v$ 的定义同[总分定理](sums.md)。

## 1. 内部的方差均值比严格小于 1

令 $x$ 为[式 (B)](sums-analytic.md)在倾斜参数 $t>0$ 下的正极点，$\lambda=-\log x$，撇号表示对 $\log t$ 求导。则
$$
0<\lambda''<\lambda'.
\tag{18}
$$
因此当 $n\to\infty$ 而 $t$ 留在正的紧区间时，$v/u$ 一致小于 1 并与 1 有固定距离。

**证明。** 在极点上，计一分和两分的块总权重之和为 1，分别记为 $1-q$ 与 $q$，
$$
1-q=t\,x^2(1-x^p)/(1-x)^2,\qquad
q=z t^2 x^{p+2}/(1-x)^2.
$$
记块分数为 $J$，块长为 $L$。取独立正整数变量 $G,G_1,G_2$，均有分布
$\Pr(G=j)=(1-x)x^{j-1}$。另取独立的 $T$ 服从 $G$ 在 $1,\ldots,p$ 上的条件分布。按长度生成函数，
$$
L\mid J=1\ \stackrel{\rm law}=G+T,\qquad
L\mid J=2\ \stackrel{\rm law}=G_1+G_2+p.
$$
令 $a=1/(1-x)$，$b=\mathbb E T$。对几何级数求导得
$$
b=a-\frac{p x^p}{1-x^p},\qquad
\operatorname{Var} T=a(a-1)-\frac{p^2x^p}{(1-x^p)^2}\le ab.
$$
这里 $p/(1-x^p)\ge a$。又因截断后的概率非增，$1\le b\le(p+1)/2$。

写 $r=((1-q)b+qp)/(1+q)>0$。由 $\alpha=\lambda'=\mathbb E J/\mathbb E L=1/(a+r)$ 及条件方差分解，
$$
\frac{\mathbb E(J-\alpha L)^2}{\alpha^2}
=(1+q)a(a-1)+(1-q)\operatorname{Var} T+
    \frac{q(1-q)}{(1+q)^2}(p-2b)^2 .
$$
最后一项至多为 1。$p=1$ 时 $b=1$。若 $p\ge2$，则 $|p-2b|\le p-1$，而
$$
\frac{q}{(1-q)^2}
=\frac{z x^{p-2}}{(1+x+\cdots+x^{p-1})^2}
\le \frac1{(p-1)^2},
$$
其中对前 $p-1$ 项用算术几何平均不等式。由 $(1-q)b\le(1+q)r$ 和 $(1+q)a>1$，上面的条件方差之和严格小于 $(1+q)(a+r)^2$。这给出 $\mathbb E(J-\alpha L)^2<\mathbb E J$。用 $\lambda''=\mathbb E(J-\alpha L)^2/\mathbb E L$ 即得 (18)。

## 2. 低分端的首个损失项

取 $t\to0,\ y=nt\to\infty$。定义
$$
c=\frac{d^3+p^2 d^2/2+zpd}{2d-p}>0,\qquad E=nt^2.
$$
有一个与 $n,t$ 无关的小复圆盘 $|\xi|\le\epsilon$，使得
$$
\log\frac{R_n(te^\xi)}{n^e W(ye^\xi)}
=-c E e^{2\xi}+o(E)
\tag{19}
$$
一致成立，对数在实轴上取实值。任意固定阶导数在更小圆盘上也有相同的误差阶。

**证明。** 记[低端两极点展开 (C)](sums-analytic.md)的主支为 $g_d$。把 $x=\exp(-g_d)$ 代入分母得
$$
(e^{g_d}-1)^2=t(1-e^{-p g_d})+zt^2 e^{-p g_d}.
$$
比较到三次项，即 $g_d(t)=dt-ct^2+O(t^3)$。副支为 $g_f(t)=ft+O(t^2)$。记 $w=te^\xi$。从 $R_n(w)$ 提出 $w^{-e}A_d(w)e^{ng_d(w)}$，从 $n^e W(nw)$ 提出 $w^{-e}A_d(0)e^{ndw}$。两项的对数差为 $-cE e^{2\xi}+O(Et+t)$，其中 $t=o(E)$。

两个剩余括号均为 $1+O(e^{-\delta y})$，但还需估计它们的**差**。副支相对振幅 $A_f(w)/A_d(w)$ 与在零点的值之差为 $O(t)$。两个相对指数 $n(g_f-g_d)(w)$ 和 $(f-d)nw$ 相差 $O(E)$，实部均小于 $-\delta y$，其连线也满足同一上界。沿线段对指数函数积分，括号之差为
$O((t+E)e^{-\delta y}+q_0^n)$，其中 $0<q_0<1$ 来自 (C)。因为 $E=y^2/n\ge1/n$，这也是 $o(E)$。对两个括号分别取零附近的对数展开，再用 Cauchy 估计即得结论。

## 3. 同均值替换的定量代价

这一段也允许一个**固定**的混合组合。第 $i$ 项长度为 $s_i n$，$s_i$ 为固定正整数，另乘固定正倾斜 $a_i$。记
$$
P_n(t)=\prod_i R^{(i)}_{s_i n}(a_i t),\qquad
W_*(y)=\prod_i W_i(s_i a_i y),\qquad
D=\sum_i s_i a_i d_i,\quad C=\sum_i s_i a_i^2 c_i,\quad b=\sum_i e_i.
$$
单串是 $s_1=a_1=1$ 的情形。置 $y=nt$。设 $P_n(t x)/P_n(t)$ 的均值、方差为 $u,v$。用唯一的 $y'>0$ 使 $W_*(y'x)/W_*(y')$ 的均值也为 $u$，方差记 $v_0$。仍假设 $t\to0,\ y\to\infty$。则
$$
u\sim v\sim v_0\sim D y,\qquad
y-y'\sim 2 C E/D,\qquad v_0-v\sim 2 C E. \tag{20}
$$
任意固定正阶的两组累积量均渐近等于 $D y$。

事实上，记 $\mu(y),V(y)$ 为 $W_*$ 在 $y$ 处的均值和方差。因为 $W_i$ 都是两个指数函数的线性组合乘 $y^{-e_i}$，
$$
\mu(y)=D y-b+O(e^{-\delta y}),\quad V(y)=D y+O(e^{-\delta y}).
$$
对任意固定阶导数也成立，必要时减小 $\delta>0$。求导时 $\mu'(y),V'(y)$ 表示对 $y$ 的普通导数，两者均趋于 $D$。对各项使用 (19) 并相加，得到 $\mu(y)-u\sim2 C E,\ V(y)-v\sim4 C E$。因 $E=o(y)$，有 $y'\sim y$。再对 $\mu,V$ 用中值定理即可。相消前一直保留 $W_*$ 的完整值，故 $E$ 远小于 $e^{-\delta y}$ 时结论仍然成立。

写 $\Phi,\Phi_0$ 为这两个分布的中心化矩母函数，当 $E\le1$ 时还有
$$
\begin{aligned}
\sup_{|\xi|\le\epsilon}|\log\Phi(\xi)-\log\Phi_0(\xi)|&=O(E),\\
\sup_{\epsilon'\le|\theta|\le\pi}|\Phi(i\theta)-\Phi_0(i\theta)|
  &=O(E e^{-\delta' u}).
\end{aligned}\tag{21}
$$
第一式用 (19) 和 $y-y'=O(E)$，在小圆盘上 $\log W_*(y e^\xi)$ 对 $y$ 的普通导数有界。第二式取任意固定小 $\epsilon'>0$。先在 $y$ 比较。对 (C) 中的两支分别使用
$$
g_j(te^{i\theta})=jte^{i\theta}+O(t^2),\qquad
A_j(te^{i\theta})=A_j(0)+O(t).
$$
在远弧上 $\max(d\cos\theta,f\cos\theta)\le d-\eta$，某个 $\eta>0$ 可统一选择。两支与各自极限项的误差在除以实轴主项后为 $O((t+E)e^{-\eta y})$，因为指数的误差为 $O(E)$ 且有界。余项 $O(q_0^n)$ 可吸收，分母的相对误差为 $O(E)$。对有限多个因子用乘积差公式，所有正的长度比例和倾斜固定。再把 $y$ 换成 $y'$，归一化远弧函数对 $y$ 的导数也是指数小。两边最后乘同一个模为 1 的中心化因子。这证明 (21)。若 $E$ 改为有固定上界，证明原样成立，隐常数可依赖该界。

$W_*$ 在 $y'\to\infty$ 时也满足[式 (A)](sums-analytic.md)中的对数和实角估计。在小圆盘上对数母函数由 $D y'(e^\xi-1)-b\xi$ 加指数小的误差给出，在远弧用上面相同的指数界。因而可对同均值的两组分布应用[局部展开和差值估计](sums-rounding.md)。
