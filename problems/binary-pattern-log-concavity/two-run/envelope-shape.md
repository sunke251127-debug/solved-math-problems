# 哪个模式长度最早达到给定间隙？

这是[跨长度极值定理](envelope.md)的连续部分。$p$ 是额外模式长度减二。本页用实数 $p$ 做优化，只有整数 $p$ 用于计数。所有小数界均表示有理数。

## 1. 结论

取 $0<\eta\le1$，$M=8/\eta$。沿用[密度函数](density-shape.md)的 $\mu,V,H=\mu^2/V$ 及临界活动量 $Z_p(\eta)$。它是存在 $0<x<1$ 使 $H\le\eta$ 的最小权重。若集合为空，取 $+\infty$。下文为方便记
$$
 l(p,M)=\log Z_p(8/M),\qquad
 B_P(M)=\min_{p\in\mathbb Z,\ p\ge P}\exp l(p,M),\qquad P\in\mathbb Z_{\ge1}.
$$

**实长度与整数长度定理。** $l$ 在其有限区间上光滑，先严格下降再严格上升。唯一最低点 $p_c(M)$ 二阶非退化，$p_c'(M)>0$，$54<p_c(8)<56$。定义
$$
 \mathcal I_P(M)=
 \begin{cases}
 \{P\},&P>p_c(M),\\
 \{\lfloor p_c(M)\rfloor,\lceil p_c(M)\rceil\},&P\le p_c(M).
 \end{cases}
$$
只比较这个集合就能算出 $B_P(M)$ 及全部取等长度。$B_P$ 连续、严格递增、趋于无穷。$M=8$ 的唯一赢家为 $p=\max(P,55)$。此后每次恰有相邻两项打平，随即由较长的取代较短的，每个更长的整数最终都会胜出。这里指连续密度的极值，有限串的修正在[后文](envelope-finite.md)单独处理。

## 2. 将触点限制在有界区域

对实数 $p>13$，令 $U=x(1-x^p)/(1-x)$。这仍给出[密度页](density-shape.md)第 1 至 5 节的公式和结论。说明两处需要核实的地方。

* 该页的方差 $w=x/(1-x)^2-p^2 x^p/(1-x^p)^2>0$，因为对 $a=-\tfrac12\log x>0$ 有 $\sinh(pa)>p\sinh a$。因而 $m=x/(1-x)-p x^p/(1-x^p)$ 随 $x$ 递增，两端极限为 $0,(p-1)/2$，足以替代整数配对。
* 该页使用 $p\ge14$ 的指数界只要求 $2(1-2/p)\ge5/3$，这里仍成立。$\min_e\Phi_p(e)$ 由大于 1 严格下降到 0。每个有限 $p>13$ 的最小值在内部取到，局部可限制在紧区间，故连续。令 $p_-(M)>13$ 为其等于 $8/M$ 的唯一解。

于是 $l$ 有限恰在 $p>p_-(M)$。对每个这样的 $p$ 有唯一触点，满足 $H=\eta,\ H_x=0,\ H_{xx}>0,\ H_{\log z}<0$。最后一个符号由该页第 5 节的 $F_e>0$ 及 $\partial_{\log z}e=-e(1-e^2)/2$ 得到。隐函数定理给出光滑性及 $l_M>0$。当 $p\downarrow p_-(M)$，触点的 $e$ 远离 0 和 1，$x\to0$，因为未归一化的 $\mu^2-\eta V$ 在固定 $e$ 下随 $x$ 严格递增，且其在 $x=0$ 的下确界趋于 0。由权重公式得 $l\to\infty$。这些论证对 $M$ 的紧区间也适用。

本页改用如下归一化量，特别是 $\sigma$ 为密度页同名变量的 $1+x$ 倍。
$$
\begin{aligned}
 \delta&=1-x=1/T,& \sigma&=p\delta,& L&=-\log x/\delta,& S&=\sigma L,\\
 R&=1/(\exp S-1),& y_0&=\sigma R,& c&=\sigma^2R(1+R),&
 B&=B_0+y_0,\quad B_0=\sigma/2-1,\\
 u&=1-e,& f&=u(2-u)e,& m&=\mu/T=2-y_0+Bu,&
 j&=V/T^2=(2-u)x-ec+B^2 f .
\end{aligned}
$$
水平面与其上的目标函数为
$$
 F=m^2-\eta j=0,\qquad
 \ell=\log z=\log\frac{u(2-u)}{4e^2}+2\log(x/\delta)+S+2\log(1-\exp(-S)). \tag{1}
$$
在 $F\le0$ 处有 $\sigma/(1+x)>5,\ S\ge2\sigma/(1+x)>10$，故 $0<y_0<0.001,\ 0<c<0.005$。并且 $x-c>0$，这是上面的 $w>0$。由 $B^2 f\ge1.999^2/\eta-2>1.9/\eta$ 及 $B<\sigma/2$ 得
$$
 z=\frac{f}{4e^3}\frac{p^2}{\sigma^2}(1-\exp(-S))^2 x^{2-p}
 \ \ge\ \frac{p^2\exp(\sigma-2)}{\eta\sigma^4}. \tag{2}
$$
故 $p\to\infty$ 时 $l\to\infty$，而且 $B_P(M)\to\infty$。连续与整数极小点都存在，紧的 $M$ 区间只需有限个整数候选。有限的 $l$ 逐项严格增加，移到左边界时发散，故 $B_P$ 连续且严格增加。

在触点还有 $F_u<0,\ 0<u<0.28$。于是
$$
 0\ge 1.999^2-2+2B(1.999-B)u+3.72B^2 u^2,
$$
因为 $f\le2u-2.72u^2$。配方得 $B>4.7$，特别是 $\sigma>11$。设
$$
 r=1/B_0,\quad v=B_0u/2,\quad t=\delta/(2r).
$$
则 $0<r<0.22$。令
$$
 A=-F_u/(\eta B^2)=3e^2-1-(x-c)/B^2-2j/(Bm)>0 .
$$
用 $j\ge B^2f$ 得 $Bu(2-u^2)<(2-y_0)(3e^2-1)$，故 $v<1$。

**触点满足 $v>0.1$。** 暂把 $\sigma,\delta,u$ 看成独立变量。由幂级数有
$$
 \frac12\le x L'\le1,\qquad S\ge\sigma+\frac{\sigma}2|\log x|.
$$
从 $R_S=-R(1+R)$ 可得 $y_{0,\sigma}<0,\ y_{0,\delta}<0$，并且
$$
 |c_\delta|=\sigma^3R(1+R)(1+2R)L'<0.025,\qquad
 |c_\sigma|\le\sigma R(1+R)(2+S(1+2R))<0.01.
$$
第一式用 $\sigma^3\exp(-\sigma)x^{\sigma/2-1}$，第二式用 $S\ge\sigma>11$。由 $m=2+B_0u-ey_0$ 得 $F_\delta>0$ 以及 $-F_\sigma/\eta\le B f+|c_\sigma|$。固定 $p,u$ 时 $\ell_{\log\delta}=2B/x$，而 $\ell_u=2/f$。在固定 $p$ 的水平曲线取驻点，消去 $u$ 得
$$
 A=\frac{-x(\sigma F_\sigma+\delta F_\delta)}{\eta B^3 f}
 \le\frac{\sigma}{B^2}+\frac{\sigma}{B}\frac{|c_\sigma|}{B^2 f}<0.55.
$$
此处 $\sigma/B^2\le 2r+2r^2$。若 $v\le0.1$，则 $u\le0.044,\ Bu\le0.201$，利用 $j\le2+2B^2u$ 反得
$$
 A\ge3(0.956)^2-1-0.22^2-2(2\cdot0.22+2\cdot0.201)/1.999>0.8.
$$

**联合驻点满足 $t<1$。** 若 $l_p=0$，在 (1) 上 $\nabla\ell$ 是 $\nabla F$ 的负倍数，因为 $\ell_u>0,\ F_u<0$。现固定 $\sigma,u$，有 $\ell_\delta<0$，即 $(1+2R)\sigma\delta x L'<2$。所以 $\delta<4/\sigma$ 且 $t<1$。

## 3. 导数的紧区间证书

目标是每个联合驻点都向上弯曲，并控制它左右各一个整数内的混合导数。用坐标 $\rho=\log r,v,\lambda=\log t$，此处 $\rho,\lambda$ 与方向及特征根无关。设 $\pi=\log p,\ \omega=\log(1/M)$。由
$$
 x=1-2rt,\quad u=2rv,\quad \sigma=2(1+r)/r,\quad
 p=\frac{1+r}{r^2 t},\qquad d=\frac{8r j}{m^2}=rM
$$
可写出两个微分。置
$$
 a=2-\frac r{1+r},\qquad C=d-d_\rho,\qquad q=d_\lambda/r,\qquad D=C+arq,
$$
则
$$
 d\lambda=-d\pi-a\,d\rho,\qquad
 d\,d\omega=D\,d\rho-d_v\,dv+rq\,d\pi. \tag{3}
$$
左端的第一个 $d$ 在第二式中为标量。再置
$$
 \alpha=r\ell_\rho,\quad g=\ell_v,\quad \beta=\ell_\lambda,\qquad
 \mathcal T=(\alpha-ar\beta)d_v+rgD,\quad
 \mathcal U=C\beta+\alpha q .
$$
固定 $\pi,\omega$ 的切向量 $(d_v,D,-ad_v)$ 给出必要条件 $\mathcal T=0$。联合驻点还需 $\mathcal U=0$，用固定 $v,\omega$ 的切向量 $(rq,0,C)$ 即得。在 $D>0$ 时由 (3) 和 $\mathcal T=0$ 得
$$
 J=\partial_\pi l=-\mathcal U/D.
$$
这里及以下，$J$ 的 $\rho,v,\lambda$ 偏导是对右边的表达式求导。记
$$
 R_1=\mathcal T_\rho-a\mathcal T_\lambda,\qquad
 E=D\mathcal T_v+d_v R_1,\quad
 H_1=-rq\mathcal T_v+d_v\mathcal T_\lambda,\quad
 I=rq R_1+D\mathcal T_\lambda.
$$
沿触点用 (3) 和 $R_1\,d\rho+\mathcal T_v\,dv=\mathcal T_\lambda\,d\pi$，若 $E>0$ 则
$$
\begin{aligned}
 \lambda_\pi&=-1-aH_1/E,\\
 E J_\pi&=-J_\lambda E+(J_\rho-aJ_\lambda)H_1+J_v I,\\
 E J_\omega&=d\big((J_\rho-aJ_\lambda)\mathcal T_v-J_v R_1\big).
\end{aligned} \tag{4}
$$
两种不同的验证都在 $0<r\le0.22,\ 0.1\le v\le1,\ 2rv\le0.28,\ d\ge8r$ 内进行。

1. $0<t\le0.45$ 时 $\mathcal T,\mathcal U$ 不能同时为零。
2. $0.4\le t\le1.1$ 且 $\mathcal T=0$ 时有 $D,E>0,\ |\lambda_\pi|<2,\ J_\pi>0,\ J_\omega>0$。

**如何复核。** [验证程序](verify_envelope_shape.py)以 $2^{-68}$ 为单位向外舍入，每个盒子只用整数运算。以下给出消去表面奇点的细节，便于独立实现。

* 用 $L=\sum_{i\ge0}\delta^i/(i+1)$，$L'=\sum_{i\ge0}(i+1)\delta^i/(i+2)$。保留 $i<12$，余项各用 $[0,\delta^{12}/x]$。$\delta L''$ 的余项用 $[0,\delta^{12}(12/x+\delta/x^2)]$。
* $S\ge h=2/r+2+2(1+r)t$。于是 $R/r^3\le1/(r^3(\exp h-1))$。右端对 $r$ 递增，因为 $2/r-2rt>3$，对 $t$ 递减。用 $r$ 上端、$t$ 下端和指数函数的 26 阶下界包住 $R/r^3$，下界只取零。置 $b_i=R/r^i,\ Y=4(1+r)tL'$。直接求导得
$$
 (b_i)_\rho=(1+R)(2L b_{i+1}-Y b_i)-i b_i,\qquad
 (b_i)_\lambda=-(1+R)Y b_i .
$$
* 代入 $m=2+2v-2e(1+r)b_1$，
$$
 rj=r(1+e)x+4v(1-rv)e(1+2(1+r)R)^2-4e(1+r)^2 b_1(1+R)
$$
求 $d$ 及其一阶导数。算 $q$ 时直接代入 $x_\lambda/r=-2t,\ (b_1)_\lambda/r=-(1+R)Y b_2$。又有
$$
 g=\frac1{v(1-rv)e},\qquad \beta=Y(1+2R)-2/x,\qquad
 \alpha=-2L(1+2R)+r(\beta+vg).
$$
这些式子及其一阶导数只需 $b_i,\ i\le3$。程序对显式表达式作区间链式求导，在 $r=0$ 或 $t=0$ 的端面使用同一连续延拓。计算 $J_\omega$ 的符号只需 (4) 中括号的正性。
* 两块初始长方体分别以 $[0,0.45],[0.4,1.1]$ 为第三边。先排除违反必要条件的盒子，在第二块检查 (4) 的符号。凡不能判定的，沿 $4r,v,t$ 宽度最大的一维对半分，两个闭子区间共用中点。最终 3,201 个盒子中，363 个由水平条件排除，1,301 个由 $\mathcal T$ 排除，53 个由 $\mathcal U$ 排除，余下 1,484 个通过第二块的全部导数检验。

## 4. 从局部符号到全局排序

所有联合驻点都在 $0.45<t<1$，从而 $J_\pi>0$。光滑函数的每个驻点都是严格非退化极小点，而两端都发散，故恰有一个驻点，且两侧严格单调。沿该点
$$
 \frac{d\log p_c}{d\omega}=-J_\omega/J_\pi<0.
$$
由[整数临界值证书](density-onset.md)第 6 节，$M=8$ 时 $p=55$ 严格胜过 $54,56$，所以 $54<p_c(8)<56$。又有 $p_c(M)>p_-(M)\to\infty$。

固定 $M$，从 $p_c$ 向左右走至多 1，必然始终在 $0.4<t<1.1$。否则在第一次离开前，$|\Delta\log t|<2|\Delta\log p|<2/53$，与初值 $0.45<t<1$ 矛盾。途中也不可能先到达 $p_-$，因在该端 $x\to0,\ t\to(p_--2)/4>2.75$。因此 (4) 对这整段有效。

对任意整数 $m\ge55$，只有在 $m\le p_c\le m+1$ 时相邻两项才可能交叉。在这段上，
$$
 \partial_\omega(l(m+1,M)-l(m,M))
 =\int_{\log m}^{\log(m+1)} J_\omega\,d\pi>0.
$$
$M$ 增加时差值严格下降，两端由实长度的单调性知符号相反。若左端被 $M=8$ 截去，用 $55$ 严格胜过 $56$ 代替。由此每对只交叉一次，交叉点以 $m$ 为序且不重合。结合 $p\ge P$ 的约束即得第 1 节全部结论。关于交叉点的精细位置见[渐近展开](envelope-series.md)。
