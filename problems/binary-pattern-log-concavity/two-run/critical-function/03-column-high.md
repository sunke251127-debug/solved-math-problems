# 从第 48 列起的逐列严格比较

[端点](03-column.md) · [质量与长串](03-column-grid.md) · [积分程序](column_high.cpp) · [有理数估计](column_bounds.py) · [尾界](column_tails.py)

设 $p\ge24,\ \lambda=z/p^2\le1.57,\ \lambda\ge0,\ k\ge48,\ u=(n-\epsilon)/p\le5r/2+4$。本页证明 $G>g_k$。[质量界](03-column-grid.md)给出
$$
 \frac{A_{r-1}A_{r+1}}{A_r^2}\ge1-\frac1{1000r}.
$$
对任意 $j\ge48$ 有 $(1+0.52/j)^2(1-1/(1000j))>j/(j-1)$。因此下文若去掉等比因子后有三个正实量 $I_{-1},I_0,I_1$，并且
$$
 I_0>(1+0.52/r)(I_{-1}+I_1)/2,                              \tag{1}
$$
则由 $s\ge r-1$ 和算术几何平均得到所需严格比较。将 (1) 右侧的 $r$ 换成 $k$ 得到更强条件。

## 1　$n/k\le2.6$ 的支撑边缘

以下用[短串证明](03-discrete-short.md)的 $\mathcal R=L\xi,\mathcal A,\nu,\beta_j$ 及 $L=x/(1-x),\ U=L(1-x^p)$，此处 $x$ 为提取系数的圆半径。右邻列为零时无需计算。否则 $n\ge r+s+2\ge2k+2$。在 $0<x\le0.24,\ y=1-x,\ w=x\exp(\mathrm i y\tau),\ |\tau|\le0.2$ 上有
$$
 |w^p|<3\cdot10^{-12} x^2,\qquad
 |z w^p/U(w)^2|<6\cdot10^{-8}x^2 .
$$
确实 $|w|\le x\exp(0.2)$，提掉 $x^2$ 后最大值都可在 $p=24,\ x=0.24$ 放大。取正根延拓，$D=\xi/L$，则 $|D-1|<2\cdot10^{-7}x^2,\ |\nu/\xi|<2\cdot10^{-7}x^2$，从而 $|\log D(w)-\log D(x)|<10^{-6}x^2$。

记 $\mathscr L=\log(\mathcal R(w)/\mathcal R(x))$，$M=yx(\log\mathcal R)'(x)$。二项式基本项的对数展开是
$$
 2\mathrm i y\tau+2\sum_{a\ge1}x^a(\exp(\mathrm i a y\tau)-1)/a .
$$
实轴上三阶余量的模不超过 $x(1+x)|\tau|^3/3$。由上面的 $\log D$ 界和 Cauchy 估计，$|\tau|\le0.16$ 的实轴上
$$
 \begin{aligned}
 &\mathscr L=\mathrm i M\tau-V\tau^2/2+E,\quad
 |M-2|\le5\cdot10^{-6}x^2,\quad |V-2x|\le5\cdot10^{-5}x^2,\\
 &|E|\le0.42x|\tau|^3.
 \end{aligned}
$$
在 $x=0.24$，$M/y>2.6$，在 $x\downarrow0$ 时趋向 2。选 $M/y=n/k$，记 $B=kx$。

**$B\le5000$。** 对 $j=-1,0,1$ 令 $i=r+j,\ m=r+s+2j,\ X=1-m/n$。则 $X<1/4,\ kX<5010$。与[基准行](03-discrete-short.md) $\binom n m$ 比较时可以直接用
$$
 \frac{\binom{n-pg}{m-2g}}{\binom n m}\le X^{(p-2)g} .
$$
左边是均匀选出 $m$ 个位置时，指定的 $2g$ 个位置全入选、另有指定的 $(p-2)g$ 个全落选的概率。只保留后者并逐个不放回地揭示，落选条件概率不超过 $X$。因此令 $\eta=zX^{p-2}$，有 $k^2\eta<0.022$。三行的相对值均在
$$
 [1-i X^p,\exp(i\eta)]\subseteq[1-0.001/k,1+0.025/k].
$$
基准行比小于 $1-1.85/k$，带误差后仍小于 $(1-1.001/k)\le k(1-1/(1000r))/(k+1)$。由 $s\ge k$ 即得结论。

**$B\ge5000$。** 令 $\omega=\sqrt B\,\tau$。沿用短串证明的傅里叶反演，用 $C=1+0.52/k$，考察 $B[I_0-C(I_{-1}+I_1)/2]$。在 $0\le\omega\le0.16\sqrt B$ 先省略第二根，则积分核为
$$
 \Re\left(\exp(k(\mathscr L-\mathrm i M\tau))
 \frac{\mathcal A(w)}{\mathcal A(x)} B(1-C\cosh\mathscr L)\right).
$$
由上面的局部展开，指数与 $-\omega^2$ 之差至多 $0.00001\omega^2+0.0061\omega^3$，也至多 $0.07\omega^2$。沿两个复数间的直线积分即得指数函数的差界。把 $\mathcal A(w)$ 除以 $L(w)^{d+\rho}/(1-w)$，余下的因子为
$$
 D(w)^\rho\{1+\epsilon(1-w)(D(w)^{-1}-1)\}/(1-\nu(w)/\xi(w)),
$$
距 1 小于 $10^{-6}$。纯基本因子的比值为特征函数，距 1 至多 $(1+x)|\tau|$，由直接微分或其均值得到。因此幅度比模至多 $1.00001$，距 1 至多 $0.00001+0.018\omega$。

又 $|\mathscr L|\le2.05|\tau|$，
$|\mathscr L-2\mathrm i\tau|\le(5\cdot10^{-6}x^2+1.08x|\tau|)|\tau|$。
$\cosh$ 的二次项后余量不超过 $0.05|\mathscr L|^4$，所以 $B(1-C\cosh\mathscr L)$ 距 $2\omega^2-0.52x$ 小于等于 $0.12\omega^2$。于是积分核与 $\exp(-\omega^2)(2\omega^2-0.52x)$ 的差可用下式控制
$$
 e^{-0.93\omega^2}\{0.121\omega^2+(2\omega^2+0.13)
 (0.00002+0.019\omega+0.00002\omega^2+0.0062\omega^3)\}.
$$
在正半轴上积分小于 $0.14$，主项在正半轴的积分为 $\sqrt\pi(1-0.52x)/2>0.75$。设 $a=0.16\sqrt B>11$。高斯主项从 $a$ 起的余量小于 $10^{-5}$。第二根对小弧的损失也小于 $10^{-5}$，因为 $k\ge5000/0.24$，且 $|\beta_j|\le 3(10^{-6})^{k-1}$。对其余圆弧直接用完整行的正系数及 $L$ 的幂，和[短串尾部](03-discrete-short.md)相同，得到
$$
 6B\int_a^\infty(1+0.4\omega^2/k)^{-k/2}d\omega
 \le (18B/a)\exp(-0.18a^2)<10^{-5}.
$$
积分前乘 $\omega/a$，再用 $a^2/k\le0.16^2$。合计仍严格为正。[有理数核对](verification/column_bounds.txt)

## 2　$n/k>2.6$ 的反演

取 $v=1/p,\ H=t/p,\ x=\exp(-H),\ m=s+1-r$。使用[有限格距反演](03-discrete-high.md)的 $G_0,g_0,\omega,\alpha,\eta,e,M,V,\mathcal R,\mathcal A,T$。本节 $\omega$ 指 $G_0g_0$。取 $0.4\le t\le1.56p$ 使
$$
 t(n-\epsilon+1)/p=rM+m-3/4 .
$$
在左端 $M>1.15$，$u\le5r/2+4$。在右端 $t\ge37.44$，$M/H\le 2/(1-\exp(-1.56))+(4\lambda\eta/g_0^2)t/(4H)$。若 $r=k+1$ 则 $m=0$，若 $r=k$ 则 $m\le2$，分别给出 $(rM+m-3/4)/(kH)<2.6$。故存在所需 $t$。

与[高斯积分分解](03-envelope-high.md)一样，取 $q=1/r,\ y=v_*/\sqrt r,\ P=-\log|\mathcal R|/y^2,\ J=\arg(\mathcal R e^{-\mathrm i My})/y^3$。这里直接对 (1) 的差乘 $r$ 后取积分下和。主根被积函数为
$$
 e^{-P v_*^2}\Re\!\left(\exp\{\mathrm i y(3/4+v_*^2J)\}
 A_m\{(1+0.52q)v_*^2 Q-0.52\}\right),
\quad A_m=(T\exp(-\mathrm i y))^m\mathcal A,
\quad Q=\frac{1-(\mathcal R+1/\mathcal R)/2}{y^2}.
$$
$y=0$ 用延拓。程序覆盖 $0\le v_*\le4.75$，它满足 $4.75<0.69\sqrt{48}$。以下称 $t<10$ 和 $t\ge10$ 分别为第一段和第二段。

## 3　圆弧和第二根

取 $y_0=0.69$。沿圆弧有
$$
 |T|^{-2}=1+4\omega\sin^2(Hy/2)/H^2,\qquad
 |U(t(1-\mathrm i y))/U(t)|^2\le(1+\eta y^2)|T|^2.
$$
下表各行给出 $|T|^{-2}\ge1+c y^2$ 的系数，最后一列一直到 $\pi/H$。前两列用 $\sin x\ge x-x^3/6$，第三列用 $\sin x\ge2x/\pi$。

| 范围 | $0\le y\le1$ | $1\le y\le y_1$ | $y\ge y_1$ | $y_1$ |
|---|---:|---:|---:|---:|
| $t<10,\ H\le10/24$ | 0.96 | 0.89 | 0.38 | 2 |
| $t\ge10,\ H\le1.56$ | 0.64 | 0.47 | 0.32 | 1.5 |

第二段有 $g_0>0.41,\ \eta<0.005,\ 4\lambda\eta/g_0^2<0.17,\ e>0.92$。按[正根额外衰减](03-envelope-high.md)的推导，若 $y\le y_0$，衰减因子 $\Phi$ 至多 $\exp(-0.19y^2)$，在 $y\ge y_0$ 上可取 $\exp(-0.18y_0^2)$。具体用第一列和 $(0.64-0.005)\cdot0.92/(2(1+0.64 y_0^2))>0.19$，另外两列各在左端验证 $|U(t')/U(t)|^2<(1-0.18y_0^2/0.92)^2$。第一段取 $\Phi=1$。小弧上的 $P$ 分别大于 $0.39,0.46$，用 $c/(2+c y_0^2)$ 及第二段的 $0.19$。

程序在小弧上检验 $|\mathcal R|^2>0.08$、$|\xi_-/\xi_+|\le0.68$、$|Q|\le8,14$。判别式平方根的归一比 $B$ 的模在两段中分别至少为 $1/5,1/3$。由于两根的模都不超过实轴的正根，主根、第二根前因子模均至多 $5,3$，已包含 $\epsilon$ 的影响。由此第二根损失可放大到
$$
 5r\big(1+1.02(1+1/0.28)/2\big)0.68^{r-1}\cdot1.5 .
$$
主根的 $v_*>4.75,\ y\le y_0$ 小弧尾由振幅上界乘
$\int_{4.75}^\infty (0.52+1.02\,Q_{\max}v_*^2)\exp(-P_{\min}v_*^2)\,dv_*$
控制。外弧用完整行，沿[格距证明](03-discrete-high.md)对上表三个区间分别积分，得到
$$
 \frac{2(2r+0.52)\sqrt r}{r-3}\Phi_0^{r-2}
 \sum_{(a,c)}\frac{(1+c a^2)^{-(r-3)/2}}{a c},
$$
其中 $a=y_0,1,y_1$，$c$ 为表中对应系数。$\Phi_0$ 取 1 或第二段外弧上界。各界对 $r\ge48$ 以首项为最大值，直接比较相邻比。[尾界的有理数复算](verification/column_tails.txt)给出下表，单位为百万分之一。

| 段 | 第二根 | 小弧尾 | 外弧 | 程序预留的下界 |
|---|---:|---:|---:|---:|
| 第一段 | 17 | 39711 | 9433 | 54000 |
| 第二段 | 17 | 7219 | 3506 | 14000 |

## 4　区间核验

[程序](column_high.cpp)覆盖 $0.4\le t\le48,\ 0\le H\le\min(t/24,1.56),\ 0\le\lambda\le1.57$，另有全尾 $t\ge48,\ 0\le H\le1.56$。$\epsilon$ 对前因子的影响用 $0\le\delta\le(1+\xi_+(t))^{-1}$。$G_0,g_0,\omega$ 分别增、减、减，小于 $0.05$ 时使用[双曲函数界](03-medium-high.md)，其余在端点外扩。复数除差、三角余项和 binary64 外扩同[连续积分说明](03-fourier.md)，$T$ 用格距公式。若判别式实部区间严格负，实部平方根改用 $|\Im D|/\sqrt{2(|D|-\Re D)}$，并要求虚部同号，故仍取正实部。对 $Q$ 也可直接用 $|\mathcal R-1|^2/(2 y^2|\mathcal R|)$ 估计模。

全尾把 $t=48$ 作为计算衰减上界的标志。用 $\beta=4\lambda\eta/g_0^2\le4(1.57)t^2\exp(-t)/[0.41^2(1-\exp(-t))^2]$，即使再乘 $t^4$，右端也递减。由 [column_tails.py](column_tails.py) 在 48 的检验得 $\beta<2\cdot10^{-16},\ \beta t^4<10^{-6},\ \alpha,\eta<10^{-15}$，$|M-2G_0|<10^{-11},\ |V-2\omega|<10^{-9}$。$U(t')/U(t)$ 中余下的分子比 $(1-\exp(-t'))/(1-\exp(-t))$ 除去常数和一阶项后的二至四阶除差，及 $(1-e^2)\exp(\mathrm i t y)$ 的一至四阶除差，均在 $[-10^{-6},10^{-6}]$，由上述幂界和三角余项得到。

每个终端盒用 $\sqrt{48/r}\in[0,1]$ 的等分区间。对每个 $v_*$ 小区间，合并与 $y$ 实际范围相交的所有角格，三种 $m$ 分别求下和，再扣除上一节预算。方向和分割顺序不影响判据。程序的 [211 个分组](check_column_high.py) 覆盖全部初始参数区，共 [707,287 个终端盒](verification/check_column_high.txt)通过。
