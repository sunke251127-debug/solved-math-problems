# 给定定量间隙后，额外命中最多能赋多大权重？

[固定权重的最优常数](density.md) · [三位模式](hermite.md) · [增长权重的系数估计](activity-saddle.md) · [高分端证明](activity-edge.md) · [独立检查](verify_activity.py)

**Abstract.** Fix any target $0\le\eta<1$. At all sufficiently large score cutoffs we determine the interval of positive activities preserving the strict scaled log-concavity gap $G>\eta$ at every supported center. The upper endpoint can converge to a finite limit, grow linearly, or grow on the scale $K^2/\log^2 K$. We locate the first tying column and give a two-length rule. The four-letter case has a logarithmic correction and an extremal length near the support edge. The proof is analytic. The Hermite inequalities and the classification of the continuous profile at level one have separate Lean proofs.

## 1. 正问题与反问题

仍用[四方向计数表](density.md)。固定一个基本模式 $10$ 或 $01$ 及一个长度 $p+2$ 的额外两段模式，$p\ge1$。重叠命中照计，末位为 1，每个额外命中使权重乘 $z>0$。记第 $k$ 列的总权重为 $b_{n,k}$。
$$
 G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right).
$$
固定权重时，我们求所有 $n\ge1,\ k\ge K$ 的最佳常数。这里把问题倒过来，给定一个实数 $0\le\eta<1$，求下列条件允许的全部 $z$。
$$
 G_{n,k}>\eta\quad
 (n\ge1,\ k\ge K,\ b_{n,k}>0). \tag{1}
$$
目标 $\eta=0$ 就是普通严格对数凹性。

**为什么要检查有限串。** 取额外长度 4、$K=256$、$z=5220$。令 $g_k=\lim_{n\to\infty}G_{n,k}$。四种方向的每一种都满足
$$
 G_{701,k_*}<-0.07<0<0.18<\inf_{k\ge256}g_k .
$$
其中方向 I 的 $k_*=256$，另三种方向的 $k_*=257$。有限位置直接取三个二项式和，右边只需由[四列定理](positive-pairs.md)核对四个有理数。[程序](verify_activity.py)用整数交叉相乘重现这两个界。只检查固定列极限，甚至会误判普通对数凹性。

**定理。** 对每个固定的方向、$p$ 和 $\eta$，当 $K$ 充分大时，解集是一个开区间 $0<z<Z(K,\eta)$。在 $Z(K,\eta)$ 处所有位置满足非严格界，只有一列出现等号，串长为一个或两个相邻整数。对每一个更大的 $z$，都有严格反例。给定充分大的截断，下面的规则通过一个或两个有限行列式的局部根确定精确端点。各处的“充分大”均允许依赖模式和目标。这里没有给出统一有效的起点。上面的有限例子单独验证。

定义
$$
 h_p=\begin{cases}
 1,&1\le p\le13,\\[2mm]
 \displaystyle\min_{0<e<1}\frac{(1+4/(p-2)-e)^2}{e(1-e^2)},&p\ge14 .
 \end{cases}
$$
令 $k_*$ 为使 $k_*+\rho$ 为奇数的最早保留列，方向 I 取最早的偶数，其他方向取最早的奇数。

| 情形 | 首个取等列 | 临界权重 |
|---|---:|---|
| $p=1$ | $k_*$ | $\theta_\epsilon k_*+O(1)$ |
| $p=2$ | $k_*$ | $k_*^2/(\log k_*-\log\log k_*-1+o(1))^2$ |
| $p\ge3,\ \eta\le h_p$ | $k_*$ | $\sim a_p^2 k_*^2/\log^2 k_*$ |
| $p\ge14,\ \eta>h_p$ | $K$ | 收敛到下文的 $Z_p(\eta)$，有限截断时从下方逼近 |

特别地，目标为零时没有最后一行。三位模式的 $\theta_0=1.0116451695\ldots$，$\theta_1=1.7186031786\ldots$。固定 $p\ge3$ 时，
$$
 A_p(x)=\frac{x+\dots+x^p}{x^{p/2}},\quad
 x_p=\arg\min_{0<x<1} A_p(x),\quad a_p=A_p(x_p).
$$
这里 $A_p$ 关于 $\log x$ 严格凸，在 0 端发散，$D A_p(1)=p/2>0$，其中 $D=x\,d/dx$。故内点唯一且 $a_p<p$。例如 $p=3$ 给出 $x_3=(\sqrt{13}-1)/6$，求导后只需解 $3x^2+x-1=0$。

## 2. 临界位置和次项

**三位。** 见[步长 3 的证明](hermite.md)第 1 和第 6 节。$2n-3k_*-\epsilon-\rho-2d$ 等于 7 或 20，取等位置唯一。该页给出了常数项和精确局部方程。

**四位或更长，$\eta\le h_p$。** 写 $k=k_*$，令
$$
 \mu_0(x)=\frac1{1-x}+\frac p2,\qquad V_0(x)=\frac{x}{(1-x)^2},\qquad
 H_0(x)=\frac{\mu_0(x)^2}{V_0(x)}
       =\frac{(1+(p/2)(1-x))^2}{x}.
$$
设 $\tau_k=k/\sqrt{Z(K,\eta)}$。当 $p\ge3$，
$$
 \tau_k=\frac{\log k+\log(4/(H_0(x_p)-\eta))}{a_p}
             +O(1/\log k),\qquad
 \frac nk=\mu_0(x_p)+O(1/\log k). \tag{2}
$$
当 $p=2$，
$$
 \tau_k+\log \tau_k=\log k-1+o(1),\qquad
 n=2k+\frac{k}{\log k}(1+o(1)). \tag{3}
$$
[临界区的证明](activity-saddle.md)给出连续方程的唯一解 $(x_c,T)$。取 $n$ 为 $k\mu_0(x_c)$ 的向下、向上取整。在两个整数长度处分别求
$$
 (k+1-\eta)b_{n,k}^2=(k+1)b_{n,k-1}b_{n,k+1} \tag{4}
$$
在 $|k/\sqrt z-T|<1$ 内的唯一根，取较小的权重。精确的阈值由此给出。式 (2)、(3) 的近似式用于估量大小，直接把首项取整未必得到正确的串长。

**固定列极限为何不够。** 令 $\bar Z(K,\eta)$ 为仅要求全部固定列极限 $g_k>\eta$ 时，自 $z=0$ 一侧的第一个临界点。在 $p\ge1$ 的全部情形，
$$
 \bar Z(K,\eta)\sim p^2 K^2/\log^2 K .
$$
所以真实阈值与这个预测值之比，依上表四种情形分别趋于 $0,\ 1/4,\ a_p^2/p^2,\ 0$，全部严格小于 1。证明只需[固定列公式](density.md)和 $C_r$ 的两根式。具体地，在 $z\to\infty$，$r=k+\rho$ 时，
$$
 \left|\frac{C_r^2-C_{r-1}C_{r+1}}{C_r^2}\right|
 = \frac{(4+o(1))q^r}{(1+(-1)^r(1+o(1))q^r)^2},
 \quad q=\exp\!\left(-2\operatorname{arsinh}\frac p{2\sqrt z}\right).
$$
$r$ 为奇数时符号为负。对任意 $0<\delta<1$，从 $z=0$ 到 $(1-\delta)p^2K^2/\log^2 K$，有界权重用一致谱隙，无界权重由 $Kq^K=o(1)$ 及 $kq^k$ 的尾部递减性得 $g_k\to1$ 一致成立。取 $(1+\delta)p^2K^2/\log^2 K$ 时，$k_*q^{k_*}\to\infty$ 给出严格反例。这样已足以确定第一临界点的等价式。

## 3. 收敛到有限值的情形

若 $p\ge14,\ h_p<\eta<1$，用[密度函数证明](density-shape.md)第 3 节的 $Z=Z_p(\eta)$。它是 $H(x,z)=\eta,\ D H(x,z)=0$ 有内点解的唯一权重，解 $x_*$ 唯一且二阶非退化。这里 $H$ 是含有 $z$ 的完整密度函数，区别于 (2) 的 $H_0$。令 $y=\mu(x,z)$，沿用[有限修正](density-onset.md)的记号，写
$$
 y_*=\mu(x_*,Z),\qquad g=\partial_z\mathcal H(y_*,Z),\qquad
 c=-\mathcal C(y_*,Z)/g .
$$
则 $g<0$，$c<0$，且
$$
 Z(K,\eta)= Z + c/K+O(K^{-2}). \tag{5}
$$
精确串长只需看下列实数的向下、向上取整，
$$
 K y_*-
 \frac{\mathcal C_y(y_*,Z)+c\,\mathcal H_{yz}(y_*,Z)}
      {\mathcal H_{yy}(y_*,Z)}. \tag{6}
$$
在这些整数处，用 $k=K$ 求 (4) 在 $Z$ 附近的根，取较小者。

**证明。** 在接触点固定 $x$，[密度函数证明](density-shape.md)第 5 节的条件 $F_e>0$ 和 $\partial_z e<0$ 给出 $\partial_z H<0$，其中 $F=\mu^2-\eta V$。因 $H_x=0$，改用 $y$ 不改变这个导数，故 $g<0$。由[取整不等式](density-onset.md) (6)，$\mathcal C_*=\mathcal C(y_*,Z)<-\mathcal H_{yy}(y_*,Z)/8<0$。

将 $z$ 限制于 $Z$ 的一个充分小的固定邻域。内点最小值 $h(z)$ 及其位置 $y(z)$ 由隐函数定理光滑延拓。对每个大 $k$，在 $y_*$ 的固定小邻域内对整数 $n$ 取最小值，得到
$$
 h(z)+C_*(z)/k+
 \big[D_*(z)+A_*(z)\,\mathrm{dist}(k y(z)+\delta(z),\mathbb Z)^2\big]/k^2+O(k^{-3}).
$$
这里 $C_*=\mathcal C(y(z),z)$，$A_*=\mathcal H_{yy}(y(z),z)/2$，$\delta=-\mathcal C_y(y(z),z)/(2A_*)$。其余项和系数如[有限长度证明](density-onset.md) (7)。展开在邻域内一致，且 $C_*+A_*/4<0$ 保持成立，所以这些最小值随 $k$ 严格增加。其他密度有严格的正间隔，由同一页第 1 节和紧性得出。

每个邻近位置的 $G_{n,k}$ 关于 $z$ 严格递减，因为一阶导数一致为 $\mathcal H_z(n/k,z)+O(1/k)$。这里可以对中心弧的展开作一次参数微分。为说明这一点，固定 $y$，在一个小复圆盘中解析延拓正实鞍点，因 $V>0$ 且参数在内部紧集，二阶下降保持一致。远弧用权重和半径的模对非负计数多项式估计，几何因子在固定角以外有指数损失，可以吸收足够小的 $O(k|\Delta z|)$ 指数变化。这样归一化余项有一致复界，用 Cauchy 估计即得导数界。

故在 $Z$ 左右最先达到目标的是第 $K$ 列，其局部最小值关于 $z$ 连续严格递减。先用一阶式得 (5)，再将其代入 $K y(z)+\delta(z)$，由 $y'(Z)=-\mathcal H_{yz}/\mathcal H_{yy}$ 得 (6) 加 $O(1/K)$ 余项。最小串长距 (6) 不超过 $1/2+O(1/K)$，故两个取整足够。比该邻域更小的权重由紧性、两端估计和 $z\le1$ 的全长下界排除。每个 $z>Z$ 都有某个密度使 $H<\eta$，取任意大的 $k$ 并取整串长即可得到严格反例。

## 4. 复核

[三位证明](hermite.md)处理表格首行。[系数估计](activity-saddle.md)及其[高分端补充](activity-edge.md)处理第二、三行。本页第 3 节处理末行。独立程序 `python3 -B -E -S verify_activity.py` 用 72 个精确有限比值核对两根积分，并对 1,560 个高分端位置作整数比较。它还用数值积分比较 $k$ 约为一亿时两个奇偶类的 168 个预测值。在收敛到有限阈值的情形，用式 (5) 选取参数，程序在 16 组固定位置用精确整数验证两侧变号。数值实验不用于推出任何无限范围的判断。这里讨论 $0\le\eta<1$。若取 $\eta=1$，[交错行列式](positive-pairs.md)已表明正权重中只有一个特殊值可能在两种方向满足要求。
