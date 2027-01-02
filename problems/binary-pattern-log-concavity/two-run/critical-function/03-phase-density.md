# 方向 I 的整段极值，模式和权重可以同时改变

2026-12-20 · [全权重定理](03-phase.md) · [返回点附近的两阶展开](03-return-location.md) · [有界尺度的插值](03-corner.md)

设 $P,K\to\infty,\ \Lambda=z/P^2,\ h=2m\operatorname{arsinh}(1/(2\sqrt\Lambda))$，$m=j+1,\ L=\log(4m)$。$U,V$ 是[两个接触权重](03-return.md)。$F$ 是 $u=(n-\epsilon)/p\le4r$ 内部的下确界。相关的全部 $z$ 在 $U\le z\le V$，故 $h\ge h_V$。本文只求 $F$，当 $V>W$ 时有一段 $F$ 会被方向 IV 的长串压低。

## 1　结论

整个区间上 $F$ 都由方向 I、第 $K$ 列取到。每个候选 $p$ 只需在实长度极小点两侧取整。$F$ 连续且严格递减。以下给出实际 $p$ 的规则。

* 归一化权重 $\Lambda$ 有界时，必取 $p=P$。当 $\Lambda\to\lambda_0$ 时，有 $\lambda_0\ge\Lambda_0=72.8685842409\ldots$，实极小点 $n/(PK)$ 趋于第 2 节的唯一内部密度位置。这里 $\Lambda_0$ 由[密度定理](03-density.md)给出。
* $\Lambda\to\infty$ 时令 $R=\log\Lambda$，$p_*=\max(P,R^2/4)$。全部赢家 $p\sim p_*$，$n\sim4pK/R$。若 $P>R^2/2$，只能取 $P$。其余情形令 $p_c(z)$ 是第 3 节的实密度最优点，只需比较 $\max(P,p_c(z))$ 的向上、向下取整。$p_c\sim R^2/4$。

记 $T_0=R+3\log R-\log2-2\log(p_*/P)$。在第二种情形，
$$
 F=\frac8{T_0}+\frac{56}{T_0^2}+\frac4{p_*}+o(R^{-2}).             \tag{1}
$$
特别是 $h\sim L$ 时 $F\sim4/L$，且各个有效分支的 $h$ 导数为 $O(L^{-3})$。不需要在并列点定义普通导数。

## 2　有界尺度的唯一极小与方向

采用[反演坐标](03-return-saddle.md)。令 $v=1/p,\ \lambda=z/p^2$。$v=0$ 时
$$
 \alpha=\frac t{\exp t-1},\quad \eta=\alpha(t+\alpha),\quad
 e=(1+4\lambda\eta)^{-1/2},\quad b=t/2-1+\alpha,
$$
$$
 M=2-\alpha+b(1-e),\quad N=1+e(1-\eta)+b^2 e(1-e^2),\quad
 \mathcal H=\frac{M^2}N,\quad y=\frac Mt .
$$
这里 $y=n/(pk)$。若 $\lambda=\Lambda_0$，高度 1 接触唯一，见[两参数临界点](03-corner.md)第 2 节。现证明所有 $\lambda\ge\Lambda_0$ 都有唯一内部最低点，二阶非退化，且最低值随 $\lambda$ 严格下降。

对 $0<\gamma\le1$，令 $B_0=M^2-\gamma N$。当 $B_0\le0$ 时必有 $t>10$，见[高列引理第 2 节](03-saddle.md)。这样的点满足 $y<4$。限制在紧的权重范围时，大 $t$ 端一致有 $\mathcal H\to2$。小 $t$ 端只在极限 $t=0$ 才有高度 1，讨论 $y\le4$ 时被排除。对 $t>10$，沿固定的 $\lambda$ 取 $\log(1-e)$ 为自变量，[原密度证明第 5 节](../density-shape.md)的 $B_0/((1-e)b^2)$ 二阶导数下界在 $v\to0$ 后仍至少为 $4(1-e)e>0$。这是在该文原公式中把均值和 $b$ 都按 $p/t$ 缩放；逆变换在每个固定内点都光滑，因为此处 $e_t>0$。因此一旦最低高度 $\gamma\le1$ 在内部取到，该点唯一且二阶非退化。

在这样的接触点先固定 $e$ 微分，在 $B_0=0$ 上有
$$
 (B_0)_t=\frac{2b'}b[-M(2-\alpha)+\gamma(1+e(1-\eta))]
                 -2M\alpha'+\gamma e\eta'<0 .
$$
确实 $b'>0.49,\ 2-\alpha>1.999,\ b|\alpha'|<0.005,\ \eta'<0$。由固定 $\lambda$ 时总导数为零和 $e_t>0$ 得 $(B_0)_e>0$，故 $\mathcal H_\lambda<0$。由高度 1 的接触出发，隐函数定理和前述紧性将极小点延续到任意有限的更大权重。更小权重不能在内部取到 $\mathcal H\le1$，否则在 $v=0$ 已有更早的高度 1 接触，违背[密度阈值](03-density.md)及其极限证明。这里也可在假定的等号点用相同导数判号，先稍微增大权重得到严格小于，再取足够大的整数 $p$。

故在 $\Lambda\to\lambda_0$ 的情形，竞争位置必须有 $p/P\to1$ 并落在上述极小点的小邻域。具体地，$U/P^2\to\Lambda_0$ 由[两参数首端点](03-corner.md)得出。内部密度值作为上界可通过给定 $p=P$ 让列号趋于无穷取得。若 $\lambda$ 收敛到较小值（包括零），在每个正紧倾斜区间上通过[反演](03-return-saddle.md)得严格间隔，在 $\lambda=0$ 时也可直接代入 $e=1$。$u\le4r$ 使倾斜参数离开零。若 $t\to\infty$ 但 $t=O(\log r)$，有 $M=2G_0+o(1),\ N\le2+o(1)$，其中 $G_0=(t/p)/(1-\exp(-t/p))\ge1$，由 $1-e\le2\lambda\eta/g^2$ 及 $g\ge\exp(-t/p)$ 得出。若 $t/\log r\to\infty$，则[极短串证明第 1、2 节](03-recovery-short.md)分别给 $G>1$ 或 $G>Q_k\ge D$。这里只需 $\lambda\le\exp(0.4t)$。在 $\lambda_0=\Lambda_0$ 时这一严格界也足够，因为从 $U$ 向右已有同一个内部中心严格低于 $D$，在 $U$ 它已经取等，见[首端点分析](03-corner.md)第 5 节。右邻为零时 $G=k+1$，不参与竞争。

在小邻域内，[列展开式 (5)](03-corner.md)连同导数仍适用。写实长度极小值
$$
 J(p,z)+\mathcal C_\delta/k+E_\delta/k^2+O(k^{-3}),
$$
$J$ 为近旁实密度极小值。在 $v=0$ 的极小点，记 $\gamma=\mathcal H$。由[方向振幅](03-corner.md)第 5 节同一计算，
$$
 \mathcal C_{\rm II}-\mathcal C_{\rm I}
 =\mathcal C_{\rm III}-\mathcal C_{\rm I}=\gamma(1-1/N),\qquad
 \mathcal C_{\rm IV}-\mathcal C_{\rm I}=\gamma(1-2/N).
$$
$N\ge1.999^2$。由[原整数修正不等式](../density-onset.md)式 (6)，有 $\mathcal C_{\rm IV}\le0$。具体可用实密度严格小于 1 时对应的整数 $p\to\infty$ 极小点取极限，若等于 1 先取较高的权重。故 $\mathcal C_{\rm I}$ 严格为负且严格最小。整数取整损失 $O(1/(p^2k^2))$，所以同列方向 I 唯一，最佳值从 $k$ 到 $k+1$ 的差为 $(-\mathcal C_{\rm I}+o(1))/k^2>0$。只取 $k=K$。固定 $z$ 的 $\log p$ 导数趋于 $-2\lambda_0\mathcal H_\lambda>0$，因为 $v$ 方向贡献为 $O(v)$。这给出至少常数乘 $1/p$ 的相邻差距，大于取整损失，故恰取 $P$。$F$ 关于 $\log z$ 的有效导数趋于 $\lambda_0\mathcal H_\lambda<0$。

## 3　$\log\Lambda$ 也增大的区域

令 $R=\log\Lambda\to\infty$。由 $z\le V$ 可知 $R\le2L$，且 $h\ge h_V$。此处给出把[返回位置定理](03-return-location.md)从 $h=L+O(1)$ 扩展到全部这个区域所需的细节。

给出上界时用最接近 $p_*$ 的允许整数，仍在[有限密度证明](03-return-middle.md)的坐标选 $Y=b(1-e)=2$。在 $t=(1\pm\varepsilon)R$ 两端，$Y$ 分居 2 两侧，所以可取 $t\sim R$。在 $p\gtrsim R^2$ 时 $t/p=O(1/R)$，由[第二阶公式 (3)](03-return-count.md)得
$$
 t=T_0+o(1),\qquad M^2/N=8/t+56/t^2+4/p+o(R^{-2}).
$$
此处 $N$ 表示[反演](03-return-saddle.md)中的方差因子 $V$。让列号趋于无穷给出 (1) 的上界。

对接近该上界或更低的位置，用[有限密度证明第 2 节](03-return-middle.md)中的估计。若 $t/\log r\to\infty$，有 $G>1/2$。对 $t=O(\log r)$，反演误差一致小于 $R$ 的任意固定负幂。若 $e\to0$，所需的次根界来自
$$
 2re=(1+o(1))a(t)\frac{rp}{mP}h,\qquad
 a(t)=\frac{t/p}{\exp(t/p)-1}\frac{\sinh(t/2)}{t/2}>1+\delta .
$$
这里 $u/r\le4$ 保证 $t$ 离开零，$h\ge L$ 且 $r/m\ge1-O(1/m)$。若 $e$ 离开 0，该误差直接指数小。于是 $t\to\infty,\ tY\to\infty$，由
$$
 tY\le C\exp(R)t^4\exp(-t+2t/p),\qquad
 \mathcal H\ge4(2G_0-\alpha)/t-8/t^2
$$
得 $t\sim R,\ t/p\to0,\ Y\to2$。用 $Y=\lambda t^3\exp(-t)(1+o(1))$，即得
$$
 t=R+3\log R-\log2-2\log(p/P)+o(1).
$$
再用 $G_0\ge1+t/(2p)$ 得 $t=R+O(\log R),\ \log(p/P)=O(\log R),\ t/p=O(\log R/R)$。由 $(2+Y)^2/Y=8+(Y-2)^2/Y$ 可将 $Y-2$ 缩到 $O(\sqrt{\log R/R})$，从而
$$
 G=\frac8t+\frac{(Y-2)^2}{tY}+\frac4p+\frac{56}{t^2}+o(R^{-2}).
$$
其中有关 $p$ 的部分为 $16(\log(p/P)+R^2/(4p))/R^2$，其唯一实极小点为 $p_*$。因此 $G\le F+o(R^{-2})$ 时 $p/p_*\to1$，并得 (1)。

现在[返回位置定理](03-return-location.md)第 1 至 4 节的证明中，局部倾斜从 $t\sim2L$ 改为 $t\sim R$，参数导数的多项式损失可用 $R$ 表示。具体而言，$v t=O(1/R)$、$\lambda\exp(-t)=O(t^{-3})$、$R\le2L=O(\log k)$ 足以保证其中全部 Taylor 展开与余项。若 $P\le R^2/2$，第 2 节的 $J$ 对 $\log p$ 的导数在 $[R^2/8,R^2/2]$ 严格递增并变号，给出 $p_c(z)$，可用同样公式在邻域内延拓。用该文式 (4)、(5) 和整数损失 $O(R/(p^2 k^2))$ 得方向 I、$k=K$ 及相邻整数判据。若 $P>R^2/2$，实极小值对 $\log p$ 的导数在竞争区域至少为常数乘 $R^{-2}$，同样的取整估计给出严格的 $p=P$。

最后，每个有效整数位置对 $\log z$ 的导数都是 $-(8+o(1))/R^2$，由[位置公式 (3)](03-return-location.md)及 $O(R^C/K)$ 的光滑修正和长度偏差得到。$h\sim L$ 时 $d\log z/dh=O(L^{-1})$，即给第 1 节的导数界。

上述局部化对任意接近下确界的序列有效。具体可在两种情形分别排除相应邻域以外的竞争位置，在紧尺度的临界点处另用第 2 节的严格 $G>Q_k$ 排除极短串。每个余下位置均可在本模式内比较至 $k=K$ 和极小点两侧整数，再比较模式。对固定的充分大 $P,K$，局部候选只需有限个 $p,n$，所以 $F$ 的最小值达到。极短串若仅由 $G>Q_k$ 排除，则在临界附近平行保留 $D$ 即可，因一个内部候选已不高于它。局部有限最小值连续，且有效分支导数的严格负号给出严格递减。完整区间上的断言按子列反证得到，不要求事先指定有界和无界两种尺度的分隔点。
