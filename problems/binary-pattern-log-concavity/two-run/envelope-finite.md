# 从整个连续包络到全部有限整数位置

本页证明[跨长度统一定理](envelope.md)的充要条件。固定最短参数 $P\ge1$，$K\to\infty$。全部 $O$ 界允许依赖 $P$。目标 $0\le\eta\le1$、权重 $z>0$、方向、整数 $p\ge P,\ k\ge K$ 和支持串长均可随 $K$ 变化。证明用序列反证法，每一步取子列都保留反例。

## 1. 三个必要约束

令 $Q=(K+1)/(K+2)$，$C_0=1,\ C_1=P,\ C_{j+2}=P C_{j+1}+z C_j$，
$$
 q_K(z)=
 \begin{cases}
 Q,&K\text{ 偶},\\
 Q(1-(K+1)z^K/C_K^2),&K\text{ 奇}.
 \end{cases} \tag{1}
$$
用[固定列公式](density.md)第 3 节取方向 IV、第 $K$ 列，奇数用 $p=P$，偶数先令串长趋于无穷再令 $p\to\infty$，都得到 $q_K$。故必须 $\eta\le q_K(z)$。若严格违反，就有某个有限中心严格反转。$K$ 奇时 $q_K$ 关于 $z$ 严格下降，从 $Q$ 降到负无穷。事实上 $C_K/z^{K/2}$ 是正系数的负幂和。

记 $h_P$ 为[单长度页](activity.md)的极限高度。在 $0\le\eta\le h_P/2$ 定义 $S_K(\eta)$ 为 $p=P$、方向 IV 的精确临界权重，更大目标暂记 $S_K=\infty$。第二个必要条件为 $z<S_K$。在其有限定义域，$S_K$ 为 $O(K^2/\log^2 K)$，有限端点处取等且端点以上都有严格反例，见[短模式证明](envelope-short.md)第 1 节。这个定义域的选择只是为了少算无关的根。

当 $\eta>0$ 时，置 $M=8/\eta,\ B=B_P(M)$。若 $\eta=0$，置 $B=\infty$。必须 $z\le B$。否则取使 $B$ 取到的固定整数 $p$，在权重 $z$ 有某个半径 $x$ 使 $H<\eta$。对这组参数令 $k$ 单独趋于无穷，取 $n$ 最接近 $k\mu(x)$，则由[内点极限](density-onset.md)给出严格反例。下面证明还要把 $B$ 向下修正，并且除此以外没有约束。

## 2. 长模式的精确根

若 $B>K^3$，定义 $L_K(\eta)=\infty$。否则只需考虑 $M=O(\log K)$，由[渐近式](envelope-series.md) (1) 即得。对每个 $p\in\mathcal I_P(M)$，写 $\ell_* =l(p,M)$、$y_*=\mu(x_*,\exp\ell_*)$，其中 $x_*$ 是唯一触点。各候选都有有限 $\ell_*$，见[实长度定理](envelope-shape.md)第 4 节。用[一致展开](envelope-saddle.md) (6) 的 $\ell=\log z,\ y=n/k$ 坐标，在触点取
$$
 g=\mathcal H_\ell<0,\qquad A_*=\mathcal H_{yy}/2>0,\qquad
 c_p=-\mathcal C_{\rm I}/g,\qquad
 N_p=K y_*-\frac{\mathcal C_{{\rm I},y}+c_p\mathcal H_{y\ell}}{\mathcal H_{yy}} . \tag{2}
$$
对 $n=\lfloor N_p\rfloor,\lceil N_p\rceil$ 在方向 I、第 $K$ 列解
$$
 (K+1-\eta)b_{n,K}^2=(K+1)b_{n,K-1}b_{n,K+1},
       \qquad |\log z-\ell_*|<K^{-1/2}. \tag{3}
$$
每个方程在指定区间有唯一根。取这两个根的较小者 $L_{p,K}$，再对候选 $p$ 取最小值得 $L_K$。有
$$
 \log L_{p,K}=\ell_*+c_p/K+O((1+M)^C/K^2),\qquad c_p<0. \tag{4}
$$
尤其 $L_K<B$。当 $M\to\infty$，$c_p\sim-M^2/16$。

下面证明这些断言，并说明为何忽略其他方向和更大的列。记 $W=x/(1-x)^2,\ W_1=D^2\log(1+\lambda)$。触点上 $V\ge1.999^2/(1-x)^2$，由[振幅公式](density-onset.md) (5)
$$
 W_1\ge0.99x(V-W),\qquad W_1-W>0.4xV .
$$
第二式用 $W/V\le x/1.999^2$。方向 I 的 $D^2\log A$ 比 II、III、IV 分别多 $V-W,W_1,W_1-W$。因此一阶修正 $\mathcal C_{\rm I}$ 严格最小，与其他三者的差距至少 $0.4\eta x$。另有
$$
 \mathcal C_{\rm I}+A_*/4<0,\qquad
 \mathcal C_{\rm I}<-1\quad(\eta=1). \tag{5}
$$
前一式由[取整证书](density-onset.md) (6) 得到。后一式在 $p\le98$ 时由同页的 $\mathcal C_{\rm IV}<-1$ 得到。当 $p\ge99$，[同一有理证书](verify_density.py)额外核实了 $x>3/4$ 及 $\mathcal C_{\rm IV}+1<1/4$。程序在 $s=(x/(1-x)+1/2)/p$ 的初始下端检查 $2s>7/p$，再在解盒上检查修正的上端。因此 $\mathcal C_{\rm I}+1<1/4-0.4\cdot3/4<0$。

以下将多项式界 $O((1+M)^C)$ 简写为 $O_*(1)$，指数可增大。对 $M$ 有界时，所需候选只在有限个 $p$ 上的紧集内变化。对 $M$ 无界时，用[触点展开](envelope-saddle.md)第 4 节，特别是 (7)。可在半径 $(1+M)^{-C}$ 的足够小邻域（有界时另乘小常数）光滑延拓内点最小值 $h(\ell)$ 及其位置 $y(\ell)$，保持 $\mathcal H_\ell<0,\ \mathcal H_{yy}>0$、方向次序和第一条 (5)。这里用到的各严格差距的倒数均为 $O_*(1)$，而 $-\mathcal C_{\rm I}-A_*/4$ 有固定正下界。记 $A=\mathcal H_{yy}(y(\ell),\ell)/2$，各无自变量系数也在这个移动点计算。对每个 $k\ge K$ 在此邻域的整数 $n$ 上取最小，由 (6) 配方得
$$
 h(\ell)+\frac{\mathcal C}k+
 \frac{\mathcal E-\mathcal C_y^2/(4A)+
       A\,\mathrm{dist}(k y(\ell)-\mathcal C_y/(2A),\mathbb Z)^2}{k^2}
     +O_*(k^{-3}). \tag{6}
$$
确实先与最接近 $k y(\ell)$ 的整数比较，二次损失至多 $O_*(|n/k-y(\ell)|/k+k^{-2})$，故 $|n-k y(\ell)|=O_*(1)$。再配方后，所有最小位置距修正中心不超过 $1/2+O_*(1/k)$。邻域可以取为一个固定的小闭区间（依赖 $p,M$），移点后仍在内部，并把端点处的损失保持为多项式倒数以上。

同列比较，方向 I 严格胜出。该方向从 $k$ 到 $k+1$ 的最小值之差至少为 $(-\mathcal C_{\rm I}-A/4)/k^2+O_*(k^{-3})>0$，故恰取 $K$。各局部候选随 $\ell$ 严格下降，由一致展开的参数导数和 $\mathcal H_\ell<0$ 得到。邻域内最小值也连续严格下降。在 $\ell_*\pm K^{-1/2}$ 分居 $\eta$ 两侧。因此局部最小值给出唯一端点，先用 (6) 得到 (4)。由 $y'(\ell_*)=-\mathcal H_{y\ell}/\mathcal H_{yy}$，端点的修正中心为 $N_p+O_*(1/K)$。故只需 (3) 所列的两个整数。每一个这样的整数也有唯一根，由同一导数与两侧界得出。这就证明 (2) 至 (4) 及相应的全部局部取等描述。

若 $L_K\le z\le B$ 且 $L_K$ 有限，在取到 $L_K$ 的方向 I 中心上已失去严格界，当 $z>L_K$ 时严格反转。的确 $B\le\exp\ell_*$，从 $L_K$ 到 $B$ 的对数距离为 $O_*(1/K)$，仍在单调区间内。

## 3. 反方向证明，有界权重

现在设
$$
 \eta\le q_K(z),\qquad 0<z\le\min(S_K(\eta),L_K(\eta)), \tag{7}
$$
允许有限端点取等以便同时分类等号。对于充分大 $K$，这些约束已蕴含 $z\le B$。事实上若 $B>K^3$，则 $\eta\to0$，必有 $S_K< K^3$。否则 $L_K<B$。同理 $z=O(K^2/\log^2 K)$，因为 $\eta\ge h_P/2$ 时 $B$ 有界。

若 $z$ 留在有界区间，全部 $p,k$、方向的固定列极限都至少为 $q_K$。先由[固定列估计](density-onset.md) (2) 得
$$
 g_k=\frac{k+1}{k+1+d}\big(1+O(k q_0^k)\big),\qquad q_0<1
$$
一致成立，$z\le1$ 也可直接在两根式中取同一谱隙。前三个方向及方向 IV 中 $k>K$ 的位置都比 $Q$ 高至少常数倍的 $K^{-2}$。只剩 IV、$k=K$，在 (1) 的计算中将 $P$ 改成 $p$。偶数列修正为正且 $p\to\infty$ 时趋于零，奇数列修正为负且随 $p$ 严格增加，因 $C_K$ 严格增加。

设某个有限中心 $G\le\eta$。在 $z\le1$ 时与[严格全长下界](uniform.md)矛盾。故只需 $z\ge1$，取子列令 $z,\eta$ 收敛。若 $p\to\infty$，由[有界权重的一致性](density-onset.md)第 2 节中 $p$ 趋于无穷的部分，有 $G>g_k$。该部分只需权重有界，限制 $z<Z_{55}$ 仅在排除有界 $p$ 的内点时用过。若 $p$ 固定，两个密度端点也有 $G>g_k$，见同页第 1 节。

在剩余的内点，取极限有 $H\le\lim\eta$，故极限目标为正。由 $z\le B$ 只能是 $H=\lim\eta$，且极限 $p$ 必须取到相应的 $B$。该 $p$ 对沿途所有充分大的参数都在 $\mathcal I_P$ 中。确实，非整数 $p_c$ 附近由连续性得出，整数 $p_c$ 只可能自身取等，约束边界 $p_c=P$ 时亦然。故该序列最终落在第 2 节的局部邻域，只有 $z=L_K$ 的所列中心能取等，不能严格反转。

## 4. 反方向证明，无界权重

现在 $z\to\infty$，由 $z\le B$ 必有 $\eta\to0$。若 $p$ 有界，取一个常值子列，将 $P$ 和该 $p$ 组成有限组，用[短模式比较](envelope-short.md)即得结论。这里只在取子列后使用固定模式论证。

设 $p\to\infty$ 且有 $G\le\eta$。因 $z\ll K^2/\log^2 K\le k^2/\log^2 k$（常数可调），[全支撑估计](envelope-saddle.md) (1) 给出 $G>0$，排除 $\eta=0$。令 $M'=8/H$，在 $z\le B$ 时有
$$
 M-o(1)\le M'\le M,\qquad
 \log B_P(M')\le l(p,M')\le\log z\le\log B_P(M).
$$
由于 $\log B_P$ 各段导数趋于 1，[渐近与稳定性](envelope-series.md)第 3、4 节先给出 $M=O(\log K)$、$\log B-\log z=o(1)$，进而
$$
 p\sim M^2/4,\qquad T\sim M/4,\qquad g_{\rm scale}\to1,\quad v\to1.
$$
这里 $g_{\rm scale}=(p/T-2)/M'$ 是渐近页的 $g$，与 (2) 的导数不同。特别地 $B\le K^3$。

在这个区域使用[精细展开](envelope-saddle.md) (6)，得 $0\le H-\eta=O_*(1/k)$ 和 $M-M'=O_*(1/k)$。固定 $p$ 的 $l_M$ 在两水平之间有界，故
$$
 0\le l(p,M)-\log z=O_*(1/k).
$$
由[整数分离界](envelope-series.md)第 3 节，$p$ 必已属于 $\mathcal I_P(M)$。再由同页 (6)，当前点的 $v$ 距 $M'$ 水平上的触点至多 $O_*(k^{-1/2})$。坐标式 (3) 及 $\mu=T m$ 给出 $|n/k-y_*|=O_*(k^{-1/2})$，这里把 $M'$ 换回 $M$ 只带来 $O_*(1/k)$ 的距离。这些距离都小于第 2 节的局部邻域半径，故同样只有 $z=L_K$ 时的指定中心才能取等。

以上穷尽了全部可能序列。因而存在只依赖 $P$ 的 $K_0(P)$，对其后全部截断、全部目标和全部权重，统一严格界的充要条件为
$$
 \boxed{\quad \eta\le q_K(z),\qquad 0<z<\min(S_K(\eta),L_K(\eta)).\quad} \tag{8}
$$
在 (7) 下每个有限等号都来自达到较小端点的候选，若两端点相同则取两组的并集。仅有 $\eta=q_K(z)$ 不能推出有限位置取等。任一约束被严格越过时都有严格反例。
