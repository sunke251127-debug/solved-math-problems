# 固定权重时的精确最优常数与两次转换

这是[统一定理](envelope.md)的正向表述。固定 $P$，$K$ 充分大。所有 $p\ge P$、拆分、方向、$k\ge K$、$b_{n,k}>0$ 的 $G$ 的下确界记作 $\Gamma_{P,K}(z)$。使用[充要条件](envelope-finite.md)中的 $q_K,Q,S_K,L_K$。本页给出 $\Gamma_{P,K}\ge0$ 的整个范围和全部最小位置。

**比较范围。** 本页固定最短长度，把截断取得充分大。涉及两次转换的是非负最优值，负值的算法见[有效归约](envelope-effective.md)。[命题、来源与验证范围](../../../CONTRIBUTIONS.zh-CN.md#phases)

## 1. 两个临界权重

先由第一式唯一确定 $\eta_s$，再在 $[\eta_s,1]$ 内由第二式唯一确定 $\eta_b>\eta_s$。方程为
$$
 S_K(\eta_s)=L_K(\eta_s)=z_s,\qquad
 q_K(L_K(\eta_b))=\eta_b,\quad L_K(\eta_b)=z_b.
$$
有 $0<z_b<z_s<S_K(0)$。下表给出确切取值，各逆函数只在表中给定的目标区间上使用。

| 权重 | $\Gamma_{P,K}(z)$ | 有限位置能否取到 |
|---|---|---|
| $0<z<z_b$ | $q_K(z)$ | 不能 |
| $z_b\le z\le z_s$ | $L_K^{-1}(z)\in[\eta_s,\eta_b]$ | 方向 I，$k=K$ |
| $z_s\le z\le S_K(0)$ | $S_K^{-1}(z)\in[0,\eta_s]$ | 方向 IV，$p=P$，$k=k_o$ |
| $z>S_K(0)$ | 严格为负 | 有严格反例 |

$k_o$ 是首个保留奇数。在 $z_b$ 仍有 $\Gamma=q_K$，且出现有限取等。在 $z_s$ 两组有限极值同时出现。首行中，$K$ 奇时取 IV、$p=P$、$k=K$，令 $n\to\infty$。$K$ 偶时取 IV、$k=K$，再让 $p\to\infty$，每个 $p$ 先取足够长的串即可。第二行只需[长模式规则](envelope-finite.md) (2)、(3) 的至多两个相邻 $p$，各自至多两个相邻串长。第三行用[短模式规则](envelope-short.md)。这里每个取等参数都允许额外模式的所有正拆分。

**证明连续性与严格单调。** 先在 $8\le M\le M_{\rm end}$ 上考察长模式根，$B_P(M_{\rm end})=K^3$。有 $M_{\rm end}\sim3\log K$。固定候选 $p$，在其可能被选取的一段上，$L_{p,K}$ 连续。对任一基点，可固定一个包含全部邻近最小位置的局部串长区间，端点上有严格损失。局部最小值是有限个连续函数的最小值，每个关于 $\ell$ 严格递减。反解后，每个有效分支都是简单根，其导数为
$$
 \frac{d}{dM}\log L_{p,K}
 =\frac{-8/M^2}{\partial_\ell G_{n,K}}
 =l_M(p,M)+O((1+M)^C/K). \tag{1}
$$
这是因为在根处 $|n/K-y_*|+|\ell-\ell_*|=O((1+M)^C/K)$，用[精细估计](envelope-saddle.md) (6) 即得。局部只需有限个这样的分支，可对最小值使用单侧界。候选集合在 $p_c$ 为整数处变化时，进出的相邻项严格较差。差距在紧区间上由严格极小与有限性得到，在 $M\to\infty$ 时为至少常数倍的 $M^{-4}$，均压过 (4) 的有限修正（见[长模式证明](envelope-finite.md)）。因此 $L_K$ 连续且随 $M$ 严格增加，在整个区间其对数关于 $M$ 的斜率有固定的正下界和有限上界。$S_K$ 在 $[0,h_P/2]$ 连续且关于 $\eta$ 严格下降，由短模式的局部根及取整论证可知。

在两者有限的公共范围，若相等，必须 $\eta\to0$。因为目标远离零时 $L_K$ 有界，而 $S_K$ 趋于无穷。在靠近 $M_{\rm end}$ 时 $L_K\sim K^3>S_K$。在任何固定的正目标 $\le h_P/2$ 上则 $L_K<S_K$。由 (1) 及[短模式导数](envelope-short.md) (3)，交叉附近随 $M$ 增大，$\log L_K$ 的斜率趋于 1，$\log S_K$ 的斜率趋于 0。两个交点之间也必有同一严格次序的导数界，故交点唯一。这也说明定义中人为截去的两段从不决定较小值。

在 $0<z\le S_K(0)$ 上 $q_K(z)=1-o(1)$ 一致成立。只需检查奇数 $K$ 的右端。由递推根式，写 $\lambda_\pm=(P\pm\sqrt{P^2+4z})/2$，有 $C_K=(\lambda_+^{K+1}-\lambda_-^{K+1})/(\lambda_+-\lambda_-)$，且
$$
 \frac{|\lambda_-|}{\lambda_+}=\exp(-2\operatorname{arsinh}(P/(2\sqrt z))).
$$
在 $S_K(0)$ 处，该比值的 $K$ 次幂乘 $K$ 趋于零。$P=1$ 用 $S_K(0)\asymp K$，$P\ge2$ 用 $S_K(0)\sim a_P^2 K^2/\log^2 K$ 且 $a_P<P$。这就给出所需界。因此 $q_K(L_K(\eta))=\eta$ 只可能在 $\eta\to1$ 处成立，这里只比较 $L_K\le S_K$ 的有效一段。此时 $z$ 在正紧区间，$q_K$ 对 $\ell$ 的导数为 $O(K^2 q_0^K)$，$q_0<1$，由根式或 (1) 的多项式公式可得。$q_K(L_K(1))<1$，在任一固定的略小目标上则大于该目标。导数比较给出唯一的 $\eta_b$。$K$ 偶时 $\eta_b=Q$，奇数时 $\eta_b<Q$。

综上，$R_K(\eta)=\min(S_K,L_K)$ 在 $[0,1]$ 上连续严格下降。在 $0\le\eta\le\eta_b$ 上 $q_K(R_K(\eta))\ge\eta$，而 $\eta>\eta_b$ 时相反。在表中第一行，取 $\eta=q_K(z)$。在 $z_b$ 附近及其左侧直到 $R_K(1)$，由以上导数界或参数化 $z=R_K(\eta)$ 得 $z<R_K(q_K(z))$。在 $z<R_K(1)$ 时也直接成立。故[充要条件](envelope-finite.md)给出第一行及不取等性。第二、三行由同页端点分类得到，第四行由短模式的严格反例得到。

## 2. 具体在哪里切换

记 $p_b=\max(P,55),\ Z_b=B_P(8)$。令 $g_b=\mathcal H_\ell$、$C_b=\mathcal C_{\rm I}$ 取在 $p_b$ 的高度 1 触点。由[有限证明](envelope-finite.md) (5)，$C_b<-1$，故
$$
 \log z_b=\log Z_b-\frac{1+C_b}{g_b K}+O(K^{-2})<\log Z_b .
$$
事实上 $\eta_b=1-1/K+O(K^{-2})$，而接触支的值为 $1+g_b(\ell-\log Z_b)+C_b/K+O(K^{-2})$。对任意固定 $z<Z_b$，充分大 $K$ 后属于第一行。若固定 $z\ge Z_b$，则属于第二行，极限为由 $B_P(M)=z$ 确定的 $8/M$，包括 $z=Z_b$。

短模式开始胜出的目标满足
$$
 \frac8{\eta_s}=\log S_K(0)-\log\log S_K(0)+\log8-9+o(1). \tag{2}
$$
因为 $\eta_s\to0$，由[短模式导数](envelope-short.md) (3) 有 $\log z_s=\log S_K(0)+o(1)$，再用 (4) 的有限修正和[权重展开](envelope-series.md) (1) 即可。积分还得到
$$
 \log\frac{S_K(0)}{z_s}\ \sim\
 \begin{cases}
 8D_0/(\theta_0 K\log K),&P=1,\\
 2/\log^3 K,&P=2,\\
 8/(H_0(x_P)\log^2 K),&P\ge3 .
 \end{cases} \tag{3}
$$
因此最后一段虽然相对很窄，却确实由另一种方向和另一种长度决定。

在第二行让 $z\to\infty$。令 $\bar M$ 为 $B_P(\bar M)=z$ 的解。由有限修正及 (1)，最优目标的 $M=8/\Gamma$ 与 $\bar M$ 相差 $O((1+\bar M)^C/K)$，于是
$$
 \bar M=\log z-\log\log z+\log8-9+o(1),\quad
 \Gamma_{P,K}(z)=\frac8{\bar M}-\frac{1/2+o(1)}K .
$$
第二式可直接由 $\log L_K(8/M)=\log B_P(M)-(1+o(1))M^2/(16K)$ 及 $\partial_M\log B_P=1+o(1)$ 得到，不要求最优整数在扰动时保持不变。由[渐近与取整](envelope-series.md)及 $M=O(\log K)$，每个方向 I 的最坏中心还满足
$$
 \left|p-\left(\bar M^2/4+13\bar M/3-67/36\right)\right|
 \le1/2+O(1/\bar M),\qquad
 n/K=\bar M+7/3+O(1/\bar M).
$$
确实候选的连续对数权重距最小值仅 $O((1+M)^C/K)$，小于任何固定次 $M^{-1}$，足以沿用四阶取整判别。

## 3. 有限截断时也逐个增加长度

在 $8\le M\le M_{\rm end}$，有限长模式的赢家从 $p_b$ 开始按顺序逐个增加。真正参与表中第二行的只取 $\eta_s\le8/M\le\eta_b$ 这一段，最后可能在相邻长度交叉前被短模式截断。

证明时令 $m\le p_c(M)\le m+1$，$m\ge p_b$。由[实长度排序](envelope-shape.md)第 4 节及[交叉导数](envelope-series.md)，在该段 $l(m+1,M)-l(m,M)$ 关于 $M$ 的导数至多 $-c/(1+M)^3$，其中 $c>0$。由 (1) 这在有限根上仍成立，可将 $c$ 减半。两端最优项的严格次序仍成立，因紧区间有正间隔，无界时至少有常数倍 $M^{-4}$。第一段若被 $M=8$ 截断，用 $p=55$ 的严格次序。故每个完整区间只交叉一次，切换时相邻两项同时取等，不存在第三项。首尾不完整的区间至多交叉一次。

还有一个有限截断的方向性修正。记 $M_m$ 为连续密度包络中 $m$ 与 $m+1$ 打平的参数，$M_{m,K}$ 为对应的有限根交叉。每个完整区间上
$$
 M_{m,K}=M_m+
 \frac{c_{m+1}(M_m)-c_m(M_m)}
      {K\,\partial_M(l(m,M_m)-l(m+1,M_m))}
 +O((1+M_m)^C/K^2).
$$
这是先用导数下界控制移动量，再在[有限根公式](envelope-finite.md) (4) 中 Taylor 展开光滑的前两项。特别地，当 $m\to\infty$，
$$
 \boxed{\quad M_{m,K}-M_m\sim M_m^2/(16K)>0.\quad} \tag{4}
$$

核对这个符号时要保留 $c_p$ 对长度的依赖。在 $Y=4p/M^2$ 的固定小邻域，$w=1/M$，由[水平参数化](envelope-series.md) (3)、(4) 有 $v_*=1-16w+O(w^2)$，$g_{\rm scale}=1+5w+O(w^2)$，一次项与 $Y$ 无关。于是 $u=4w(1-21w+O(w^2))$，$B=g_{\rm scale}/(2w)+\flat$。由[四阶导数公式](density-onset.md) (5)
$$
 V/T^2=(2/w)(1-16w+O(w^2)),\quad
 D^2 V/T^4=(2/w^3)(1-43w+O(w^2)).
$$
第二式只需保留 $B^4 f((3e^2-1)^2-6ef)$，其余项为 $O(1/w)$。方向 I 中 $D^2\log A/V=O(w)$，因为 $E/V=-1+O(w)$，$D^2\log(1+\lambda)/V=1+O(w)$，$W/V=O(w)$。由此
$$
 \mathcal C_{\rm I}=-1/2-14w+O(w^2),\qquad
 l_M=1+(-3+4/Y)w+O(w^2).
$$
由 $\mathcal H_\ell=-8/(M^2 l_M)$ 得
$$
 c_p=-M^2/16-(25+4/Y)M/16+O(1).
$$
所有余项按所写阶数归一化后关于 $w,Y$ 光滑，见[平坦项处理](envelope-series.md)第 2 节。故相邻差为 $(1+o(1))/M$。再用连续交叉处的导数 $-(16+o(1))/M^3$ 即得 (4)。
