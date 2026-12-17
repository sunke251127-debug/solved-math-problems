# 任意目标间隙的逐行临界权重

[普通严格对数凹性](envelope-eventual.md) · [每行最小值及全部候选](eventual-minimum.md) · [要求所有串长时的判据](envelope.md) · [连续密度](envelope-shape.md)

**Quantitative version.** At any fixed score cutoff and target, the admissible nonnegative weights for each sufficiently long row form an initial interval. Apart from the two degenerate target regimes, its endpoint is the smallest of at most five roots. These come from the first retained odd column and at most two scores near each of at most two interior density minima. A polynomial sign test settles equality for eventual strict bounds.

## 1. 两个临界权重

沿用[上一页](envelope-eventual.md)的四个方向、$P,K,j,m,A_i,Q_i,B_j$，其中 $m=j+1$，$Q_i=(i+1)/(i+2)$。记 $\mathcal L_n(z,\eta)$ 表示方向、拆分、$p\ge P$、$k\ge K$ 全部允许的正支撑中心都满足 $G_{n,k}>\eta$。**固定任意 $P,K\ge1$ 和有限实数 $\eta$**。这里的充分大起点可以依赖三者，不依赖于 $z$。

先取 $\eta\le Q_K$ 且 $\eta<Q_j$。定义两个端点。

* **奇数列。** 令 $U=P^2 t$，其中 $B_j(t)=\eta$，即
  $m t^j=(1-\eta/Q_j)A_j(t)^2$。正根唯一。
* **连续密度。** 若 $\eta\le0$，令 $B=+\infty$。若 $\eta>0$，令 $B=B_P(8/\eta)$，即[连续极值定理](envelope-shape.md)给出的首次存在 $p\ge P,\ 0<x<1$ 使 $H_p(x,z)\le\eta$ 的权重。达到 $B$ 的整数 $p$ 至多两个。$B$ 以上总有严格反例密度。

置 $W=\min(U,B)$。对第一项的方向 IV、$p=P$，令 $b_i=b_{n,i}$，写

$$
 T_n(z;\eta)=(m-\eta)b_j(z)^2-m b_{j-1}(z)b_{j+1}(z).
 \tag{1}
$$

用[移位公式](envelope-eventual.md) (3) 去掉二项式截断，得到对充分大 $n$ 恒等的多项式。记 $S$ 为 **$T_n(U;\eta)$ 关于 $n$ 的最高非零系数的符号**，恒等于零时记为 0。这里必须先代入 $U$ 并合并同次幂。$(1)$ 只需查看至多 $2m+1$ 个系数。

**定理。** 对任意 $0\le l\le u<\infty$，

$$
 \boxed{\displaystyle
 \big[\exists N\ \forall n\ge N\ \forall z\in[l,u],\ \mathcal L_n(z,\eta)\big]
 \ \Longleftrightarrow\
 \big[u<W\ \text{或}\ (u=U<B\ \text{且}\ S=+1)\big].}
 \tag{2}
$$

若右侧不成立，则每个充分大串长在 $z=u$ 都有 $G\le\eta$。仅当 $u=U<B,\ S=0$ 才须允许等号反例。对 $\eta=0$，[上一页](envelope-eventual.md)已证明 $S$ 永远不为零，且 $S=+1$ 恰当且仅当 $j<J(P)$。

另外两种情形为

* $\eta>Q_K$ 时，充分大的每一行都没有通过的权重。
* $\eta=Q_K$ 且 $K$ 为奇数时，只有 $u=0$ 满足 (2) 左侧。此时 $j=K$，每个充分大的 $n$ 仍有一个正的逐行端点，它趋于零。

## 2. 每一行至多比较五个正根

在非退化情形 $\eta\le Q_K,\ \eta<Q_j$，对每个充分大的 $n$，

$$
 \mathcal L_n(z,\eta)\ \Longleftrightarrow\ 0\le z<R_n .
$$

$R_n$ 由下列规则得到。哪一项给出了最小根，哪一项就在根处取等。并列全部保留。根之上有严格反例。

1. 若 $U\le B$，取 (1) 的唯一正根 $R_{0,n}$。记 $t=U/P^2,\ f_i=tA_i'/A_i$ 和 $d_j$ 如[一阶公式](envelope-eventual.md) (7)。则
   $$
   R_{0,n}=U+\frac{U(m-\eta)d_j}{(Q_j-\eta)(j-2 f_j)n}+O(n^{-2}).
   \tag{3}
   $$
2. 若 $B\le U$，对在 $B$ 取到的每个整数 $p$，只看**方向 I** 即 $10$ 配 $0^a1^b$。在以下两个整数分数上，各取 $G_{n,k}(z)=\eta$ 在 $|\log z-\log B|<n^{-1/2}$ 中的唯一根。若两整数相同只算一次。

为说明选分规则，令 $\alpha=k/n,\ \ell=\log z$，用 $\mu(x,z)=1/\alpha$ 解出半径 $x$。记

$$
 F(\alpha,\ell)=H_p(x,z),\qquad
 C(\alpha,\ell)=\mathcal C_{\rm I}(1/\alpha,\ell)/\alpha,
$$

其中 $\mathcal C$ 是[内点展开](density-onset.md) (3) 至 (5) 中按 $1/k$ 的系数。各导数均在该 $p$ 对应的触点 $(\alpha_*,\ell_*)=(1/\mu(x_*,B),\log B)$ 处取，$F=\eta,\ F_\alpha=0,\ F_{\alpha\alpha}>0,\ F_\ell<0$。令

$$
 a=-C/F_\ell<0,\qquad
 q_n=n\alpha_*-\frac{C_\alpha+aF_{\alpha\ell}}{F_{\alpha\alpha}} .
$$

取 $k=\lfloor q_n\rfloor,\lceil q_n\rceil$。这两根都满足

$$
 \log R_{p,k,n}=\log B+a/n+O(n^{-2}).
 \tag{4}
$$

$U=B$ 时必须比较两类根。此时至少一个密度根严格低于 $B$。式 (3) 的 $d_j$ 可以为零，(1) 中的有限系数检验依然适用。

## 3. 排除其余参数

以下把 $z$ 暂限于 $[0,U+1]$。当 $k$ 有界、$n\to\infty$ 时，先取子列固定方向及分数。用[极值序列第 2 节](envelope-extremizers.md)的列极限比较及[有限归约第 3 节](envelope-effective.md)。对趋于 $[0,W]$ 的权重，若 $\limsup G\le\eta$，则只有两种可能。

* 奇数列 IV、$p=P,k=j,\ z\to U$，要求 $U=W$。
* $\eta=Q_K$、$K$ 偶、方向 IV、$k=K$、$z/p^2\to0$。这一种最终严格大于 $\eta$。

说明第二种可能的严格性和边界。前三个方向的奇数行指标有额外正余量，偶数行指标若要达到 $Q_K$，由[偶行等号检查](envelope-extremizers.md)只余 $P=p=1,\ K=2,\ z=2/3$。但该点 $B_3(2/3)<Q_2$，故 $U<2/3$，矛盾。若 $p/n$ 不趋于零而 $p$ 无界，沿相应子列有严格的极限余量。若 $p=o(n)$，对 IV 用[变长模式展开](open-length.md) (6)。它在任意固定紧权重区间上仍成立，因归一化后是关于 $p/n,1/p,t$ 的解析函数，$A_i(t)>0$。此时偶数列极限 $\ge Q_K$，一阶项中 $d_K=p+2+o(1)$，$O(p^2/n^2)$ 的余项不足以抵消它。固定 $p,\ z\to0$ 时同理。此论证在 $z\to W$ 的两侧均适用。

若 $k\to\infty$，则 $z\le1$ 的部分由[全长界](uniform.md)一致给出 $G\ge1-o(1)$。对 $z\ge1$，由[大列下界](envelope-tail.md)和[连续极值定理](envelope-shape.md)，$z\to z_*<B$ 时有严格余量。若 $z\to B\le U$，只能是达到 $B$ 的至多两个 $p$。因为 $p\ge10\sqrt{U+1}$ 时各密度大于 1，剩余有限组有连续的密度最小值。固定其中一个 $p$ 后也只能有 $\alpha\to\alpha_*$。确实，[高分端和低分端](density-onset.md)的极限下界至少为 1，内部由连续极小点的唯一性得到。这里 $\eta\le Q_K<1$，使两个端点与目标之间有固定正差。

以上序列论证保证，选定所需的小邻域后，其他参数在全部 $0\le z\le W+\epsilon$ 上最终都严格通过，某个 $\epsilon>0$ 可固定。否则令 $\epsilon\downarrow0$ 即得到前述反例子列。若 $\eta=Q_K$，可能靠近第二种有界列情形，但其最终严格性已经单独证明。

## 4. 临界位置的比较

**固定奇数列。** 在 (1) 中除以 $P^{2j}n^{2m}/(m!)^2$，令 $z=P^2t$，逐系数极限为

$$
 (Q_j-\eta)A_j(t)^2-Q_jm t^j .
$$

因此充分大 $n$ 的多项式恰好只有最高次项为负。和[普通判据](envelope-eventual.md)一样，正根唯一且全半轴由它分为两段。$dB_j(z/P^2)/dz$ 在 $U$ 等于 $-(Q_j-\eta)(j-2 f_j)/U<0$，故得到 (3)。当 $U<B$ 时，根在 $U$ 的哪一侧由 (1) 的最终符号精确决定。

**内部密度。** 由[带参数展开](envelope-saddle.md)第 4 节，在固定触点的小邻域，对任一方向 $c$ 一致有

$$
 G_{n,k}=F(\alpha,\ell)+C_c(\alpha,\ell)/n+E_c(\alpha,\ell)/n^2+O(n^{-3}).
 \tag{5}
$$

其中 $C_c=\mathcal C_c/\alpha,\ E_c=\mathcal E_c/\alpha^2$。各显式系数光滑，固定 $n,k$ 时对 $\ell$ 求一次导数也成立。这里以及下文均不对整数指标求导。[内点符号证书](density-onset.md) (6) 给出 $C_{\rm I}<0$，而[方向比较](envelope-finite.md)第 2 节给出 $C_{\rm I}<C_c$ 对其余三者成立。$k$ 在内点紧邻域时所有相邻计数均有支撑。收小邻域后，各个间隙都对 $\ell$ 严格递减，且同一分数上 I 严格最小。

记 (5) 中去掉余项的部分为 $F+C/n+E/n^2$。对 $\ell$ 解它等于 $\eta$，所得光滑函数可以在 $\alpha_*$ 附近写为

$$
 L(\alpha)+a(\alpha)/n+b(\alpha)/n^2+O(n^{-3}),
$$

其中 $F(\alpha,L(\alpha))=\eta$，$a(\alpha)=-C(\alpha,L(\alpha))/F_\ell(\alpha,L(\alpha))$。因为 $F_\ell$ 严格为负且隔离于零，由中值定理，真实整数位置的对数根也有上述展开及一致余项。在触点 $L'=0,\ L''=-F_{\alpha\alpha}/F_\ell>0$，$a'=-(C_\alpha+aF_{\alpha\ell})/F_\ell$。

与最靠近 $n\alpha_*$ 的整数比较，任何最小根都满足
$|\alpha-\alpha_*|^2=O(|\alpha-\alpha_*|/n+n^{-2})$，故 $k-n\alpha_*=O(1)$。配方后根的二次损失为
$L''(k-q_n)^2/(2n^2)$，其余与 $k$ 有关的项共 $O(n^{-3})$。因此所有最小根都在列出的两个整数中，二者均满足 (4)。这也证明了所用邻域内的半直线判定。

若 $U\le B$，所有再大的权重均由方向 IV 排除。若 $B<U$，还要排除 $B+\epsilon\le z\le U+1$。对每个这样的 $z$ 有某个固定 $p$ 和内部密度给出 $H<\eta$。取 $k$ 为离 $n/\mu$ 最近的整数，(5) 的内点极限在该权重的小邻域仍给出严格反例。紧性给出有限覆盖，故所有充分大 $n$ 一致成立。$z>U+1$ 则由奇数列的多项式排除。这样也证明了 (2)。

## 5. 退化目标也有逐行结论

若 $\eta>Q_K$，取一个足够大的固定 $p$，在任意预先给定的有界权重区间内，IV 的 $k=K$ 列极限一致接近 $Q_K$，因而能一致严格低于 $\eta$。先把这个区间取到[普通严格对数凹端点](envelope-eventual.md)加 1。区间外的所有权重在充分大 $n$ 上都有 $G<0$，故无解。

若 $\eta=Q_K$ 且 $K=j$ 为奇数，则充分大 $n$ 仍有
$\mathcal L_n(z,\eta)\Longleftrightarrow 0\le z<R_n$，其中 $R_n$ 是 (1) 唯一正根，且

$$
 R_n=P^2\left(\frac{P+2}{n}\right)^{1/j}
       \left(1+O(n^{-1/j})\right).
$$

事实上，对 IV、$p=P$，(1) 的归一化极限只剩 $-Q_jm t^j$，其余各系数为 $O(1/n)$，常数项由[一阶公式](envelope-eventual.md) (7) 得到 $Q_jm(P+2)/n+O(n^{-2})$。令 $t=b n^{-1/j}$，再乘以 $n/(Q_jm)$，则在有界 $b$ 区间上函数和导数以 $O(n^{-1/j})$ 的误差趋于 $P+2-b^j$ 及其导数。其正根简单。$b$ 足够大时，最高次负项一致压过其他项，因为换元后各系数有界，最高次系数趋于 $-1$。这给出全半轴唯一性和所列根式。

余下只须对 $0\le z\le R_n$ 证明其他中心最终严格。此时 $z\to0$。和第 3 节一样，唯一须进一步比较的是 IV、$k=K,\ p>P,\ p=o(n)$。写 $a_K=K+1-Q_K$，由一阶展开

$$
 \frac{G_{n,K}-Q_K}{a_K}
 =\frac{p+2}{n}-(z/p^2)^K
       +o\left(\frac{p+2}{n}\right).
$$

因为 $(z/p^2)^K\le(P/p)^{2K}(P+2+o(1))/n$，而 $p\ge P+1$，故严格为正。这样覆盖全部实目标。

## 6. 一阶系数何时需要进一步检验

对同一奇数列，$d_j(P,t)$ 随 $t$ 从 0 增至无穷严格递减，从 $P+2$ 趋于 $P-j$。所以 $P\ge j$ 时在 $U<B$ 处总允许等号，而 $P<j$ 时**至多一个目标**需要用高阶系数。

证明沿用[双曲函数式](envelope-eventual.md) (8)。写
$x=\tanh s,\ q=\coth(ms),\ V=(q^2-1)/(q^2-x^2)$，则

$$
 d_j=P+1+xq-(Vxq)(m^2+1-2mx/q).
$$

$xq$ 随 $s$ 严格递增，由 $\sinh(2ms)>m\sinh(2s)$ 即得。最后一个括号为正且严格递减。又有

$$
 Vxq=\frac{\sinh(2s)\coth(ms)}{2\cosh((m+1)s)\cosh((m-1)s)} .
$$

其对数导数为
$2\coth(2s)-2m/\sinh(2ms)-(m+1)\tanh((m+1)s)-(m-1)\tanh((m-1)s)$。
由 $a\coth a$ 严格递增、$a/\sinh a$ 严格递减，前两项之和小于
$(m+1)\coth((m+1)s)-2(m+1)/\sinh(2(m+1)s)=(m+1)\tanh((m+1)s)$。故 $Vxq$ 严格递减。于是 $d_j$ 对 $s$ 严格递增，对 $t$ 严格递减。两端直接取极限即得。$P=1,j=3$ 时这个例外正是[临界四次式的正根](envelope-endpoint.md)，此处对应负目标。

**证明范围。** 逐行候选定理采用上述解析证明和已链接的连续密度区间证书。固定列的一阶极限、奇数列同奇偶次序及普通对数凹判据的分界点已在 [Lean](../Lean/Patterns/EventualSwitch.lean) 中证明。这里不把一般目标的密度比较、统一起点或取整步骤计作已形式化结果。
