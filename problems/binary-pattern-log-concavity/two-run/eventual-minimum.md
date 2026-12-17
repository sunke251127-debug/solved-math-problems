# 每个充分长的串长上，最坏位置在哪里？

[统一极值定理](envelope.md) · [逐行临界权重](eventual-targets.md) · [方向 IV 的变长展开](open-length.md) · [连续密度](envelope-shape.md) · [平局计算器](eventual_bound.py)

**Row minima.** For every fixed cutoff, minimum extra length and compact interval of nonnegative weights, we give all minimizers for each sufficiently long row. At most five exact candidates remain. A second, independent single crossing decides ties of the two column limits when weight zero is allowed.

**比较范围。** 这里优化每个充分长的有限行，允许模式长度与分数都变化。[一般大幂估计](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603)只提供渐近方法。最小点个数、舍入和平局选择需分别证明。[命题、来源与验证范围](../../../CONTRIBUTIONS.zh-CN.md#five)

## 1. 极限及全部候选

在[四方向](envelope.md)中固定 $P,K\ge1$ 和 $0\le l\le u<\infty$。给定串长 $n$，在所有方向、$p\ge P,\ z\in[l,u],\ k\ge K,\ b_{n,k}>0$ 上取 $G_{n,k}$ 的下确界 $M_n$。$p+2$ 是额外模式长度，$j$ 是不小于 $K$ 的最小奇数，$m=j+1$。沿用[奇数列](envelope-eventual.md)和[连续密度](envelope-shape.md)中的记号，令

$$
 Q=\frac{K+1}{K+2},\qquad T=\frac{u}{P^2},\qquad
 B_j(T)=\frac m{m+1}\left(1-\frac{mT^j}{A_j(T)^2}\right),
$$

$$
 h=h_P(u)=\min\left(1,\inf_{p\ge P,\ 0<x<1}H_p(x,u)\right).
$$

$u=0$ 时约定 $h=1$。等价地，在 $u\le B_P(8)$ 时 $h=1$，此后由 $B_P(8/h)=u$ 唯一确定。$h$ 在低于 1 后严格递减。

**定理。** 每个充分大的 $n$ 都取到最小值，且

$$
 \boxed{\displaystyle \lim_{n\to\infty} M_n = M=\min\{Q,\ B_j(T),\ h\}.}
 \tag{1}
$$

以下只保留等于 $M$ 的项，再按规则求出候选，**用原计数比较至多五个数就得到该行的精确最小值和所有取等情形**。每个胜出项的全部正指数拆分都取等。$u=0$ 时直接取方向 IV、$p=P,\ k=K,\ z=0$，无须比较。

### A. 奇数列

若 $B_j(T)=M$，只取方向 IV、$p=P,\ k=j,\ z=u$。它的值为

$$
 B_j(T)+(j+1-B_j(T))d_j(P,T)/n+O(n^{-2}).
$$

### B. 偶数列

$u>0$ 时，若 $Q=M$，则 $K$ 必为偶数。$h=Q$ 时删去本项。否则取方向 IV、$k=K$，再按以下规则选长度和权重。

* $l>0$ 时取 $z=l$，只比较 $p=\lfloor X\rfloor,\lceil X\rceil$，其中 $X=(2K l^K n)^{1/(2K+1)}$。若 $B_j(T)=Q$，则直接删去偶数列。
* $l=0$ 时取 $p=P$。令 $t_n$ 为 $G_{n,K}(P,P^2t)$ 关于 $t$ 的导数在 $[a_n/2,2a_n]$ 的唯一零点，其中 $a_n=(2/(Kn))^{1/(K-1)}$。取 $z=P^2 t_n$。这是一个多项式方程，$t_n/a_n\to1$。若 $B_j(T)=Q$，用第 3 节的严格比较，只需保留一项。

### C. 分数与串长成正比

若 $h=M$，则 $h<1$。取连续极小值为 $h$ 的每个整数 $p\ge P$，至多两个。只看**方向 I、权重 $u$**。以 $\alpha=k/n$ 为变量，沿用[逐行临界权重](eventual-targets.md)中 $F,C$ 的定义，这里固定 $\ell=\log u$。在该长度的唯一极小点 $\alpha_*$ 处计算

$$
 q_n=n\alpha_*-\frac{C_\alpha}{F_{\alpha\alpha}}.
$$

只比较 $k=\lfloor q_n\rfloor,\lceil q_n\rceil$。注意这里求固定权重的最小值，所以不含临界权重随 $n$ 移动的导数项。每个长度的最小值为

$$
 h+\frac{C_*}n+\frac{E_* - C_\alpha^2/(2F_{\alpha\alpha})
               +(F_{\alpha\alpha}/2)\operatorname{dist}(q_n,\mathbb Z)^2}{n^2}
        +O(n^{-3}),\qquad C_*<0.
$$

$E_*$ 是[同一展开](eventual-targets.md) (5) 的二阶系数。若有并列，包括密度与奇数列并列，都按实际值比较。式 (1) 允许负数，权重没有预设上界。

## 2. 证明

**极限与定位。** 方向 IV、$p=P,z=u$ 给出奇数项。若 $K$ 为偶数，取 $p\to\infty,\ p=o(n)$ 给出 $Q$，若 $K$ 为奇数则 $B_j(T)\le Q$。当 $h<1$，在相应触点取 $k$ 最接近 $n\alpha_*$ 给出密度项。这些选择对每个充分大的 $n$ 都有效。反过来，对任意 $\eta<M$，[逐行临界权重定理](eventual-targets.md)给出充分大 $n$ 上共同的严格下界，故得到 (1)。

取一列趋于 (1) 的允许位置。若 $k\to\infty$，由[大列下界](envelope-tail.md)和[逐行判据第 3 节](eventual-targets.md)，只可能有 $h=M,\ z\to u$，且 $p$ 最终是指定的至多两个值，$\alpha$ 趋于相应内点。若 $k$ 有界，固定 $k$ 和方向取子列。$p/n$ 离开零且 $p$ 无界的部分有严格极限余量，见[有限归约第 3 节](envelope-effective.md)。$p=o(n)$ 时只需比较列极限。按[极值序列第 2 节](envelope-extremizers.md)逐项排除，前三个方向均不可能。该页对列极限的比较对任意有限权重成立，唯一的偶行等号例外有更小的奇数项。故当 $u>0$ 时只可能是 A 中的 $p=P,\ z\to u$ 或 B 中的 $z/p^2\to0$。当 $u=0$ 时只能是 IV、$k=K$。

**取到与局部最小点。** 上述定位可以用趋于 (1) 的任意序列，故对一个固定小邻域之外有一致余量。否则取余量趋零的反例子列。A、B 中保留的分数有界，充分大 $n$ 时仅用单格的计数就为正，这一点对 $p\ge P$ 一致，因为每个单格均可取代价 1。C 在正权重内点邻域，所有相邻列都在支撑中。各邻域可取闭的，固定 $n$ 后只涉及有限组分数和模式长度，因为 $p>n$ 没有额外命中。故即使在 $z=0$ 有些高分中心消失，最小值也一定取得。

A 中极限关于 $z$ 在 $u>0$ 的导数严格为负。计数为固定多项式，导数也一致收敛，故最终取 $u$。若 $u=0$，展开首项给出 $n(G-Q)=(K+1-Q)(p+2)+O_K(p^2/n)$，对 $p=o(n)$ 一致，所以唯一最优长度为 $p=P$。

B 中[变长模式证明第 6、7 节](open-length.md)的局部计算仍适用。具体地，令 $a=K+1-Q$，则

$$
 (G-Q)/a=(1+o(1))\big((z/p^2)^K+(p+2)/n\big)
$$

在 $z/p^2\to0,\ p=o(n)$ 时成立。对于 $l>0$，取 $z=l,p$ 最接近 $X$，得到 $O(X/n)$，故任何最小点有 $p\asymp X$。令 $p=Xv$，将左侧乘 $n/X$ 后在该紧集上按 $C^2$ 趋于 $v+(z/l)^K/(2Kv^{2K})$。对 $z$ 导数严格为正，故最终取 $l$。相对极小点满足 $v=1+O(X^{-2})$，因为 $X^{-1}$ 阶只有与 $v$ 无关的 $2/X$。严格凸性及最近整数比较给出两个候选。首个修正为正且量级为 $X/n$，遇到 A 的 $O(1/n)$ 修正即被排除。

对于 $l=0$，取 $p=P,z=0$ 已有 $O(1/n)$，故最优 $p$ 有界且 $z\to0$。正的一阶项迫使 $p=P$。按 $t=z/P^2$ 求导，除以 $a$ 后得到
$Kt^{K-1}(1+O(t))+(-2+O(t))/n+O(n^{-2})$。
故零点必在所列区间内，导数在两端异号，且二阶导数在此区间严格为正，给出唯一极小点。这些估计只在 $t\to0$ 使用，原局部展开中固定上界 $9/2$ 可换为任意给定有限上界。

C 中由[带参数展开](eventual-targets.md) (5) 的负权重导数和严格方向比较，最终恰为 $z=u$、方向 I。与最邻近 $n\alpha_*$ 的整数比较后有 $k-n\alpha_*=O(1)$，对二次项配方即得所列公式。因 $C_*<0$，若 C 和 B 打平则必删去 B。至此候选总数至多为 $1+2\cdot2=5$。

## 3. 允许零权重时，两列平局也只切换一次

设 $K$ 为正偶数，$m=K+2$，$l=0,\ u>0$，两列极限打平，即

$$
 A_{m-1}(T)^2=m^3 T^{m-1}.
 \tag{2}
$$

它与普通对数凹临界方程相差一个 $m^2$ 的因子。以下判断两列的胜负。若 $h>Q$，它也直接给出全局胜者。若 $h\le Q$，还须按第 1 节与 C 比较。

记 $x=(1+4T)^{-1/2},\ q=\sqrt{1+(1-x^2)/m^3}$，定义

$$
 \Psi_m=m-3+\frac1m-\frac{m(m-1)}{m+1}xq-\frac{2}{m+1}x^2 .
 \tag{3}
$$

**平局定理。** 对每个 $P$，存在唯一的正偶数 $K_*(P)$。在两列的极限相等且下端权重为零时，$K<K_*(P)$ 最终选偶数列，$K\ge K_*(P)$ 最终选奇数列。这里 $K$ 仅取偶数，并有

$$
 K_*(P)=\min\{K\ge2:\ K\ {\rm even},\ \Psi_{K+2}>P\},
 \qquad K_*(P)=P+\tfrac32\log P+O(1).
$$

| $P$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 100 | 1000 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $K_*(P)$ | 6 | 6 | 8 | 10 | 10 | 12 | 12 | 14 | 16 | 16 | 110 | 1014 |

这把[有界权重下逐一检验的 14 组平局](open-length.md)推广到无上界的 $P,K,T$。它与普通严格对数凹性的[端点分界 $J(P)$](envelope-eventual.md)解决不同问题，前者近似线性增长，后者指数增长。

**一阶比较。** 写 $T=(2\sinh s)^{-2}$。由 (2)，$\sinh(ms)=m^{3/2}\cosh s$，故 $q=\coth(ms)$。由[一阶公式](envelope-eventual.md) (8)，

$$
 d_{m-1}=P+1+\frac{(m^3-m^2)xq+2mx^2}{m^3+1}.
$$

将 A 的值减去 B 中优化后的值，其 $1/n$ 系数为
$(m-Q)d_{m-1}-(m-1-Q)(P+2)=P-\Psi_m$。

**严格单调。** 方程 $\sinh(ms)/\cosh s=m^{3/2}$ 的左侧随 $s$ 严格递增。固定解 $s=s_m$ 时，$ms>\operatorname{arsinh}(m^{3/2})>3/2$，所以

$$
 \frac{\sinh((m+2)s)}{\sinh(ms)}>e^{2s}>
 \left(1+\frac2m\right)^{3/2}.
$$

故 $s_{m+2}<s_m$，$x$ 严格递减，$xq$ 也严格递减，因为 $x^2(1+(1-x^2)/m^3)$ 随 $x^2\in(0,1)$ 递增、随 $m$ 递减。又有 $0<xq<1$。在 (3) 中从 $m$ 到 $m+2$，前三项之和增加 $2-2/(m(m+2))$，而 $xq$ 前面的正系数只增加 $2-4/((m+1)(m+3))$，严格小于前者。最后一个扣除量也严格减小，故 $\Psi_m$ 严格递增。

**排除整数相等。** 令 $w=1/T$，$R(w)=w^{(m-2)/2}A_{m-1}(1/w)$。由 $wR(w)^2=m^3$ 的唯一实根性及首一整系数性质，仍只须排除正整数 $w$。$m=4,6,8$ 时根分别在 $(2,3),(1,2),(1,2)$。$m=10$ 时 $R(1)=55$，平方已超过 $10^3$，以后每两步 $R(1)$ 至少翻倍，$(m+2)^3/m^3<4$。因此 $w$ 及 $x^2=w/(w+4)$ 都不满足一次或二次有理方程。若 $P=\Psi_m$，令 $y=x^2$，移项平方给出

$$
 \big((m+1)(m(m-3-P)+1)-2my\big)^2=m(m-1)^2y(m^3+1-y).
$$

这是非零二次式，矛盾。由此永远不需二阶判定。

最后，$\sinh(ms)=m^{3/2}\cosh s$ 和 $s_m$ 递减先给出 $s=O(\log m/m)$，再代回得
$m x q=\tfrac32\log m+\log2+O((\log m)^3/m^2)$。故 $\Psi_m=m-3-\tfrac32\log m-\log2+O(\log m/m)$，给出无界性与所列分界点渐近式。

## 4. 复算

在本目录运行 `python3 eventual_bound.py 1000 --first-odd-tie` 得 1014。[精确计算器](eventual_bound.py)用与[普通判据](envelope-eventual.md)相同的外向二进区间计算，改用 (2) 的因子 $m^3$。平方前先判断左侧括号为正，再比较两边，因括号随 $y$ 递减、右侧随 $y$ 递增而可严格夹住。[独立测试](verify_eventual.py)另用有限求和、均值及相邻列之差复算。这里的逐行最小点、平局分界和密度比较使用解析证明。普通判据的 [Lean 分界定理](../Lean/Patterns/EventualSwitch.lean)对应另一条序列。
