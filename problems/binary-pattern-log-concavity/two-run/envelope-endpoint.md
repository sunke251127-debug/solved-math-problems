# 跨模式长度的最佳常数与精确权重端点

[结论总览](envelope.md) · [两项公式](envelope-exact.md) · [有限最优串长](envelope-steps.md) · [插入估计](endpoint-insertion.md) · [整数证书](verify_envelope_endpoint.py) · [计算器](sharp_bound.py)

**Sharp endpoint.** Let $\zeta$ be the positive root of $4z^4-10z^3-30z^2-16z-3$. At an arbitrary activity $z\ge0$, every finite supported score strictly exceeds its own column limit if and only if $z\le\zeta$. This is also the exact range on which the two-candidate infimum works simultaneously for all minimum pattern lengths and all score cutoffs. Above the root, score 3 of $10$ paired with $100$ or $110$ approaches its limit from below. We classify all cutoffs through $z=9/2$, including the exceptional finite minimizers.

**比较范围。** 第三列展开给出必要性，正根处的一阶项消失。第 1 节的充分性要证明包括该点在内的所有有限中心严格比较，另用插入估计和整数证书。[展开与符号](PRIOR_ART.md#critical)。[命题、来源与验证范围](../../../CONTRIBUTIONS.zh-CN.md#endpoint)

**Contribution.** The [third-column calculation](review.md#r1) gives the necessary quartic. At the root its next term controls only sufficiently large lengths in that column. The insertion and separation arguments below prove sufficiency for every supported finite center, including the endpoint. [中文对照](review.zh-CN.md#r1)

## 1. 一个四次方程给出最大适用范围

长度为 $n$ 的二进制串末位固定为 1。计分时把基本模式和额外模式的出现次数相加，允许重叠。额外模式出现 $m$ 次的串权重为 $z^m$，约定 $0^0=1$。令 $b_{n,k}$ 是恰得 $k$ 分的总权重。取 $a,b\ge1,\ p=a+b-2\ge1$。下表沿用[四方向的字面计数公式](pattern-families.md)。

| 方向 | 基本模式 | 额外模式 | $\epsilon$ | $\rho$ | $d$ |
|---|---|---|---:|---:|---:|
| I | $10$ | $0^a1^b$ | 1 | 1 | 0 |
| II | $01$ | $1^a0^b$ | 1 | 0 | 0 |
| III | $01$ | $0^a1^b$ | 0 | 0 | 0 |
| IV | $10$ | $1^a0^b$ | 0 | 0 | 1 |

对 $n,k\ge1,\ b_{n,k}>0$，记
$$
 G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),
 \qquad g_k=\lim_{n\to\infty}G_{n,k}.
$$
$g_k$ 保持方向、$p,z,k$ 固定。给定 $P,K\ge1$，在四个方向、全部 $p\ge P,\ k\ge K$ 及上述有限位置上取下确界 $\Gamma_{P,K}(z)$。设 $j$ 是不小于 $K$ 的最小奇数，定义
$$
 C_0=1,\quad C_1=P,\quad C_{i+2}=P C_{i+1}+zC_i,\qquad Q_i=\frac{i+1}{i+2},
$$
$$
 D(P,z,K)=\min\left\{Q_K,\ Q_j\left(1-\frac{(j+1)z^j}{C_j^2}\right)\right\}.
$$
[本项目的列极限定理](envelope-exact.md)对**每个** $z\ge0$ 给出 $\inf g_k=D(P,z,K)$。因此总有 $\Gamma_{P,K}(z)\le D(P,z,K)$。要得到等号，尚须控制全部有限串长。

**定理 1（精确端点）。** 令
$$
 F(z)=4z^4-10z^3-30z^2-16z-3,\qquad
 F(\zeta)=0,\quad 4.413436023838113<\zeta<4.413436023838114 .
$$
$\zeta$ 是唯一正根。对任意实数 $z\ge0$，以下三个条件等价。

1. $z\le\zeta$。
2. 对每一个方向、模式长度、拆分、正列号和支持串长，都有 **$G_{n,k}>g_k$**。
3. 对所有 $P,K\ge1$ 都有 **$\Gamma_{P,K}(z)=D(P,z,K)$**。

即使只问第 3 项中 $P=1,\ K=3$ 的等式，也得到相同的充要条件。$K=2$ 亦然。任意删除有限个初始串长，这些等价关系仍成立。

第 2 项更强的用处在于可任意挑选列。只要每个被选的方向、模式、权重和分数都保留无界的串长子集，且各权重都不超过 $\zeta$，在任意这样的非空集合上都有 $\inf G=\inf g$，有限位置不取等。下界逐点成立，反向沿任一固定列的保留子列取极限即可。特别地，若允许权重在 $[0,z]$ 内同时变化，$z\le\zeta$ 时仍得 $D(P,z,K)$。

**定理 2（全部截断，$0\le z\le9/2$）。** 在整个闭区间上，除了
$$
              P=1,\quad K\in\{2,3\},\quad \zeta<z\le9/2                 \tag{1}
$$
以外，$\Gamma_{P,K}(z)=D(P,z,K)$，每个有限位置严格更大。(1) 中 $\Gamma_{P,K}(z)<D(P,z,K)<-2$，且最小值取到。唯一可能的模式是 $10$ 配 $100$ 或 $110$，得分 3。最优串长是[六次式的唯一正根](envelope-steps.md)向上取整再加 6，若根本身是整数，下一串长也同样最优。这里保留所有串长。[权重区间与逼近序列定理](envelope-extremizers.md)把结论推广到任意无界的串长子集和任意 $[l,u]\subseteq[0,9/2]$。只需取权重 $u$，例外时比较转折点两侧至多两个保留串长。

| $P$ | $K$ | $z$ | $\Gamma_{P,K}(z)$ | 如何达到或逼近 |
|---:|---:|---:|---:|---|
| 2 | 2 | $9/2$ | $623/1690$ | $p=2,\ k=3,\ n\to\infty$ |
| 1 | 7 | $9/2$ | $881431/6372450$ | $p=1,\ k=7,\ n\to\infty$ |
| 4 | 10 | $9/2$ | $11/12$ | $k=10$，先令 $n\to\infty$，再令 $p\to\infty$ |
| 1 | 2 或 3 | $9/2$ | $-125649346850/59373120667$ | $p=1,\ k=3,\ n=283$ |

表中均用方向 IV。对**任意非负目标** $\eta$，当 $0\le z\le9/2$ 时，两项非严格比较就判定所有有限位置的严格不等式，
$$
 \boxed{\quad [\,\text{全部允许位置都有 }G_{n,k}>\eta\,]\ \Longleftrightarrow\
 \eta\le Q_K\quad\text{且}\quad
 (j+1)z^j\le (1-\eta/Q_j)C_j^2 .\quad}                               \tag{2}
$$
因为在例外 (1) 中两项比较已经失效。其余情形在 $\eta=D$ 时也严格。任意删除有限个起始串长，或允许所有 $0\le u\le z$ 的权重，(2) 不变。若右端不成立，固定列极限的下确界已经严格低于目标。若成立，用 $z^j/C_j^2$ 的单调性即可。

当 $\eta>Q_K$，所有非负权重都不合格。若 $0\le\eta\le Q_K$，第二个条件的等号有唯一的非负根，因为 $z^j/C_j^2$ 从零严格增加到无穷。该根若不超过 $9/2$，就给出了**所有**非负权重上的精确端点，含等号。若根更大，超过 $9/2$ 的部分在这里仅作必要条件。这扩展了[小目标判据](envelope-low.md)。若目标为负数，可直接用定理 2，(1) 中必须严格小于最优值，其余可等于最优值。

## 2. 两个定理的归约

下面证明 $1\le z\le9/2$ 时，除方向 IV、$p=1,\ k=3,\ z>\zeta$ 以外，所有位置均有 $G_{n,k}>g_k$。$0\le z\le1$ 已有[从字面计数出发的 Lean 证明](uniform.md)。

先说明为何这足够。若 $z\le\zeta$，由逐列不等式和 $\inf g_k=D$ 得到定理 1 中的两个推论。若 $z>\zeta$，**不设上限**，方向 IV、$p=1,k=3$ 的极限为
$$
 g_3=\frac45\left(1-\frac{4z^3}{(1+2z)^2}\right).
$$
令 $x=n-6$。[相邻差的分子](envelope-steps.md)关于 $x$ 的六次项为 $(2z+1)F(z)x^6$。此恒等式对全部正权重成立。因 $F(z)>0$，从某个串长起，差分严格为正。故 $G_{n,3}$ 终将从下方严格递增趋于 $g_3$。又 $g_3$ 随 $z$ 严格下降，在 $22/5$ 已小于 $-2$。因此对 $P=1,\ K=2,3$，$g_3=D$，有限位置使等式失效。这就给出定理 1 的全部逆向结论，参见 [Lean 证明](../Lean/Patterns/EndpointQuartic.lean)。

对定理 2，若包含这一例外列且 $K=2,3$，用[有限最优串长定理](envelope-steps.md)。若 $K=1$，例外列的全部值大于 $-4$，见[小目标证明第 5 节](envelope-low.md)，但 $D(1,z,1)=2(1-2z)/3<-5$。因此该列不影响答案。

## 3. 逐列主不等式

固定方向，写 $N=n-\epsilon,\ r=k+\rho,\ s=k+d$。取
$$
 U=x+\cdots+x^p,\quad V=x^p,\quad L=x/(1-x),\quad
 H_{-1}=0,\quad H_0=1,\quad H_{i+1}=UH_i+zVH_{i-1},\quad
 W_i=H_i+\epsilon H_{i-1}.
$$
令 $A_i=W_i(1)$，则 $A_0=1,\ A_1=p+\epsilon$，递推和 $C_i$ 相同但系数用 $p$。令 $f_l=\binom{N-l}s_+$，上标不足时为零，并记
$$
 M(i,v)=\sum_l[x^l]W_i\binom{N-l}v_+,\quad B_i=M(i,s+i-r),\quad
 R=\frac{B_{r-1}B_{r+1}}{B_r^2},\quad R_*=\frac{M(r-1,s)M(r+1,s)}{B_r^2}.
$$
由游程计数 $B_{r+i}=b_{n,k+i}$，$i=-1,0,1$。要证的正是
$$
 \boxed{\displaystyle \frac{s+1}s R <
 \frac{A_{r-1}A_{r+1}}{A_r^2}=1-\frac{\Delta_r}{A_r^2},\qquad
 \Delta_r=(-z)^{r-1}\big(\epsilon(p+1)-z\big).}                       \tag{3}
$$
等号部分由递推得到。固定列时 $M(r,s)\sim A_r N^s/s!$，于是 $g_k=(k+1)(1+s\Delta_r/A_r^2)/(s+1)$，(3) 等价于 $G_{n,k}>g_k$。任一相邻列为零时 (3) 立即成立。

按下表分界。第 4 至 6 节处理 $r\ge r_0$，第 7 节处理其余各列。表中阈值只用于证明，与问题的截断 $K$ 无关。

| $p$ | 1 | 2 | 3 | 4 | 5 | $\ge6$ |
|---|---:|---:|---:|---:|---:|---:|
| $r_0$ | 45 | 25 | 17 | 15 | 11 | 9 |

## 4. 斜线比较的余量

设 $r\ge r_0$，两个相邻列都正。以下先给出最重要的有限长度增益，
$$
 \frac{s+1}{s}R\ \le\ (1-\delta/N)R_*,\qquad
 \delta=\begin{cases}
 1 &p=1,\\
 1/2 &p=2,\\
 3/(100(p+1)) &p\ge3 .
 \end{cases}                                                       \tag{4}
$$
$p=1$ 时实际可把 $1-\delta/N$ 换成 $e/(e+1)$，其中 $e=N-s-\lceil(r-\epsilon)/2\rceil$。

**行方向的次序。** 用 $X\preceq Y$ 表示 $X_iY_j\ge X_jY_i$ 对 $i<j$ 成立。由[分离证明第 1、2 节](envelope-separation.md)，对 $i\le s$ 有 $H_i/(1-x)^{s+1}$ 对数凹，从而
$$
 \frac{W_i}{(1-x)^{s+1}}\preceq\frac{W_{i+1}}{(1-x)^{s+1}} .
$$
下面在 $i=r$ 也用这条比较。当 $r=s+1$ 时只需补上 $L^rH_r$ 对数凹，递推证明就可推进一步。对 $p\ge3$ 见[插入证明第 2 节](endpoint-insertion.md)。$p=1$ 的 $H_i$ 已对数凹。对于 $p=2$，每个路径因子 $L^2(U^2+aV)$ 在 $a\ge0$ 上均对数凹，见[小目标证明第 3 节](envelope-low.md)。所以在 $p=1,2$ 时，分母幂为 $s$ 的左侧比较也可推进到 $i=r-1$。

**$p=1,2$。** 由左右两次次序比较和[行多项式证明](weighted-kernel.md)第 4.1 节，便有 (4)。说明一下权重范围。正邻列给出 $N\ge\deg W_r$。$p=1$ 时路径匹配的边权为 $\epsilon,z,\ldots,z$，非负即足以使用实根性和 Newton 不等式。$p=2$ 时三对角矩阵的非对角部分为实反对称矩阵，非实特征值实部在 $[0,1/2]$，这也只需要 $z\ge0$。该节的卷积结论给出因子 $1-1/(N-m_r+l-s+1)$，其中 $m_r=r-\epsilon,\ l\le(r+1)/2$，小于或等于 $1-1/(2N)$。

**$p\ge3$。** 置 $c_0=s+1-r,\ Y_i=L^{i+c_0}W_i$。对含 $h$ 个自由因子 $L$ 的行 $Y$，在 $t=N+1$ 定义
$$
 T_Y=h\,\frac{[x^t]LY}{[x^t]Y}.
$$
由于 $M(r+1,s+1)/M(r+1,s)\le M(r,s+1)/M(r,s)$，而左侧比值可用 $T_{Y_{r-1}}=sM(r-1,s)/B_{r-1}$ 表示，得
$$
 \frac{s+1}{s}\frac{R}{R_*}\le \frac{T_{Y_r}}{T_{Y_{r-1}}}.
$$
$T_{Y_{r-1}}$ 是若干 $N-l-s+1$ 的加权平均，介于 0 与 $N$ 之间且严格为正。[新的插入估计](endpoint-insertion.md)证明 $T_{Y_{r-1}}-T_{Y_r}\ge3/(100(p+1))$。这就得到 (4)。该估计使用向前平移一位的单格因子，同时控制双格贡献和求导项。

## 5. 长串与极限的比较

记 $J_a=\epsilon(f_a+\sum_{i=1}^p f_{a+i})$，$\mathcal D_r=B_r^2(1-R_*)$。由[两步 Cassini 比较](envelope-separation.md)式 (5)，$a=ph$ 时
$$
 \mathcal D_{2h+1}\ge z^{2h} f_a(J_a-z f_{a+p}),\qquad
 \mathcal D_{2h+2}\ge z^{2h+1} f_{a+p}(z f_{a+p}-J_a).                 \tag{5}
$$
相应的一式用中心列的 $s$ 计算。把各 $f_i$ 换成 1，右侧恰为 $\Delta_r$。

令 $P_0(w)=P_1(w)=1,\ P_{i+2}(w)=P_{i+1}(w)+wP_i(w)$，置
$$
 E_i(w)=w^i/P_i(w)^2,\quad v=\frac9{2p^2},\qquad
 B=(p+6)\begin{cases} E_r(v)&p\le3,\\ v^r&p\ge4.\end{cases}
$$
因 $P_i$ 次数为 $\lfloor i/2\rfloor$ 且系数非负，$E_i(w)$ 随正 $w$ 非减，奇数 $i$ 时 $E_i(w)/w$ 也非减。再用 $A_r\ge p^rP_r(z/p^2)$ 和 $1\le z\le9/2$，得到
$$
 \frac{|\Delta_r|}{A_r^2}\le
 \frac{z^{r-1}(p+1+z)}{A_r^2}\le B,\qquad
 (12pr(r+1)+2)B <\delta .                                            \tag{6}
$$
最后的数值不等式只需在表中每个 $p=1,\ldots,6$ 的 $r_0,r_0+1$ 检查。由 $P_{r+2}\ge(1+v)P_r$，$B$ 两步的比至多为 $\theta^2$，其中 $p\le3$ 时 $\theta=v/(1+v)$，否则 $\theta=v$。初始点均有 $(r_0+2)\theta<r_0$。当 $p\ge6$ 固定 $r\ge9$ 时，除去 $v^r$ 后，左侧再除以 $\delta$ 至多按 $p^3$ 增长，故最坏为 6。

设 $N\ge2prs$。从 $N$ 个位置等概率选 $s$ 个，避开前 $i$ 个的概率是 $f_i/f_0$。并集界给出对 $i\le pr$ 有 $1-u\le f_i/f_0\le1$，其中 $u=prs/N\le1/2$。$B_r/(A_r f_0)$ 也有相同界。于是 $A_r^2 f_i f_j/B_r^2$ 介于 $1-2u$ 和 $1+6u$ 之间，后者用 $(1-u)^{-2}\le1+6u$。在 (5) 逐项应用，不论 $\Delta_r$ 的符号如何均得
$$
 R_*\le 1-\Delta_r/A_r^2+6prsB/N .
$$
由 (4) 及 $6prs B<\delta(1-B)$ 得 (3)。

## 6. 较短串的比较

以下 $N<2prs$。写 $j'=2h+1$ 为 $r,r-1$ 之一。若 $R_*\le1$，由 (4)、(6) 已足够。以下设 $R_*>1$。由 (5)，在 $r$ 为偶数时必有 $\epsilon=1$，且两种奇偶性都要求 $f_{ph+p}>0$。

### $p\ge2$

记
$$
 m=\frac{p(p-1)}2,\quad w=z/m,\quad a=ph,\quad S=\sum_{l=1}^p f_{a+l},
 \qquad f=f_{a+p}.
$$
无论 $r$ 奇偶，$W_r$ 都含有 $H_{j'}$。在 $H_{j'}$ 的每种铺砖中保留最后一个单格，将其余单格依次配对。**每对只要求总代价不超过 $p$**，因此有 $m$ 种选择。若双格数为 $i$，其余 $h-i$ 对和 $i$ 个双格的总代价至多为 $a$。因 $f_l$ 非增，得到
$$
 B_r\ge\sum_{i=0}^h\binom{j'-i}{i}z^i m^{h-i} S=m^h P_{j'}(w)S .
$$
由对数凹性 $f_{a+l}f_{a+p-l}\ge f_a f$，故 $S\ge(p-1)\sqrt{f_a f}$。由 (5)，$r$ 奇时 $R_*-1$ 至多为 $m E_{j'}(w) f_af/S^2$，$r$ 偶时至多为 $m E_{j'}(w) f(f_a+S-zf)/S^2$。用 $f(S-zf)\le S^2/(4z)$ 及第 5 节的单调性得
$$
 R_*-1\le H_{j'}^*:=\left(\frac{p}{2(p-1)}+\frac1{4w_*}\right) E_{j'}(w_*),
 \qquad w_*=\frac9{p(p-1)} .
$$
此处所需的初值比 (6) 更紧，
$$
                  2p(j'+1)(j'+2)H_{j'}^*<\frac45\delta .             \tag{7}
$$
$p=2,\ldots,5$ 直接代入 $j'=r_0$。$p\ge6$ 时以
$E_5(w_*)(w_* /(1+w_*))^{j'-5}$ 代替 $E_{j'}(w_*)$ 作上界，在 $p=6,\ j'=9$ 代入。确实，$(p w_* /(2(p-1))+1/4)E_5(w_*)/w_*$ 随 $p$ 非增，而 $w_* /(1+w_*)=9/(p^2-p+9)$ 从 6 起至少按 $1/p$ 的速度衰减，指数至少 4，足以抵消 $p/\delta$。对每个初值都有 $(r_0+2)w_* /(1+w_*)<r_0$，故两步递推保持 (7)。初值均由[精确分数检查](verify_envelope_endpoint.py)复算。

因为 $N<2pr(r+1)\le 2p(j'+1)(j'+2)$，由 (6)、(7) 有 $NB<\delta/6,\ N(R_*-1)<4\delta/5$。所以 $(1-\delta/N)R_*<1-B$，得到 (3)。

### $p=1$

此时 $h\ge22$，写 $S=2h+3\ge s$，$e=N-s-\lceil(r-\epsilon)/2\rceil$。正邻列使 $e\ge1$。置 $e'=N-s-h-1\in\{e-1,e\}$，$q=\binom{h+2}3$。取 $H_{j'}$ 中双格数最多的两项，
$$
 B_r\ge z^h f_{h+1}\Lambda,\qquad
 \Lambda=h+1+\frac qz\frac{e'}{e'+s}.
$$
由 $z\ge1$，(5) 两种情形都给出 $-\mathcal D_r\le z^{2h+1} f_h f_{h+1}$。用 $f_h/f_{h+1}=1+s/(e'+1)$ 得
$$
               e(R_*-1)\le\frac92\frac{e+s}{\Lambda^2}<\frac12.
$$
最后一步分三段。

| 范围 | $\Lambda$ 的下界 | 该下界的平方严格大于 |
|---|---|---|
| $e=1$ | $h+1$ | $9(S+1)$ |
| $2\le e\le s$ | $h+1+2q/(9(S+2))$ | $18S$ |
| $e>s$ | $h+1+q/9$ | $9S(4h+5)$ |

第三段用 $e<N<2rs,\ r\le2h+2$。三条比较通分后次数至多 6，在 $h=22$ 起的常数项为正，各阶前向差分非负。于是 $R_*e/(e+1)<1-1/(2(e+1))\le1-1/(2N)$，再用 (6) 得 (3)。

## 7. 小下标的全区间验证

尚需处理 $r<r_0$ 的情形。对 $p=1$ 方向 IV 第 3 列，$22/5\le z\le\zeta$ 的严格不等式由[相邻差符号](envelope-steps.md)给出，$\zeta<z\le9/2$ 属于例外。其他列的验证包含 $z=9/2$。这里检查的多项式为
$$
                  s A_{r-1}A_{r+1} B_r^2-(s+1)A_r^2 B_{r-1}B_{r+1}.   \tag{8}
$$
它在支持位置严格为正就等价于 (3)。关于 $z$ 的次数至多 $2r-1$。各项由[二项式容斥公式](weighted-kernel.md)式 (3) 重建。下面列出[程序](verify_envelope_endpoint.py)从有限运算推到无界参数的全部步骤。

**$p\ge2,\ r\le8$。** 在 $q=0,\ldots,r$ 取 $p=1+x+y,\ N=qp+x$，最后 $q=r+1$ 取 $p=2+y,\ N=qp+x$，$x,y$ 是非负整数。容斥中上标为 $N-ip$ 的截断二项式在各片内或者恒为零，或者具有非负仿射上标。因此 (8) 在该片关于 $x,y$ 的总次数至多 $D_0=4r+2s$。在 $x+y\le D_0$ 的三角网格求所有原点混合差分，这给出基 $\binom{x}{i}\binom{y}{j}$ 的全部系数。各差分再以 $z=9t/(2+2t)$ 代入，乘 $(2+2t)^{2r-1}$，得到非负系数。未变换前已逐项非负时可略去这一步。

在网格中每个合法支持点 $N\ge r+s-\epsilon$，直接检查 $z=0,9/2$ 的值为正。变换后的系数关于 $x,y$ 分别非减，故包含所有中间权重且严格。网格外先将 $x$ 缩至 $\min(x,D_0)$，再将 $y$ 缩至使和为 $D_0$。当 $q=0$ 时新的 $N=\min(N,D_0)$，其余片新的 $N\ge D_0$。$p\ge2$ 也保留，故非减性传递严格不等式。共 205 片，检查 1,763,430 个系数。

**固定短模式。** 对 $p=1$ 取全部 $r<45$，对 $2\le p\le5$ 取 $9\le r<r_0$，都限于 $k\ge1$。从支持下端
$$
 N_0=\begin{cases}s+\lceil(r-\epsilon)/2\rceil &p=1,\\
                    s+r-\epsilon &p\ge2
       \end{cases}
$$
开始，取 $T=\max(N_0,p(r+1))$。$N_0\le N<T$ 逐个检查，$N\ge T$ 时所有容斥项都能用普通多项式计算，(8) 关于 $N$ 次数至多 $2s$。从 $T$ 取到 $2s$ 阶的全部前向差分。把每一项和每个孤立点中的 $z$ 换成 $(b+at)/(b+bt)$ 并乘 $(b+bt)^{2r-1}$，这里 $a/b=9/2$，例外列取 $22/5$。所得系数均非负，且孤立点与零阶差分的各项均严格正。因此覆盖整个闭区间 $[1,a/b]$ 和所有支持串长。共 303 种固定参数，检查 632,202 个系数。

这完成了逐列证明以及两个定理。分界表可降低复核开销，它不从数值趋势外推任何结论。

## 8. 复核与形式化范围

在本目录运行以下命令。第一个证明有限差分符号，第二个用独立的后缀自动机检错，第三个核对临界四次式和有限最优串长的相邻差，最后两条可直接查询答案。

~~~sh
python3 -B -E -S verify_envelope_endpoint.py
python3 -B -E -S verify_envelope_endpoint_words.py
python3 -B -E -S verify_envelope_steps.py
python3 sharp_bound.py 2 2 4.5
python3 sharp_bound.py 1 3 4.42
~~~

* [四次式与反例](../Lean/Patterns/EndpointQuartic.lean)从字面计数证明了唯一正根的隔离区间、决定性一列在任意串长尾部的充要条件、越过根后所有充分大串长的严格反例。权重没有上限。
* [权重比较](../Lean/Patterns/EndpointWeight.lean)证明例外列在串长至少 7 时对权重严格递减。[串长截断](../Lean/Patterns/EndpointTail.lean)证明该列在任意 $n\ge N$ 及所有较小权重下的最小值规则。
* [插入证明](endpoint-insertion.md)说明哪些步骤已经形式化。[独立测试](../Lean/EndpointTest.lean)通过统一入口导入。原有[列极限下确界](../Lean/Patterns/EnvelopeSharp.lean)适用于任意非负权重，[有限串统一定理](../Lean/Patterns/EnvelopeUnit.lean)适用于 $0\le z\le1$。
* 扩展区间的充分性由本文和插入证明给出。分组与区间符号使用可复算的 Python 整数证书。它们与其余解析步骤尚未全部移入 Lean 内核。
* [自动机](verify_envelope_endpoint_words.py)另检验 116 对模式，含 910,076 个逐列严格比较、244,992 个插入比较。决定性第三列的两个拆分另查至串长 3,650，包含最优串长 283 和 3,642。程序还检验了 525 组最优值和取等判定、43,728 次权重严格比较，以及稀疏串长切换的 15 组样例。有限抽查只用于交叉验证。
