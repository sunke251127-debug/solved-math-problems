# 三位额外模式的临界权重和第一处失效

[四种方向与记号](positive-pairs.md) · [任意长度的临界权重](activity.md) · [路径计数](weighted-three.md) · [步长 3 的 Lean 定理](../Lean/Patterns/HermiteSharp.lean) · [整数证书](verify_hermite.py)

**Abstract.** Count overlapping occurrences of a base transition and a three-letter two-run pattern in binary words ending in 1. Give each extra hit weight $z>0$. For every sufficiently large score cutoff $K$, we determine the exact interval of weights for which ordinary strict log-concavity holds at **all** lengths and scores $k\ge K$. At its upper endpoint exactly one center ties. It is within one column of $K$, at excess 7 or 20 depending on the two initial bits. The two slopes are algebraic. The proof uses a sharp three-step inequality for the coefficients of $\exp(at+t^2)$ and a linear modification of them. Lean proves both three-step inequalities, their unique critical indices and the simplicity of the roots. The finite-length passage uses a uniform analytic argument.

[Compound Poisson theory](https://arxiv.org/pdf/0912.0581#page=19) treats ordinary adjacent coefficients. The step-three inequality, the boundary modification and the transfer back to finite words are separate issues. [Source comparison](../../../CONTRIBUTIONS.md#hermite)

[已有的复合 Poisson 判据](review.zh-CN.md#r11)可以从相邻项比较得到 $a\ge\sqrt2$ 的步长三充分范围。下文需要两个更小的锐阈值、唯一触点及从极限到有限长度的比较。

## 1. 从所有有限串里找第一处失效

采用[正权重篇](positive-pairs.md)的四种方向，取 $p=1$。二进制串长 $n$，末位为 1。每次命中基本模式或额外模式都使分数加一，额外模式每命中一次还给整串权重乘 $z$，命中可重叠。记总权重为 $b_{n,k}$。额外模式写成两段，每段长度为正，合计为 3。

固定一种方向。问哪些 $z>0$ 能让以下不等式同时成立。
$$
 b_{n,k}^2>b_{n,k-1}b_{n,k+1}
 \quad(n\ge1,\ k\ge K,\ b_{n,k}>0). \tag{1}
$$
这里比较普通对数凹性。$z$ 可以随截断 $K$ 增长。设
$$
 R=k+\epsilon+\rho,\qquad s=k+d,\qquad m=2n-R-2s.
$$
中心有正权重当且仅当 $m\ge0$，右邻列存在当且仅当 $m\ge3$，这里及下文只需 $k$ 充分大。令 $k_*$ 为不小于 $K$ 且使 $k_*+\rho$ 为奇数的最小整数。

**定理。** 对充分大的 $K$，(1) 的解集恰为 $0<z<Z(K)$。在 $z=Z(K)$，只有一个中心取等号，其余中心均严格成立。这个中心为
$$
 k=k_*,\qquad n=(3k_*+\epsilon+\rho+2d+m_*)/2.
$$
每个 $z>Z(K)$ 都有严格反例。阈值是第 3 节给出的有限代数方程的局部唯一根，并且
$$
 Z(K)=\theta_\epsilon k_*+c_{\mathrm{type}}+O(1/k_*).
$$

| 方向 | 基本 | 额外 | $(\epsilon,\rho,d)$ | $m_*$ | $\theta_\epsilon$ 约值 | $c_{\mathrm{type}}$ 约值 |
|---|---|---|---|---:|---:|---:|
| I | 10 | 001 或 011 | $(1,1,0)$ | 20 | 1.7186031786 | 0.1796392576 |
| II | 01 | 100 或 110 | $(1,0,0)$ | 20 | 1.7186031786 | −2.6712427436 |
| III | 01 | 001 或 011 | $(0,0,0)$ | 7 | 1.0116451695 | 0.4542709631 |
| IV | 10 | 100 或 110 | $(0,0,1)$ | 7 | 1.0116451695 | −0.5573742064 |

例如原模式 $10,011$ 取最早的偶数列 $k_*$，临界串长为 $3k_*/2+11$。若只考察该列在 $n\to\infty$ 时的极限，会错过这个失效位置。定理是关于充分大的截断的结论，本文没有给出适用的最小 $K$。

## 2. 两个步长为 3 的不等式

给定 $a>0$，令 $E_{-1}=0$，定义
$$
 E_m=[t^m]\exp(at+t^2)=\sum_{j+2v=m}\frac{a^j}{j!\,v!},\quad
 B^{(0)}_m=E_m,\quad
 B^{(1)}_m=E_{m-1}+2a E_m.
$$
设 $a_\epsilon$ 为下面这个关于 $a$ 的方程的唯一正根，$m_*$ 取表中对应值。
$$
 (B^{(\epsilon)}_{m_*})^2=B^{(\epsilon)}_{m_*-3}B^{(\epsilon)}_{m_*+3}.
 \tag{2}
$$
则 $\theta_\epsilon=1/(4a_\epsilon^2)$。

**引理。** 对全部 $m\ge3$ 同时有
$$
 (B^{(\epsilon)}_m)^2\ge B^{(\epsilon)}_{m-3}B^{(\epsilon)}_{m+3}
$$
当且仅当 $a\ge a_\epsilon$。等号只在 $(a_\epsilon,m_*)$ 出现。更强地，删去 $m_*$ 后，对 $a\ge L_\epsilon$ 全部严格成立，其中
$L_0=62/125,\ L_1=61/160$，且 $3/8<L_\epsilon<a_\epsilon$。

[Lean 主定理](../Lean/Patterns/HermiteSharp.lean)中的 `all_iff`、`equality_iff` 和 `strict_other` 分别给出充要条件、唯一取等指标和去掉该指标后的较低界。[阈值模块](../Lean/Patterns/HermiteThreshold.lean)证明正根唯一且导数为正。下述解析推导中的有限串极限与鞍点估计另行证明。

若关心的是失效后归一化损失能有多大，则[另一个锐界](../Lean/HermiteRate.zh-CN.md#peaks)由不同的余量决定。无边界修正时为 $m=3,5$，有边界修正时为 $m=10$。 对实际计数，[有界余量定理](../Lean/Excess.zh-CN.md)还要求且只要求 $k/z\to0$ 和余量最终只取相应的最优值。

**对两个下标作平衡。** 约定 $E_{-1}=0$。利用 $E_i'=E_{i-1}$，对 $1\le i\le j$ 有
$$
 (E_i E_j-E_{i-1} E_{j+1})'= E_i E_{j-1}-E_{i-2} E_{j+1}.
$$
当 $i=1$ 时右端非负系数。其余情形，右端常数项非负，因为 $\alpha_i=E_i(0)$ 满足 $i\alpha_i=2\alpha_{i-2}$ 且 $i\le j+1$。据此对次数归纳，得左端括号里所有非常数项的系数非负。具体地，对右端的正次数，若 $i<j$，从 $(i-2,j+1)$ 到 $(i,j-1)$ 使用两次低一次数的比较。若 $i=j$，交换两因子后只用一次。此证明见 [HermiteProduct](../Lean/Patterns/HermiteProduct.lean)。

令 $P_m=E_m^2-E_{m-3}E_{m+3}$，$P_2=E_2^2$。连续使用三次平衡，得到 $P_m$ 的全部非常数项系数非负。边界修正的行列式为
$$
 Q_m=P_{m-1}+2aP_m'+4a^2P_m\qquad(m\ge3).
$$
其非常数项系数也非负。唯一要另查的是二次项中 $[a^2]P_m+P_m(0)\ge0$。$m$ 为偶数时两项均非负，$m=2h+1$ 时，乘 $(h-1)!(h+2)!$ 后为 $(5h+4)/(2h)-1>0$。展开见 [HermiteParity](../Lean/Patterns/HermiteParity.lean) 与 [HermiteMixed](../Lean/Patterns/HermiteMixed.lean)。

**只需 12 个小下标。** $P_m$ 在 $m$ 偶时常数项为正，$Q_m$ 在 $m$ 奇时常数项为正。对另一种奇偶性，分别写 $m=2h+1,\ 2h+2$，其中 $h\ge1$。把行列式乘以 $(h-1)!(h+2)!$，保留下表各项即可。每项由 $[a^j]E_i=1/(j!((i-j)/2)!)$ 的卷积得到，不合法的下标按 0 处理。

| 幂次 | $P_{2h+1}$ 的归一化系数 | $Q_{2h+2}$ 的归一化系数 |
|---|---|---|
| 0 | $-1$ | $-1$ |
| 2 | $(5h+4)/(2h)$ | $(5h^2+33h+36)/(2h(h+1))$ |
| 4 | $(3h+4)/4$ | $(3h^2+28h+48)/(4h)$ |
| 6 | $(12h^2+15h-8)/120$ | $(12h^3+159h^2+496h+240)/(120h)$ |
| 8 | 无需使用 | $(24h^3+399h^2+1633h+1128)/3360$ |
| 10 | 无需使用 | $(96h^4+1872h^3+8809h^2+4523h-4140)/302400$ |

对左列取 $a=L_0,\ h=4+r$，对右列取 $a=L_1,\ h=10+r$。分别用 $h$ 和 $h(h+1)$ 清分母，展开后关于 $r$ 的每个系数都严格为正。故左列覆盖 $m\ge9$ 的奇数，右列覆盖 $m\ge22$ 的偶数。见 [HermiteFar](../Lean/Patterns/HermiteFar.lean)。

只剩 $P_3,P_5,P_7$ 和 $Q_4,Q_6,\ldots,Q_{20}$。在各自的 $L_\epsilon$ 处，[有理数代入](../Lean/Patterns/HermiteChecks.lean)给出只有 $P_7,Q_{20}$ 为负。这两个多项式在 $1/2$ 处为正，二次项系数为正。故在正半轴严格递增且正根唯一、为单根。这就证明了引理。另有[独立的整数检查](verify_hermite.py)，它展开 $3\le m\le194$ 的 384 个行列式，并用下述另一种递推覆盖余下的下标。

**独立的尾部检查。** 令 $D_i=E_i^2-E_{i-1}E_{i+1}$，$f_i=E_{i-1}/E_i$。从 $(i+1)E_{i+1}=aE_i+2E_{i-1}$ 得
$$
 (i+1)D_i=E_i^2-2D_{i-1},\qquad
 f_{i+2}=\frac{(i+2)(a+2f_i)}{a^2+2af_i+2i+2}.
$$
当 $a\ge3/8$ 时，
$$
 D_{190}>0,\qquad D_{191}>0,\qquad E_{191}^2>2E_{190}^2/191.
$$
证书把 $a=(3+X)/8$ 代入，清除正分母，核实每个系数非负、常数严格正。

若 $f_i\le u=\sqrt{i/2}$，则 $f_{i+2}<w=\sqrt{(i+2)/2}$。右端关于 $f_i$ 递增，代入 $u$ 后只需验证
$$
 a^2+2au+4u^2+2-2w(a+2u)=(a-w+u)^2+(w-u)^2>0.
$$
从 $f_0=0$ 和第 191 项出发，故 $f_i<\sqrt{i/2}$ 对 $i\ge191$ 成立。若 $D_{i-2}>0$，则 $2D_{i-1}<2E_{i-1}^2/i<E_i^2$。归纳即得 $D_i>0$ 对 $i\ge190$ 成立。正相邻比严格下降也推出
$E_{i-1}E_i>E_{i-2}E_{i+1}$，所以展开平方可知 $E_{i-1}+2aE_i$ 自 $i\ge191$ 起同样严格对数凹。相乘三个相邻比便覆盖所有 $m\ge195$。引理得证。

## 3. 余量有界时的精确方程

比较同一行的三列 $k+h$，其中 $h=0,\pm1$。写 $u=\epsilon+\rho+h$，
$m_h=m-3h$，$q=1/k$，$a=\sqrt{k/(4z)}$。定义
$$
 \begin{aligned}
 F_h(a,q;m)=\sum_{j+2v=m_h}
 &\frac{a^j}{j!\,v!}
 \prod_{i=0}^{j-1}(1+q(u+j-2i))
 \prod_{i=1}^v(1+q(d+h+i))\\
 &{}\times
 \left(\frac{2j+4a^2(1+q(u-j))}{1+q(u+j)}\right)^\epsilon.
 \end{aligned} \tag{3}
$$
$k$ 大于固定的 $m+3$ 时有精确等式
$$
 b_{n,k+h}=z^{(k+u)/2} k^{m_h/2-\epsilon}F_h(a,q;m).
$$
确实，[路径模型](weighted-three.md)中单格有 $j$ 个，双格有 $i=(k+u-j)/2$ 个。未计首格修正的权重为
$$
 z^i\binom{(k+u+j)/2}{j}\binom{k+d+h+v}{v}.
$$
首格为双格的比例是 $(k+u-j)/(k+u+j)$。若 $\epsilon=1$ 则该双格权重须由 $z$ 改成 1。直接约去公因子即得 (3)。

比较三列时前面的幂次相消，故看
$$
 J_m(a,q)=F_0^2-F_{-1}F_1 .
$$
在 $q=0$，$F_h=(2a)^\epsilon B^{(\epsilon)}_{m_h}$。若 $k\to\infty,\ z/k\to0$，则 $a\to\infty$。每个 $F_h$ 的最高次项来自 $j=m_h$，首项系数随 $q\to0$ 趋于 $4^\epsilon/m_h!$。所以相邻乘积除以中心平方趋于
$$
 \frac{m(m-1)(m-2)}{(m+1)(m+2)(m+3)}<1.
$$

对 $m=m_*$，从第 2 节知 $\partial_a J_{m_*}(a_\epsilon,0)>0$。隐函数定理给出在 $q=0$ 附近唯一的解析根 $a(q)$，$a(0)=a_\epsilon$。令
$$
 Z_k=\frac{k}{4a(1/k)^2},\qquad
 c_{\mathrm{type}}=\frac{\partial_q J_{m_*}}{2a_\epsilon^3\,\partial_a J_{m_*}}(a_\epsilon,0). \tag{4}
$$
这给出表中的二项展开，以及临界区间内的精确方向，$z<Z_k$ 时严格成立，$z=Z_k$ 时取等号，$z>Z_k$ 时严格反转。该区间可以取成 $|z/k-\theta_\epsilon|<\eta$，其中 $\eta>0$ 固定，$k$ 充分大。

## 4. 排除所有增长的余量

只需普通严格对数凹性时，[有限变号定理](dimer-sign.zh-CN.md#root)的式 (10) 给出另一条证明。若存在正根，必有 $Z/k\to\infty$。因此任意固定倍数的线性权重范围最终都在正根左侧。下面的解析估计还给出第 6 节所需的定量下界。

需证明对每个固定 $C>0$，若 $k\to\infty,\ m\to\infty,\ 1\le z\le Ck$，则 (1) 最终严格成立。更小的 $z$ 已有[全长下界](uniform.md)。这里要允许 $z$ 增长，故给出一致估计。

在[二项式核](positive-pairs.md)中用 $t^2$ 标记串长。令
$$
 H(t)=\operatorname{arsinh}(t/(2\sqrt z)),\quad
 P(t)=\frac{t^3 e^{H(t)}}{1-t^2},\qquad
 A(t)=\frac{t^{\rho+2d}e^{\rho H(t)}}{2\cosh H(t)(1-t^2)^{d+1}}
 \begin{cases}
 e^{H(t)},&\epsilon=0,\\
 t e^{H(t)}/\sqrt z+1/z,&\epsilon=1.
 \end{cases}
$$
由两个根 $\sqrt z\,t e^{H(t)}$ 和 $-\sqrt z\,t e^{-H(t)}$ 直接得到
$$
 b_{n,k+h}=2z^{(R+h)/2}
 [t^{2n}]\ t^\epsilon A(t)P(t)^{k+h}. \tag{5}
$$
第二根在偶次提取中与第一根相同，可由 $t\mapsto-t$ 看出。

记 $D=t\,d/dt,\ T=t/(2\sqrt z)$。取唯一的 $0<t<1$ 满足 $k\mu=2n$，其中
$$
 \mu=D\log P=3+\frac{2t^2}{1-t^2}+\frac{T}{\sqrt{1+T^2}},\qquad
 V=D\mu=\frac{4t^2}{(1-t^2)^2}+\frac{T}{(1+T^2)^{3/2}}.
$$
设 $M=k(t^2+T)$。当 $t\to0$，$M\asymp m$，其他情形 $M\asymp k$。下式对上述序列成立。
$$
 \log\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}
 =-\frac{\mu^2}{kV}+O(M^{-2}),\qquad
 \frac{\mu^2}{kV}\asymp M^{-1}. \tag{6}
$$

给出细节以排除在负实轴上的第二个峰。积分圆取 $t e^{i\phi}$。对 $T\le1/2$，令 $u+iv=H(te^{i\phi})$，则
$T^2=\sinh^2u+\sin^2v$，$T\sin\phi=\cosh u\sin v$。
因 $\cos v>0$，$\cos\phi<0$ 时有 $u\le0$。在另一半圆，由
$T-\sinh u=\sin^2v/(T+\sinh u)$ 可得 $H(t)-u\gg T\sin^2\phi$。于是全圆上
$$
 H(t)-u\gg T(1-\cos\phi),\qquad
 \left|\frac{1-t^2}{1-t^2e^{2i\phi}}\right|
 =\left(1+\frac{4t^2\sin^2\phi}{(1-t^2)^2}\right)^{-1/2}.
$$
振幅相对正实值一致有界，因 $\cosh H$ 一致离零，括号中两项在正实点同号。$kT\gg\sqrt M$，所以负实半圆多一个 $e^{-c\sqrt M}$ 的抑制因子。

具体地，令 $\delta=1-t^2$，则 $kV\asymp M/\delta^2$。在 $|\phi|\le c_0\delta$ 上有 $e^{-c_1 kV\phi^2}$ 的相对界，负实轴附近另乘上述抑制。若 $t\le1/2$，两个小弧以外相对界为 $e^{-c_2 M}$。若 $t>1/2$，以距最近实轴的角度除以 $\delta$ 为变量 $v'$，其余积分相对界为
$O(\delta)\int_{c_0}^\infty(1+c_3 v'^2)^{-(k-1)/2}\,dv'=O(\delta e^{-c_4 k})$。
这样即使 $\delta$ 极小，误差相对主积分仍小于任意固定次幂。

三列共用中心圆，去掉零角值后令 $y=\sqrt{kV}\phi$。在固定倍数的 $\delta$ 半径内，对数相位的 $j$ 阶导数乘 $\delta^j$ 后为 $O_j(t^2+T)$（$j\ge2$），振幅 $t^\epsilon A$ 相对于中心值的同类导数为 $O_j(1)$。可直接从显式函数看出，$t\to0$ 时先去掉线性对数项，$t\to1$ 时取足够小的固定倍数避开极点。相位一次项由鞍点方程消去。和[固定行展开](row-saddle.md)第 2 节相同，展开至 $M^{-3/2}$，奇次项积分为零，余项积分 $O(M^{-2})$。具体可在 $|y|\le M^{1/12}$ 对 $M^{-1/2}$ 作 Taylor 展开，余项乘高斯前受 $O(M^{-2}(1+|y|)^{12})$ 控制，其余由小弧模界处理。

三列的区别来自
$\exp(h(\log P(te^{i\phi})-\log P(t)))$。至 $M^{-1}$ 阶，除常数项及关于 $h$ 的线性项外，唯一一项为 $-h^2\mu^2 y^2/(2kV)$。高斯二阶矩是 1，取对数再作二阶中心差分得到 (6)。这也说明普通严格对数凹性不会在增长的余量上首先失效。

## 5. 从局部根到全局阈值

取 $\eta>0$ 充分小使 $\theta_\epsilon+\eta<1/(4L_\epsilon^2)$，并满足第 3 节的局部根条件。对 $0<z/k\le\theta_\epsilon+\eta$，除表中指定余量且落在局部根区间的情形外，充分大的 $k$ 上全部严格成立。否则可取一列反例，让 $m$ 趋于无穷或固定，并使 $z/k$ 收敛。前者由第 4 节排除，后者由 (3) 和第 2 节的严格不等式排除。若 $m<3$，右邻列为零，直接成立。

$m=m_*$ 的必要奇偶条件恰为 $k+\rho$ 奇。沿此奇偶类，$Z_{k+2}-Z_k=2\theta_\epsilon+O(1/k)>0$。故 $z\le Z_{k_*}$ 时只可能在 $k_*$ 的指定中心取等号，且仅当 $z=Z_{k_*}$。反之，任取 $z>Z_{k_*}$，选使 $Z_k<z$ 的最大合格列 $k\ge k_*$，则 $0<z-Z_k\le Z_{k+2}-Z_k=O(1)$。于是 $z/k$ 在局部反转区间内。这个选择对任意大的 $z$ 都有效，不要求某一个中心的行列式随权重全程单调。

## 6. 同时给定定量下界

把 (1) 加强为 $G_{n,k}>\eta_0$，其中 $G$ 用原缩放 $k+1$，$0\le\eta_0<1$ 固定。全部结论仍成立。首个取等位置和斜率保持不变，只需把 (3) 之后的行列式换为
$$
 J_{m,\eta_0}(a,q)=J_m(a,q)-\frac{\eta_0 q}{1+q}F_0(a,q;m)^2 .
$$
因此截距由 $c_{\mathrm{type}}$ 变为
$$
 c_{\mathrm{type}}-\eta_0\,\frac{F_0(a_\epsilon,0;m_*)^2}
 {2a_\epsilon^3\,\partial_a J_{m_*}(a_\epsilon,0)} .
$$
在 $q=0$ 多项式和根的单重性均未改变。增长余量处，式 (6) 给出 $G=(\mu^2/V)(1+O(1/M))$。令 $x=t^2$，两次导数的因子在比值里抵消，所以 $\mu^2/V$ 就是[密度页](density-shape.md)中 $p=1$ 的 $H$，处处大于 1。对 $z\le1$，[全长下界](uniform.md)和根模比的一致谱隙给出 $\inf_{n,\,k\ge K}G_{n,k}\to1$，收敛对 $0<z\le1$ 一致。其余仍按第 5 节选列。

## 7. 核对和已有工具

运行 `python3 verify_hermite.py`。除第 2 节的精确证书外，程序用一般的二项式核核对 (3) 的 1,368 个值，用有理区间隔离两个斜率，并在四种方向分别检验大列的局部变号。表中截距用 (4) 计算，取近似值只为阅读方便。

$E_m$ 归一化后是跳跃大小为 1、2 的复合 Poisson 分布。Johnson、Kontoyiannis、Madiman 的[复合 Poisson 对数凹研究](https://arxiv.org/abs/0912.0581)讨论了相邻项，对应此处 $a^2\ge2$ 的充分条件。本篇所需的是步长 3、附带边界修正的两个精确阈值，以及它们对所有有限串的共同约束。
