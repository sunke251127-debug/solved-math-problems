# 固定中心的大权重极限与最优得分常数

[English](fixed-rate.md) · [记号与方向](envelope.md) · [有限符号](small-pattern-sign.zh-CN.md) · [两种余量](../Lean/Space.zh-CN.md) · [独立核对](verify_fixed_rate.py)

<a name="result"></a>
## 1　先让权重增大

固定实际的方向、两段长度、字长 $n$ 和中心得分 $k\ge1$，合称中心 $c$。额外模式长 $p+2$，本页取 $p\ge2$。只讨论中间行有正支撑的中心。记 $b_i=b_{n,i}(z)$，$G_c=(k+1)(1-b_{k-1}b_{k+1}/b_k^2)$。定义

$$
 L(c)=\lim_{z\to\infty}\frac{-G_c(z)}z,\qquad
 H(c)=(k+2)L(c),\qquad
 M(P,K)=\sup_{p\ge P,\ k\ge K,\ c} H(c).
$$

这里 $P\ge2,K\ge1$。先固定中心取极限，再对所有允许的中心取上确界。允许 $z,k,n,p$ 同时变化的结论另见[统一尾界](global-tail.md)。系数支撑从 (3) 读出，拆分只通过 $p$ 起作用。

令 $S_p(u)=1+u+\cdots+u^{p-1}$，并定义两个显式量

$$
 C_p=\max_{0\le u\le1}\frac{4u^{p-2}}{S_p(u)^2},\qquad
 B(k)=\frac{36(k+1)(k+2)(k-2)(2k-3)}
 {(2k+1)^2(2k+2)^2(2k+3)}.
$$

**定理。** 每个 $L(c)$ 存在且非负，最优常数如下。

| 截断 | $M(P,K)$ | 有限中心能取到吗 |
|---|---|---|
| $P=2$ | $C_2=4$ | 不能 |
| $P=3$ | $C_3$ | 不能 |
| $P=4,5$ | $1/2$ | 不能 |
| $P=6,\ 1\le K\le11$ | $B(\max(6,K))$ | 能，位置见下文 |
| $P=6,\ K\ge12$ 或 $P\ge7$ | $C_P$ | 不能 |

取到时，全部位置恰为 $p=6$、方向 III、$k=\max(6,K)$、$n=2k+3$，拆分任意。特别地，$K\le6$ 时最优值为 $864/5915$。若 $p\ge3$，求 $C_p$ 只需解一个方程

$$
 2u S_p'(u)=(p-2)S_p(u),\qquad 0<u<1 .
 \tag{1}
$$

以权重 $u^i$ 对 $0,\ldots,p-1$ 加权，$u S_p'/S_p$ 为均值，对 $\log u$ 求导得到严格为正的方差。两端的均值依次为 $0$ 和 $(p-1)/2$，故根唯一。$C_p$ 随 $p$ 严格递减，且

$$
 \frac4{p^2}<C_p\le\frac4{(p-1)^2}.
 \tag{2}
$$

前一条严格不等式来自 $u=1$ 并非最优点，后一条由 $S_p$ 前 $p-1$ 项的算术几何平均不等式得到。特别地，$C_3>1/2$（取 $u=1/2$），而 $C_4<1/2$。

<a name="support"></a>
## 2　只有两类中心能给正极限

方向 I 至 IV 的 $(\epsilon,\rho,d)$ 依次为 $(1,1,0),(1,0,0),(0,0,0),(0,0,1)$。记 $r=k+\rho,\ s=k+d$。由[字级展开](global-tail.md)，第 $i$ 个权重系数为正恰当

$$
 2i\le r,\qquad
 n\ge s+r+(p-2)i+\epsilon\,{\bf1}_{2i=r}.
 \tag{3}
$$

邻行只把 $k$ 改为 $k\pm1$。若右邻无支撑则 $L=0$。其余情形三行都有支撑。记三行次数为 $l,m,h$。若 $l+h\le2m$，则 $L=0$。

**满次数。** 若 $m=\lfloor r/2\rfloor$，只可能在 $r=2m+1$ 且右邻能用 $m+1$ 个双格时有正极限。此时 $l=m,\ h=m+1$。

**次数不足。** 若 $m<\lfloor r/2\rfloor$ 且 $l+h>2m$，则必有

$$
 \begin{gathered}
 p\ge5,\quad l=m+1,\quad h=m,\quad r\ge2m+3,\\
 n=s+r+(p-2)m+b,\qquad b=p-4+v\ge2,\qquad v\in\{0,1\}.
 \end{gathered}
 \tag{4}
$$

这是[两个余量的限制](../Lean/Patterns/SpaceStrip.lean)。简言之，$p=2$ 时右邻有支撑就能达到满次数。否则令 $\ell=p-2$。中心再放一个双格不可行，故 $0\le b\le\ell$，且 $r\ge2m+3$ 时 $b<\ell$。右邻至多放 $m$ 个。若 $\ell\ge3$，左邻至多放 $m+1$ 个。若 $\ell=1,2$，要多放两个就必须 $r\ge2m+5$，从而 $b<\ell$。用 $l\le m+\lfloor(b+2)/\ell\rfloor$ 和 $h\le m+\lfloor(b-2)/\ell\rfloor$ 可知 $l+h\le2m$。左邻只多放一个且右邻能放 $m$ 个时又要求 $r\ge2m+3$、$2\le b<\ell$，故 $\ell\ge3$。最后左邻多出的双格要求 $b+2\ge\ell$，得到 (4)。

两类情形均有 $l+h=2m+1$，$L$ 等于 $k+1$ 乘两邻最高系数之积再除以中间最高系数的平方。条件 (4) 有时会把一个左邻最高系数为零的位置也包含进来。把相应乘积取零，以下上界仍有效。

<a name="full"></a>
## 3　满次数的精确包络

设 $r=2m+1$，右邻能用 $m+1$ 个双格。设 $D=n-\epsilon-(m+1)p-s-1\ge0$，$x=D+p+1$，$t=s+1$，并写

$$
 Q=\binom{D+p+t}t,\qquad Q_0=\binom{D+t}t,\qquad
 R=Q/Q_0=\prod_{j=1}^p\left(1+\frac{t}{x-j}\right).
$$

按[三行最高项](../Lean/Patterns/RatioThree.lean)及帕斯卡公式，左、中、右三项分别为

$$
 \frac{s t Q}{x(x+1)},\quad
 (m+1)(Q-Q_0)+\epsilon Q\frac{t}{x},\quad Q_0 .
$$

中间最后一项来自可选的边界步。写 $\psi(R)=R+R^{-1}-2$。丢掉这个非负项，并用 $k+1\le2(m+1)$ 和 $s\le k+1$，得到

$$
 H\le \frac{(k+1)(k+2)s}{4(m+1)^2 t}
       \frac{4t^2}{x(x+1)\psi(R)}
 < \frac{4t^2}{x^2\psi((1+t/x)^p)}
 = \frac{4u^{p-2}}{S_p(u)^2},\qquad
 u=\frac{x}{x+t}.
 \tag{5}
$$

严格号利用 $R>(1+t/x)^p>1$。反过来，任取 $0<u<1$，用方向 IV、奇数 $k\to\infty$，让 $D/t\to u/(1-u)$。第一个因子等于一，$\epsilon=0$，乘积中每一项趋于 $1/u$。故 (5) 右端可逼近。沿偶数得分也可取方向 I，此时首因子趋于一，边界项与主项之比为 $\epsilon t/[x(m+1)(1-1/R)]\to0$。因此无论得分下限取何值，满次数类的上确界均为 $C_p$，从不取到。$p=2$ 时再令 $u\downarrow0$。

**正权重的推论。** 由[四至六位的符号定理](small-pattern-sign.zh-CN.md#top)，$2\le p\le4$ 时若行列式能为负，则相应极限来自满次数类，且 $-G_c(z)/z$ 在每个 $z>0$ 都严格小于这个极限。因此

$$
 2\le p\le4,\quad z>0
 \quad\Longrightarrow\quad -(k+2)G_c(z)/z<C_p .
 \tag{6}
$$

这三个常数各自最优。取逼近 (5) 的一列中心，再为每个中心单独选取足够大的权重即可。

<a name="short"></a>
## 4　次数不足时的半数界

沿用 (4)。令 $q=r-2m\ge3,\ N=q+m,\ T=s+q=2N+d-\rho$。记 $W(T,b)=\binom{T+b}b$ 和 $A(T,b)=(T+1)(T+2)W(T,b)$。左、中、右三项分别有以下上、下、上界。

$$
 \binom{N-2}{m+1} W(T-4,v),\qquad
 \binom{N-1}m W(T,b),\qquad
 \binom{N+1}m W(T+2,b-2).
$$

这里各行余量均小于 $p-2$，有界部件的上限不起作用。若有边界步，用帕斯卡公式合并两项，取两种铺法数中较小或较大者，见[二项式夹逼](../Lean/Patterns/RecoveryBracket.lean)。铺法因子的比为

$$
 \frac{(q-1)(q-2)N(N+1)}{(m+1)(N-1)q(q+1)}
 \le\frac{N-2}{m+1}
$$

因为 $q\le N$。代入 $W(T+2,b-2)/W(T,b)=b(b-1)/((T+1)(T+2))$ 得

$$
 H\le \frac{(k+1)(k+2)}{m+1}(N-2)
       W(T-4,v)\frac{b(b-1)}{A(T,b)} .
 \tag{7}
$$

由 $k\le N+m,\ m\le N-3$，第一个分式至多为 $(N+1)(N+2)$。又 $2N\le T+1$，$W(T-4,v)\le T-3$。故

$$
 8H\le (T+3)(T+5)(T-3)^2\,\frac{b(b-1)}{A(T,b)}<4 .
 \tag{8}
$$

为验证严格号，只需 $b=2,3$。从 $b=3$ 起，增一时右端比值为 $(b+1)^2/((b-1)(T+b+1))\le1$，因为 $T\ge5$。两项约分后依次为

$$
 (T+3)(T+5)(T-3)^2 < (T+1)^2(T+2)^2,\qquad
 9(T+5)(T-3)^2 < (T+1)^2(T+2)^2 .
$$

代入 $T=5+y$，右减左的系数全非负且常数项为正。由相同的比值，$b\ge3$ 时 $H<9/(2(T+3))$。若 $v=0$，在 (7) 中用 $W(T-4,0)=1$ 得 $H<1/(2(T-3))$。由于 $T\ge k+3$，只有 $p=5,v=1$ 能在高分时保留非零的归一化极限。

取方向 III、$p=5,m=0,n=2k+2$，直接代入三项得到

$$
 H=\frac{(k+2)(k-2)(2k-3)}{(k+1)(2k+1)^2}
 >\frac12-\frac2{k+1}\qquad(k\ge4).
 \tag{9}
$$

因此 $1/2$ 是次数不足类的锐界。结合 (2) 与 (5) 已得到定理的前三行。

<a name="wide"></a>
## 5　从八位起，只有一列可能胜过满次数类

在 (7) 取 $p\ge6$。先把右端改成 $v=1$ 时的上界，令 $b'=p-3$。若原来 $v=0$，旧界除以新界为

$$
 \frac{(b-1)(T+b+1)}{(b+1)^2(T-3)}\le\frac34,\qquad b=p-4\ge2.
$$

只需代入 $T=5$，再用 $b^2-4b+15>0$。以下把 $b'$ 简记为 $b$。设 $e=\rho$ 和 $t=2N-e$。定义

$$
 F_b(N,e)=
 \frac{(N+1-e)(N+2-e)(N-2)(t-3)b(b-1)}{A(t,b)} .
$$

因 $T\ge t\ge5$，且 $(T-3)/A(T,b)$ 随 $T$ 递减（比较相邻比值即可），得到

$$
 H\le\lambda F_b(N,e),\qquad
 \lambda=\frac{(N+m+1-e)(N+m+2-e)}
 {(m+1)(N+1-e)(N+2-e)} .
$$

若 $m=0$ 则 $\lambda=1$。若 $m\ge1$ 则 $\lambda\le3/4$。取 $e=1,N=m+3$ 即可核对，因为每个分式随 $N-e$ 不增。清分母后右减左为 $26x+17x^2+3x^3$，其中 $x=m-1$。

下面四个有理式不等式可由同一方法核对。表中 $N_0$ 起，将分母乘目标上界再减分子，代入 $N=N_0+x$，多项式各项系数严格为正。其余从 $N=3$ 起逐个代入。[复核脚本](verify_fixed_rate.py)只用整数。

| $(b,e)$ | $F_b(N,e)$ 的严格上界 | $N_0$ |
|---|---|---|
| $(3,0)$ | $4/27$ | $7$ |
| $(3,1)$ | $4/27$ | $6$ |
| $(4,0)$ | $4/49$ | $5$ |
| $(4,1)$ | $3/35$ | $5$ |

若 $b\ge4,\ t\ge6$，则 $(b+3)^2F_b$ 随 $b$ 递减，因为

$$
 (b+3)^2(b-1)(b+7)-(b+4)^2(b+1)^2
 =17+108x+29x^2+2x^3>0,\qquad x=b-4.
$$

唯一的 $t=5$ 是 $N=3,e=1$，此时 $(b+3)^2 F_b<4$ 也直接成立。清分母得到

$$
 4\cdot42\prod_{i=1}^5(b+i)-24\cdot120(b+3)^2b(b-1)>0,
$$

令 $b=4+x$ 后系数均为正。于是若 $m\ge1$ 或 $v=0$，表中上界和 $3/4$ 因子保证 $p=6$ 时 $H<1/9$，$p\ge7$ 时 $H<4/p^2$。

**剩下 $m=0,v=1$。** 此时 $N=k+\rho$。若 $k=2$，只能是 $t=5$，在 $p=6$ 时也直接代入得 $H<1/9$。设 $k\ge3$，有

$$
 H\le F_{p-3}(k,0),
 \tag{10}
$$

且等号恰在方向 III 取得。事实上，左邻最高项在四个方向上依次为

$$
 (k-2)(2k-3)+(k-1),\quad (k-2)(2k-5),\quad
 (k-2)(2k-3),\quad(k-2)(2k-2).
$$

见[逐方向计数](../Lean/Patterns/PermanentCounts.lean)。中、右两项为 $W(T,b),W(T+2,b-2)$。方向 II 的 $T=2k$ 与 III 相同，左项更小。方向 I、IV 的 $T=2k+1$，只需把 I 与 III 比较。由 $b\ge3$，两者之比至多为

$$
 \frac{(k-2)(2k-3)+(k-1)}{(k-2)(2k-3)}
 \frac{(2k+1)^2}{(2k+3)(2k+4)}<1.
$$

清分母后差为 $25+130x+96x^2+16x^3$，$x=k-3$。由表及递减性，$p\ge7$ 时仍有 $H<4/p^2$。

<a name="eight"></a>
## 6　八位模式的切换

$p=6$ 时，(10) 右端为 $F_3(k,0)=B(k)$。它从 $k=3$ 到 $6$ 严格递增，之后严格递减。前三步直接比较。对 $k=6+x$，将 $B(k)-B(k+1)$ 通分，分子关于 $x$ 的系数均严格为正。

只需夹住 $C_6$。记 $f_p(u)=4u^{p-2}/S_p(u)^2$。一边直接代入，另一边令 $x=1-u$，对 $0<u\le1$ 有

$$
 S_6(u)/u^2= u^{-2}+u^2+u^{-1}+u+1+u^3
 \ge5+5x^2+u^3\ge6-3x+7x^2\ge159/28>\sqrt{32}.
$$

于是

$$
 B(12)<f_6(5/6)\le C_6<1/8<B(11).
$$

这给出 $K=11$ 与 $K=12$ 之间的严格切换及全部等号情形。所有推断只比较固定中心的极限，不涉及交换权重与得分极限。

<a name="lean"></a>
## 7　验证范围

[Lean 主定理](../Lean/Patterns/FixedRateMaximum.lean)中，`best_lub` 给出上确界，`attained_iff` 判定何时能取到，`best_iff` 列出全部等号位置。形式化定义用参数 $1/u>1$ 对 (5) 右端取上确界，来表示 $C_P$。下面给出转到闭区间极大值的证明。全权重估计 (6) 另见正文。

| 步骤 | Lean 源码 |
|---|---|
| 从实际二元串计数出发 | [存在性](../Lean/Patterns/FixedRateClassification.lean) · [极限及归一化](../Lean/Patterns/FixedRateScore.lean) |
| 任意门槛的满次数情形 | [严格上界](../Lean/Patterns/FixedRateFull.lean) · [取整构造](../Lean/Patterns/FixedRateApproximation.lean) · [上确界](../Lean/Patterns/FixedRateCap.lean) · [端点](../Lean/Patterns/FixedRateEndpoint.lean) |
| 加入短行的两种余量 | [半数界](../Lean/Patterns/FixedRateSpeed.lean) · [门槛 $P=2,3$](../Lean/Patterns/FixedRateLow.lean) · [门槛 $P=4,5$](../Lean/Patterns/FixedRateSharp.lean) |
| 分离八位例外 | [正次数](../Lean/Patterns/FixedRatePositive.lean) · [零次](../Lean/Patterns/FixedRateFlat.lean) · [$p\ge6$ 的所有短行](../Lean/Patterns/FixedRateWide.lean) |
| 确定切换位置 | [方向](../Lean/Patterns/FixedRateOrientation.lean) · [峰值](../Lean/Patterns/FixedRateEight.lean) · [比较](../Lean/Patterns/FixedRateSix.lean) · [取到的中心](../Lean/Patterns/FixedRateCandidate.lean) · [二分](../Lean/Patterns/FixedRateSwitch.lean) |
| 计算曲线最大值 | [临界点方程](../Lean/Patterns/FixedRateEquation.lean) · [上下界与严格递减性](../Lean/Patterns/FixedRateOptimizer.lean) |

<a name="moment"></a>
### 由一个根得到唯一极大值

取 $p\ge3$ 和 $m=p-2$。将 (1) 改写为 $M(u)=\sum_{i=0}^{p-1}(2i-m)u^i=0$。由于 $M(0)=-m$，$M(1)=p$，有一个[内点根](../Lean/Patterns/FixedRateMoment.lean)。对任意 $q\ge0$ 及整数 $i\ge0$，[幂的不等式](../Lean/Patterns/FixedRateTangent.lean)给出

$$
 q^{2i}\ge q^m(1+(2i-m)(q-1)).
$$

若 $q\ne1$，在 $i=0$ 处为严格不等式。乘以 $u^i$ 求和，一次项恰好消掉，故 $S_p(q^2u)>q^m S_p(u)$。任取 $v\ge0,\ v\ne u$，令 $q=\sqrt{v/u}$，即得 $f_p(v)<f_p(u)$。所以[每个内点根都是唯一极大点](../Lean/Patterns/FixedRateVariational.lean)，从而根也唯一。

### 另一条短行证明

第 5 节在形式化时还可以缩短。对 $m\ge1$，用

$$
 2(k+1)(k+2)\le (N+2)(N+3)(m+1).
$$

在 $k=N+m$ 时右减左为 $(m-1)(N^2+N-2m-2)$。由[得分因子的乘积界](../Lean/Patterns/FixedRatePair.lean)可复用铺法比值。当 $v=1$ 时，只需在高度 $2N-1$ 上核对 $b=3,4,5$ 的[三个多项式](../Lean/Patterns/FixedRateStarts.lean)，再[对余量和高度归纳](../Lean/Patterns/FixedRateGain.lean)。当 $v=0$ 时，少掉的 $T-3$ 因子已经够用。若 $m=0$，则保留左项的精确边界贡献。

[Lean 例子](../Lean/FixedRateTest.lean)覆盖切换两侧。[独立整数脚本](verify_fixed_rate.py)检查第 5 节原来的四个多项式界，并对照有限字长的实际计数。
