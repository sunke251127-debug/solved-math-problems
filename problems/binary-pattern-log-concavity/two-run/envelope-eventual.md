# 串长充分大时，哪些权重保持严格对数凹？

[统一极值定理](envelope.md) · [任意目标](eventual-targets.md) · [逐列 Lean 定理](../Lean/Patterns/EventualSwitch.lean) · [临界实例](../Lean/Patterns/EventualExamples.lean) · [精确计算器](eventual_bound.py) · [交叉检验](verify_eventual.py)

**Sharp eventual log-concavity.** Fix the minimum extra pattern length and the score cutoff. For every sufficiently large word length, all four orientations and all permitted pattern lengths and scores are strictly log-concave exactly below a single polynomial root. This root tends to an explicit limit. At the limit the first retained odd score decides strictness, with exactly one change from inclusion to exclusion as the cutoff grows. The first excluded odd scores are 19, 109 and 757 for minimum lengths 3, 4 and 5.

**比较范围。** 列极限给出临界值的候选，不能决定临界点本身，也不保证所有列共用起始串长。下文把固定列的符号、移动列的一致控制与短串例外分开。[命题、来源与验证范围](../../../CONTRIBUTIONS.zh-CN.md#eventual)

令最小奇数列的极限为零，就得到临界方程。还须证明对模式长度和权重一致的起点，并判定临界端点归属。$19,109,757$ 是相应的首个排除端点的奇数列号。与单一无权模式对的最终严格性比较见[复核第 6 组](review.zh-CN.md#r6)。

## 1. 临界权重和端点

[四个方向](envelope.md)中，基本模式是 $10$ 或 $01$，额外模式是 $0^a1^b$ 或 $1^a0^b$，$a,b\ge1$，$p=a+b-2$。末位为 1，重叠命中全部计分。每次额外命中再把权重乘以 $z\ge0$。记总权重为 $b_{n,k}$，仅在 $b_{n,k}>0$ 处考察

$$
 G_{n,k}=(k+1)(1-b_{n,k-1}b_{n,k+1}/b_{n,k}^2).
$$

固定 $P,K\ge1$。记 $\mathcal L_n(z)$ 为 **四个方向、所有 $p\ge P$、所有拆分和 $k\ge K$ 同时有 $G_{n,k}>0$**。令 $j$ 为不小于 $K$ 的最小奇数，$m=j+1$。设

$$
 A_0=A_1=1,\qquad A_{i+2}=A_{i+1}+tA_i,\qquad
 A_j(t_m)^2=m t_m^j,\quad t_m>0,\qquad U=P^2t_m.
 \tag{1}
$$

**定理一。** 对每个 $P$，恰有一个奇数 $J(P)$ 使以下结论对任意 $K$ 和任意 $0\le l\le u<\infty$ 成立。

$$
 \boxed{\displaystyle
 \big[\exists N\ \forall n\ge N\ \forall z\in[l,u],\ \mathcal L_n(z)\big]
 \ \Longleftrightarrow\
 u<U\quad\text{或}\quad (u=U\ \text{且}\ j<J(P)).}
 \tag{2}
$$

若右侧不成立，**每个充分大的串长**都有反例。取权重 $u$、方向 IV 即 $10$ 配 $1^a0^b$、$p=P$、$k=j$，任一允许拆分都给出 $G_{n,j}<0$。因此在 (2) 左侧改为只看任意无界串长集合，甚至只要求无穷多行同时满足非严格不等式，答案不变。取 $l=u$ 就是指定单个权重。

| 最短额外长度 $P+2$ | 首个排除端点的奇数列 $J(P)$ | 首次排除端点的截断 $K$ |
|---:|---:|---:|
| 3 | 19 | 18 |
| 4 | 109 | 108 |
| 5 | 757 | 756 |
| 6 | 5,521 | 5,520 |
| 7 | 40,707 | 40,706 |
| 8 | 300,671 | 300,670 |

每一对截断 $K=j-1,j$ 共用一个临界权重和同一个端点判定。$j=1$ 时只取 $K=1$，$U=P^2/2$，端点总是包含。$P=1$ 时，第 17 列的 $U$ 约为 $17.29528151656$，端点包含。第 19 列的 $U$ 严格介于 $20.40578531350523$ 和 $20.40578531350524$ 之间，端点排除。

**短串会改变答案。** 取 $P=1,K=17,z=17$，(2) 成立。但对 $10$ 配 $110$ 或 $100$，在 $n=35$ 处

$$
 (b_{35,16},b_{35,17},b_{35,18})
 =(110719561043033334,\ 123291672486411123,\ 139556271423828090).
$$

中项平方减两邻项乘积等于 $-250772608352197199513647177430931$。见[从原始串计数出发的 Lean 反例](../Lean/Patterns/EventualReversal.lean)。要求从 $n=1$ 开始全部成立时，可用[小权重全长定理](envelope-endpoint.md)和[任意给定权重的有效归约](envelope-effective.md)。

## 2. 每一行的阈值

下文单独写 $b_i(z)$ 时取方向 IV、$p=P$、固定串长 $n$，分数为 $i$。由[计数公式](pattern-families.md)，

$$
 b_i(z)=\sum_{h=0}^{\lfloor i/2\rfloor}\binom{i-h}{h}z^h
 \sum_{v=0}^{i-2h}(-1)^v\binom{i-2h}{v}
 \binom{n-P(h+v)}{2i+1-2h}_+ ,
 \tag{3}
$$

其中上标小于下标时取零。令 $T_n(z)=b_j(z)^2-b_{j-1}(z)b_{j+1}(z)$。

**定理二。** 存在只依赖于 $P,K$ 的 $N_0$。对每个 $n\ge N_0$，$T_n$ 有唯一正根 $\rho_n$，且

$$
 \boxed{\quad\forall z\ge0,\qquad \mathcal L_n(z)\ \Longleftrightarrow\ z<\rho_n.\quad}
 \tag{4}
$$

根处恰好是上述方向、长度和奇数列取等。所有其他允许的中心严格。超过根时这一列严格反向。令

$$
 x=(1+4t_m)^{-1/2},\qquad r=\frac{1-x}{1+x},\qquad
 v=\frac{1-r^m}{1+r^m},\qquad X=\frac{mx}{v},
$$

$$
 \Lambda_m=\frac{m-1}{m+1}(X-x^2)-x^2-1 .
$$

则有

$$
 \rho_n= U+\frac{D}{n}+O_{P,K}(n^{-2}),\qquad
 D=\frac{(m+1)U(P-\Lambda_m)}{X-x^2}\ne0.
 \tag{5}
$$

$j<J(P)$ 时最终严格递减至 $U$，$j\ge J(P)$ 时最终严格递增至 $U$。因此在去掉任意有限段短串后，两端仍有不同的取等行为。例如，$D<0$ 时，令 $u$ 从下方趋于 $U$，最后一个使 $\mathcal L_n(u)$ 失败的串长为 $|D|/(U-u)+O_{P,K}(1)$。$D>0$ 时，令 $u$ 从上方趋于 $U$，最后一个通过的串长为 $D/(u-U)+O_{P,K}(1)$。两式都由 (5) 和最终单调性反解。

## 3. 为什么一列能决定整行

写 $Q_i=(i+1)/(i+2)$。对奇数 $j$，方向 IV 的列极限为

$$
 B_j(t)=Q_j\left(1-\frac{m t^j}{A_j(t)^2}\right),\qquad t=z/p^2.
$$

因 $A_j(t)=\sum_h\binom{j-h}{h}t^h$，$jA_j-2t A_j'$ 的各项系数为正，且 $2\deg A_j=j-1$。故 $B_j$ 从 $Q_j$ 严格降至负无穷，(1) 的根存在且唯一。由[任意权重的列极限公式](envelope-exact.md)，对 $0\le z\le U$ 每一列的极限至少为 $\min(Q_K,B_j(U/P^2))=0$。

**固定列等号只能出现在方向 IV、$p=P,\ k=j,\ z=U$。** 具体理由是，偶数行指标的列极限至少为 $Q_k$。若行指标 $s$ 为奇数，前三个方向与 IV 在同一行指标上的下界比较至少多 $1/(s+2)$，见[极值序列证明第 2 节](envelope-extremizers.md)。对 IV 的奇数行，$B_{i+2}(t)>B_i(t)$，由 $A_{i+2}\ge(i+3)tA_i/(i+1)$ 逐项比较即可。再用 $B_j$ 严格递减即得。此处只用列极限比较，没有对权重设 $9/2$ 的上限。见 [Lean 等号分类](../Lean/Patterns/EventualIsolation.lean)。

**一致排除其他列。** 存在 $\epsilon,c>0$ 和 $N$，对 $n\ge N,\ 0\le z\le U+\epsilon$，去掉 IV、$p=P,\ k=j$ 后所有允许的 $G$ 均至少为 $c$。若不然可取 $n\to\infty,\ z\to z_*\in[0,U]$ 和其余中心，令 $\limsup G\le0$。分三种情形。

1. 若 $k\to\infty$，在 $z\le1$ 用[全长逐列严格界](uniform.md)和两项公式，所得下界一致趋于 1。在 $1\le z\le U+1$，用[大列估计](envelope-tail.md)取 $\delta=1/2$。右侧密度下界在此紧区间上有严格正的共同下界，由[有限归约第 2 节](envelope-effective.md)给出的有限长度截断和连续性得到。
2. 固定 $k$，若 $p\to\infty$，当 $p>n$ 时没有额外命中。其余取子列 $p/n\to c_0\in[0,1]$。[有限归约第 3 节](envelope-effective.md)的归一化在 $c_0>0$ 时给出前三个方向极限至少 1，方向 IV 极限严格大于 $Q_k$。在 $c_0=0$ 时分别趋于 1 和 $Q_k$。这些极限只用 $z$ 有界，主项来自零个双格的项。也可在 $z\le1$ 直接用全长逐列严格界和 $p\to\infty$ 的列极限。
3. 固定 $k,p$ 及方向，三个相邻计数在充分大的 $n$ 上都是 $n,z$ 的多项式。相应最高次系数在 $0\le z\le U+1$ 的整个紧区间严格为正，故列极限一致。第一段的等号分类排除了剩余可能。

这给出了**同一个**起始串长，允许模式长度、分数和权重同时随 $n$ 改变。

**正根及半直线。** $b_i$ 关于 $n$ 的首项为 $P^i A_i(z/P^2)n^{i+1}/(i+1)!$。由 $A_j^2-A_{j-1}A_{j+1}=(-t)^j$，

$$
 \frac{(m+1)(m!)^2}{P^{2j}n^{2m}}T_n(P^2t)
 \longrightarrow A_j(t)^2-mt^j.
 \tag{6}
$$

这是逐系数收敛，次数至多为 $j$。极限从常数项到 $j-1$ 次项全部严格正，最高次项严格负。故充分大的 $n$ 也有相同符号。除以 $t^j$ 后在 $t>0$ 上严格递减，从正无穷到负值，因而只有一个正根。中心对所有非负权重均有支撑。由 (6) 得 $\rho_n\to U$，最终 $\rho_n<U+\epsilon$，结合上一段就证明了 (4)。这里 **无须截断 $z$**，因为更大的权重都被同一个反例排除。

## 4. 首项为零时的一阶修正

对方向 IV 取 $p=P$。令 $f_i=tA_i'/A_i$，即双格数的带权均值，$\delta_i=f_{i+1}-f_i$。当 $z$ 靠近 $U$ 时，[计数展开](open-length.md)给出

$$
 G_{n,j}=B_j(t)+(m-B_j(t))\frac{d_j}{n}+O(n^{-2}),\qquad
 d_j=P+2-(m+1)\delta_j+(m-1)\delta_{j-1}.
 \tag{7}
$$

确实，固定双格数 $h$ 时，每个单格的代价均匀分布在 $1,\ldots,P$，每个双格代价为 $P$。第 $i$ 列的平均总代价为 $i(P+1)/2-f_i$。展开移位二项式，计数除以首项后的 $1/n$ 系数为

$$
 -(i+1)\big(i(P+2)/2-f_i\big).
$$

取相邻三项比值即得 (7)。只涉及有限次求和，且分母常数项非零，对任意给定的有限权重邻域都有一致余项。见[任意方向的一阶极限](../Lean/Patterns/EventualRate.lean)。

以下用 $x,v,X$ 在临界点附近也表示把 $t_m$ 换成 $t$ 后的函数。写 $t=(2\sinh s)^{-2}$，则 $x=\tanh s,\ v=\tanh(ms)$，且 $t\,d/dt=-(x/2)d/ds$。由递推的两根式

$$
 A_i=t^{i/2}\frac{1}{\cosh s}
 \begin{cases}
 \sinh((i+1)s),&i\text{ 奇},\\
 \cosh((i+1)s),&i\text{ 偶}.
 \end{cases}
$$

因此 $2f_j=j+x^2-X$，在两邻列 $i=j\pm1$ 时有
$2f_i=i+x^2-(i+1)x\tanh((i+1)s)$。令 $q=1/v$，利用
$\tanh((m\pm1)s)=q-(q^2-1)/(q\pm x)$ 代回得到

$$
 d_j=P+1+xq-\frac{q^2-1}{q^2-x^2}
               \big((m^2+1)xq-2mx^2\big).
 \tag{8}
$$

在根 $t_m$ 上，$\sinh^2(ms)=m\cosh^2s$，所以

$$
 m(1-v^2)=v^2(1-x^2),\qquad
 X^2=mx^2(m+1-x^2),\qquad
 d_j=P-\Lambda_m.
 \tag{9}
$$

最后一个等式也可由[带权总代价递推](../Lean/Patterns/EventualMoment.lean)和[临界位置的代数恒等式](../Lean/Patterns/EventualContact.lean)直接得到，不需要微分双曲函数。

在 $z=U$，$dB_j(z/P^2)/dz=-Q_j(X-x^2)/U<0$。充分大的 $n$ 以后，(6) 左侧是 $1/n,t$ 的多项式。隐函数定理使正根成为 $1/n$ 在零点附近的解析函数。由 (7) 取一阶项即为 (5)。只要 $D\ne0$，解析性还给出 $\rho_{n+1}-\rho_n=-D/n^2+O(n^{-3})$。

## 5. 为什么不需要再判二阶项

$P-\Lambda_m$ 与下式同号。这里 $y=x^2$。

$$
 E(P,m,y)=\big((P+1)(m+1)+2my\big)^2-m(m-1)^2 y(m+1-y).
 \tag{10}
$$

由 (9)，这是两个正数的平方差，其差为 $(m+1)(P-\Lambda_m)$。当 $m=2$ 时，$t_2=1/2$ 且 $\Lambda_2=-1$。

若 $m\ge4$，则 $t_m$ **既不是有理数，也不满足任何非零有理二次方程**。设 $w=1/t_m$，$R(w)=w^{(m-2)/2} A_{m-1}(1/w)$。它是首一整系数多项式，系数为正，且

$$
 wR(w)^2=m.
$$

该方程在全实轴只有一个实根，负半轴不可能，正半轴严格递增。若 $w$ 为有理数，首一性迫使它是正整数。但 $R(1)=A_{m-1}(1)\ge m-1$，故 $R(1)^2>m$。若 $w$ 的次数为二，另一个共轭也必须是不同的实根，同样矛盾。取倒数不改变这两个排除结论。[Lean](../Lean/Patterns/EventualQuadratic.lean)用两项线性表达式同时代入两个实根，避免预设最小多项式的次数。

将 $y=1/(1+4t_m)$ 代入 (10) 并乘 $(1+4t_m)^2$，所得二次式的首项系数为 $16(P+1)^2(m+1)^2>0$。所以 (10) 永不为零，(5) 的一阶项总能决定方向。

## 6. 为什么端点只切换一次

随着偶数 $m$ 递增，$t_m$ 严格递增，由第 3 节的奇数列比较即知。因此 $x$ 严格递减。另一方面，$A_{m-1}$ 的最高次项是 $(m/2)t^{(m-2)/2}$。代入 (1) 得 $4t_m\ge m$，故 $x^2\le 1/(m+1)$。由 (9)，

$$
 v_m^2=\frac{m}{m+1-x^2}<\frac{m+2}{m+3}<v_{m+2}^2.
$$

中间的不等式等价于 $(m+2)x^2<2$。函数

$$
 R_0(a)=\frac1a\log\frac{1+a}{1-a}\qquad(0<a<1)
$$

严格递增，因为分子的导数 $2/(1-a^2)$ 严格递增，且分子在零点消失。于是 $X=R_0(v)/R_0(x)$ 严格递增且趋于无穷。由于 $X>x^2$，表达式
$(m-1)(X-x^2)/(m+1)-x^2-1$ 也严格递增且无界。令

$$
 J(P)=\min\{j\ge1:\ j\ \text{为奇数},\ \Lambda_{j+1}>P\}.
$$

由第 5 节，没有等号。这样 (5) 的符号、(4) 和 (2) 均已证明。$m=4$ 时代入 $x^2\le1/5$ 和 $X^2=4x^2(5-x^2)$ 得 $\Lambda_4<1$，故首个排除端点的截断确为 $J(P)-1$。见 [Lean 单调性](../Lean/Patterns/EventualOrder.lean)和[存在唯一性](../Lean/Patterns/EventualSwitch.lean)。

**分界点有多大？** 记 $L=\log(2\sqrt m)$。由 $x^2\le1/(m+1)$ 先得 $s=O(m^{-1/2})$，再由 $ms=\operatorname{arsinh}(\sqrt m\cosh s)$ 得 $s=O(L/m)$。再代回即得

$$
 ms=L+\frac{1}{4m}+O(L^2/m^2),\qquad
 X=ms\left(1+\frac1{2m}+O(L^2/m^2)\right),
$$

$$
 \Lambda_m=L-1+\frac{1/4-3L/2}{m}+O(L^3/m^2).
$$

特别地 $J(P)\sim e^{2P+2}/4$。更精细地，令 $M=e^{2P+2}/4+3(P+1)-1/2$，则

$$
 -O(P^3e^{-2P})\ \le\ J(P)+1-M\ \le\ 2+O(P^3e^{-2P}).
$$

事实上 $J(P)+1$ 与前一个偶数夹住过渡位置。用上一式中去掉余项的光滑函数，它在 $M$ 处为 $P+O(P^3e^{-4P})$，在 $m\sim M$ 上的导数为 $(1+o(1))/(2M)$，即得所列误差。实际取整使用精确判据，不按渐近式舍入。

## 7. 复算与证明范围

~~~sh
python3 eventual_bound.py 1 17
python3 eventual_bound.py 1 19 --weight 20.41
python3 eventual_bound.py 2 --first-open
python3 eventual_bound.py 1 17 --row 35
python3 -B verify_eventual.py
~~~

* [计算器](eventual_bound.py)以整数包住 $x$。对试值 $0<x<1$ 置 $r=(1-x)/(1+x)$，比较 $(1-x^2)(1-r^m)^2$ 和 $4mr^m$。由第 4 节，前者大等于后者等价于 $\sinh^2(ms)\ge m\cosh^2s$，也就是 $x\ge x_m$。用反复平方得到 $r^m$ 的外向舍入二进区间。若区间重叠便把位数加倍。$m\ge4$ 时根不可能是有理 $x$，$m=2$ 时 $x=1/\sqrt3$ 也不可能。由区间宽度随精度趋零和 (10) 不取零，各比较必停机。求首个排除位置时先倍增再二分，不展开至第 $j$ 列。
* `--row` 只计算给定串长下这一列的正根。先验证系数符号，再用整数二分隔离。**不能据此断言某个指定小串长的其他列都通过**。定理二是在所有充分大的串长上给出整行结论。
* [交叉检验](verify_eventual.py)用未归一化的整数递推核对 2,178 个权重测试，用双格数均值直接夹住 183 个一阶项，另用逐位读入的后缀计数核对 1,568 个行列式和五个反向实例。还检验前十个分界点、108 个一阶展开和正根移动。检验不替代一般证明。
* **Lean 的量词范围。** [逐列定理](../Lean/Patterns/EventualColumns.lean)从原计数证明了 (2) 中把 $\exists N$ 放到方向、模式、权重和分数之后的版本。失败方向对一个固定反例族的每个充分大串长成立，因而证明了原量词次序的必要性。[分界点定理](../Lean/Patterns/EventualSwitch.lean)及[前三个精确分界点](../Lean/Patterns/EventualExamples.lean)也由内核检查，见[独立测试](../Lean/EventualTest.lean)。第 3 节的统一起点、整行多项式根的解析展开和分界点渐近式仍使用本文的解析证明。
