# 卷积何时保留二项式幂归一化的对数凹性

**定理 1 的充分性已有公开证明。** Feihu Liu（2026）的[初版引理 A.1，第 49 页](https://arxiv.org/pdf/2610.06338v1#page=49)已有此陈述，[第三版第 48–51 页](https://arxiv.org/pdf/2610.06338v3#page=48)给出 Lorentzian 算子证明。允许非满容量支撑。定理 2 的充分性可在同一符号的两坐标分别用幂，见[代换和符号验证](convolution-prior.md)。因此两项充分性的贡献分别计为已知结论和证明的小幅推广。下文保留局部卷积的初等证明，第 4 节单独证明必要性。双向 Lean 验证另计。[分类与出处](../../../CONTRIBUTIONS.zh-CN.md#powers)

设 $a=(a_0,\dots,a_M)$、$b=(b_0,\dots,b_N)$ 非负，正支撑各为一个区间。允许支撑严格小于给定范围，区间外补零。令 $h_k=\sum_{i+j=k}a_i b_j$。

**定理 1。** 对于给定实数 $\alpha$，如果
$$
\left(\frac{a_i}{\binom Mi^\alpha}\right)_{i=0}^M,\qquad
\left(\frac{b_j}{\binom Nj^\alpha}\right)_{j=0}^N
$$
对数凹，就一定有
$$
\boxed{\displaystyle \left(\frac{h_k}{\binom{M+N}k^\alpha}\right)_{k=0}^{M+N}
\text{ 对数凹}}
$$
对所有容量和上述输入成立，当且仅当 $0\le\alpha\le1$。

**定理 2。** 更一般地，可在每一行将第 $i$ 项乘以
$$
(i!)^\alpha\,((M-i)!)^\beta,
$$
对另一个分量和卷积结果分别换成其容量。归一化后的对数凹性对任意输入、任意容量都在卷积下封闭，当且仅当
$$
\boxed{(\alpha,\beta)\in[0,1]^2.}
$$
两个指数相等时，乘法因子只比定理 1 多一个与 $i$ 无关的正因子 $(M!)^\alpha$。

以下证明来自[局部卷积定理](local-convolution.md)。它给出每一列的估计，还可以把上界加强到逐个拆分的加权平均。普通对数凹的卷积封闭性以及 $\alpha=\beta=1$ 的有限阶超对数凹性均为经典结果，后者是 [Liggett 定理](https://arxiv.org/pdf/0804.1181#page=1)。本页考察两端独立的连续幂次及其精确适用范围。

## 1. 同时控制低分端和高分端

记 $R_a(k)=a_{k-1}a_{k+1}/a_k^2$。只在 $k\ge1,\ a_k>0$ 处使用这个比值。取 $0\le c,d\le1$ 和实偏移 $s,u\ge0$，要求
$$
R_a(k)\le \left(1-\frac{c}{k+s+1}\right)
             \left(1-\frac{d}{M-k+u+1}\right).
\tag{1}
$$
对 $b$ 取同样的 $c,d$ 和自己的偏移 $t,v$。则 $h$ 满足
$$
\boxed{\displaystyle R_h(k)\le
\left(1-\frac{c}{k+s+t+1}\right)
\left(1-\frac{d}{M+N-k+u+v+1}\right).}
\tag{2}
$$

**证明。** 支撑端点的左边为零。其余情形令 $m=k-1$，在局部卷积定理 (5) 中使用 $D(i)=i+s$ 和 $E(j)=j+t$。对 $i+j=m$ 且 $a_i b_j>0$ 的每个拆分，记 $x=M+u-i$、$y=N+v-j$。若两项都允许加一，由 (1) 可用的额外余量为 $d/x$ 和 $d/y$。二者的并联和为
$$
\frac{(d/x)(d/y)}{d/x+d/y}=\frac{d}{x+y}.
$$
$d=0$ 时直接取零。若第一项不能再加一，则使用第二项的 $d/y\ge d/(x+y)$，反之亦然。两个分量同时不能加一会与 $h_k>0$ 矛盾。由于 $x+y=M+N+u+v-m$ 与拆分无关，对所有拆分取平均便得到 (2)。

这个加强结论针对标量卷积。不能把它改成每项系数都非负的结论。取 $a=b=(1,1)$、$c=d=1$、偏移为零，在第一分量标记变量 $X$，有 $H_0=1,H_1=1+X,H_2=X$。差 $H_1^2-4H_0H_2=(X-1)^2$ 的一次项系数为 $-2$。

## 2. 两个可变的距离函数

用两个取值于 $[0,1]$ 的非增函数 $f,g$ 代替 (1) 中的常数。每个函数的自变量是它所在的分母。即
$$
R_a(k)\le\left(1-\frac{f(k+s+1)}{k+s+1}\right)
        \left(1-\frac{g(M-k+u+1)}{M-k+u+1}\right).
\tag{3}
$$
同样有 (2)，其中 $c=f(k+s+t+1)$、$d=g(M+N-k+u+v+1)$。

事实上，固定输出的 $k$，(2) 的证明只用到 $i+j=k-1,\ a_i b_j>0$ 的输入估计。此时 $i+s+2\le k+s+t+1$，且 $M+u-i\le M+N-k+u+v+1$。两个函数在分量处的取值都至少是对应的输出值。另一分量同理。因而逐列应用 (2) 的证明即可。

## 3. 充分性

这一节从局部不等式出发，不调用 Lorentzian 理论。实偏移下的标量定理另有[二阶 Schur 补证明](convolution-prior.md#3-a-scalar-lorentzian-proof-with-real-shifts)。两种推导的结论强度有别，双端的逐系数版本一般不成立。

对 $0\le\alpha\le1$ 和 $x\ge1$，置
$$
f_\alpha(x)=x\left[1-\left(1-\frac1x\right)^\alpha\right].
$$
在 $\alpha=0$ 时函数恒为零。其余情形由 $0\le t\le1$ 时 $t\le t^\alpha\le1$ 得 $0\le f_\alpha\le1$。若 $1\le x\le y$，使用 $t^\alpha$ 的凹性，
$$
\left(1-\frac1y\right)^\alpha
\ge\frac xy\left(1-\frac1x\right)^\alpha +1-\frac xy.
$$
因此 $f_\alpha(y)\le f_\alpha(x)$。取 $f=f_\alpha$、$g=f_\beta$，在 (3) 令偏移为零，变成
$$
R_a(k)\le \left(\frac{k}{k+1}\right)^\alpha
\left(\frac{M-k}{M-k+1}\right)^\beta
\qquad (1\le k<M).
\tag{4}
$$
这恰好是定理 2 的归一化对数凹条件。整理相邻二项式系数的比值即得定理 1。任意实指数只在内部使用 (4)，因此定义定理 2 时不会出现零的负次幂。

## 4. 必要性

Liu 的充分性无需这一方向。下列测试用于排除参数范围以外的全部指数，未就这些反例主张优先权。

只证明 $0\le\alpha\le1$。将两行都按各自容量反转会交换两个指数，卷积也恰好按总容量反转，所以同一论证也给出 $0\le\beta\le1$。

令 $M\ge2$，取支撑在前三个位置的行
$$
a=(1,1,q_M,0,\ldots,0),\qquad q_M=2^{-\alpha}(1-1/M)^\beta.
$$
唯一需要检查的内部不等式在 $k=1$ 取等。

* 取 $M=2$，再与容量为 1 的 $(0,1)$ 卷积。第 2 列的相邻比值仍为 $q_2$，所以需要 $(1/2)^\alpha(1/2)^\beta\le(2/3)^\alpha(1/2)^\beta$。这排除了 $\alpha<0$。
* 取两个相同的 $a$。卷积前三项为 $1,2,1+2q_M$，所以 $1+2q_M\le4q_{2M}$。令 $M\to\infty$，得 $1\le 2^{1-\alpha}$，即 $\alpha\le1$。

定理 1 的上端还可直接由 $(1,1)*(1,1)=(1,2,1)$ 得到。

## 5. 形式化入口

| 结论 | Lean 4.28 |
|---|---|
| 双端不等式与偏移相加 | [`Patterns.Conv.TwoSided.convolve`](../Lean/Patterns/ConvFinite.lean) |
| 两个非增函数 | [`Patterns.Conv.PairedLaw.convolve`](../Lean/Patterns/ConvProfilePair.lean) |
| 两个实指数的充分性 | [`Patterns.Conv.Powers.convolve`](../Lean/Patterns/ConvPower.lean) |
| 反转与必要性 | [`Patterns.Conv.PowerClosed.swap`](../Lean/Patterns/ConvPowerReverse.lean)、[`Patterns.Conv.powerClosed_iff`](../Lean/Patterns/ConvPowerSharp.lean) |
| 字面二项式系数与指数范围 | [`Patterns.Conv.binomial_iff`](../Lean/Patterns/ConvBinomial.lean)、[`Patterns.Conv.binomial_convolution_iff`](../Lean/Patterns/ConvPowerRange.lean) |

[独立检查](verify_local_convolution.py)使用整数及有理数重建双端有理参数的等号序列。任意实指数的论证由 Lean 处理。
