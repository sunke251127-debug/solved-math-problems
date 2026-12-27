# 整条权重轴上，竞争模式能有多长？

[English](Uniform.md) · [模型与参照](Axis.zh-CN.md#model) · [有权重上限时](LongPattern.zh-CN.md) · [选取整数串长](IntegerSearch.zh-CN.md#search) · [测试](UniformTest.lean)

**给定得分范围后，所有非负权重可以共用同一批模式。** 固定 $P,K\ge1$ 和 $K\le k\le J$。设实际额外模式长为 $p+2$，串长为 $n$，中间计数为正，归一化间隙为 $G$。令

$$
L=\lfloor K/2\rfloor,\qquad M=J+3,\qquad
B=\max\{104M^3P,\ 32M^2L(L+1)P^2\}.
$$

对四个方向、全部拆分和每个有限串长 $n\ge1$，都有

$$
p\ge B\quad\Longrightarrow\quad
G(z)\ge D_K(z/P^2)+\frac{1}{3n}\qquad(z\ge0).
$$

[`Patterns.Weighted.Uniform.third`](Patterns/UniformCutoff.lean) 包括等号处。严格失效和取等都要求 $P\le p<B$。当 $K=1$ 时，第二项消失。[`Patterns.Weighted.Uniform.combined`](Patterns/UniformCutoff.lean) 还允许在 $B$ 与原来的 $\max\{5,\lceil32M^2z\rceil\}$ 中取小。两个界各自在不同的权重范围有用。

| $P,K,J$ | $104M^3P$ | $32M^2L(L+1)P^2$ | 从哪个 $p$ 起排除 |
|---|---:|---:|---:|
| $2,4,7$ | 208,000 | 76,800 | 208,000 |
| $16,4,7$ | 1,664,000 | 4,915,200 | 4,915,200 |

表中的截断是充分界。[另一个跨得分配对证明](../two-run/critical-function/07-search-transport.md)用其他估计和外部计算处理得分无上界的情形。这里的 Lean 推导只用有限行递推、已有的固定权重估计和参照多项式。

<a name="finite"></a>

## 1　哪些数量与权重无关？

取 $j$ 为不小于 $K$ 的最小奇数。假设 $J\ge j$，使逼近参照所需的两个得分都在范围内。[`Patterns.Weighted.Uniform.search`](Patterns/UniformSearch.lean) 把参照和[选出的整数串长](IntegerSearch.zh-CN.md#search)处的正中心值取最小，得到范围内的准确下确界，并保留每个达到它的中心。[`Patterns.Weighted.Uniform.smaller`](Patterns/UniformSearch.lean) 使用当前权重下较小的界，结论相同。

候选列可以固定，具体选取的串长可随 $z$ 改变。分别计算每种拆分，由 [`Patterns.Weighted.Uniform.search_count`](Patterns/UniformCount.lean) 和 [`Patterns.Weighted.Uniform.band_count`](Patterns/UniformCount.lean)，**每个**权重处候选数和并列最优数的上界依次为

$$
\begin{aligned}
&4B^2J\big(\max\{1+(J+2)B,2J+2\}+2(4(J+1)-2)\big),\\
&4B^2J\big((J+2)B+2(J+1)\big).
\end{aligned}
$$

对全得分的下确界，[`Patterns.Weighted.Uniform.global_count`](Patterns/UniformCount.lean) 仍以第二个数控制 $k\le J$ 的全部最优中心。对满足 $G\le D$ 且 $p\to\infty$ 的任意序列，[`Patterns.Weighted.Uniform.score_diverges`](Patterns/UniformCount.lean) 给出 $k\to\infty$，即使权重本身也趋于无穷。

一阶许可区间内可用[一张固定串长表](Ray.zh-CN.md)。权重充分大后，所有最优中心组成的集合也不再变化。

<a name="product"></a>

## 2　为什么误差只需和权重成正比

用 $A,B_1,C$ 记三个相邻得分的计数，用 $A_0,C_0$ 记两端在零权重时的计数。本节写 $m=k+3$。只要求 $p\ge16m$，就有

$$
p^2(AC-A_0 C_0)\le 8704m^4 z B_1^2.
$$

[`Patterns.Weighted.Uniform.product`](Patterns/UniformWords.lean) 的有限证明如下。用 $F_{r,s}(a)$ 表示[带越界保护的二项式行](Patterns/WeightedLimit.lean)，这里 $a$ 表示偏移量，与两个指数无关。从 $\binom{n-a}{s}$ 开始，$a>n$ 时取零。普通步对 $1$ 至 $p$ 的偏移求和，首步允许一个额外边界项。双格占两步，偏移 $p$，乘权重 $z$。三项的首项下标为 $r,s\le k$，之后两个下标每次都各增一。

1. **标记一个双格。** 在零权重时消失的每一项都能标记。[`Patterns.Weighted.Uniform.delete`](Patterns/UniformDelete.lean) 将第 $r+2$ 行的增量控制在 $(r+1)z F_{r,s}(a+p)$ 以内。其余双格仍保留原权重。
2. **预留所有可能的双格。** 令 $N=n-a-\lfloor r/2\rfloor p$。若 $N\ge p$，[`Patterns.Weighted.Uniform.row_change`](Patterns/UniformReserve.lean) 和 [`Patterns.Weighted.Uniform.half`](Patterns/UniformShifts.lean) 说明偏移至多 $N/(4m)$ 后至少保留一半计数。在普通步求和中取 $\lfloor p/(8m)\rfloor$ 项，帕斯卡求和中取 $\lfloor N/(8m)\rfloor$ 项。这个[矩形](Patterns/UniformRectangle.lean)给出 $npA\le512m^3B_1$。零权重时只要 $n-a\ge p$，就有 $npA_0\le512m^3B_1$。
3. **选择交叉项的归属。** 写 $X=A-A_0$ 和 $Y=C-C_0$。[两种展开](Patterns/UniformProduct.lean)分别使用不同的短偏移估计。两种情形都有 $pY\le mznB_1$。当 $n-a<p$ 时，双格没有贡献。

| 剩余长度 | $AC-A_0C_0$ | 其余用到的界 |
|---|---|---|
| $N\ge p$ | $XC_0+AY$ | $p^2X\le16mzA,\quad C_0\le npB_1$ |
| $N<p\le n-a$ | $XC+A_0Y$ | $p^4X\le4096mzB_1,\quad C\le mnpB_1,\quad n\le mp$ |

[两次或四次偏移](Patterns/UniformReplace.lean)给出 $X$ 的界。表中第二行对 $C$ 的控制来自[取走一个双格后的归纳](Patterns/UniformShort.lean)。乘积证明不需要除以计数。中间计数随权重不减，且在 $p\ge2$ 时正支撑不变。此时相除得到 [`Patterns.Weighted.Uniform.fall`](Patterns/UniformGap.lean)，

$$
G(z)\ge G(0)-8704m^5 z/p^2.
$$

<a name="odd"></a>

## 3　与参照函数比较

置 $t=z/P^2$。若 $t\le L(L+1)$，最大值中的第二项保证 $32m^2z\le p$，可直接用[固定权重界](LongPattern.zh-CN.md)。其余情形由[奇偶配对递推](Patterns/UniformOdd.lean)得到，对 $0\le l\le L$，

$$
tC_{2l}(t)\le(t+l(l+1))t^l,\qquad C_{2l+1}(t)\le2(l+1)t^l.
$$

因此 $t^j/C_j(t)^2\ge t/(j+1)^2$。若 $j>k$，则 $j=k+1\ge3$ 且 $t>2$。从 $Q_j$ 换到 $Q_k$ 消耗的差距至多是奇数列下降量的六分之一。[`Patterns.Weighted.Uniform.drop`](Patterns/UniformReference.lean) 和 [`Patterns.Weighted.Uniform.slope`](Patterns/UniformSlope.lean) 给出

$$
D_K(t)\le Q_k-\frac{5t}{6(j+2)}
\le Q_k-8704m^5 z/p^2.
$$

最后一步用到 $j+2\le m$、$p\ge104m^3P$ 和 $5\cdot104^2\ge6\cdot8704$。固定权重定理在零权重时给出 $G(0)\ge Q_k+1/(3n)$。合并即得所述余量。
