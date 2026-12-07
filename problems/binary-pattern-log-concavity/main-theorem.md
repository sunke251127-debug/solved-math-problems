# Ronova 定理 · 相对对数凹差的最优统一常数

设 $b_{n,k}$ 是长度为 $n\ge1$、以 1 结尾的二进制串中，模式 10 与 011 合计恰好出现 $k$ 次的串数。按起始位置计数，允许重叠。令

$$
d_n=\left\lfloor\frac{2n-2}{3}\right\rfloor,\qquad
\Delta_{n,k}=b_{n,k}^{\,2}-b_{n,k-1}b_{n,k+1}\quad(k\ge1).
$$

恰在 $0\le k\le d_n$ 时有 $b_{n,k}>0$。

**Ronova 定理。** 对任意实数 $C$，下列两个条件等价。

1. 对所有 $n\ge1$ 及 $1\le k\le d_n$，都有 $\Delta_{n,k}/b_{n,k}^{\,2}>C/(k+1)$。
2. $C\le 8/9$。

特别地，对所有这些 $n,k$，都有严格不等式

$$
\boxed{\displaystyle \frac{\Delta_{n,k}}{b_{n,k}^{\,2}}>\frac{8}{9(k+1)}.}
$$

在右端点 $k=d_n\ge1$，相对差恰为 1。在所有 $k\ge1$ 中，普通对数凹不等式恰在 $k>d_n$ 时取等号。

2026 年 12 月 1 日，FlareZ123/sniper 已给出上述支撑和正支撑内部的严格对数凹性。其固定下标系数公式给出 $b_{n,0}\sim2$、$b_{n,1}\sim3n$、$b_{n,2}\sim5n^2/2$，从而 $2\Delta_{n,1}/b_{n,1}^2\to8/9$。下文证明与该上限相匹配的统一下界。[严格对数凹的在先证明](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [固定下标的渐近式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

## 为什么 $8/9$ 不能再大

固定 $k=1$。把 $0,1,2$ 分别代入游程计数公式，当 $n\ge4$ 时，有

$$
b_{n,0}=2,\qquad b_{n,1}=3n-7,\qquad 2b_{n,2}=5n^2-35n+62.
$$

因此

$$
2\,\frac{\Delta_{n,1}}{b_{n,1}^{\,2}}
=\frac{8n^2-14n-26}{(3n-7)^2}
\longrightarrow \frac89 .
$$

给定任何 $C>8/9$，可以具体选取整数 $t>70/(9C-8)$ 并令 $n=t+5$。上式与 $8/9$ 之差是

$$
\frac{210t+424}{9(3t+8)^2}<\frac{70}{9(3t+8)}<C-\frac89 .
$$

所以在这个长度上，相对差的两倍严格小于 $C$。这也给出了 Lean 最优性定理所用的反例。

## 为什么 $8/9$ 对所有下标成立

游程计数给出正支撑。右端点由 $b_{n,k+1}=0$ 直接得到。以下取 $1\le k<d_n$，置 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$、$h=\lceil(k+2)/2\rceil$ 和 $e=n-h-k\ge1$。目标是 $R<(9k+1)/(9(k+1))$。二阶子式、牛顿不等式和带权 Cassini 不等式的推导见中文证明第 II 至 V 节。[游程公式与基础不等式](求解记录.md)

若 $k$ 为偶数，已有估计直接给出

$$
R\le\frac{k}{k+1}\,\frac e{e+1}<\frac{k}{k+1}.
$$

若 $k$ 为奇数，写 $k=2h-3$。令 $a_m=\binom{n-m}{k}$，$U=b_{n,k}$，$L=U/a_h$。游程和中 $m=h,h+1$ 的两项系数分别是 $h$ 和 $B=\binom{h+1}{3}$。又 $a_{h+1}/a_h=e/(e+k)$，故

$$
q=\frac e{e+k},\qquad L\ge h+Bq.
$$

我们先证明 $L^2\ge 9k/(9-8q)$。对 $h\ge2$ 有 $B\ge 2h-3$，因为 $h=2$ 时两边相等，而 $h$ 每增加 1，左边增加 $\binom{h+1}{2}\ge3$。在 $q=0,1$ 两端比较两个一次式，得到 $h+Bq\ge(h-1)(1+2q)$。再用 $(h-1)^2-k=(h-2)^2$ 以及

$$
(1+2q)^2(9-8q)=9+4q(1-q)(8q+7)\ge9
$$

即得所需估计。由于 $9-8q=(e+9k)/(e+k)$，它给出

$$
L^2\ge\frac{9k(e+k)}{e+9k}>
\frac{9ke(e+k+1)}{(e+1)(e+1+9k)}.
$$

最后的严格不等式用到了 $(e+1)(e+k)>e(e+k+1)$ 和 $e+1+9k>e+9k$。将 $a_{h-1}/a_h=(e+k+1)/(e+1)$ 代入带权 Cassini 估计，再乘以牛顿估计，便有

$$
R\le\frac{k}{k+1}\left(\frac{e}{e+1}+
 \frac{e(e+k+1)}{(e+1)^2 L^2}\right)
<\frac{k}{k+1}\left(1+\frac1{9k}\right)
=\frac{9k+1}{9(k+1)}.
$$

这证明了 $C=8/9$ 时的严格下界，所有更小的 $C$ 也随之成立。结合 $k=1$ 的极限，就得到定理的充要条件。

## 对排列问题的推论

在同时避免 123 和 132 的排列中，称满足 $\pi_i-\pi_{i+1}\ge2$ 的位置 $i$ 为大下降。Elizalde、Rivera Jr. 与 Zhuang 的引理 3.6 给出保统计量双射，因此最优统一常数也适用于这一排列类的大下降数分布。其定理 3.8 给出与同时避免 132 和 213 的排列的等分布。原猜想 4.6 在这一等价类上要求的普通对数凹性是主定理的推论。[原论文，第 3.3、3.4 和 4.2 节](https://doi.org/10.1007/s00026-026-00805-1)

## Lean 形式化

| Lean 定理 | 数学陈述 |
| --- | --- |
| [`Patterns.ronova_theorem`](Lean/Patterns/Optimal.lean) | 对所有合法 $n,k$ 都成立的实常数 $C$ 恰为 $C\le8/9$ |
| [`wordCount_optimal_bound`](Lean/Patterns/OptimalBound.lean) | 整数形式 $9(k+1)b_{n,k-1}b_{n,k+1}<(9k+1)b_{n,k}^2$ |
| [`wordCount_larger_constant_fails`](Lean/Patterns/SharpWitness.lean) | 给定任一实数 $C>8/9$，存在满足条件的长度 $n$，使下界在 $k=1$ 时失效 |
