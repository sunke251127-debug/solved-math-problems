# 加强主定理：对数凹差的定量下界与等号条件

设 $b_{n,k}$ 是长度为 $n\ge1$、以 1 结尾的二进制串中，模式 10 与 011 合计恰好出现 $k$ 次的串数。出现位置可以重叠。令

$$
d_n=\left\lfloor\frac{2n-2}{3}\right\rfloor,\qquad
\Delta_{n,k}=b_{n,k}^{\,2}-b_{n,k-1}b_{n,k+1}\quad(k\ge1).
$$

**定理。** 正支撑恰为 $0\le k\le d_n$。其中每个 $1\le k\le d_n$ 都满足

$$
\boxed{\displaystyle \frac{\Delta_{n,k}}{b_{n,k}^{\,2}}>\frac{2}{3(k+1)}.}
$$

因此，对每个 $n\ge1$ 和 $k\ge1$，$\Delta_{n,k}>0$ 当且仅当 $k\le d_n$，而 $\Delta_{n,k}=0$ 当且仅当 $k>d_n$。当 $k=d_n\ge1$ 时，右邻项为零，相对差恰为 1。

## 定量界的证明

游程计数给出支撑范围。以下只需考虑 $1\le k<d_n$。记 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$，$h=\lceil(k+2)/2\rceil$，$e=n-h-k\ge1$。二阶子式不等式将 $R$ 控制在两个因子之积以内。代入行的牛顿不等式和带权 Cassini 不等式后，若 $k$ 为偶数，有

$$
R\le\frac{k}{k+1}\frac{e}{e+1}<\frac{k}{k+1}.
$$

若 $k$ 为奇数，则 $k=2h-3$。两个因子给出的估计为

$$
R\le\frac{k}{k+1}\frac{e}{e+1}
\left(1+\frac{k+e+1}{h^2(e+1)}\right).
$$

这两式分别来自中文证明的式 (3)、式 (4) 与第五节对偶数行、奇数行的估计，其中行号为 $r=k+2$。[游程计数和两个因子的推导](求解记录.md)

令 $u=1/(e+1)>0$。奇数情形中，$k/(k+1)$ 后面的乘积等于

$$
(1-u)\left(1+\frac{1+ku}{h^2}\right)
=1+\frac1{h^2}-\frac{(h^2+1-k)u+ku^2}{h^2}
<1+\frac1{h^2}.
$$

这里 $h^2-3k=(h-3)^2\ge0$，故 $k/h^2\le1/3$，且被减去的量严格为正。于是

$$
R<\frac{k+k/h^2}{k+1}\le\frac{3k+1}{3(k+1)}.
$$

偶数情形的界也严格小于最右侧。由 $\Delta_{n,k}/b_{n,k}^{\,2}=1-R$ 得到主定理的下界。当 $k=d_n\ge1$ 时直接用 $b_{n,k+1}=0$。当 $k>d_n$ 时，中心项与右邻项均为零，得到全部等号情形。

## 原猜想作为推论

在同时避免 123 和 132 的排列中，若相邻两项满足 $\pi_i-\pi_{i+1}\ge2$，便称 $i$ 为一个大下降。Elizalde、Rivera Jr. 与 Zhuang 的引理 3.6 给出了保统计量双射，故加强主定理也适用于这一排列类的大下降数分布。其定理 3.8 给出与同时避免 132 和 213 的排列的等分布。原猜想 4.6 在这一等价类上只要求 $\Delta_{n,k}\ge0$，这是上述结果的直接推论。[原论文，第 3.3、3.4 和 4.2 节](https://doi.org/10.1007/s00026-026-00805-1)

## Lean 中的陈述

Lean 使用等价的整数形式 $3(k+1)b_{n,k-1}b_{n,k+1}<(3k+1)b_{n,k}^2$。对应的公开定理分别是 `wordCount_quantitative_log_concave`（定量下界）、`wordCount_strict_log_concave_iff`（严格不等号的范围）和 `wordCount_log_concave_eq_iff`（等号条件）。[Lean 定理与证明](Lean/Patterns.lean) · [定量估计的形式化](Lean/Patterns/Quantitative.lean)
