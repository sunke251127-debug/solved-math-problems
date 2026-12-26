# 最优常数何时由有限串决定？

[正权重与固定列](positive-pairs.md) · [给定目标求权重](activity.md) · [密度函数证明](density-shape.md) · [有限长度与取整证明](density-onset.md) · [Lean](../Lean/Patterns/DensitySharp.lean) · [区间证书](verify_density.py)

**Abstract.** Give each extra hit a fixed positive weight. For every sufficiently large score cutoff we classify the sharp ordinary scaled gap over all lengths and all retained columns. Through extra length 15, two fixed-column limits suffice. From length 16 on, each length has a critical activity above which the minimum is attained at a finite word length in the first retained column. The smallest critical activity over all lengths occurs at length 57. At the threshold itself there is a boundary correction depending on orientation. The classification uses a uniform saddle expansion and exact rational certificates. Lean proves the length-16 transition for the limiting series ratio and its logarithmic derivatives directly from literal word counts.

若让权重和截断一起增长，见[三位模式的定量阈值](hermite.md)。

[Large-power asymptotics](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) and [coefficient log-concavity](https://arxiv.org/pdf/2203.12008#page=2) supply methods. Here the degree may be fixed while the power changes. Normalization, integer lengths and the orientation corrections enter the transition at the threshold. [Source comparison](../../../CONTRIBUTIONS.md#density)

## 1. 一个有限反例

原题的 $10,011$ 把两种模式的出现总数记为 $k$。现在保留一个基本模式 $10$ 或 $01$，将额外模式换成长度 $p+2$ 的任意两段串，$p\ge1$。仍统计长度为 $n$、以 1 结尾的二进制串，允许重叠。若额外模式命中 $J$ 次，整串权重为 $z^J$，其中 $z>0$。记同分串的权重和为 $b_{n,k}$。定义
$$
 G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),\qquad
 g_k=\lim_{n\to\infty}G_{n,k},\qquad
 L_K=\inf_{\substack{n\ge1,\ k\ge K\\b_{n,k}>0}}G_{n,k}.
$$
是否总有 $L_K=\inf_{k\ge K} g_k$？

**反例。** 取长度 57 的额外模式、$z=1\,200\,000$ 和 $K=301$。下面的严格分隔对四种方向和每一种拆分都成立。
$$
 G_{3552,301}<0.9962<0.9963<\inf_{k\ge301}g_k .
$$
[精确计算](verify_density.py)直接计算三个有限计数和四个固定列极限，用[四列定理](positive-pairs.md)处理无限尾部。全部比较可用整数交叉相乘。这一例只说明严格分隔，没有假定 3552 是最小值对应的串长。

## 2. 完整分类

| 方向 | 基本模式 | 额外模式 | $\epsilon$ | $\rho$ | $d$ |
|---|---|---|---:|---:|---:|
| I | 10 | $0^a1^b$ | 1 | 1 | 0 |
| II | 01 | $1^a0^b$ | 1 | 0 | 0 |
| III | 01 | $0^a1^b$ | 0 | 0 | 0 |
| IV | 10 | $1^a0^b$ | 0 | 0 | 1 |

这里 $a,b\ge1$ 且 $a+b=p+2$。固定 $p,z$ 和方向。对所有充分大的截断 $K$，只会有下列两个结果。

* **固定列。** $L_K=\min(g_K,g_{K+1})$，在这两列中选一列、让串长趋于无穷即可逼近。每个有限正支撑位置都严格大于对应的 $g_k$，所以没有有限串长取到下确界。
* **有限串。** $L_K<\inf_{k\ge K}g_k$，且最小值恰在 $k=K$ 取得。串长只有一个或两个相邻的选择。第 3 节给出只算两个串长的规则。

**定理。** 对 $p\ge14$，存在一个与方向、拆分均无关的有限正临界权重 $Z_p$。其定义见第 3 节。

| 额外模式长度 | 条件 | 结果 |
|---|---|---|
| 3 至 15 | 任意固定 $z>0$ | 固定列 |
| 至少 16 | $z<Z_p$ | 固定列 |
| 至少 16 | $z>Z_p$ | 有限串 |
| 至少 16 | $z=Z_p$，方向 I、II、III | 有限串 |
| 16 至 100 | $z=Z_p$，方向 IV | 有限串 |
| 至少 101 | $z=Z_p$，方向 IV | 固定列 |

方向 IV 的最后一次变化来自原缩放 $k+1$。它的固定列极限为 $1-1/k+O(k^{-2})$，另外三个方向的偏离量指数小。本页全程使用原缩放。表格不适用于把方向 IV 的乘子改为 $k+2$ 后的临界判定。

**所有长度的共同阈值。** 严格最小值出现在 $p=55$，即长度 **57**。有
$$
 1\,187\,190.198 < Z_{55} < 1\,187\,190.207,\qquad
 Z_p>1\,187\,224\quad(p\ge14,\ p\ne55).
$$
相邻的 $Z_{56}$ 在 1,187,224 和 1,187,225 之间。对任意固定 $0<U<Z_{55}$，存在同一个 $K_0(U)$，使全部 $0<z\le U$、全部长度和方向、全部 $K\ge K_0(U)$ 都满足固定列结论。把 $U$ 增至 $Z_{55}$ 就失效。这里没有给出 $K_0(U)$ 的数值上界。已有[全长定理](uniform.md)给出 $U\le1$ 时可以直接取 $K_0=1$。

**独立的有理数证书。** [Lean 中的排序证明](../Lean/Peak.zh-CN.md)把前两名缩小到 $1187190.2024<Z_{55}<1187190.20276$ 和 $1187224.0945<Z_{56}<1187224.09485$。对所有其他 $p\ge14$ 得到 $Z_p>1187300$。这里每个候选长度只用一组试探数据，通过二次不等式控制连续半径。该结论只涉及临界权重及其排序。有限串的边界修正仍由本文引用的分析证明处理。

## 3. 如何计算最优常数

**固定列的公式。** 记 $C_0=1,C_1=p+\epsilon,C_{i+2}=pC_{i+1}+zC_i$。取 $r=k+\rho,\ s=k+d$，则
$$
 g_k=\frac{k+1}{s+1}\left(1+
 \frac{s(-z)^{r-1}(\epsilon(p+\epsilon)-z)}{C_r^2}\right).
$$
例如原来的 $p=1,z=1$、方向 I，回到 Fibonacci 公式。另一个推论是对每个固定的 $1\le p\le13$，方向 I、II 取 $z=p+1$ 时，充分大截断上的最佳常数为 1，有限位置全部严格。对 $p=1$ 已有更强的[全长 Lean 证明](positive-pairs.md)。

**临界权重。** 用 $x\in(0,1)$ 标记串长，$D=x\,d/dx$。定义
$$
 U=x+\cdots+x^p,\quad
 \lambda=\frac{U+\sqrt{U^2+4zx^p}}2,\quad
 P=\frac{x\lambda}{1-x},\quad
 \mu=D\log P,\quad V=D\mu,\quad H=\mu^2/V .
$$
$Z_p$ 是使 $H=1,\ DH=0$ 在 $0<x<1$ 同时成立的唯一正权重。这时解 $x_*$ 也唯一。$z>Z_p$ 时改取使 $H$ 达到全局最小的唯一内点 $x_*$。令 $h=H(x_*)$，则在有限串情形
$$
 \lim_{K\to\infty} L_K=h,\quad
 h=1\ (z=Z_p),\qquad h<1\ (z>Z_p).
$$
对 $z>Z_p$，该极限随 $z$ 严格下降，趋于
$$
 \min_{0<e<1}\frac{(1+4/(p-2)-e)^2}{e(1-e^2)}.
$$

**有限串的公式。** 令 $y=\mu(x)$，记 $\mathcal H(y)=H(x)$，一阶修正 $\mathcal C(y)$ 见[有限长度证明](density-onset.md)第 3 节。令
$$
 y_*=\mu(x_*),\qquad q_K=K y_*-
 \frac{\mathcal C'(y_*)}{\mathcal H''(y_*)}.
$$
只需计算 $n=\lfloor q_K\rfloor,\lceil q_K\rceil$ 两个位置的 $G_{n,K}$，取较小者。全部最小点都在其中。这里的最优常数满足
$$
 L_K=h+\frac{\mathcal C(y_*)}{K}+O(K^{-2}),\qquad \mathcal C(y_*)<0.
$$
一个细节是，直接用连续变量最小值替代整数最小值会漏掉 $K^{-2}$ 阶取整误差。它和把 $K$ 换成 $K+1$ 的差值同阶，必须一起控制。

## 4. 证明与复核

* [从字面计数到密度函数](../Lean/Patterns/DensitySharp.lean)给出精确生成函数、相邻列比值的极限、两次对数导数、首次跌破 1 的长度。可执行[边界测试](../Lean/DensityTest.lean)。$x=1/101$ 和 $z=11U^2/(100x^p)$ 对每个 $p\ge14$ 都给出 $H<1$ 的显式例子。
* [密度函数的证明](density-shape.md)给出临界权重和唯一性。[从密度回到整数](density-onset.md)给出有限修正、取整、方向 IV 的临界点和跨长度的一致性。这些渐近和最优化步骤为解析证明。
* 运行 `python3 -B -E -S verify_density.py` 可复核取整界、全部 $p\ge14$ 的临界比较和第 1 节的有限反例。整数区间证书不作为 Lean 假设。
