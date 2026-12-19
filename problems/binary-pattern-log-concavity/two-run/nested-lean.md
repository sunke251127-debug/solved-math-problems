# 嵌套阈值的联合分布与固定列极限

本页区分两类问题。第一类允许额外模式长度不连续，可以在任意多个位置跳级。第二类要求模式每次恰好多一位，称为逐级链。两类的联合计数与极限使用同一套 Lean 证明。全长阶乘对数凹性的[分类定理](chains-uniform.md)只针对逐级链及单位权重。

[游程标记](https://arxiv.org/pdf/1407.6831#page=10)是已有工具。这里的形式化包括两个统计量的联合分布及多个阈值的首项抵消。从列极限到全部有限行的下界还需单独证明。[贡献与文献](../../../CONTRIBUTIONS.zh-CN.md#nested)

## 1. 长度相同为什么足够

基础模式取 $10$ 或 $01$。固定一位 $u\in\{0,1\}$，令 $\bar u=1-u$。另取 $\ell$ 个模式
$$
u^{a_i+1}\bar u^{b_i+1},\qquad 0\le i<\ell ,
$$
其中 $a_i,b_i$ 分别非减，$p_i=a_i+b_i$，$p_0\ge1$。用零起始下标和减一后的指数，与代码保持一致。若有限列表用完，最后一对可以任意单调延伸，延伸部分不参与计数。模式完全相同时按列表中的重数计分。

在以 1 结尾的每个长 $n$ 串上，令 $I$ 为基础命中数，$J$ 为全部额外命中数，允许重叠。对任意实值函数 $f$，总和
$$
\sum_{w} f(I(w),J(w))
$$
只依赖于基础方向、$u,n,\ell$ 和长度列表 $(p_i+2)_i$。特别地，$f(I,J)=\mathbf1_{\{I+J=k\}}z^J$ 给出 $b_{n,k}(z)$。取 $f$ 为任意一对取值的示性函数即可恢复联合分布。这里说的是初始模式和**全部额外命中的总数**这两个统计量。

[Lean 证明](../Lean/Patterns/NestedTransfer.lean)从逐位扫描得到。暂把基础模式选作 $\bar u u$。在串头加 $u$ 时，额外模式 $i$ 恰在剩余串以 $u^{a_i}\bar u^{b_i+1}$ 开头时新增一次命中。此时新串在同一处分界的两段游程也满足此前的所有阈值。被剥掉的前缀从原串里移走 $p_i$ 位，保留一位 $\bar u$。此前同一分界在原串中已有的命中由函数差处理。各差相加后，保留了所有同时命中的贡献。

具体地，若当前新增加的得分从 0 变到 $d$，使用
$$
f(I,J+d)-f(I,J)=\sum_{s=0}^{d-1}\big[f(I,J+s+1)-f(I,J+s)\big].
$$
按涉及的阈值收集差项就得到只含前缀长度的递推。一般基础方向由
$N_{01}-N_{10}=\mathbf1_{\{\text{首位为 }0\}}$
恢复。对应的 Lean 声明是 `at_trigger`、`start_step`、`joint_congr` 和 `count_packed`。例如 $10,001,00001$ 和 $10,011,01111$ 的联合分布在所有长度下一致，长度列表是 $(3,5)$。

## 2. 固定列主项

记 $p=p_0$，令 $e=1$ 仅当基础为 $10$ 且 $u=1$，否则 $e=0$。对 $\ell\ge2$、任意固定实数 $z$、任意固定 $k\ge0$，序列 $b_{n,k}(z)$ 的 $k+e$ 阶前向差分从某项起等于常数 $C_k$，故
$$
\lim_{n\to\infty}\frac{b_{n,k}(z)}{n^{k+e}}=\frac{C_k}{(k+e)!}.
$$

| 模型 | 基础 | $u$ | $C_0$ | $C_k$，$k\ge1$ |
|---|---|---:|---:|---:|
| I | $10$ | 0 | $p+1$ | $(p+1)p^k$ |
| II | $01$ | 1 | $1$ | $(p+1)p^{k-1}$ |
| III | $01$ | 0 | $1$ | $p^k$ |
| IV | $10$ | 1 | $1$ | $p^k$ |

因此每个固定列最终为正，连 $z<0$ 的有符号和也如此。涉及有限长度的正支撑与概率结论仍需相应的正权重条件。与只加一个模式时的[广义 Fibonacci 数](pattern-families.md)相比，第二个嵌套模式消去了最高次项中的权重依赖。

**证明。** 仍先对基础 $\bar u u$ 计数。把长 $m+1$ 串按首位为 $u$ 或 $\bar u$ 分成两行 $A_m(k), B_m(k)$。规定下标为负时取零，记 $\Delta X_m=X_{m+1}-X_m$。上节给出[精确递推](../Lean/Patterns/NestedRows.lean)
$$
\begin{aligned}
\Delta B_m(k+1)&=A_m(k),\\
\Delta A_m(k)&=B_m(k)+\sum_{i=0}^{\ell-1}
\left[z^{i+1}B_{m-p_i}(k-i-1)-z^iB_{m-p_i}(k-i)\right].
\end{aligned}
$$
$B_m(0)=1-u$，$A_m(0)=u+(1-u)\min(m,p)$。设 $\alpha_k=(u+(1-u)p)p^k$，$\beta_0=1-u,\ \beta_{k+1}=\alpha_k$。归纳证明 $A_m(k),B_m(k)$ 的 $k$ 阶差分最终分别等于 $\alpha_k,\beta_k$。

先从第一式得到 $B_m(k+1)$ 的结论。第二式右侧取列 $k+1$，合并成
$$
 B_m(k+1)-B_{m-p}(k+1)+z[B_{m-p}(k)-B_{m-p_1}(k)]
 + \text{列号至多为 } k-1 \text{ 的项}.
$$
第一对取 $k$ 阶差分后最终等于 $p\alpha_k$，因为它是 $p$ 个一阶差分之和。第二对相消，余项为零。这就证明了 $A_m(k+1)$ 的结论。在只有一个额外模式时缺少 $p_1$ 那一项，无法发生上述抵消。

取 $m=n-1$。I、II 的计数为 $A_m(k)+B_m(k)$，III 为 $A_m(k-1)+B_m(k)$，IV 为 $A_m(k)+B_m(k+1)$。代入即得表中四行。[有限差分引理](../Lean/Patterns/EventualDifference.lean)从原序列减去 $C_k\binom{n}{k+e}$ 并降阶得到极限。[主项证明](../Lean/Patterns/NestedLeading.lean)不需要先求有理生成函数的极点。

## 3. 最优性的一个方向

对 $k\ge1$，
$$
\lim_{n\to\infty}\widehat G_{n,k}
=1+(k+e)\frac{C_k^2-C_{k-1}C_{k+1}}{C_k^2}
=\begin{cases}
1+1/(p+1)&\text{II 且 } k=1,\\
1&\text{其他情形}.
\end{cases}
$$
对每个 $K\ge1$，保留列的最小极限分别为
$$
\min_{k\ge K}\lim_n\widehat G_{n,k}=1,\qquad
\min_{k\ge K}\lim_n G_{n,k}=\frac{K+1}{K+1+e}.
$$
在 I、III、IV 取 $k=K$，在 II 取 $k=\max(2,K)$。因此，任何更大的统一下界都会被任意晚的某一行否定，而且可以要求三个相邻计数都为正。见[极限与反例](../Lean/Patterns/NestedLimit.lean)。

这里没有交换下确界和极限。以 $10,011,0111$ 为例，每个固定正列的极限都是 1，所有有限位置里的最小值却是 $500025/528529$。要用最小列极限得到所有串长的下确界，需要补上有限下界。

## 4. 逐级链的有限长度

现在要求 $p_i=i+1$，模式总数为 $q=\ell+1$。在上面的递推中，把 $A$ 的增量按相邻项相减，得
$$
\Delta A_m(k)=\sum_{i=0}^{\ell-1}D_i+z^\ell B_{m-\ell}(k-\ell),
\qquad
D_i=\begin{cases}
z^i & i=m=k,\ u=0,\\
z^i A_{m-i-1}(k-i-1)& i<m,\ i<k,\\
0&\text{其他}.
\end{cases}
$$
这里 $D_i=z^i(B_{m-i}(k-i)-B_{m-i-1}(k-i))$，所以包括了左端的初值。[这个递推](../Lean/Patterns/NestedStep.lean)在 $z\ge0$ 时只用非负项。$z>0$ 时归纳得到
$$
\begin{aligned}
A_m(k)>0 &\iff (q+1)k+1-u\le qm,\\
B_m(k)>0 &\iff k\ge u,\quad(q+1)k\le qm+u .
\end{aligned}
$$
例如为证 $A_{m+1}(k)>0$ 的充分条件，先由目标不等式得 $k\le m$。当 $k>\ell$，或 $k=\ell$ 且 $u=0$，最后一个 $B$ 项即可。当 $k\le\ell$ 且没有被前一情况处理，若 $A_m(k)$ 不为正，取 $D_{k-1}$ 即可，例外是 $m=k,u=0$ 时改取 $D_k$。此时 $k<\ell$。这也处理了 $k=0$。必要条件逐项检查。
代入四个边界公式便有[精确支撑](../Lean/Patterns/NestedSupport.lean)
$$
b_{n,k}(z)>0\iff (q+1)k+d\le qn,\qquad (d_{\rm I},d_{\rm II},d_{\rm III},d_{\rm IV})=(q,q-1,0,q).
$$
该部分允许任意 $z>0$，并不要求 $z\le1$。对 III，$z=1$ 的得分还等分布于任意长 $n-1$ 串上 $N_0-N_{0^{q+1}}$，见[逐位证明](../Lean/Patterns/CappedRuns.lean)。

**Lean 核验范围。**

* $q=1$ 时，[基础模式](../Lean/Patterns/NestedBase.lean)证明 $b_{n,k}=\binom{n}{2k+\nu}$，其中基础为 $10$ 时 $\nu=1$，为 $01$ 时 $\nu=0$。$G$ 在正截断 $K$ 的精确下确界是 $2-(2\nu+1)/(2K+2\nu+1)$，有限位置严格大于此值。
* $q=2$ 时，[正权重的特殊值](positive-pairs.md)满足完整充要条件。$\widehat G>1$ 在任意给定正截断内处处成立，当且仅当 $z=0$ 或两模式起始位不同且 $z=2$。任意 $q\ge2$ 的零权重计数只取决于第一个额外模式，允许任意跳级。[Lean 定理](../Lean/Patterns/ResAvoid.lean)和[独立测试](../Lean/ResTest.lean)覆盖这两项。
* $q=2,3$ 时，[内核求值](../Lean/Patterns/NestedEval.lean)给出了四方向共八处 $\widehat G<1$ 的显式反例，单位权重下均由字面计数的递推计算。三模式的四个反例取在[解析证明给出的全局最小位置](triple-sharp.md)。证明所有其他位置更大仍用解析及整数证书。$q=2$ 在单位权重下的完整最优性另见[八组模式的 Lean 定理](../Lean/Patterns/WeightedThree.lean)。
* $q\ge4$ 时，[约化](../Lean/Patterns/NestedReduction.lean)证明只要某个截断内的 $\widehat G>1$，即可得到两种尺度的严格有限界和精确下确界。[全部有限位置的严格不等式](chains-uniform.md)使用解析证明与可复算证书，尚未在 Lean 中证明。代码中保留此项为明确的假设。

[独立测试](../Lean/NestedTest.lean) · [公理审计](../Lean/Audit.lean) · [回到多模式总览](overview.zh-CN.md)
