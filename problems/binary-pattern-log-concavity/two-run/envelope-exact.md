# 任意截断下，两项给出跨模式长度的精确常数

本页是[统一极值定理](envelope.md)中无须大截断假设的部分。采用[四方向计数](density.md)，允许全部 $p=a+b-2\ge P\ge1$，任意正截断 $K$，并允许任意删去 $n<N$ 的有限前缀。令 $j$ 为不小于 $K$ 的最小奇数，写
$$
 C_0=1,\qquad C_1=P,\qquad C_{i+2}=P C_{i+1}+u C_i,\qquad
 Q_i=\frac{i+1}{i+2}.
$$

**比较范围。** 本页的任意非负权重结论针对列极限。有限串公式在本页只证单位区间。[精确端点](envelope-endpoint.md)还需要额外的有限长度估计。[命题、来源与验证范围](../../../CONTRIBUTIONS.zh-CN.md#limits)

## 1. 精确公式

**定理。** 对任意 $u\ge0$，固定每次额外命中的权重 $z=u$，跨所有方向、模式长度、拆分及 $k\ge K$ 的固定列极限 $g_k=\lim_{n\to\infty}G_{n,k}$ 的下确界恰为
$$
 \boxed{D(P,u,K)=
 \min\left\{Q_K,\ Q_j\left(1-\frac{(j+1)u^j}{C_j^2}\right)\right\}.} \tag{1}
$$
允许 $0\le z\le u$ 也给出相同下确界。若 $0\le u\le1$，则 (1) 同时是所有有限支持中心 $n\ge\max(N,1),\ k\ge K$ 的下确界，每一个位置都严格高于它。这四种结论都允许 $u=0$。

两个候选均可由方向 IV、权重 $u$ 逼近。第一项取 $k=K$，先令 $n\to\infty$，再令 $p\to\infty$。第二项只取 $p=P,\ k=j$，令 $n\to\infty$。从而无论 $u$ 多大，任何超过 (1) 的统一下界都会在实际有限串上失败。[精确端点定理](envelope-endpoint.md)把有限串结论推广到最大公共区间 $0\le u\le\zeta$，其中 $\zeta=4.413436023838113\ldots$，并分类到 $u=9/2$。

## 2. 为什么其他方向都不能更低

对于任一方向，记 $r=k+\rho,\ s=k+d$，$A_0=1,\ A_1=p+\epsilon,\ A_{i+2}=p A_{i+1}+z A_i$。有[固定列公式](positive-pairs.md)
$$
 g_k=\frac{k+1}{s+1}\left(1+\frac{s\,\Delta_r}{A_r^2}\right),
 \qquad \Delta_r=(-z)^{r-1}(\epsilon(p+\epsilon)-z).
$$
由递推归纳
$$
 z^{r/2} C_r\le u^{r/2} A_r,\qquad
 \frac{z^r}{A_r^2}\le\frac{u^r}{C_r^2}. \tag{2}
$$
第一式按 $r$ 推进时单格系数满足 $\sqrt z\,P\le\sqrt u\,p$，双格系数均为 $zu$。全程无须除以 $z$。

**偶数 $r=2h$。** $\epsilon=0$ 时 $\Delta_r\ge0$，直接有 $g_k\ge Q_K$。$\epsilon=1$ 时 $s=k$。在 $A_{2h}$ 中只保留最高两次的 $z$ 项，或者用递推与 $p\ge1$ 归纳，得
$$
 A_{2h}\ge z^{h-1}(z+h(p+1)).
$$
因为 $A_{2i+1}\ge z^i(p+1)$，每次递推恰可再加入一个 $z^{h-1}(p+1)$。关键的平方为
$$
 (z+h(p+1))^2-4h(h+1)z(p+1-z)=((2h+1)z-h(p+1))^2.
$$
故 $-r(r+2)\Delta_r\le A_r^2$。若 $\Delta_r<0$，再用 $k\le r$ 得 $g_k\ge Q_k\ge Q_K$。另一符号显然。

**奇数 $r$。** 有 $\Delta_r\ge-z^r$。若 $s=k$，对 $a\ge0$ 有 $1-ka\ge 1-ra\ge Q_r(1-(r+1)a)$。若 $s=k+1$，则 $r=k$，后一表达式本已是所需的形式。因此由 (2) 得
$$
 g_k\ge Q_r(1-(r+1)u^r/C_r^2).
$$
右侧就是 $p=P,\ z=u$ 的方向 IV 在第 $r$ 列的极限。该方向的[任意权重两列定理](positive-pairs.md)表明尾部最小值只需比较 $K,K+1$。其中的偶数列至少为 $Q_K$。这就证明 (1) 的下界。方向 IV 的两种逼近方式证明最优性，第一种只需 $C_K(p,u)\ge p$。当 $u\le1$ 时，再用[四方向全长严格界](uniform.md)即得有限串的结论。

## 3. 哪些截断需要两项？

$K$ 奇时，第二项已经不大于第一项。$K$ 偶时 $j=K+1$，直接交叉相乘得
$$
 D(P,u,K)=Q_K\quad\Longleftrightarrow\quad
 (j+1)^3u^j\le C_j^2 . \tag{3}
$$
当 $u\le1$，只有 $P=1,\ K=2,4,6$ 可能不满足 (3)。用 (2) 只需检查 $u=1$。$P\ge2$ 从 $P=2,j=3$ 的 $4^3<12^2$ 开始，$P=1$ 从 $j=9$ 的 $10^3<55^2$ 开始。因为 $C_{j+2}\ge2u C_j$ 且 $((j+3)/(j+1))^3<4$ 对 $j\ge3$ 成立，两步归纳即可。特别地，$P=u=1$ 时有

| $K$ | 1 | 2 或 3 | 4 或 5 | 6 或 7 | 8 |
|---|---:|---:|---:|---:|---:|
| $\inf G$ | $-2/3$ | $4/9$ | $87/112$ | $3464/3969$ | $9/10$ |

三个小截断及其在 $[0,1]$ 内的切换点见已有的[方向 IV 逐行定理](open-length.md)第 1 节。这里补上跨四方向及任意权重的比较。对固定模型、单独方向，超过 1 的权重可能[确实需要四列](positive-pairs.md)。

**任意正权重的切换序列。** 固定 $K$ 偶，置 $m=K+2$，$t=u/P^2$，令 $s>0$ 满足 $2\sqrt t\sinh s=1$。解递推得
$$
 C_j/u^{j/2}=\sinh(ms)/\cosh s .
$$
因此 (3) 等价于 $t\le t_m$，其中 $t_m=(2\sinh s_m)^{-2}$，$s_m$ 是
$$
 \sinh(m s_m)=m^{3/2}\cosh s_m \tag{4}
$$
的唯一正根。左侧除以 $\cosh s_m$ 从 0 严格增至无穷，由 $m\coth(ms)>\tanh s$ 可知。将 $m$ 看成实数，$m\ge4$ 时在根上 $ms_m\ge\operatorname{arsinh}(m^{3/2})>3/2$。故 $\partial_m\log(\sinh(ms)/m^{3/2})>0$，$s_m$ 严格下降，$t_m$ 严格增加。由
$\exp((m-1)s_m)\le 2m^{3/2}+1$ 得 $s_m=O(\log m/m)$。再用 (4) 得
$$
 ms_m=\tfrac32\log m+\log2+O(\log^2 m/m^2),\qquad
 t_m=\frac{m^2}{(3\log m+2\log2)^2}+O(1).
$$
这是列极限的切换序列。在 $0\le u\le9/2$ 内，除 $P=1,\ K=2,3,\ u>\zeta$ 以外，两项公式也给出固定权重的有限串下确界。例外时改用[串长切换公式](envelope-steps.md)。

## 4. 形式化范围

* [质量比较与平方](../Lean/Patterns/EnvelopeMass.lean)证明 (2) 和关键偶数项估计。
* [跨方向选列](../Lean/Patterns/EnvelopeColumns.lean)与[最优性](../Lean/Patterns/EnvelopeSharp.lean)证明 (1) 的列极限版本，包括固定活动量、活动量上限和每个更强界在实际有限串上的反例。
* [从字面串计数到下确界](../Lean/Patterns/EnvelopeUnit.lean)证明 $u\le1$ 时的两个有限串版本及统一严格界的充要条件。[奇偶判据](../Lean/Patterns/EnvelopeSwitch.lean)证明 (3) 和三个例外以外的统一公式。[独立测试](../Lean/EnvelopeTest.lean)含上表全部数值。
* 上述 Lean 定理不含 (4) 的连续参数分析、[全部逼近序列](envelope-extremizers.md)或[大权重的有限串修正](envelope-phases.md)。
