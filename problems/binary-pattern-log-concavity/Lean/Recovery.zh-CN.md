# 最后一段只由两个截断决定

[English](Recovery.md) · [一阶根](Axis.zh-CN.md) · [六组交点](Slope.zh-CN.md#six) · [有限搜索](Space.zh-CN.md) · [Lean 示例](RecoveryTest.lean)

<a name="rule"></a>
## 1　每个有界得分范围的充要条件

取 $P,K\ge1$，记 $j$ 为不小于 $K$ 的首个奇数，**任取** $J\ge j$。检验全部方向、拆分、$p\ge P$、串长及得分 $K\le k\le J$ 的正支撑中心是否都有 $G\ge D$。所有充分大的实权重都通过，当且仅当

$$
 j\le P,\qquad (P,K)\notin\{(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)\}.
$$

条件成立时，全部比较最终同时**严格**成立。仍可让串长趋于无穷来逼近参照。若条件不成立，则有一个 $k\le j$ 的固定中心长期失效。共同起点可以依赖 $J$。

| 问题 | Lean |
|---|---|
| 哪些得分范围最终恢复且每个有限比较都严格？ | [`Patterns.Weighted.Recovery.recovery_iff`](Patterns/RecoveryClassification.lean) · [`Patterns.Weighted.Recovery.strict`](Patterns/RecoveryClassification.lean) |
| 不限制得分时，何时能找到一个长期失效的固定见证？ | [`Patterns.Weighted.Recovery.fixed_iff`](Patterns/RecoveryClassification.lean) · [`Patterns.Weighted.Recovery.witness`](Patterns/RecoveryClassification.lean) |
| 能否省去有限搜索？ | [`Patterns.Weighted.Recovery.closed_form`](Patterns/RecoveryDecision.lean) · [`Patterns.Weighted.Recovery.band_independent`](Patterns/RecoveryDecision.lean) |

例如 $P=7$ 时，$K=4,5,6,7$ 的答案依次为**否、是、否、是**。`Recovery.returns` 返回 `true` 表示恢复，[搜索程序](Space.zh-CN.md#test)返回 `true` 表示存在障碍，所以两位恰好相反。在 $(381289,116)$，对任意 $J\ge117$ 都不用枚举任何串。

<a name="positive"></a>
## 2　正次数中项的直接上界

设 $j\le P$。由[最高次项比较](Ratio.zh-CN.md#length)及[两种余长](Space.zh-CN.md#strips)，长期失效必须满足

$$
 q=r-2m\ge3,\quad N=q+m,\quad T=s+q\ge2N-1,\quad b=p-4+v\ge2,\quad v\in\{0,1\}.
$$

其中 $m$ 为中项次数，$r=k+\rho,\ s=k+d$ 为偏移后的行号。记 $E(T,b)=\binom{T+b}T$，$F(T,b)=(T+1)(T+2)E(T,b)$。以 $L,M,R$ 表示三个首项计数。由 Pascal 恒等式有[上下界](Patterns/RecoveryBracket.lean)

$$
 L\le\binom{N-2}{m+1}(T-3)^v,\quad
 M\ge\binom{N-1}m E(T,b),\quad R\le\binom{N+1}m E(T+2,b-2).
$$

当 $m\ge1$ 时，$N\ge4$。用 $2(k+1)\le(N+2)(m+1)$ 及 $(q-1)(q-2)N(N-1)\le(N-2)(N-3)q(q+1)$，[`Patterns.Weighted.Recovery.slots`](Patterns/RecoverySlots.lean) 将铺法部分压到只依赖 $N$ 的上界。只需证明

$$
 \frac{(N+2)(N-2)(N-3)(N+1)}{2(N-1)^2}\,
 (T-3)(b+3)^2(b+5)b(b-1)<4F(T,b).
$$

在 $T\ge7$ 时，$(T-3)/F(T,b)$ 非增。从 $b=5$ 起，左右两边的比值也随 $b$ 非增。只剩 $T=2N-1$ 和 $b=2,3,4,5$。写 $N=4+x$，清分母再乘 $b!$。四个差多项式的系数全部为正，常数项依次为 $205248,1244160,10575360,124047360$。[恒等式](Patterns/RecoveryInitial.lean)保留了变量 $x$。

因此所有正次数都有 $(k+1)LR(j+2)P^2<4M^2$，六组例外也包括在内。[`Patterns.Weighted.Recovery.positive`](Patterns/RecoveryPositive.lean) · [`Patterns.Weighted.Recovery.positive_strip`](Patterns/RecoveryBracket.lean)

<a name="flat"></a>
## 3　余下的固定见证只能是零次

当 $j\le P$ 时，[`Patterns.Weighted.Recovery.two_lengths`](Patterns/RecoveryWitnesses.lean) 将每列的剩余长度减到至多两个，包括六组例外。对每个保留下来的串长，中项计数在**全部**非负权重下保持不变。[完整名单](Permanent.zh-CN.md#list)进一步将串长减为至多一个，并给出 $p=P$、$k\le14$ 和 $n\le30$。

仍设 $j\le P$，再排除六组例外。若 $m=0$，比较的分母为 $F(T,b)$，其中 $T=2k$ 或 $2k+1$。当 $k\ge3$ 时写 $a=(k-2)(2k-3)$。奇数情形的左邻系数上界可从 $a$ 增至 $a+k-1$。利用 $F$ 变化的精确比值即可吸收这一增量，只有 $k=3,b=2$ 需直接核对。得分二有[单独的上界](Patterns/RecoveryFlat.lean)。

$$
 (k+1)a C(k,b)b(b-1)<4F(2k,b),\qquad
 C(k,b)=\begin{cases}
 125& b=2,\\
 180& b=3,\\
 49(k+2)& b=4,\\
 (k+3)(b+3)^2& b\ge5.
 \end{cases}
$$

当 $v=1$ 时，上界用到 $P\le6$ 时 $j\le3$，以及 $P=7$ 时 $j\le k$。当 $v=0$ 时，左邻系数上界少了因子 $2k-3$，足以抵消实际模式参数的增大。比较[严格成立](Patterns/RecoveryZero.lean)，因此斜率平手不会带来新的例外。

[`Patterns.Weighted.Recovery.flat_bound`](Patterns/RecoveryFlat.lean) · [`Patterns.Weighted.Recovery.odd_bound`](Patterns/RecoveryFlatOdd.lean) · [`Patterns.Weighted.Recovery.zero_strip`](Patterns/RecoveryZero.lean)

<a name="tail"></a>
## 4　哪一步还需要高分估计？

要将严格恢复推广到**全部**得分，[`Patterns.Weighted.Recovery.strict_tail_iff`](Patterns/RecoveryEscape.lean) 给出了精确的额外条件。除参数判据外，还要排除 $z\to\infty$、$k\to\infty$ 且 $G\le D$ 的序列。任意固定的得分范围已经处理完。

[`Patterns.Weighted.Recovery.valid_of_estimate`](Patterns/RecoveryTransfer.lean) 以 `Recovery.Estimate` 为假设，所需的[高分证明](../two-run/global-tail.md)独立给出。当 $P\ge2$ 时，$-G/z$ 的上极限至多为零，当 $P=1$ 时至多为 $2/3$。在恢复情形下，这些上界都严格小于 $4/((j+2)P^2)$。[双区间定理](../two-run/critical-function/25-axis.md)还需控制中间权重段。
