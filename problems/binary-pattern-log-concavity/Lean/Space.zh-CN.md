# 大权重下，哪些得分范围能够恢复？

[English](Space.md) · [一阶截断](Axis.zh-CN.md) · [最高次数存在](Ratio.zh-CN.md#length) · [六个见证](Slope.zh-CN.md#six) · [Lean 示例](SpaceTest.lean)

取 $P,K\ge1$，记 $j$ 为不小于 $K$ 的第一个奇数，固定 $J\ge j$。考虑满足 $p\ge P$、$K\le k\le J$ 且中项为正的全部中心。记这些中心都满足 $G\ge D$ 的非负权重集合为 $E_J$。权重和串长均无上界。

<a name="test"></a>
## 1　最后一段的整数判定

**直接取答案**可以用[两个截断和六组例外](Recovery.zh-CN.md#rule)。对任意 $J\ge j$，[`Patterns.Weighted.Recovery.closed_form`](Patterns/RecoveryDecision.lean) 证明直接判据与下方搜索一致。搜索还可以定位具体见证。

[`Space.obstruction`](Patterns/SpaceDecision.lean) 只读入三个自然数。它的结果有两种等价的解释。

| 返回值 | 中心 | 权重 |
|---|---|---|
| `true` | 某个固定有限中心在所有充分大的权重处都有 $G<D$ | $E_J$ 有上界 |
| `false` | 超过一个共同的权重后，范围内全部中心都通过 | $E_J$ 包含一条尾射线 |

[`Patterns.Weighted.Space.decides`](Patterns/SpaceDecision.lean) · [`Patterns.Weighted.Space.window_bounded`](Patterns/SpaceDecision.lean) · [`Patterns.Weighted.Space.final_window`](Patterns/SpaceDecision.lean)

若 $j>P$，[一阶障碍](Patterns/SlopeExceptions.lean)直接给出 `true`。若 $j\le P$，[`Patterns.Weighted.Space.stable`](Patterns/SpaceStable.lean) 还有更强的结论。**全部失效中心**最终固定为同一个有限集合，保留原有拆分。得分范围内其余有支撑的中心在[同一个起点后](Patterns/SpaceStable.lean)都严格满足 $G>D$。

返回真时，[不限得分的有效集](Patterns/SpaceDecision.lean)也有上界。返回假时，只覆盖直至 $J$ 的得分。即使逐个证完每个 $J$，仍需一致控制更高得分。参见 [`Patterns.Weighted.Space.final_criterion`](Patterns/SpaceDecision.lean) 和[解析分类](../two-run/critical-function/03-last.md)。

<a name="strips"></a>
## 2　只剩两种余长

设 $j\le P$。沿用[四个方向的偏移](Patterns/JointWords.lean) $r=k+\rho$、$s=k+d$ 和 $\epsilon\in\{0,1\}$。记中项次数为 $m$。当 $p\ge2$ 时，次数 $i$ 的系数为正恰好等价于

$$
 2i\le r,\qquad n\ge r+s+(p-2)i+\epsilon\mathbf1_{\{2i=r\}} .
$$

边界单格需要空位，双格占满时就要补回这一位。[`Patterns.Weighted.Space.literal`](Patterns/SpaceSum.lean) · [`Patterns.Weighted.Space.coeff_iff`](Patterns/SpaceLimit.lean)

[最高次数存在的情形](Ratio.zh-CN.md#length)最终通过。其余情形若要长期失效，左右次数之和必须超过 $2m$。格数和串长限制迫使它们依次为 $m+1,m$。[`Patterns.Weighted.Space.excess`](Patterns/SpaceSlope.lean) · [`Patterns.Weighted.Space.restrict`](Patterns/SpaceStrip.lean)

$$
 p\ge5,\quad r-2m\ge3,\quad S=n-r-s-(p-2)m=p-4+v\ge2,\quad v\in\{0,1\}.
$$

因此 $p\le4$ 在该得分范围内最终通过。固定方向、$p$ 和 $k$ 后，编号 $2m+v<k$ 就能恢复串长。[搜索](Patterns/SpaceScan.lean)对每列只取一种代表拆分，至多检查 $k$ 个串长，按[全轴模式截断](Uniform.zh-CN.md)取 $\max(P,5)\le p<B$。搜索必定终止，但上界保守，扫完整张表可能费时。

[`Patterns.Weighted.Space.narrow`](Patterns/SpaceStable.lean) · [`Patterns.Weighted.Space.Strip.code`](Patterns/SpaceProbe.lean) · [`Patterns.Weighted.Space.sample_same`](Patterns/SpaceEntry.lean) · [`Patterns.Weighted.Space.scan_iff`](Patterns/SpaceScan.lean)

[排除正次数](Recovery.zh-CN.md#positive)之后，长期失效只剩 $m=0$。因此 [`Patterns.Weighted.Recovery.two_lengths`](Patterns/RecoveryWitnesses.lean) 把每列候选限制到至多**两个**串长。

<a name="ties"></a>
## 3　三个计数和平手判定

给定次数 $i$ 和余长 $w$，令 $T=s+r-2i$。所检位置的[系数](Patterns/SpaceValue.lean)为

$$
 N(r,s,i,w)=\binom{r-i}i\binom{T+w-\epsilon}T+
 \epsilon\binom{r-1-i}i\binom{T+w-\epsilon}{T-1}.
$$

$$
 L=N(r-1,s-1,m+1,v),\quad M=N(r,s,m,S),\quad R=N(r+1,s+1,m,S-2).
$$

比较 $(k+1)LR(j+2)P^2$ 和 $4M^2$。前者大则长期失效，前者小则排除长期失效。这两个推论来自[斜率极限](Patterns/SpaceCompare.lean)。

平手时，取中项平方和[两个消去分母的比较多项式](Patterns/FiniteAxisOdd.lean)。从高次往下跳过零，三个首项系数都须为正，零多项式按零处理。对每个固定中心，权重达到三个列表中系数绝对值的最大值加一后，符号判定就完全准确。整个得分范围的**共同**起点只证明存在。

[`Patterns.Weighted.Space.sign_iff`](Patterns/SpaceSign.lean) · [`Patterns.Weighted.Space.late_iff`](Patterns/SpaceCheck.lean) · [`Patterns.Weighted.Space.Strip.compare_iff`](Patterns/SpaceProbe.lean)

**例子。** 在 $(P,K)=(5,4)$ 取方向 III，$p=k=5$、$m=0$、$v=1$。此时 $n=12$，$(L,M,R)=(21,66,1)$。整数比较为 $22050>17424$。不用计算[交叉权重](Slope.zh-CN.md#six)就能证得长期失效。
