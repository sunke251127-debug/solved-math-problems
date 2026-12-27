# 三位模式的实际串计数能损失多少？

[English](Excess.md) · [Hermite 常数](HermiteRate.zh-CN.md) · [高分估计](../two-run/global-tail.md#hermite-rate) · [示例](ExcessTest.lean)

取 $p=1$。给定串长 $n$、得分 $k$、正权重 $z$，用 $b_i$ 记得分 $i$ 的[加权计数](Patterns/AxisCenter.lean)。定义带符号的损失

$$
L=-G/z=\frac{k+1}{z}\left(\frac{b_{k-1}b_{k+1}}{b_k^2}-1\right).
$$

余量衡量串长离这一行的短端有多远。取 $r=k+\rho$、$s=k+d$、$m=\max(0,2n-2s-r-\epsilon)$。[高分估计](../two-run/global-tail.md#hermite-rate)里记作 $r$ 的量还包含 $\epsilon$。

<a name="result"></a>
## 1　同一个得分下界对所有正权重有效

| 方向 | $(\epsilon,\rho,d)$ | 渐近锐界 $C$ | 能逼近锐界的余量 |
|---|---|---|---|
| I | $(1,1,0)$ | $40/147$ | $10$ |
| II | $(1,0,0)$ | $40/147$ | $10$ |
| III | $(0,0,0)$ | $2/3$ | $3,5$ |
| IV | $(0,0,1)$ | $2/3$ | $3,5$ |

固定 $M$ 和边界标志 $\epsilon$。对任意 $b>C$，存在 $N$，只要 $m\le M$、$k\ge N$、$z>0$，就有 $L<b$。附加模式可以任选两种拆分之一。这是渐近界，[有限中心](ThreeBit.zh-CN.md)的损失可以超过它。

对任意满足上述范围且 $k\to\infty$ 的序列，$L\to C$ **当且仅当** $k/z\to0$ 且从某项起余量只取表中所列的值。同一边界标志对应的两个方向可交替出现。若 $m<3$，右邻列为零。若 $m\ge3$，中心计数严格为正。中心为空时 Lean 按除以零得零的约定计算。

* [`Patterns.Weighted.Excess.cutoff`](Patterns/ExcessCut.lean) · [`Patterns.Weighted.Excess.band_iff`](Patterns/ExcessBounded.lean)
* [`Patterns.Weighted.Excess.small`](Patterns/ExcessParameter.lean) · [`Patterns.Weighted.Excess.support`](Patterns/ExcessSupport.lean)

**实例。** 对每个列出的余量，按边界标志选方向 III 或 II。基模式取 $01$，附加模式分别取 $001$ 或 $110$。令 $k=2(i+K)+1$、$n=(3k+\epsilon+m)/2$、$z=k^2$。任取起始得分 $K$，这些[构造](Patterns/ExcessSharp.lean)从第一项起就有正的中心计数。

* [`Patterns.Weighted.Excess.sharp`](Patterns/ExcessSharp.lean)

<a name="proof"></a>
## 2　从有限计数到极限

令 $u=\sqrt z$、$v=\sqrt k$、$q=1/k$、$x=v/(2u)$。将求和指标从双格数换成单格数 $j$，取 $w=(m-j)/2$。定义

$$
F(r,s,m)=\sum_{\substack{0\le j\le m\\ j\equiv m\pmod2}}
\binom{(r+j)/2}{j}(2q)^j\binom{s+w}{w}q^w x^j .
$$

当 $2n=2s+r+\epsilon+m$ 且 $m<r$ 时，计数除以 $u^rv^{m-\epsilon}$，在 $\epsilon=0$ 时得到 $F(r,s,m)$。在 $\epsilon=1$ 时得到 $F(r,s,m-1)+2xF(r-1,s,m)$，其中 $m=0$ 时第一项为零。相邻得分的三个指标变化量为 $(\pm1,\pm1,\mp3)$，而 $q,x$ 保持不变。三个缩放因子在比值中抵消。

* [`Patterns.Weighted.Excess.normalize`](Patterns/ExcessScale.lean) · [`Patterns.Weighted.Excess.words`](Patterns/ExcessWords.lean) · [`Patterns.Weighted.Excess.identity`](Patterns/ExcessGap.lean)

固定 $m$ 后，$x^j$ 的系数趋于 $1/(j!w!)$。若 $x$ 趋于有限正数，直接得到 [Hermite 公式](HermiteRate.zh-CN.md#peaks)。趋于零时，按奇偶性决定是否从中间多项式约去一个 $x$。趋于无穷时，提出最高次项后，计数比值的极限严格小于一。取子列即可覆盖任意正权重，再覆盖所有有界余量。

* [`Patterns.Weighted.Excess.profile_limit`](Patterns/ExcessProfile.lean) · [`Patterns.Weighted.Excess.zero_limit`](Patterns/ExcessSingular.lean) · [`Patterns.Weighted.Excess.high_negative`](Patterns/ExcessHigh.lean)
* [`Patterns.Weighted.Excess.fixed_iff`](Patterns/ExcessFixed.lean) · [`Patterns.Weighted.Excess.by_index`](Patterns/ExcessSubsequence.lean)

<a name="scope"></a>
## 3　不限得分还需什么？

若三位模式序列满足 $k,z\to\infty$ 且损失始终不低于某个 $b>2/3$，余量必趋于无穷。因此给定 $p\ge2$ 的[高分估计](Recovery.zh-CN.md#tail)，$p\ge1$ 的估计等价于只检验 $p=1$ 且 $m\to\infty$ 的情形。[有限系数法](../two-run/dimer-sign.zh-CN.md#limit)处理增长余量。[更长模式](../two-run/global-tail.md)另行论证。这两个估计在此处的 Lean 归约中仍为输入。

* [`Patterns.Weighted.Excess.diverges`](Patterns/ExcessCut.lean) · [`Patterns.Weighted.Excess.estimate_iff`](Patterns/ExcessTransfer.lean)
