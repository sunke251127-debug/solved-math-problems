# 逐项贡献与先行成果

[English](CONTRIBUTIONS.md) · [中文首页](README.zh-CN.md) · [定理索引](problems/binary-pattern-log-concavity/RESULTS.md) · [文献对照与检索限制](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#scope) · [Lean 审计](problems/binary-pattern-log-concavity/Lean/README.md)

**下列每项的最近核查日期均为北京时间 2026-12-18。** 链接给出查到的最接近的公开结果和本项目证明。命题中的编号指向相应证明。每项中的字母分别对应下文区分的不同部分，不代表质量分级或对证明的信心。

| 分类 | 含义 |
|---|---|
| A | 已有明确公开命题。同期公开的情形另作说明。 |
| B | 代换、特化或简短计算即可得到的直接推论。若前提本身来自项目，会特别说明。 |
| C | 对已有论证的小幅修改或自然推广。 |
| D | 另一证明、简化证明或 Lean 形式化。能独立推导不证明历史上的独立完成。 |
| E | 有明确的数学增量。截至核查日期，在已核查的公开资料中尚未发现同等结论。 |
| F | 尚未充分查新，原创性待确认。 |

E 仅列作进一步审查的候选。未检出先例、证明不同或机器检查成功都不能证明优先权。未能取得 `big-descent-edges` 指定版本的全文。[另两份相关稿件](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#rays)已分别核对。有序拆分见[同期结果和精确换元](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#parts)。首一 Jacobi 多项式的归一化见[更正记录](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#correction)。

**命名与研究过程。** Ronova 是项目自定名称。数学推导、证明撰写、程序、形式化与文献对照均有 OpenAI Codex 参与。作者说明，最初提交 $8/9$ 和 $61/64$ 时依据的是 AI 报告的 Lean 检查结果。当前公理审计的对象是所链接的 Lean 命题，不能据此推断发表优先权或稿件经过独立人工审查。

[跨模式长度的极值](#section-joint) · [原 Fibonacci 问题](#section-fib) · [卷积不等式与 Johnson 界](#section-conv) · [参考序列与有序拆分](#section-refs) · [单个额外两段模式](#section-pairs) · [固定行的极值](#section-rows) · [嵌套模式与一般模式集合](#section-nested) · [独立计分与总分截断](#section-sums)

## 记号和范围

二进制串长 $n\ge1$，末位为 1，允许重叠。基础与额外模式每次命中各计一分，每个额外命中再乘权重 $z\ge0$，约定 $0^0=1$。$b_{n,k}$ 为分数 $k$ 的总权重。在 $b_{n,k}>0$ 处使用

$$
R_k=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2},\qquad
G=G_{n,k}=(k+1)(1-R_k),\qquad G^{(s)}=(k+s+1)(1-R_k).
$$

截断只限制中心 $k\ge K\ge1$，仍取原行的左右两邻项。$g_k$ 为 $G$ 的固定列极限，$j$ 为不小于 $K$ 的首个奇数。单个两段额外模式取 $p=a+b-2\ge1$，其中 $a,b\ge1$。四种方向和偏移如下。

| 方向 | 基础 | 额外 | $\epsilon$ | $\rho$ | $d$ |
|---|---|---|---|---|---|
| I | $10$ | $0^a1^b$ | 1 | 1 | 0 |
| II | $01$ | $1^a0^b$ | 1 | 0 | 0 |
| III | $01$ | $0^a1^b$ | 0 | 0 | 0 |
| IV | $10$ | $1^a0^b$ | 0 | 0 | 1 |

$$
C_0=1,\quad C_1=p+\epsilon,\quad C_{i+2}=pC_{i+1}+zC_i,\qquad r=k+\rho,\quad s=k+d.
$$

跨长度问题中 $\Gamma$ 是 $G$ 在四个方向、$p\ge P\ge1$、全部拆分、$n$ 和 $k\ge K$ 上的下确界。使用以下记号，$\zeta$ 为 $F(z)$ 的唯一正根。

$$
\begin{aligned}
A_0(t)&=A_1(t)=1,\qquad A_{i+2}(t)=A_{i+1}(t)+tA_i(t),\\
Q_i&=(i+1)/(i+2),\quad B_j(t)=Q_j\left(1-\frac{(j+1)t^j}{A_j(t)^2}\right),\\
D&=\min\{Q_K,B_j(z/P^2)\},\\
F(z)&=4z^4-10z^3-30z^2-16z-3,\qquad \zeta=4.413436023838113\ldots
\end{aligned}
$$

带整数下标的 $F_i$ 表示从 $0,1$ 开始的 Fibonacci 数。其余局部记号以所链命题为准。$q$ 个模式的逐级链含一个基础转折及 $q-1$ 个同方向额外阈值，从 $(1,1)$ 开始每次给一个坐标加一。独立计分时各串分别计分，无跨界命中。除特别注明外，总分结果固定一个 $0<z\le1$ 的有限类型集，不逐串独立倾斜。

序列比较使用非负、正支撑为区间、越界补零的行。正参考 $F$ 的 $\mathcal L(F)$ 由 $F_i a_i$ 组成，$a$ 对数凹且正支撑为区间。有限卷积 $(a*b)_k=\sum_{i=0}^k a_i b_{k-i}$ 的容量和偏移相加。逐系数结论先用变量标记拆分再比较。Lean 链接给出模块，旁边的说明限定实际范围。其余为解析或组合证明，部分含可复现的有限证书。数值例子本身不证明统一定理。

<a name="section-joint"></a>

## 跨模式长度的极值

<a name="limits"></a>

### 01 · 列极限与单位区间　`D` `E`

四族共同满足 $z\ge0$ 时 $\inf g_k=D$。$0\le z\le1$ 时还有 $\Gamma=D$，无有限取等。两者均允许权重在 $[0,z]$ 内变化及删去任意有限初始串长。 [证明](problems/binary-pattern-log-concavity/two-run/envelope-exact.md) · [2](problems/binary-pattern-log-concavity/two-run/uniform.md)

**文献对照**　游程计数和单个无权族为组成步骤提供先例。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

**本项判断**　两项候选要在无上界的模式参数和分数上优化。列极限只能从上方约束有限串下确界。

**证明范围**　所列命题已形式化。 [`EnvelopeSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeSharp.lean) · [`EnvelopeUnit`](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeUnit.lean)

<a name="quartic"></a>

### 02 · 第三列给出的必要条件　`B` `D`

方向 IV 的 $p=1,k=3$ 满足 $G_{n,3}-g_3=-16F(z)/(5(1+2z)^3 n)+O_z(n^{-2})$。故 $z>\zeta$ 排除普适公式。 [证明](problems/binary-pattern-log-concavity/two-run/envelope-steps.md) · [2](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md)

**文献对照**　原模式对已有固定列展开。所引工作是这一计算的背景。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)

**本项判断**　此处 B 是由本项目明确的带权计数直接推出，不能据此称已有文献写出此多项式。根处一阶项为零。

**证明范围**　关键列和反例已形式化，此处展开为解析核对。 [`EndpointQuartic`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean) · [`ThresholdWords`](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdWords.lean)

<a name="endpoint"></a>

### 03 · 四次根处的一致充分性　`D` `E`

$z\le\zeta$、全部有限支撑中心满足 $G>g_k$、全部 $P,K$ 满足 $\Gamma=D$ 三者等价。可删去任意有限初始串长 $n$。 [证明](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) · [2](problems/binary-pattern-log-concavity/two-run/endpoint-insertion.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-exact.md)

**文献对照**　原固定模式结果未给这一致比较。一阶修正只检验必要性。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**本项判断**　包括根在内的充分性需插入估计、小参数核验和分离界，同时控制所有变化的参数。

**证明范围**　至 1 已全证。超过 1 已形式化插入估计和临界列，一致充分性另用分析和整数证书。 [`EndpointInsertion`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointInsertion.lean) · [`EndpointQuartic`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean) · [`EnvelopeUnit`](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeUnit.lean)

<a name="low"></a>

### 04 · 权重至 4.5 的全部截断　`D` `E`

$0\le z\le9/2$ 时，对 $\eta\ge0$，所有位置 $G>\eta$ 当且仅当 $\eta\le D$。仅 $P=1,K\in\{2,3\},z>\zeta$ 时 $\Gamma=D$ 失效，此时取到负最小值。 [证明](problems/binary-pattern-log-concavity/two-run/envelope-low.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-separation.md)

**文献对照**　普通比较不能判定负值的有限取等。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)

**本项判断**　小目标的独立证明覆盖 $0\le\eta\le1/8$。分离例外列得到全范围。

**证明范围**　根、第 3 列及大列估计的推论。全局分离用分析及证书。 [`LowRoot`](problems/binary-pattern-log-concavity/Lean/Patterns/LowRoot.lean) · [`LowThird`](problems/binary-pattern-log-concavity/Lean/Patterns/LowThird.lean) · [`LowTail`](problems/binary-pattern-log-concavity/Lean/Patterns/LowTail.lean)

<a name="switches"></a>

### 05 · 最优串长的无穷次切换　`D` `E`

对 $P=1,K\in\{2,3\},\zeta<z\le9/2$，方向 IV 的 $p=1,k=3$ 取胜。每个整数 $n\ge283$ 都在某个开子区间成为唯一最优串长。相邻平局点从右侧聚于 $\zeta$。 [证明](problems/binary-pattern-log-concavity/two-run/envelope-steps.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-separation.md)

**文献对照**　右端比值峰位在固定边距下改变串长，归一化也不同。 [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**本项判断**　相邻长度符号计算结合分离界，得到随权重变化的无穷多次最优整数切换。

**证明范围**　从字面串起证该列，排除其余列为解析证明。 [`ThresholdSwitches`](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdSwitches.lean) · [`ThresholdInfimum`](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdInfimum.lean)

<a name="subsets"></a>

### 06 · 任意无界串长集　`E`

串长保留任意无界子集且 $[l,u]\subseteq[0,9/2]$ 时，上端权重决定下确界。仅上述例外需比较相邻两个保留串长。保留原二次渐近式当且仅当相邻串长比趋于一。 [证明](problems/binary-pattern-log-concavity/two-run/envelope-extremizers.md)

**文献对照**　相关比值论文固定的变量不同。 [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**本项判断**　证明还刻画全部逼近序列，含稀疏串长集。

**证明范围**　第 3 列权重及串长尾部的比较。一般集合与渐近式为解析证明。 [`EndpointWeight`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointWeight.lean) · [`EndpointTail`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointTail.lean)

<a name="effective"></a>

### 07 · 代数输入的有效归约　`B` `E`

代数权重 $z\ge0$ 或两端点为代数数的有界闭区间上，$\Gamma$ 或区间下确界及取等均可判定。值为代数数，固定有理 $z$ 时为有理数。 [证明](problems/binary-pattern-log-concavity/two-run/envelope-effective.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-tail.md)

**文献对照**　实量词消去可处理有界的多项式比较，大幂估计是密度分析的背景。 [Basu 2014 · §2.1, Thm. 2.1](https://arxiv.org/pdf/1409.1534#page=5) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　增量是将含负最小值的问题有效归约为这类比较，串长的整数条件需另证。

**证明范围**　解析算法。程序实现单列求解。

<a name="global"></a>

### 08 · 全权重共用的有限表　`E`

固定 $P,K$ 后，整个 $z\ge0$ 轴只需 $D$、共用的带方向有限三元组 $(p,k,n)$ 表，外加可能需要无界 $n$ 的方向 IV、$p=P,k=j$。 [证明](problems/binary-pattern-log-concavity/two-run/global-activity.md) · [2](problems/binary-pattern-log-concavity/two-run/global-tail.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-effective.md)

**文献对照**　固定代数输入的消元并不给出无界权重共用的表。 [Basu 2014 · §2.1, Thm. 2.1](https://arxiv.org/pdf/1409.1534#page=5) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**本项判断**　一致尾界和紧性给出归约。这里证明表存在，未给出全局表长的可计算上界。

**证明范围**　仅一阶列极限。全局论证用分析与组合方法。 [`EventualRate`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualRate.lean)

<a name="accumulation"></a>

### 09 · 至多一个聚点　`E`

$P\ge j$ 时串长 $n$ 也可用有限表。$P<j$ 时切换只能从右侧聚于 $P^2t_*$，其中 $t_*$ 为定理 B 式 (2) 的唯一正根。 [证明](problems/binary-pattern-log-concavity/two-run/global-activity.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-steps.md)

**文献对照**　其他比值的峰位不能直接给出聚点判据。 [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**本项判断**　驻点比较给出该点附近至多两个相邻候选。只在具体参数上断言实际存在聚点。

**证明范围**　仅一阶列极限。 [`EventualRate`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualRate.lean)

<a name="eventual"></a>

### 10 · 最终严格性与临界端点　`D` `E`

令 $U=P^2t$，其中 $A_j(t)^2=(j+1)t^j$。在 $[l,u]$ 上一致最终严格对数凹当且仅当 $u<U$ 或 $u=U,\ j<J(P)$。$P=1,2,3$ 首个排除奇数为 $19,109,757$。 [证明](problems/binary-pattern-log-concavity/two-run/envelope-eventual.md) · [2](problems/binary-pattern-log-concavity/two-run/eventual-targets.md)

**文献对照**　固定模式渐近式及一般系数估计没有判定长度变化时的端点。 [FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10)

**本项判断**　每个 $P$ 的端点纳入性只切换一次。失败时每个充分长行都有反例。

**证明范围**　逐列等价性、一致必要性、三个分界点及短串反例。一致充分性为解析证明。 [`EventualSwitch`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualSwitch.lean) · [`EventualColumns`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualColumns.lean) · [`EventualExamples`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualExamples.lean) · [`EventualReversal`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualReversal.lean)

<a name="five"></a>

### 11 · 实数目标及全部行最小点　`E`

固定实数 $\eta$ 后，充分长的每一行中 $G>\eta$ 的容许权重构成初始区间，非退化时至多比较五根。固定紧区间 $[l,u]$ 后至多五值决定全部行最小点。 [证明](problems/binary-pattern-log-concavity/two-run/eventual-targets.md) · [2](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-shape.md)

**文献对照**　局部极限或边缘峰位不能选出精确的整数竞争者。 [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**本项判断**　候选包括固定列和至多两个密度极小点各自的两个舍入分数。最小值问题还处理偶数列的移动候选。

**证明范围**　一阶修正已形式化。选择与平局分析用解析估计及证书。 [`EventualRate`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualRate.lean)

<a name="density-envelope"></a>

### 12 · 跨长度的密度极小值　`E`

有限 $M=8/\eta\ge8$ 时，临界对数权重关于实长度参数有唯一非退化极小点，其位置递增。整数赢家从 $\max(P,55)$ 开始，依次经过每个更大整数。 [证明](problems/binary-pattern-log-concavity/two-run/envelope-shape.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-series.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-saddle.md)

**文献对照**　大幂分析提供固定参数下的密度框架。 [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　先对长度优化连续密度，处理舍入及小间隙振荡，尚未加入有限串修正。

**证明范围**　解析证明、有理区间与级数复核。

<a name="phases"></a>

### 13 · 大截断的三个区间　`E`

固定 $P$，对所有充分大的 $K$ 及 $z>0,\ 0\le\eta\le1$，普遍界 $G>\eta$ 等价于证明中定义的 $\eta\le q_K(z),\ z<\min(S_K(\eta),L_K(\eta))$。 [证明](problems/binary-pattern-log-concavity/two-run/envelope.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-finite.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-phases.md) · [4](problems/binary-pattern-log-concavity/two-run/envelope-short.md) · [5](problems/binary-pattern-log-concavity/two-run/envelope-saddle.md)

**文献对照**　固定长度系数估计不覆盖权重、分数与长度共同增长。 [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)

**本项判断**　非负最优值依次由列极限、方向 I 的 $k=K$、方向 IV 的 $p=P,k=j$ 决定。切换规则含平局。

**证明范围**　解析证明，含有限及区间核验。

<a name="section-fib"></a>

## 原 Fibonacci 问题

<a name="word-model"></a>

### 14 · 支撑与普通严格对数凹　`A` `B` `D`

对 $10,011$，支撑为 $0\le k\le d_n=\lfloor(2n-2)/3\rfloor$，内部严格对数凹。 [证明](problems/binary-pattern-log-concavity/proof.en.md) · [2](problems/binary-pattern-log-concavity/求解记录.md)

**文献对照**　ERZ 给出编码和生成函数。两份公开证明稿都给出二项式和、支撑及普通严格性。 [Elizalde, Rivera Jr. & Zhuang 2024/26 · 3.5–3.6, 3.8–3.9](https://arxiv.org/pdf/2408.15111v2#page=21) · [xzwwwwww/math 2026 · 1.1, 2.1–2.2](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

**本项判断**　本仓库从字面串推导计数。用 ERZ 双射与反向互补，将界转到回避 $\{123,132\},\{132,213\},\{123,213\}$ 的三类排列均为直接推论。

**证明范围**　串计数及由更强界得到的严格性。排列双射引用文献。 [`WordModel`](problems/binary-pattern-log-concavity/Lean/Patterns/WordModel.lean) · [`Words`](problems/binary-pattern-log-concavity/Lean/Patterns/Words.lean) · [`OptimalBound`](problems/binary-pattern-log-concavity/Lean/Patterns/OptimalBound.lean)

<a name="ordinary-variants"></a>

### 15 · 条件计数与首位权重　`A`

固定除至多四个命中结束位置外的事件指示量后，按自由事件数计数，关于各位置权重逐系数对数凹。另一结论是以 $0<z\le1$ 同时标记额外命中和首位 1 时，内部普通严格对数凹。 [证明](problems/binary-pattern-log-concavity/main-theorem.md) · [2](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md)

**文献对照**　Zeng 的双位置因子是 $2$。Schubr 细分中的权重是 $z^{N_{011}+\mathbf1_{\{w_1=1\}}}$。 [Zeng 2026 · Thm. 1, Cors. 2–3, §4](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex) · [Schubr 2026 · 1.1, 3.1, 7.1](https://research.luminaryoddities.org/big-descent-log-concavity-pattern-avoiding-permutations/v/1)

**本项判断**　文献笔记给出换算。两种代换都不能直接给出未条件化整行的任意截断界。

**证明范围**　只作文献对照。

<a name="cassini"></a>

### 16 · 带权 Cassini 不等式　`B` `C` `D`

对区间支撑的对数凹列 $a\ge0$，$U_r=\sum_i\binom i{r-i}a_i$ 在 $r\ge1$ 时满足 $U_r^2-U_{r-1}U_{r+1}\ge(-1)^r a_{\lfloor r/2\rfloor}a_{\lceil r/2\rceil}$。 [证明](problems/binary-pattern-log-concavity/proof.en.md) · [2](problems/binary-pattern-log-concavity/tiling-proof.md)

**文献对照**　多项式 Cassini 恒等式及中心变号均有来源。命题 6.1 的证明也使用向中心不减的权重。 [Johnson, Kontoyiannis & Madiman 2008 · (32), Lem. 4.3](https://arxiv.org/pdf/0805.4112v1#page=18) · [Amdeberhan, Chen, Moll & Sagan 2013 · Thm. 4.1](https://arxiv.org/pdf/1306.6511#page=11) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**本项判断**　按反对角线求和并保留最低层即可。一般权重是简短推广。另有具体应用与机器证明。

**证明范围**　有理权重且反对角线乘积向中心不减，含所需二项权重。 [`CassiniSign`](problems/binary-pattern-log-concavity/Lean/Patterns/CassiniSign.lean) · [`Cassini`](problems/binary-pattern-log-concavity/Lean/Patterns/Cassini.lean)

<a name="fixed-limit"></a>

### 17 · 固定列 Fibonacci 首项　`A` `B` `D`

固定 $k\ge0$ 时 $b_{n,k}\sim F_{k+3}n^k/k!$。$k\ge1$ 时 $g_k=1+(-1)^k k/F_{k+3}^2$。 [证明](problems/binary-pattern-log-concavity/main-theorem.md) · [2](problems/binary-pattern-log-concavity/proof.en.md)

**文献对照**　先行端点计算已有首项和 Cassini 计算，前三列还可由 ERZ 提取。 [Elizalde, Rivera Jr. & Zhuang 2024/26 · 3.5–3.6, 3.8–3.9](https://arxiv.org/pdf/2408.15111v2#page=21) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**本项判断**　代入即得上限 $8/9,61/64,436/441$。仅有极限不能决定有限长度的方向。

**证明范围**　固定列首项与最优性所用的奇数列极限。 [`CutoffLimit`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffLimit.lean)

<a name="even"></a>

### 18 · 正偶数列　`B` `D`

每个正偶数支撑列 $k$ 都有 $G_{n,k}>1$。 [证明](problems/binary-pattern-log-concavity/tiling-proof.md) · [2](problems/binary-pattern-log-concavity/proof.en.md)

**文献对照**　已有稳定多项式满足 $h_{k+1}\ge h_{k-1}$，且最低层留下正项。 [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

**本项判断**　在命题 5.1 的证明中保留 Newton 因子，再用 6.1。最右端直接成立。推导见文献笔记。

**证明范围**　所列命题已形式化。 [`Newton`](problems/binary-pattern-log-concavity/Lean/Patterns/Newton.lean) · [`OptimalBound`](problems/binary-pattern-log-concavity/Lean/Patterns/OptimalBound.lean)

<a name="fibonacci"></a>

### 19 · 所有有限长度的奇数列　`D` `E`

每个有限长度的正奇数支撑列 $k\ge1$ 都有 $G_{n,k}>1-k/F_{k+3}^2$。 [证明](problems/binary-pattern-log-concavity/main-theorem.md) · [2](problems/binary-pattern-log-concavity/proof.en.md) · [3](problems/binary-pattern-log-concavity/tiling-proof.md)

**文献对照**　先行端点极限和一致渐近展开配合小列核对，还能推出前两个截断在充分长行的界。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

**本项判断**　三个区间内的归一化铺砖和估计控制负项，短行也成立。这是候选的有限长度增量。

**证明范围**　所列命题已形式化。 [`CutoffFinite`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffFinite.lean) · [`CutoffOptimal`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean)

<a name="cutoff"></a>

### 20 · 截断锐界与逼近序列　`B` `D` `E`

对 $K\ge1$ 有 $\inf G=1-j/F_{j+3}^2$。逼近当且仅当最终 $k=j$ 且 $n\to\infty$。 [证明](problems/binary-pattern-log-concavity/main-theorem.md) · [2](problems/binary-pattern-log-concavity/proof.en.md)

**文献对照**　固定列极限给上界。两篇比值稿固定右端距离，优化未缩放比值。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**本项判断**　全长结论依赖上一条奇数估计。得到它后，奇数列单调性和有限严格性直接给出最优值及逼近序列的刻画。

**证明范围**　所列命题已形式化。 [`CutoffOptimal`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [`CutoffExtremizers`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffExtremizers.lean)

<a name="section-conv"></a>

## 卷积不等式与 Johnson 界

<a name="powers"></a>

### 21 · 二项式系数的单指数　`A` `B` `D`

容量 $M$ 的行除以 $\binom Mi^\alpha$ 后的对数凹性对所有容量在卷积下封闭，当且仅当 $0\le\alpha\le1$。 [证明](problems/binary-pattern-log-concavity/two-run/power-convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-prior.md)

**文献对照**　Liu 已明确证明充分性，包括容量超过次数的情形。Liggett 给出上端点。 [Liu 2026 · Lem. A.1, v1](https://arxiv.org/pdf/2610.06338v1#page=49) · [Liu 2026 · Lem. A.1, v3](https://arxiv.org/pdf/2610.06338v3#page=48) · [Liggett via Gurvits 2008 · Thm. 1.1](https://arxiv.org/pdf/0804.1181#page=1)

**本项判断**　移位点质量排除负幂，两条 Bernoulli 行排除大于一的幂。必要性来自初等测试。

**证明范围**　用初等方法证明两个方向。 [`ConvBinomial`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvBinomial.lean) · [`ConvPowerRange`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerRange.lean)

<a name="power-pair"></a>

### 22 · 两个独立的阶乘指数　`C` `D`

在第 $i$ 项乘以 $(i!)^\alpha((M-i)!)^\beta$ 后的对数凹性对任意有限容量在卷积下封闭，当且仅当 $(\alpha,\beta)\in[0,1]^2$。 [证明](problems/binary-pattern-log-concavity/two-run/power-convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-prior.md)

**文献对照**　Liu 符号的两个坐标因子可在命题 3.25 分别取幂。 [Liu 2026 · Lem. A.1, v3](https://arxiv.org/pdf/2610.06338v3#page=48) · [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22)

**本项判断**　充分性是小幅推广。必要性另用递增容量上的三项行、点质量与反转。

**证明范围**　双向均证，不依赖 Lorentzian 理论。 [`ConvPower`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPower.lean) · [`ConvPowerSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerSharp.lean)

<a name="shifted"></a>

### 23 · 端点的整数偏移　`B` `D`

整数 $s,t\ge0$ 时，单端 $G^{(s)}\ge1$ 逐系数传递，偏移变成 $s+t$。双端整数偏移且 $c=d=1$ 时是标量结论。 [证明](problems/binary-pattern-log-concavity/two-run/convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-prior.md)

**文献对照**　带移位的 Pascal 三角阵具有双重 LC 正性，定理 3.10 允许三行上的第二因子。 [Wang & Yeh 2007 · 2.4(iii), 2.5, 3.4, 3.6](https://arxiv.org/pdf/math/0504164v7#page=6) · [Wang & Yeh 2007 · Thm. 3.10](https://arxiv.org/pdf/math/0504164v7#page=12) · [Saumard & Wellner 2014 · Thm. 4.1](https://arxiv.org/pdf/1404.5886#page=21) · [Johnson & Goldschmidt 2006 · Thm. 1.4](https://www.numdam.org/item/10.1051/ps%3A2006008.pdf#page=2)

**本项判断**　以阶乘代换直接推出两者。常数三角阵还给出 $c=0$ 的标记端点。

**证明范围**　作为一般定理的特例。 [`ConvCoefficients`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvCoefficients.lean) · [`ConvFinite`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvFinite.lean)

<a name="profiles"></a>

### 24 · 实偏移及双端标量界　`C` `D`

若两行均满足 $R_k\le(1-f(x)/x)(1-g(y)/y)$，其中 $x=k+s+1,\ y=M-k+u+1$，共用值域在 $[0,1]$ 的非增函数 $f,g$，则卷积相加容量和非负实偏移后保持此界，见式 (3)。 [证明](problems/binary-pattern-log-concavity/two-run/power-convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-prior.md)

**文献对照**　二元 Lorentzian 刻画与算子定理给出标量保持性的推导路线。 [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22) · [Liu 2026 · Lem. A.1, v3](https://arxiv.org/pdf/2610.06338v3#page=48) · [Wang & Yeh 2007 · Thm. 3.10](https://arxiv.org/pdf/math/0504164v7#page=12)

**本项判断**　还需用二阶 Schur 补核查相应符号。即使 $(1,1)*(1,1)$ 也不满足双端逐系数非负。

**证明范围**　标量定理的局部推导。 [`ConvFinite`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvFinite.lean) · [`ConvProfilePair`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvProfilePair.lean)

<a name="marked"></a>

### 25 · 逐系数界、严格性及余量　`C` `D` `E`

对实数 $s,t\ge0$ 和 $0\le c\le1$，设两行分别满足 $G^{(s)},G^{(t)}\ge c$。记 $H_n=\sum_i a_i b_{n-i}X^i$，则对 $n\ge1$，差 $(n+s+t+1-c)H_n^2-(n+s+t+1)H_{n-1}H_{n+1}$ 逐系数非负。严格输入或 $0<c<1$ 且两行非单点时，支撑中心在 $X>0$ 处有严格不等式。 [证明](problems/binary-pattern-log-concavity/two-run/convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-lean.md)

**文献对照**　Wang–Yeh 提供对称区间化简和整数端点。所有正实代入成立也不能推出逐系数结论。 [Wang & Yeh 2007 · 2.4(iii), 2.5, 3.4, 3.6](https://arxiv.org/pdf/math/0504164v7#page=6) · [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22)

**本项判断**　实偏移在 $c=1$ 时只须补边界项。内部参数的逐系数插值和严格性用到单调数组。再保留中心层即可推出式 (2a) 的余量乘积下界。

**证明范围**　标记不等式、余量及两种严格性。 [`ConvCoefficients`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvCoefficients.lean) · [`ConvSum`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvSum.lean)

<a name="local"></a>

### 26 · 两个条件拆分分布　`D` `E`

在局部条件 (3) 下，$h_mh_{m+2}>0$ 时有 $h_m h_{m+2}\mathbb E_{m+2}F(D+E)\le h_{m+1}^2(1-\mathbb E_m P)$，含终端拆分。 [证明](problems/binary-pattern-log-concavity/two-run/local-convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/local-comparison.md)

**文献对照**　只用标量保持性无法保留两个条件分布。算子定理还需专门的三行符号。 [Wang & Yeh 2007 · Thm. 3.10](https://arxiv.org/pdf/math/0504164v7#page=12) · [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22)

**本项判断**　拆分律、并联和与平方恒等式给出不依赖具体模型的定量结论。未在核查范围内发现等价公式。

**证明范围**　两输入不等式。文末多输入迭代为解析推论。 [`ConvLocal`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvLocal.lean) · [`ConvQuadratic`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvQuadratic.lean)

<a name="harmonic"></a>

### 27 · 局部界的调和平均加强　`C`

同样假设且外侧两行均正时，式 (4) 中 $1-\mathbb E_m P$ 可替换为 $1/\mathbb E_m[(1-P)^{-1}]$。 [证明](problems/binary-pattern-log-concavity/two-run/local-comparison.md) · [2](problems/binary-pattern-log-concavity/two-run/local-convolution.md)

**文献对照**　算子判据为既有理论，出发点是本仓库已有的局部证明。 [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22) · [Wang & Yeh 2007 · Thm. 3.10](https://arxiv.org/pdf/math/0504164v7#page=12)

**本项判断**　重选前缀权重即可。第二条证明核查两个三行符号。损失不恒定时严格改进。

**证明范围**　两份解析证明及精确抽查。

<a name="johnson"></a>

### 28 · Johnson 猜想的全支撑情形　`B` `D`

对 $\mathbb N$ 上全正行，记 $r_a(0)=0,\ r_a(i)=a_{i-1}/a_i$。若 $\Delta r_a\ge c>0,\Delta r_b\ge d>0$，则 $\Delta r_{a*b}\ge(1/c+1/d)^{-1}$。 [证明](problems/binary-pattern-log-concavity/two-run/johnson.md) · [2](problems/binary-pattern-log-concavity/two-run/local-convolution.md)

**文献对照**　Johnson 提出这一问题。对两项中心化打分之和直接用离散 Efron 单调性即可。 [Johnson 2017 · Def. 1.2, after Lem. 5.1](https://arxiv.org/pdf/1507.06268v3#page=10) · [Efron 1965 via Saumard & Wellner 2014 · 6.1–6.2](https://arxiv.org/pdf/1404.5886#page=27)

**本项判断**　另一条推导用式 (4) 与切线界，单独处理零点。Poisson 输入取等。不作首创判断。

**证明范围**　两种证明均含零点，所需条件单调性另证。 [`ConvJohnson`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvJohnson.lean)

<a name="section-refs"></a>

## 参考序列与有序拆分

<a name="intervals"></a>

### 29 · 化简到区间等比乘数　`A` `B` `D`

对 $[0,m],[0,n]$ 上的 $F,G>0$，在 $\mathcal L(F)*\mathcal L(G)$ 上检验 $h_{k-1}h_{k+1}\le r h_k^2$ 可化为两个区间上的等比乘数。 [证明](problems/binary-pattern-log-concavity/two-run/tilts.md)

**文献对照**　Marsiglietti–Melbourne 已给区间化简法，推论 3.2 使用同一参考。 [Marsiglietti & Melbourne 2023 v4 · 2.9, 3.1–3.2](https://arxiv.org/pdf/2004.12005v4#page=9) · [Yu 2010 · (2.9), Thms. 2, 11](https://arxiv.org/pdf/1010.2043#page=8)

**本项判断**　定理 3.1 对两输入依次使用即得不同参考情形。另有有限极值证明及形式化。

**证明范围**　所列命题已形式化。 [`TiltIntervals`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltIntervals.lean) · [`TiltLocalize`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltLocalize.lean) · [`TiltCriterion`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltCriterion.lean)

<a name="tilts"></a>

### 30 · 去掉全部区间端点　`D` `E`

若两个参考各自的正反相邻比都离散凸，计入存在的零端点，则最佳 $r$ 为 $\sup_{z>0}P_{k-1}P_{k+1}/P_k^2$，其中 $P_j=\sum_iF_iG_{j-i}z^i$。 [证明](problems/binary-pattern-log-concavity/two-run/tilts.md) · [2](problems/binary-pattern-log-concavity/two-run/bessel.md)

**文献对照**　区间化简仍需选择四个端点。Yu 指定输出参考为 $F*G$。 [Marsiglietti & Melbourne 2023 v4 · 2.9, 3.1–3.2](https://arxiv.org/pdf/2004.12005v4#page=9) · [Yu 2010 · (2.9), Thms. 2, 11](https://arxiv.org/pdf/1010.2043#page=8)

**本项判断**　证明去掉全部截断。一般情形在 $F=G=(1,1,1)$、$k=2$ 就会失败。无限版本用凸比值延长每个有限前缀。

**证明范围**　有限判别及第 2 节含正向比下降假设的无限版本。 [`TiltFull`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltFull.lean) · [`TiltMaximum`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltMaximum.lean) · [`TiltCriterion`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltCriterion.lean) · [`TiltInfinite`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltInfinite.lean)

<a name="rigidity"></a>

### 31 · 条件均值必要性　`C` `D`

对 $m,n>0$，相对 $F*G$ 封闭迫使权重为 $F,G$ 的独立变量满足 $\mathbb E[I\mid I+J=k]=mk/(m+n)$ 及 $(F(X)/F_0)^n=(G(X)/G_0)^m$。 [证明](problems/binary-pattern-log-concavity/two-run/tilts.md) · [2](problems/binary-pattern-log-concavity/two-run/bessel.md)

**文献对照**　Yu 提出一般问题。即使没有凸比值假设，也允许全区间的指数扰动。 [Yu 2010 · (2.9), Thms. 2, 11](https://arxiv.org/pdf/1010.2043#page=8) · [Marsiglietti & Melbourne 2023 v4 · 2.9, 3.1–3.2](https://arxiv.org/pdf/2004.12005v4#page=9)

**本项判断**　必要的等比检验在等号处求导即可给出这个障碍。条件本身不充分。

**证明范围**　有限恒等式与无限参考的均值条件。 [`TiltMean`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltMean.lean) · [`TiltPowers`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltPowers.lean) · [`TiltInfiniteMean`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltInfiniteMean.lean)

<a name="turan"></a>

### 32 · Bessel 全区间等比检验的 Turán 比较　`B` `C` `D`

对 $F=G=B(a,1)$，记 $B_i(a,t)=t^i/(i!(a)_i)$，全区间等比检验全部成立当且仅当 $a\ge3/2$。 [证明](problems/binary-pattern-log-concavity/two-run/bessel.md)

**文献对照**　作首一多项式换元后，Krasikov 直接给出 Turán 递推和充分性。 [Krasikov 2004 · Thm. 4, (5), (14)](https://arxiv.org/pdf/math/0401299#page=4) · [Yuan & Kalbfleisch 2000 · (1.1)](https://www.ism.ac.jp/editsec/aism/pdf/052_3_0438.pdf#page=1)

**本项判断**　首个系数差在 $z=1$ 附近即给出必要性。系数证明在阈值以下给出第 2 列显式失败点 $z=6/(2a+3)$。

**证明范围**　从系数出发，含 $a=1/2$。 [`BesselRecurrence`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselRecurrence.lean) · [`BesselTuran`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselTuran.lean) · [`BesselThreshold`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselThreshold.lean)

<a name="bessel"></a>

### 33 · 双 Bessel 参考及 Poisson 边界　`D` `E`

对正形状和正尺度，$\mathcal L(B(a,t))*\mathcal L(B(b,s))\subseteq\mathcal L(B(a,t)*B(b,s))$ 当且仅当 $a=b\ge3/2,\ t=s$。两个 Poisson 参考可任取尺度，混合对均失败。 [证明](problems/binary-pattern-log-concavity/two-run/bessel.md) · [2](problems/binary-pattern-log-concavity/two-run/tilts.md)

**文献对照**　Yu 已覆盖 Poisson 对。全区间等比检验本身不能处理任意乘数区间。 [Yu 2010 · (2.9), Thms. 2, 11](https://arxiv.org/pdf/1010.2043#page=8) · [Marsiglietti & Melbourne 2023 v4 · 2.9, 3.1–3.2](https://arxiv.org/pdf/2004.12005v4#page=9) · [Krasikov 2004 · Thm. 4, (5), (14)](https://arxiv.org/pdf/math/0401299#page=4) · [Yuan & Kalbfleisch 2000 · (1.1)](https://www.ism.ac.jp/editsec/aism/pdf/052_3_0438.pdf#page=1)

**本项判断**　去截断与必要的均值恒等式共同给出这几族参考的分类，范围限于这些族。

**证明范围**　所列命题已形式化。 [`BesselPair`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselPair.lean) · [`BesselMixed`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselMixed.lean) · [`BesselPoisson`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselPoisson.lean)

<a name="parts"></a>

### 34 · 归一化有序拆分的方向及等号　`A` `B` `D`

正长度权重 $m_i$ 对数凹时，$A_s(n)=[x^n]\,m(x)^s/\binom{n-1}{s-1}$ 沿 $u\ge1,\ v\le u$ 的方向 $(u,v)$ 对数凹。最短长度为 $d+1$ 时，式 (3) 在固定 $n$ 下用 $\binom{n-ds-1}{s-1}$。 [证明](problems/binary-pattern-log-concavity/two-run/compositions.md)

**文献对照**　2026 年 12 月 17 日有同期公开稿。Xie 提交的稿件包含剩余量下降的方向及等比取等判别。有界拆分的普通对数凹性较弱。 [OpenAI Codex / Zhongjia Xie 2026 · Thm. 1.1 (1.2)–(1.3)](https://projectdiderot.com/papers/e64818b4-d0d4-4ce1-9f20-d4c0f17a3222) · [Belbachir & Mendonça 2026 · §5.2](https://arxiv.org/pdf/2610.31865v2) · [Heim & Neuhauser 2025 · Thm. 1.1, §4](https://publications.rwth-aachen.de/record/1011737/files/1011737.pdf?version=1#page=3)

**本项判断**　每段减一或减最短长度，起始零项用极限处理。无法据此判定优先权。

**证明范围**　矩形形式含负步长。最短长度取等判别要求正中项及 $n\ge(d+1)(s+2)$。 [`LengthRectangle`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthRectangle.lean) · [`LengthDirection`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthDirection.lean) · [`LengthMinimum`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthMinimum.lean) · [`LengthSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthSharp.lean) · [`LengthEquality`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthEquality.lean)

<a name="tails"></a>

### 35 · 反向判别　`C` `D`

每个 $v>u$ 都有反例。所有重编号尾序列均满足固定总长的归一化对数凹及区间支撑，当且仅当 $m$ 对数凹且为区间支撑。 [证明](problems/binary-pattern-log-concavity/two-run/compositions.md)

**文献对照**　公开稿的充分方向没有给出这些逆命题。 [OpenAI Codex / Zhongjia Xie 2026 · Thm. 1.1 (1.2)–(1.3)](https://projectdiderot.com/papers/e64818b4-d0d4-4ce1-9f20-d4c0f17a3222)

**本项判断**　斜率用 $m_i=i,\ (s,n)=(u,v)$，尾序列用总长四和支撑。两项检验都很短。

**证明范围**　所列命题已形式化。 [`LengthFailure`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthFailure.lean) · [`LengthDirection`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthDirection.lean) · [`LengthConverse`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthConverse.lean) · [`LengthCharacter`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthCharacter.lean)

<a name="heterogeneous"></a>

### 36 · 各段权重不同的情形　`B` `C` `D`

设 $H=g_1*\cdots*g_s$，$B=m*H$，$C=m*B$，各段权重对数凹且如第 6 节满足 $g_i\preceq m$，则 $B(n)>0$ 时 $(s+1)(1-H(n)C(n)/B(n)^2)\ge n/(n-s)$。 [证明](problems/binary-pattern-log-concavity/two-run/compositions.md)

**文献对照**　Efron 允许对独立、对数凹、整数区间支撑的变量作条件单调性比较。同期拆分定理使用相同因子。 [Efron 1965 via Saumard & Wellner 2014 · Thm. 6.1, Rem. 6.2](https://arxiv.org/pdf/1404.5886#page=27) · [OpenAI Codex / Zhongjia Xie 2026 · Thm. 1.1, §3.2](https://projectdiderot.com/papers/e64818b4-d0d4-4ce1-9f20-d4c0f17a3222)

**本项判断**　[合并两段](problems/binary-pattern-log-concavity/two-run/compositions.md#efron)的条件期望恰为 $(t-s)H(t)/B(t)$。Efron 单调性与一次配对直接给出式 (9)（B）。从同质情形看，逐段比较是自然推广（C）。原有行列式证明及 Lean 验证另计（D）。

**证明范围**　Lean 已证式 (9)。新增条件期望证明及倒转次序的反例为解析推导。 [`LengthOrder`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthOrder.lean) · [`LengthMass`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthMass.lean) · [`LengthPower`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthPower.lean)

<a name="section-pairs"></a>

## 单个额外两段模式

<a name="runs"></a>

### 37 · 游程计数与边界约定　`A` `B` `C` `D`

固定 $a+b$ 和方向，计数与拆分无关。$10,01$ 得 $\binom{n-1}k$，$10,00$ 则在 $n\ge2$ 得 $2\binom{n-2}k$。 [证明](problems/binary-pattern-log-concavity/two-run/计数模型.md) · [2](problems/binary-pattern-log-concavity/two-run/pattern-families.md) · [3](problems/binary-pattern-log-concavity/two-run/uniform.md)

**文献对照**　已有游程生成函数和原问题的二进制编码。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [Elizalde, Rivera Jr. & Zhuang 2024/26 · 3.5–3.6, 3.8–3.9](https://arxiv.org/pdf/2408.15111v2#page=21)

**本项判断**　标记满足条件的转折是自然推广。两个边界计数直接选择变化位置或首位以后的零位。

**证明范围**　两段模式及 $10,01$ 已形式化。$10,00$ 是初等对照。 [`TwoRunBinomial`](problems/binary-pattern-log-concavity/Lean/Patterns/TwoRunBinomial.lean) · [`StripWords`](problems/binary-pattern-log-concavity/Lean/Patterns/StripWords.lean) · [`WeightedWords`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedWords.lean)

<a name="pairs"></a>

### 38 · 四方向的全长不等式　`D` `E`

每个方向在 $p\ge1,\ 0\le z\le1$ 时，$(k+d)!\,b_{n,k}/C_{k+\rho}$ 严格对数凹。两种缩放的截断常数均为 $K,K+1$ 两列极限的较小值。 [证明](problems/binary-pattern-log-concavity/two-run/uniform.md) · [2](problems/binary-pattern-log-concavity/two-run/weighted-kernel.md) · [3](problems/binary-pattern-log-concavity/two-run/pattern-families.md) · [4](problems/binary-pattern-log-concavity/two-run/任意长度的最优常数.md) · [5](problems/binary-pattern-log-concavity/two-run/一般模式的矩阵引理.md) · [6](problems/binary-pattern-log-concavity/two-run/前十列的整数证书.md)

**文献对照**　单个无权模式、游程模型和 Cassini 机制只提供部分比较。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**本项判断**　归一化有限不等式覆盖短串。方向 I 在 $z=1$ 的常数是 $1-pj/C_{j+1}^2$，也适用于 $p=0$，此时为 1。

**证明范围**　所列命题已形式化。 [`StripFamily`](problems/binary-pattern-log-concavity/Lean/Patterns/StripFamily.lean) · [`WeightedFamily`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedFamily.lean) · [`StripOriginal`](problems/binary-pattern-log-concavity/Lean/Patterns/StripOriginal.lean)

<a name="windows"></a>

### 39 · 参数区间及第一列　`B` `D`

$P\le p\le Q,\ l\le z\le u\le1$ 时每个方向只需一至两个参数点。$l=0$ 时可去掉 $Q$。$K=1,\ p\ge P,\ z\in[0,u]$ 的共同下确界是 $\frac23(1-2u/P^2)$。 [证明](problems/binary-pattern-log-concavity/two-run/parameter-window.md) · [2](problems/binary-pattern-log-concavity/two-run/first-score.md) · [3](problems/binary-pattern-log-concavity/two-run/uniform.md)

**文献对照**　经典计数提供基础。此处的直接依赖是项目的模式对定理。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**本项判断**　优化两列极限并将权重 $2/3$ 截入区间得到规则。仅看首列，$P=2,u=1$ 时的共同下确界为 $1/3$。

**证明范围**　所列命题已形式化。 [`StripFloor`](problems/binary-pattern-log-concavity/Lean/Patterns/StripFloor.lean) · [`StripRows`](problems/binary-pattern-log-concavity/Lean/Patterns/StripRows.lean) · [`StripEquality`](problems/binary-pattern-log-concavity/Lean/Patterns/StripEquality.lean) · [`WindowMinimum`](problems/binary-pattern-log-concavity/Lean/Patterns/WindowMinimum.lean) · [`StripBox`](problems/binary-pattern-log-concavity/Lean/Patterns/StripBox.lean) · [`FirstClass`](problems/binary-pattern-log-concavity/Lean/Patterns/FirstClass.lean)

<a name="avoidance"></a>

### 40 · 禁止命中及有限修正　`B` `D`

$z=0$ 时，$R_k\le\frac{s}{s+1}\frac{C_{r-1}C_{r+1}}{C_r^2}\frac{t-s-1}{t-s}$，其中 $r=k+\rho,s=k+d,t=n+1-\epsilon$。按 $k+1$ 缩放时，方向 IV 的截断常数为 $(K+1)/(K+2)$，其余为 1。 [证明](problems/binary-pattern-log-concavity/two-run/avoidance.md) · [2](problems/binary-pattern-log-concavity/two-run/compositions.md)

**文献对照**　取 Type II 阈值 $1,p+1$ 和标记 $u,0$ 得自由边界的游程计数。 [Inoue & Aki 2005 · Props. 2.2–2.3, (2.7)–(2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=5) · [Saumard & Wellner 2014 · Thm. 6.1, Rem. 6.2](https://arxiv.org/pdf/1404.5886#page=27)

**本项判断**　[首尾拆分](problems/binary-pattern-log-concavity/two-run/avoidance.md#joint-runs)给出四行。有限因子由[第 36 项](#heterogeneous)直接推出，II 型首列还用 $M_i\le pY_i/(p+1)$。固定列极限给出锐性（B）。原游程论文给出计数工具，未将该不等式列为定理。

**证明范围**　四种字面串的原有证明均已形式化（D）。新增的文献换元为解析推导。 [`AvoidLiteral`](problems/binary-pattern-log-concavity/Lean/Patterns/AvoidLiteral.lean) · [`AvoidBridge`](problems/binary-pattern-log-concavity/Lean/Patterns/AvoidBridge.lean) · [`AvoidFormula`](problems/binary-pattern-log-concavity/Lean/Patterns/AvoidFormula.lean) · [`AvoidOptimal`](problems/binary-pattern-log-concavity/Lean/Patterns/AvoidOptimal.lean)

<a name="short-pairs"></a>

### 41 · 长度三与四　`B` `D` `E`

$0\le z\le1$ 时，长度三存在负间隙当且仅当方向 IV 且 $z>1/2$。$z=1$ 首次反转在 $n=9$。长度四、$K=1$ 时共同 $\inf G=(2-z)/3$。 [证明](problems/binary-pattern-log-concavity/two-run/weighted-three.md) · [2](problems/binary-pattern-log-concavity/two-run/weighted-four.md) · [3](problems/binary-pattern-log-concavity/two-run/四位模式的最优常数.md) · [4](problems/binary-pattern-log-concavity/two-run/四位模式的矩阵引理.md)

**文献对照**　原无权模式已有普通界。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [xzwwwwww/math 2026 · 1.1, 2.1–2.2](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**本项判断**　常数也可由一般定理特化。另有路径证明、根方法证明及精确的首个失效长度。

**证明范围**　所列命题已形式化。 [`WeightedThreeThreshold`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedThreeThreshold.lean) · [`WeightedThreeRows`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedThreeRows.lean) · [`FourFamily`](problems/binary-pattern-log-concavity/Lean/Patterns/FourFamily.lean) · [`FourClass`](problems/binary-pattern-log-concavity/Lean/Patterns/FourClass.lean)

<a name="column-switch"></a>

### 42 · 选择极小极限列　`D` `E`

$0<z\le1$ 时，只有原缩放下的方向 IV 可随权重改变极小列。$z/p^2$ 的四个无理阈值对应 $K=2,4,6,8$。 [证明](problems/binary-pattern-log-concavity/two-run/switches.md) · [2](problems/binary-pattern-log-concavity/two-run/uniform.md)

**文献对照**　原列极限和右端峰位研究的是不同优化问题。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**本项判断**　比较相邻极限可判定平局。$p=1$ 时逼近要求 $n\to\infty$ 且最终处在最小列。零权重的次数缩放需 $k/n\to0$，方向 II 还需最终避开首列。

**证明范围**　任意长度的极限选列及长度三的有限串序列判别。 [`SwitchClassification`](problems/binary-pattern-log-concavity/Lean/Patterns/SwitchClassification.lean) · [`SwitchExtremizers`](problems/binary-pattern-log-concavity/Lean/Patterns/SwitchExtremizers.lean) · [`ZeroMoving`](problems/binary-pattern-log-concavity/Lean/Patterns/ZeroMoving.lean)

<a name="sign"></a>

### 43 · 阶乘阈值的单次变号　`D` `E`

$z\in[0,1]$ 的加权核中，$C_r^2\ge C_{r-1}C_{r+1}$ 时阶乘行列式恒正，否则变号一次。方向 I 在 $z=1$ 时仅 $(p,k,n)=(1,1,25)$ 取等。 [证明](problems/binary-pattern-log-concavity/two-run/weighted-transition.md) · [2](problems/binary-pattern-log-concavity/two-run/sign-transition.md) · [3](problems/binary-pattern-log-concavity/two-run/exact-transition.md)

**文献对照**　首项在不消失时给出最终符号。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**本项判断**　单次变号、方向 I 单位权重下的精确取整与取等判别需要有限估计。

**证明范围**　仅原模式首列的变号。 [`SignWindow`](problems/binary-pattern-log-concavity/Lean/Patterns/SignWindow.lean)

<a name="walk"></a>

### 44 · 反射法处理长串　`C` `D`

$p\ge2$ 且 $N=n-\epsilon\ge2p(k+d)(k+d+1)$ 时，同一严格界及精确下确界成立，另有有限误差界与一阶修正。 [证明](problems/binary-pattern-log-concavity/two-run/long-walk.md) · [2](problems/binary-pattern-log-concavity/two-run/weighted-kernel.md) · [3](problems/binary-pattern-log-concavity/two-run/uniform.md) · [4](problems/binary-pattern-log-concavity/two-run/长串范围的统一估计.md)

**文献对照**　游程变换和铺砖递推是已有工具。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

**本项判断**　反射及矩比较给出另一充分范围。主不等式也是全长定理的特化。

**证明范围**　所列命题已形式化。 [`RunFamily`](problems/binary-pattern-log-concavity/Lean/Patterns/RunFamily.lean) · [`RunRate`](problems/binary-pattern-log-concavity/Lean/Patterns/RunRate.lean) · [`RunVariance`](problems/binary-pattern-log-concavity/Lean/Patterns/RunVariance.lean)

<a name="minors"></a>

### 45 · 跨串长的子式　`D` `E`

$p\ge3,\ 0\le z\le1$ 时，$b_{n,k}/\binom{D_n}k^\alpha$ 的每对列在任一长度尾部所有二阶子式非负当且仅当 $\alpha\le1$，其中 $D_n=2(n+1-\epsilon)-d-1$。 [证明](problems/binary-pattern-log-concavity/two-run/dimer.md)

**文献对照**　二阶全正性、阵列判据和路径根有经典理论。 [Dümbgen & Mösching 2023 · Thm. 13](https://arxiv.org/pdf/2209.07868#page=6) · [Chen, Liang & Wang 2016 · Thm. 2.1](https://arxiv.org/pdf/1601.05637#page=3) · [Wang & He 2004 · §1](https://www.fq.math.ca/Papers1/42-4/quartwang04_2004.pdf#page=1)

**本项判断**　这里给出临界指数、严格支撑条件与比值上确界。指定的三阶子式在 $p\ge7$ 或 $p=6,z>28/87$ 时失效。

**证明范围**　所列命题已形式化。 [`DimerLiteral`](problems/binary-pattern-log-concavity/Lean/Patterns/DimerLiteral.lean) · [`DimerSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSharp.lean) · [`DimerLimits`](problems/binary-pattern-log-concavity/Lean/Patterns/DimerLimits.lean) · [`DimerThird`](problems/binary-pattern-log-concavity/Lean/Patterns/DimerThird.lean)

<a name="wide"></a>

### 46 · 任意固定正权重　`D` `E`

固定 $p,z>0$ 和方向时，$K$ 至 $K+3$ 足以求两种极限最小值。$10,011$ 在 $z=20,K=1$ 就需看至第四列。最终严格性由第 3 节五项判据给出。 [证明](problems/binary-pattern-log-concavity/two-run/positive-pairs.md)

**文献对照**　单个无权列的计算未必能优化带权尾部。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

**本项判断**　删去有限行列后阶乘严格性要求方向 I 或 II 且 $z=p+1$。$p=1$ 时这给出全长严格性及下确界 1。

**证明范围**　四列规则、固定列符号比较、必要条件及 $p=1$ 共振。符号为零和移动列另用分析。 [`WideCutoff`](problems/binary-pattern-log-concavity/Lean/Patterns/WideCutoff.lean) · [`WideSigns`](problems/binary-pattern-log-concavity/Lean/Patterns/WideSigns.lean) · [`ResSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/ResSharp.lean) · [`ResAvoid`](problems/binary-pattern-log-concavity/Lean/Patterns/ResAvoid.lean)

<a name="density"></a>

### 47 · 额外长度 16 的分界　`D` `E`

固定 $p,z>0$ 且 $K$ 充分大时，长度至 15 只需头两列极限。从长度 16 起，超过临界值时有有限最小点，最低临界值在长度 57。 [证明](problems/binary-pattern-log-concavity/two-run/density.md) · [2](problems/binary-pattern-log-concavity/two-run/density-onset.md) · [3](problems/binary-pattern-log-concavity/two-run/density-shape.md)

**文献对照**　鞍点估计解释密度极限。 [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10) · [Zhang 2022 · Thms. 1.2, 1.4](https://arxiv.org/pdf/2203.12008#page=2)

**本项判断**　离散参数分界、排序及端点处与方向有关的修正需另证。

**证明范围**　极限级数比及导数的长度 16 分界。有限过渡和排序用分析及区间核验。 [`DensityWords`](problems/binary-pattern-log-concavity/Lean/Patterns/DensityWords.lean) · [`DensitySharp`](problems/binary-pattern-log-concavity/Lean/Patterns/DensitySharp.lean) · [`DensityVariance`](problems/binary-pattern-log-concavity/Lean/Patterns/DensityVariance.lean)

<a name="activity"></a>

### 48 · 给定间隙的临界权重　`E`

固定方向、$p$、$0\le\eta<1$ 且 $K$ 充分大时，全部保留位置 $G>\eta$ 的正权重构成从零开始的开区间。上端点有有限极限、线性增长或为 $K^2/\log^2 K$ 量级。 [证明](problems/binary-pattern-log-concavity/two-run/activity.md) · [2](problems/binary-pattern-log-concavity/two-run/activity-edge.md) · [3](problems/binary-pattern-log-concavity/two-run/activity-saddle.md)

**文献对照**　经典固定参数估计是鞍点方法的背景。 [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　处理增长权重及高分端后得到初次取等及取等列中至多两个相邻串长。

**证明范围**　解析证明。

<a name="hermite"></a>

### 49 · 三位模式的阈值　`D` `E`

$p=1$、$K$ 充分大、目标为零时，普通严格性首先在唯一中心失败，分数为 $K$ 或 $K+1$，余量由起始位决定，为 7 或 20。 [证明](problems/binary-pattern-log-concavity/two-run/hermite.md) · [2](problems/binary-pattern-log-concavity/two-run/activity.md)

**文献对照**　Johnson、Kontoyiannis 和 Madiman 对复合 Poisson 系数 $\exp(at+t^2)$ 在 $a^2\ge2$ 时给出普通相邻对数凹性，无法据此确定步长三的临界下标。 [Johnson, Kontoyiannis & Madiman 2011 · 5.4–5.5](https://arxiv.org/pdf/0912.0581#page=19) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Krasikov 2004 · Thm. 4, (5), (14)](https://arxiv.org/pdf/math/0401299#page=4)

**本项判断**　$\exp(at+t^2)$ 系数及其线性修正的步长三锐界给出两个代数斜率。

**证明范围**　系数不等式、唯一临界下标及单根。有限串另需一致解析论证。 [`HermiteSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteSharp.lean) · [`HermiteThreshold`](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteThreshold.lean)

<a name="tiles"></a>

### 50 · 铺砖不等式与整数证书　`A` `B` `C` `D` `E`

方向 I 无权证明中 $p\ge2$ 时，按铺砖记号 $G_j=H_j+LH_{j-1}$ 在 $j\ge1$ 时系数于 $[2j-1,\infty)$ 对数凹。小列证书覆盖 $1\le k\le10$。 [证明](problems/binary-pattern-log-concavity/two-run/铺砖计数的对数凹性.md) · [2](problems/binary-pattern-log-concavity/two-run/插入一格砖的统一估计.md) · [3](problems/binary-pattern-log-concavity/two-run/局部斜率证书.md) · [4](problems/binary-pattern-log-concavity/two-run/一般模式的矩阵引理.md) · [5](problems/binary-pattern-log-concavity/two-run/四位模式的矩阵引理.md) · [6](problems/binary-pattern-log-concavity/two-run/前十列的整数证书.md)

**文献对照**　同步列在共同卷积与非负求和下的封闭性已有明确证明（A）。矩阵与 Fibonacci 根的论证有先例。 [Gross, Mansour, Tucker & Wang 2014/15 · (2.1), Thms. 2.3–2.4](https://arxiv.org/pdf/1407.6325#page=6) · [(2.4), Thm. 2.8](https://arxiv.org/pdf/1407.6325#page=9) · [Johnson & Goldschmidt 2006 · Thm. 1.4](https://www.numdam.org/item/10.1051/ps%3A2006008.pdf#page=2) · [Dümbgen & Mösching 2023 · Thm. 13](https://arxiv.org/pdf/2209.07868#page=6) · [Wang & He 2004 · §1](https://www.fq.math.ca/Papers1/42-4/quartwang04_2004.pdf#page=1) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**本项判断**　[逐因子比较](problems/binary-pattern-log-concavity/two-run/铺砖计数的对数凹性.md#synchronization)在 $p=2$ 时可直接用定理 2.8（B）。$p\ge3,c>0$ 时，所需行列式等于 $-c\binom p3$。该障碍只排除这条直接路线。矩阵法是已有思路的推广（C）。候选增量限于合并后的三格、四格比较，局部斜率及 $p\ge3,k\ge11,n\ge2k+1$ 时的 $1/3$ 插入界（E）。

**证明范围**　解析推导与整数证书（D）。一般串定理另有 Lean 路线。

<a name="section-rows"></a>

## 固定行的极值

<a name="fib-rows"></a>

### 51 · Fibonacci 行的换列　`D` `E`

对 $10,011$ 或 $10,001$ 的每个非空行尾，奇数 $K$ 取胜。偶数 $K$ 恰换到 $K+1$ 一次，无平局。严格对数凸的换列长度从 $26,77,329,1690,9339$ 开始。 [证明](problems/binary-pattern-log-concavity/two-run/fibonacci-rows.md) · [2](problems/binary-pattern-log-concavity/two-run/fibonacci-integrals.md) · [3](problems/binary-pattern-log-concavity/two-run/fibonacci-error.md) · [4](problems/binary-pattern-log-concavity/two-run/fibonacci-middle.md)

**文献对照**　固定列极限或固定右端距离的峰位均不能定位固定有限行的最小值。 [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**本项判断**　式 (1) 把换列时刻确定到整数。证明同时控制其余列及取整误差。

**证明范围**　$1\le K\le11$ 的全部行及取整准则。一般结果用分析与整数证书。 [`FibTrace`](problems/binary-pattern-log-concavity/Lean/Patterns/FibTrace.lean) · [`FibRound`](problems/binary-pattern-log-concavity/Lean/Patterns/FibRound.lean)

<a name="row-critical"></a>

### 52 · 14 次临界权重　`E`

$p=1$ 且固定 $0<z\le1$ 时，充分大的截断 $K$至多四个候选。14 次阈值 $z_c=0.0087937406\ldots$ 区分有界、平方根和线性跳列区域。 [证明](problems/binary-pattern-log-concavity/two-run/row-profile.md) · [2](problems/binary-pattern-log-concavity/two-run/row-critical.md) · [3](problems/binary-pattern-log-concavity/two-run/row-saddle.md)

**文献对照**　鞍点估计是光滑轮廓的出发点。 [FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**本项判断**　穿过退化点控制整数最小列需要临界展开及平局比较。

**证明范围**　仅 $n=100,K=48,z=1/1000$ 的四个整行。一般证明为解析。 [`TiltJumps`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltJumps.lean)

<a name="length27"></a>

### 53 · 长度 27 与变长模式　`E`

$p\ge2,\ 0\le z\le1$ 且 $K$ 充分大时一致至多三个候选。长度 4–26 只需 $K,K+1$。每个至少 27 的固定长度即使 $z=1$ 也可线性跳列。 [证明](problems/binary-pattern-log-concavity/two-run/length-profile.md) · [2](problems/binary-pattern-log-concavity/two-run/length-growing.md) · [3](problems/binary-pattern-log-concavity/two-run/length-shape.md) · [4](problems/binary-pattern-log-concavity/two-run/length-saddle.md)

**文献对照**　所引一般系数定理没有给出 $p$ 增长时的一致整数选择规则。 [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**本项判断**　$p,n/p$ 同趋无穷时，定理 2 中 $Kp/n$ 的极限分界为 $0.83175<\alpha_0<0.83176$。未给有效的统一截断起点。

**证明范围**　计数与支撑，另有 $n=420$ 的四个长度 87 算例。 [`LongJumps`](problems/binary-pattern-log-concavity/Lean/Patterns/LongJumps.lean) · [`LongLayers`](problems/binary-pattern-log-concavity/Lean/Patterns/LongLayers.lean) · [`LongSupport`](problems/binary-pattern-log-concavity/Lean/Patterns/LongSupport.lean)

<a name="finite-iv"></a>

### 54 · 方向 IV 的五种有限切换　`D` `E`

方向 IV、$0\le z\le1$ 时，$(p,K)=(1,2),(1,4),(1,6),(1,8),(2,2)$ 在单位权重的首次换列依次为 $n=9,18,62,2308,68$。 [证明](problems/binary-pattern-log-concavity/two-run/switches-finite.md) · [2](problems/binary-pattern-log-concavity/two-run/switches.md)

**文献对照**　相关峰位结果使用不同射线及未缩放比值。 [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**本项判断**　从各指定长度起，唯一的有限行平局权重严格递减到极限阈值。

**证明范围**　单位权重的相邻列及 $p=1,\ K\le9$ 的整行。实权重切换另需分析及整数证书。 [`IVWords`](problems/binary-pattern-log-concavity/Lean/Patterns/IVWords.lean) · [`IVGlobal`](problems/binary-pattern-log-concavity/Lean/Patterns/IVGlobal.lean)

<a name="open"></a>

### 55 · 在无上界模式长度中取最优　`E`

方向 IV、偶数 $K$、$p\ge P$、$[l,u]\subseteq[0,9/2]$ 时，有十个归一化平局阈值及十四组可行 $(K,P)$ 平局。偶数列胜出且 $l>0$ 时，$p\sim(2K l^K n)^{1/(2K+1)}$。 [证明](problems/binary-pattern-log-concavity/two-run/open-length.md) · [2](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md)

**文献对照**　固定长度轮廓不优化无上界的模式长度。 [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Prékopa via Saumard & Wellner 2014 · Thm. 3.3](https://arxiv.org/pdf/1404.5886#page=13)

**本项判断**　另作展开控制变长与取整。$l=0$ 时可有趋零的内部权重。

**证明范围**　单位区间规则、限定区域的逃逸及算例。渐近选择为解析证明。 [`OpenThreshold`](problems/binary-pattern-log-concavity/Lean/Patterns/OpenThreshold.lean) · [`StripBox`](problems/binary-pattern-log-concavity/Lean/Patterns/StripBox.lean) · [`OpenEscape`](problems/binary-pattern-log-concavity/Lean/Patterns/OpenEscape.lean) · [`OpenExample`](problems/binary-pattern-log-concavity/Lean/Patterns/OpenExample.lean)

<a name="section-nested"></a>

## 嵌套模式与一般模式集合

<a name="nested"></a>

### 56 · 联合计数与跳级阈值　`C` `D`

嵌套阈值即使跳级，基础计数与额外总计数的联合分布也只依赖方向和长度。至少两个额外模式时正固定列 $\lim G^{(d)}=1$，唯 II 型 $k=1$ 为 $1+1/(p+1)$，$p$ 为首个额外参数。 [证明](problems/binary-pattern-log-concavity/two-run/nested-lean.md) · [2](problems/binary-pattern-log-concavity/two-run/chains.md) · [3](problems/binary-pattern-log-concavity/two-run/pattern-families.md)

**文献对照**　块标记与游程生成函数有现成方法。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [Bassino, Clément & Nicodème 2011 MS · §4.3](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=10)

**本项判断**　嵌套块计数可以相消，第二个额外模式消去首项对权重的依赖。零权重只需禁止首个额外模式。

**证明范围**　联合计数和首项允许固定实权重，另证禁止情形的归约。 [`NestedTransfer`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedTransfer.lean) · [`NestedLimit`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedLimit.lean) · [`ResZero`](problems/binary-pattern-log-concavity/Lean/Patterns/ResZero.lean) · [`ResAvoid`](problems/binary-pattern-log-concavity/Lean/Patterns/ResAvoid.lean)

<a name="triple"></a>

### 57 · 三模式的有限取等　`D` `E`

$q=3,z=1$ 时两种缩放均有有限最小值。I 型 $K=1$ 唯一最小值为 $(29,2)$ 处的 $500025/528529$。最优列为 $\max(2,K)$，但 II 在 5、III 在 4、IV 次数缩放在 4 改取 $K+1$。 [证明](problems/binary-pattern-log-concavity/two-run/triple-sharp.md) · [2](problems/binary-pattern-log-concavity/two-run/triple-cutoffs.md) · [3](problems/binary-pattern-log-concavity/two-run/triple-phase.md)

**文献对照**　游程计数和一般鞍点估计不能定位有限最小点。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　证明对十六种选择排除其他中心，并给出整数串长规则及整行失效分析。

**证明范围**　仅核验四种中心的取值。全局排除及任意截断用解析证明及证书。 [`NestedEval`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedEval.lean)

<a name="chains"></a>

### 58 · 全部单位权重链　`D` `E`

单位权重的 $q$ 模式逐级链，全部有限支撑中心 $G^{(d)}>1$ 当且仅当 $q=1$ 或 $q\ge4$。$q\ge4$ 时 $\inf G^{(d)}=1$ 且 $\inf G=(K+1)/(K+1+d)$。 [证明](problems/binary-pattern-log-concavity/two-run/chains-uniform.md) · [2](problems/binary-pattern-log-concavity/two-run/chains-finite.md) · [3](problems/binary-pattern-log-concavity/two-run/chains-arc.md) · [4](problems/binary-pattern-log-concavity/two-run/chains-bounds.md)

**文献对照**　游程分布及超对数凹判据提供背景，单用这些工具不能分类有重叠的截顶游程。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [Johnson, Kontoyiannis & Madiman 2011 · 5.4–5.5](https://arxiv.org/pdf/0912.0581#page=19)

**本项判断**　有限下界对 $q,n,k$ 一致。短链反例及极限只给出一个方向。

**证明范围**　已证 $q=1$、排除 2 与 3、联合归约、极限及严格界下的最优性。$q\ge4$ 的严格界为解析证明。 [`NestedBase`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedBase.lean) · [`NestedReduction`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedReduction.lean) · [`NestedLimit`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedLimit.lean)

<a name="run-mgf"></a>

### 59 · 集中界推论　`B`

公平抛币 $N$ 次，对零游程求 $X=\sum\min(\ell,q)$。$q=1$ 或 $q\ge4$ 时 $\mathbb E e^{u(X-\mu)}\le\exp(\mu(e^u-1-u))$，$\mu=N/2-(N-q)_+/2^{q+1}$。 [证明](problems/binary-pattern-log-concavity/two-run/chains-uniform.md)

**文献对照**　已有超对数凹分布的集中定理给出此界。 [Aravinda, Marsiglietti & Melbourne 2021 · Thm. 1.1](https://arxiv.org/pdf/2104.05054#page=2) · [Marsiglietti & Melbourne 2026 v4 · Thm. 2.3](https://arxiv.org/pdf/2205.08293#page=5)

**本项判断**　链分类及 $X=N_0-N_{0^{q+1}}$ 后直接代入。没有断言指数界的逆命题。

**证明范围**　解析证明。

<a name="overlap"></a>

### 60 · 非嵌套反例　`C` `D`

单位权重的 $10,001,011$ 首列恰在 $n\ge5$ 时反转普通对数凹，间隙下无界。 [证明](problems/binary-pattern-log-concavity/two-run/pattern-families.md) · [2](problems/binary-pattern-log-concavity/two-run/edge-laws.md)

**文献对照**　联合出现计数是经典方法。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Bassino, Clément & Nicodème 2011 MS · §4.3](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=10)

**本项判断**　小列直接计数得 $n\ge7$ 时 $(b_0,b_1,b_2)=(1,3,3n-4)$。这排除直接推广到任意模式集合。

**证明范围**　所列命题已形式化。 [`Multiple`](problems/binary-pattern-log-concavity/Lean/Patterns/Multiple.lean)

<a name="caps"></a>

### 61 · 大分数与整行的权重范围　`E`

固定 $q\ge3,z>0$ 时，充分大分数上一致 $G^{(d)}>1$ 恰对应 3 个模式时 $z\le(\sqrt7-1)/2$，4 个时 $z<z_4=1.34896834719741984\ldots$，$q\ge5$ 时 $z\le3/2$。 [证明](problems/binary-pattern-log-concavity/two-run/weighted-caps.md) · [2](problems/binary-pattern-log-concavity/two-run/chains-uniform.md)

**文献对照**　游程模型给出支撑及系数提取思路。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　定理 2 另给各方向的整行分界。普通严格性在每个固定正权重下最终都成立。

**证明范围**　解析证明，含系数及区间证书。

<a name="cap-window"></a>

### 62 · 四模式临界窗口　`E`

$q=4,z=z_4$ 时去掉指定低列后，方向 $i$ 的失效数为 $2d_i\sqrt n+O(1)$。$n$ 在前 $X$ 个正整数均匀取值且 $X\to\infty$ 时，中心化计数趋于密度 $(1-\vert x\vert)_+$ 的三角分布。 [证明](problems/binary-pattern-log-concavity/two-run/cap-window.md) · [2](problems/binary-pattern-log-concavity/two-run/weighted-caps.md)

**文献对照**　单用高斯或鞍点近似不能确定相切处的取整波动。 [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603)

**本项判断**　定理 A–C 处理临界窗口、有限行分界及大截断的唯一最坏串长。

**证明范围**　解析、消元、有向取整及精确样本。

<a name="automata"></a>

### 63 · 两个加权自动机的比较　`B`

真前缀状态数为 $d,d'$ 的两套联合计数在所有末位 1 的行上相同，当且仅当前 $d+d'$ 个长度都相同。 [证明](problems/binary-pattern-log-concavity/two-run/equivalence.md)

**文献对照**　加权自动机等价判定和有限多模式联合计数已有先例。 [Kiefer 2020 · Prop. 2.1, Thm. 2.3](https://arxiv.org/pdf/2009.01217#page=4) · [Bassino, Clément & Nicodème 2011 MS · §4.3](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=10)

**本项判断**　直接在有理函数域上对直和用线性表示，终位 1 放入输出向量。

**证明范围**　解析证明。

<a name="replacement"></a>

### 64 · 整组模式替换　`E`

两段目标至多四个候选。固定 $01$ 基础和下降目标，通过结构检验后，$L$ 个混合额外模式只需查基础分 $1,\ldots,L+1$ 即可判定联合等价。 [证明](problems/binary-pattern-log-concavity/two-run/equivalence.md) · [2](problems/binary-pattern-log-concavity/two-run/run-criterion.md)

**文献对照**　自动机界依赖前缀长度。 [Kiefer 2020 · Prop. 2.1, Thm. 2.3](https://arxiv.org/pdf/2009.01217#page=4) · [Bassino, Clément & Nicodème 2011 MS · §4.3](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=10)

**本项判断**　定理 2–4 分类指定子族。混合替换的游程界不依赖目标长度。

**证明范围**　解析证明。

<a name="column-algorithm"></a>

### 65 · 指定列的判定算法　`B` `C`

有理 $z\ge0$ 下，零分图的含圈分量均为简单圈时，固定正列可按同余类判定符号区间、支撑和取等，非空且有下界时下确界为有理数。 [证明](problems/binary-pattern-log-concavity/two-run/fixed-column.md)

**文献对照**　多项式增长自动机和有理生成函数提供最终拟多项式。 [Krieger, Rampersad & Shallit 2007 · Lem. 3, Thm. 5](https://arxiv.org/pdf/0711.4990#page=2) · [Kiefer 2020 · Prop. 2.1, Thm. 2.3](https://arxiv.org/pdf/2009.01217#page=4) · [Basu 2014 · §2.1, Thm. 2.1](https://arxiv.org/pdf/1409.1534#page=5)

**本项判断**　用于分层图后以多项式符号比较相邻三项。任一组含转折模式即满足图条件。

**证明范围**　解析证明。

<a name="edge-laws"></a>

### 66 · 阶乘失效数　`B` `C` `D` `E`

令 $s=k+e$，方向 IV 取 $e=1$，其余取 $e=0$。定理 1 的 $d_r<0$ 时，首个失效长度为 $L_k=\kappa C_r^2/|d_r|+O_{p,z}(k^2)$。单个额外模式在 $0<z\le1$ 时有 $\log n/(2\log R)+O(1)$ 个阶乘失效位置，$R$ 见定理 1。固定 $z\ge0$，至少两个不同同向额外模式且定理 2 的 $d$ 为正时，存在 $\eta>0$ 使 $4\le s\le\eta n$ 上一致 $G^{(e)}=1+\kappa s/n+O(s(s+1)/n^2)$。 [证明](problems/binary-pattern-log-concavity/two-run/edge-laws.md) · [2](problems/binary-pattern-log-concavity/two-run/edge-expansion.md) · [3](problems/binary-pattern-log-concavity/two-run/triple-phase.md)

**文献对照**　已有大幂估计允许固定偏移和趋零的鞍点。原二进制行的式 (9) 在 $k$ 为对数量级时给出的对数曲率估计有 $O(k^{-2})$ 的余项界，尚不足以判断阶乘加权后的符号。 [De Angelis 2003 · Prop. 1](https://vdeangel.xula.edu/Publications/asy.pdf#page=6) · [Thms. 2–3](https://vdeangel.xula.edu/Publications/asy.pdf#page=12) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) ·[FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603)

**本项判断**　[从命题 1 换元](problems/binary-pattern-log-concavity/two-run/edge-expansion.md#saddle-comparison)并保留第二项可另得一致展开（C）。相邻比值递推是另一证明（D）。候选增量是四方向的加权临界长度渐近式与多模式的显式 $\kappa$ 判据（E）。单次变号和几何增长推出对数计数，$\kappa<0$ 推出线性数量（B）。

**证明范围**　解析证明与有理数核对。有限检验不证明一致性。

<a name="periodicity"></a>

### 67 · 符号周期与余数类　`A` `C`

非退化密度内部，本原计数矩阵有有限个主相位，按符号周期的分数余数得到各类振幅。 [证明](problems/binary-pattern-log-concavity/two-run/bulk-laws.md)

**文献对照**　Bertoni 等已有谱周期判据及局部极限的余数因子。Goldwurm–Vignati 分析倾斜后的本原模型。 [Bertoni, Choffrut, Goldwurm & Lonati 2006 · Thms. 10, 15 (19)](https://lonati.di.unimi.it/lavori/tocs05.pdf#page=19) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　谱判据可用于倾斜后的矩阵。主振幅相同时还需高阶比较。

**证明范围**　解析证明。

<a name="bulk"></a>

### 68 · 内部密度与整除检验　`E`

每个紧内部密度区间上最终无空列且严格对数凹，等价于所有 $t>0$ 的振幅相等。此时该区间 $G^{(e)}=\alpha/V(\alpha)+O(1/n)$。单位权重、周期 $d>1$ 时只需按定理 2 的 $D,n_*$ 检验 $(1+\cdots+t^{d-1})^{D+1}\mid B_{n_*}(t)$。 [证明](problems/binary-pattern-log-concavity/two-run/bulk-laws.md)

**文献对照**　高斯主项无法分辨相对 $1/n$ 阶的差。 [Bertoni, Choffrut, Goldwurm & Lonati 2006 · Thms. 10, 15 (19)](https://lonati.di.unimi.it/lavori/tocs05.pdf#page=19) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　相邻比判据及有限整除判据只处理内部。失衡时有缺失余数类或有某余数类的间隙线性趋于负无穷。

**证明范围**　解析证明。

<a name="section-sums"></a>

## 独立计分与总分截断

<a name="trim"></a>

### 69 · 逐串截断　`B` `D`

$m$ 个 Fibonacci 分量各自计分且各至少 $d$，对可变 $m$ 和总分大于 $md$ 的锐常数是 $1-j/F_{j+3}^2$，$j$ 为大于 $d$ 的最小奇数。$d=0$ 时每个固定 $m\ge1$ 都给 $8/9$。 [证明](problems/binary-pattern-log-concavity/two-run/convolution-lean.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution.md)

**文献对照**　经典卷积保持性是背景。这里直接使用项目的锐界与偏移定理。 [Wang & Yeh 2007 · 2.4(iii), 2.5, 3.4, 3.6](https://arxiv.org/pdf/math/0504164v7#page=6) · [Liggett via Gurvits 2008 · Thm. 1.1](https://arxiv.org/pdf/0804.1181#page=1)

**本项判断**　长度三的混合类型保留共同可用的 $c\in[0,1]$ 并相加偏移。只截总分则不同。三条长度 400 的串在第 4 列给 $G<436/441$。

**证明范围**　所列命题已形式化。 [`ConvFibonacci`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvFibonacci.lean) · [`WeightedMixtures`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedMixtures.lean) · [`ConvWitness`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvWitness.lean)

<a name="sums"></a>

### 70 · Fibonacci 总分截断　`E`

Fibonacci 独立计分、正条数和串长不限时，总分截断 $K$ 给 $C_K^\Sigma=\gamma_*+b_*/K+O(K^{-2})$，$\gamma_*=0.97277777728\ldots,\ b_*=-0.01340374631\ldots$。 [证明](problems/binary-pattern-log-concavity/two-run/sums.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-analytic.md) · [3](problems/binary-pattern-log-concavity/two-run/sums-rounding.md) · [4](problems/binary-pattern-log-concavity/two-run/sums-variance.md)

**文献对照**　二项和可计算系数，鞍点近似可处理指定乘积。 [Adegoke 2025 · §2, Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**本项判断**　截断 $K$ 充分大时的精确下确界用总分 $K$ 和式 (2) 中 $K/\mu_*+\eta$ 周围两个舍入条数，以等长串趋于无穷逼近。无有效起点。

**证明范围**　仅上列有限反例。渐近优化为解析证明。 [`ConvWitness`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvWitness.lean)

<a name="mixed-sums"></a>

### 71 · 有限类型集　`E`

固定有限类型集、$0<z\le1$ 且不逐串倾斜时，$\lim C_K^\Sigma=1/\max_i\sup_{y>0}h_i(y)$，其中 $h_i$ 是第 2 节 $W_i$ 的方差均值比。 [证明](problems/binary-pattern-log-concavity/two-run/sums.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-variance.md) · [3](problems/binary-pattern-log-concavity/two-run/sums-ties.md) · [4](problems/binary-pattern-log-concavity/two-run/sums-four.md)

**文献对照**　鞍点计算把固定幂和方差联系起来。 [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　大于 1 的并列需有限混合比较。逐串倾斜时同一极限要求各自下确界为正。最小者为零则各截断值为零，负则均为 $-\infty$。

**证明范围**　解析证明。

<a name="even-sums"></a>

### 72 · 第二方向与奇偶分界　`E`

仅 II 型且固定有限类型集时，每个大总分截断由单分量首个保留偶数列决定。大奇数列的下确界为 1，除非有 $p=1,z>3/4$ 的类型，此时取式 (30) 的双等长分量值。 [证明](problems/binary-pattern-log-concavity/two-run/sums-even.md) · [2](problems/binary-pattern-log-concavity/two-run/sums.md)

**文献对照**　双因子恒等式本身不优化条数。 [Adegoke 2025 · §2, Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603)

**本项判断**　比较容许任意正倾斜、串长与重复使用。

**证明范围**　解析证明。

<a name="two-ii"></a>

### 73 · 方向 II 的两条等长串　`D` `E`

两条等长 II 型串共用 $p,z$，充分大奇数列各自的固定列极限低于 1 当且仅当 $4z>3p^2$。$p=z=1$ 时第 7、9 列首次反转长度为 246127、178726。 [证明](problems/binary-pattern-log-concavity/two-run/sums-critical.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-even.md)

**文献对照**　经典二项卷积和固定列极限给出指数和。 [Adegoke 2025 · §2, Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**本项判断**　符号阈值、后续保持及有限转折顺序需要另作估计。

**证明范围**　所列命题已形式化。 [`ConvDownLimit`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvDownLimit.lean) · [`ConvDownUnit`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvDownUnit.lean) · [`ConvDownWords`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvDownWords.lean)

<a name="budget"></a>

### 74 · 独立分量的条数上限　`E`

固定有限类型集、至多 $M$ 条时，关于 $M$ 一致的首项为 $[1+(M/K)F(K/M)]^{-1}+O(K^{-1})$，用式 (25) 的凹包络。单一 I 或 III 型在大 $K$ 时只需等长或一条较长。 [证明](problems/binary-pattern-log-concavity/two-run/sums-budget.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-budget-proof.md) · [3](problems/binary-pattern-log-concavity/two-run/sums-budget-series.md)

**文献对照**　所引系数估计尚需另作条数优化。 [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　定理 A–D 处理切换，含 $\sqrt M$ 量级修正及固定条数项。

**证明范围**　解析估计、有理区间及符号展开。

<a name="iv-budget"></a>

### 75 · 有第四方向时的条数上限　`E`

固定含 IV 的有限类型集且 $K$ 充分大时，$M\ge3$ 只需式 (37) 的极大 IV 类型的等长极限。两条时可能必须混用不同类型。 [证明](problems/binary-pattern-log-concavity/two-run/sums-budget-iv.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-budget-pair.md)

**文献对照**　单个级数的幂本身不含不同因子。 [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**本项判断**　$p=1$ 且权重为 $44/49,161/256$ 时，混合对在充分大偶数列取胜，长度比趋于 $7/8$。

**证明范围**　解析证明及长度比的有理核验。

<a name="fixed-sums"></a>

### 76 · 固定长度比例　`E`

固定各分量类型、串长 $s_i n$ 的正整数比例 $s_i\in\mathbb N_{>0}$ 和正倾斜。令 $b$ 为 IV 型条数，$g_k$ 为移位间隙极限。对一切充分大的 $K$ 有 $\inf_{n\ge1,k\ge K}G^{(b)}=\min(1,g_K,g_{K+1})$。 [证明](problems/binary-pattern-log-concavity/two-run/sums-fixed.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-variance.md)

**文献对照**　指数和描述奇偶效应，本身不能比较全部有限中心。 [Adegoke 2025 · §2, Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**本项判断**　式 (22)–(27) 给出严格有限控制、各不利大列的唯一转折及含显式系数的对数计数。

**证明范围**　解析证明。

<a name="parity"></a>

### 77 · 两条串各计一个转折　`D` `E`

两条串分别计 $01$ 或 $10$ 时，式 (1)–(2) 的锐常数由第 $K$ 列给出，严格增至 2。$K=1$ 时计 $10$ 的分量有零、一、两个，依次为 $4/3,5/4,6/5$。 [证明](problems/binary-pattern-log-concavity/two-run/parity.md)

**文献对照**　游程计数、实根子列及标量双曲方程各有先例。 [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Brändén 2014 · §1, after Thm. 1.3](https://arxiv.org/pdf/1410.6601#page=4) · [Reeb & Wolf 2015 · Rem. 9](https://arxiv.org/pdf/1304.0036#page=8)

**本项判断**　定理 2–3 确定全部极限长度比及速度。两种计分各一条且首个截断时，$01$ 与 $10$ 的长度比趋于 $1/\sqrt5$。

**证明范围**　所列命题已形式化。 [`ParityWords`](problems/binary-pattern-log-concavity/Lean/Patterns/ParityWords.lean) · [`ParityCutoff`](problems/binary-pattern-log-concavity/Lean/Patterns/ParityCutoff.lean) · [`ParityRigidity`](problems/binary-pattern-log-concavity/Lean/Patterns/ParityRigidity.lean) · [`ParityRate`](problems/binary-pattern-log-concavity/Lean/Patterns/ParityRate.lean)
