# 所有长期失效的固定中心

[English](Permanent.md) · [恢复判据](Recovery.zh-CN.md) · [六组交点](Slope.zh-CN.md#six) · [Lean 示例](PermanentTest.lean)

<a name="list"></a>
## 1　完整名单

取 $P,K\ge1$，以 $j$ 表示不小于 $K$ 的首个奇数，假设 **$j\le P$**。先固定两种模式、方向、串长和得分。失效要求中项计数为正。下列三个条件等价。

1. 在任意大的权重处都能看到这个中心失效，即 $G<D$。
2. 这个中心在所有充分大的权重处都失效。
3. 它出现在下表中，同时满足 **$p=P$**、$k\ge K$ 和 **$n=T+P-3$**。允许全部拆分。方向 I 和 IV 取 $T=2k+1$，方向 II 和 III 取 $T=2k$。

| $(P,K)$ | I | II | III | IV | 中心数 |
|---|---|---|---|---|---:|
| $(5,4)$ | $5\le k\le12$ | $6\le k\le12$ | $4\le k\le14$ | $5\le k\le12$ | $204$ |
| $(5,5)$ | $5\le k\le12$ | $6\le k\le12$ | $5\le k\le14$ | $5\le k\le12$ | $198$ |
| $(6,4)$ | $4$ | — | $4\le k\le7$ | — | $35$ |
| $(6,5)$ | — | — | $5\le k\le7$ | — | $21$ |
| $(7,4)$ | — | — | $4$ | — | $8$ |
| $(7,6)$ | — | — | $6$ | — | $8$ |

末列计入全部拆分。[独立核验](../two-run/check_index.py)按后缀匹配直接统计原始二进制串，对 $p=P$ 和上述串长逐一核对从 $k=K$ 到 $15$ 的所有拆分，含表中上界之后的第一个得分。排除更高得分的证明见[第 2 节](#proof)。

[定义](Patterns/PermanentData.lean)里的方向位 `(base,start)` 按顺序为 `(true,false)`、`(false,true)`、`(false,false)`、`(true,true)`。例如 $(P,K)=(5,4)$ 时，取 $k=14$ 就只剩方向 III，对应串长为 $30$。这两个上界同时达到。

| Lean 证明了什么？ | 声明 |
|---|---|
| 单个固定中心的充要条件 | [`Patterns.Weighted.Permanent.frequent_iff`](Patterns/PermanentClassification.lean) · [`Patterns.Weighted.Permanent.permanent_iff`](Patterns/PermanentClassification.lean) |
| 得分与串长的最优上界 | [`Patterns.Weighted.Permanent.Listed.scores`](Patterns/PermanentList.lean) · [`Patterns.Weighted.Permanent.Listed.short`](Patterns/PermanentSharp.lean) · [`Patterns.Weighted.Permanent.sharp`](Patterns/PermanentSharp.lean) |
| 非负权重全轴上只有一个代数交点 | [`Patterns.Weighted.Permanent.Listed.line`](Patterns/PermanentLine.lean) · [`Patterns.Weighted.Permanent.crossing_iff`](Patterns/PermanentClassification.lean) |

每个入选中心都对应唯一的代数数 $t>1$。非负权重小于 $t$ 时它严格高于参照，在 $t$ 取等，超过 $t$ 时严格失效。这个交点只描述该中心。别的中心可能更早失效。另见[名单中最早的交点](Champion.zh-CN.md#first)和[最终最小值](Champion.zh-CN.md#last)。

<a name="proof"></a>
## 2　为什么只需查到十四分

[次数论证](Recovery.zh-CN.md#positive)只留下常数中项和两个可能的串长。[较短的一个可排除](Patterns/PermanentReduce.lean)。在较长的串长处，写 $b=p-3$，用 $L$ 表示左邻计数中 $z$ 的系数。右邻计数为常数。取上文的 $T$，间隙是 $z$ 的仿射函数，下降速率为

$$
 \frac{(k+1)L\,b(b-1)}{(T+1)(T+2)\binom{T+b}{T}}.
$$

按上述顺序，$L$ 依次为 $(k-2)(2k-3)+k-1$、$(k-2)(2k-5)$、$(k-2)(2k-3)$、$(k-2)(2k-2)$。方向 I 和 II 都要保留[边界贡献](Patterns/PermanentCounts.lean)。要达到或超过 $4/((j+2)P^2)$，由[较长模式的比较](Patterns/PermanentCut.lean)可知必须有 $p=P$。

当 $P=5,6,7$ 时，$(j+2)P^2$ 分别不超过 $175,252,441$。先[归约到偶数行号之和](Patterns/PermanentCut.lean)，再乘 $b!$ 清分母。分别从 $k=15,8,7$ 起，按超出起点的分数展开，[三个多项式恒等式](Patterns/PermanentHigh.lean)的全部系数为正，常数项依次为 $5056,747792,14618880$。剩余的[整数检验](Patterns/PermanentSigns.lean)在入选和落选两边都给出严格不等式，斜率没有平手。

<a name="tail"></a>
## 3　怎样交换量词

每个固定的 $J\ge14$ 都由 [`Patterns.Weighted.Permanent.stable`](Patterns/PermanentClassification.lean) 得到**全部**失效中心最终恰为上表。较小的得分上界只需保留 $k\le J$ 的部分。起效权重可以依赖 $J$。

`High P K J` 指超过某个统一权重后，全部得分 $k>J$ 的正支撑中心都严格通过。由 [`Patterns.Weighted.Permanent.fourteen`](Patterns/PermanentTransfer.lean)，只要存在这样的 $J$，就能取 $14$。[`Patterns.Weighted.Permanent.thirteen`](Patterns/PermanentSharp.lean) 说明不能统一换成 $13$。

[`Patterns.Weighted.Permanent.all_of_estimate`](Patterns/PermanentTransfer.lean) 在 `Recovery.Estimate` 假设下把整张表推广到**不限得分**的情形。[高分估计](../two-run/global-tail.md)仍由单独的数学论证给出。固定中心的分类和上述两个最优上界都不依赖该输入。
