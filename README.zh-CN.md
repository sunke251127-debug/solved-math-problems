<a name="数学问题与证明"></a>

# 二进制串模式计数在任意截断下的最优常数（Ronova 定理）

[English](README.md) · **简体中文** · [研究结果与 Lean 证明索引](problems/binary-pattern-log-concavity/RESULTS.md)

记 $b_{n,k}$ 为长度 $n$、以 $1$ 结尾，且连续模式 $10$ 和 $011$ 合计出现 $k$ 次的二进制串数，出现位置允许重叠。支撑的右端点为 $d_n=\lfloor(2n-2)/3\rfloor$。给定正整数 $r$，只保留 $k\ge r$ 的下标，Ronova 定理给出归一化对数凹差的最佳统一下界。

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)>C_r,\qquad C_r=1-\frac{j}{F_{j+3}^2}.
$$

其中 $j$ 是不小于 $r$ 的最小奇数，$F_m$ 是斐波那契数，$F_0=0$、$F_1=1$。每个有限长度 $n\ge1$ 和合法下标 $r\le k\le d_n$ 都满足严格不等式。固定 $k=j$、令 $n\to\infty$，归一化差趋于 $C_r$，且只有这一列能逼近它。每个正偶数下标都满足 $G_{n,k}>1$。

| 截断起点 $r$ | 最佳常数 $C_r$ | 逼近下确界的列 |
| --- | --- | --- |
| $1$ | $8/9$ | $k=1$ |
| $2$ 或 $3$ | $61/64$ | $k=3$ |
| $4$ 或 $5$ | $436/441$ | $k=5$ |

先行稿的固定列渐近式给出了每个截断的常数上限。v0.3.4 证明了反方向的不等式，对每个有限长度和每个保留的下标都得到与上限匹配的严格下界。[任意截断的证明](problems/binary-pattern-log-concavity/main-theorem.md#all-cutoffs) · [先行固定列公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

## 证明与形式化

证明把计数写成一个二项系数数组的对角线。牛顿不等式估计同一行上相邻系数的变化。带权 Cassini 不等式控制另一方向，并解释偶数下标为什么能得到更强的界。Lean 从逐位计数的定义证明了任意正整数截断的严格下界、首个保留奇数列的极限及所有合法参数上的下确界。配套程序以精确整数逐点核对了 $n\le200$ 的 13,200 个正支撑下标及 $n\le1000$ 的 332,667 个正支撑下标。铺砖附证从先行递推给出此前两个锐界的另一证明。[中文证明](problems/binary-pattern-log-concavity/main-theorem.md) · [铺砖附证](problems/binary-pattern-log-concavity/tiling-proof.md) · [Lean 截断定理](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [论文 PDF](https://github.com/sunke251127-debug/solved-math-problems/releases/download/v0.3.4/binary-pattern-log-concavity.pdf)

带权 Cassini 引理可由 Johnson、Kontoyiannis、Madiman 于 2008 年证明的系数变号性质与经典 Cassini 恒等式推出。本文用它控制奇数下标处的对数凹差。 [2008 年原文，式 (32) 与引理 4.3](https://arxiv.org/pdf/0805.4112v1#page=19)

## 推广到任意长度的两段模式

将 $011$ 换成任意 $0^a1^b$，其中 $a,b\ge1$。[逐列锐界与截断公式](problems/binary-pattern-log-concavity/two-run/任意长度的最优常数.md)只依赖 $a+b$。从字面串计数到每个有限位置的严格不等式和任意截断的下确界，都有 [Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/StripOriginal.lean)。额外长度为 5 时，前两个不同的常数为 $166/169$ 和 $20155/20164$。[文献核对](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md)

## 多模式与带权计数

[多模式研究总览](problems/binary-pattern-log-concavity/two-run/overview.zh-CN.md)给出四个方向、连续权重和任意截断的[统一定理](problems/binary-pattern-log-concavity/two-run/uniform.md)。基础模式取 $10$ 或 $01$，额外模式取长度至少 3 的上升或下降两段模式，每次额外命中乘 $0\le z\le1$。对每个截断 $K$，最佳常数是第 $K,K+1$ 列极限的较小者，已有[完整 Lean 证明](problems/binary-pattern-log-concavity/Lean/Patterns/StripFamily.lean)。长度至少 4 的额外模式共享锐界 $G>1/3$。[反转分类](problems/binary-pattern-log-concavity/Lean/Patterns/StripRows.lean)表明只有 $10$ 配 $100$ 或 $110$ 且 $z>1/2$ 时，第一列会违反普通对数凹性。单位权重时恰从串长 9 起失效。

[最优常数何时由有限串决定](problems/binary-pattern-log-concavity/two-run/density.md)？对固定正权重和充分大截断，额外长度 3 至 15 始终由两列极限决定。从长度 16 起，超过临界权重后最差位置变成第一列的有限串长。所有长度中，长度 57 的临界权重最小。Lean 已证明密度函数的长度分界，有限位置的判定用解析证明和整数证书。

[权重超过 1](problems/binary-pattern-log-concavity/two-run/positive-pairs.md) 后，最小的固定列极限可能要查到第 4 个保留列。例如 $10,011$ 每次命中 $011$ 乘 20，第 4 列极限比前三列都小。若权重恰取 2，任意正截断的下确界都是 1，所有有限正支撑位置都严格大于 1。

增加第三个模式后，$10,011,0111$ 的[最小值](problems/binary-pattern-log-concavity/two-run/triple-sharp.md)为 $500025/528529$，仅在 $n=29,k=2$ 取到。$10,001,011$ 的第一列则[下无界](problems/binary-pattern-log-concavity/Lean/Patterns/Multiple.lean)。[任意模式集合判据](problems/binary-pattern-log-concavity/two-run/bulk-laws.md)处理远离两端的列。[Lean 已核验三模式最小位置的取值](problems/binary-pattern-log-concavity/Lean/Patterns/NestedEval.lean)，全局下界和一般判据采用解析论证与精确核验。

单位权重下继续增加模式，$10,011,0111,01111,\ldots,01^q$ 在 $q\ge4$ 时每个有限串长的正支撑位置都满足 $G>1$，且每个正截断的下确界都为 1。[完整分类](problems/binary-pattern-log-concavity/two-run/chains-uniform.md)覆盖四个方向和任意长的逐级嵌套阈值。[Lean 已证明](problems/binary-pattern-log-concavity/two-run/nested-lean.md)联合计数、支撑、固定列极限和对更大常数的排除。全长严格不等式由解析证明、整数差分和区间证书给出。

[任意正权重的嵌套链](problems/binary-pattern-log-concavity/two-run/weighted-caps.md)中，四模式的[临界权重](problems/binary-pattern-log-concavity/two-run/cap-window.md)约为 1.3489683472。权重取临界值时，阶乘加权后有一段宽度为 $\Theta(\sqrt n)$ 的连续区间失效，失效列数减去主项后的极限服从三角分布。此处使用解析证明与精确证书。

若多条串独立计分再相加，[卷积定理](problems/binary-pattern-log-concavity/two-run/convolution.md)可保留 $[0,1]$ 内的共同下界。[Lean 已证明](problems/binary-pattern-log-concavity/two-run/convolution-lean.md)余量卷积下界及其对字面计数的应用。任意指定条数的 Fibonacci 串相加，允许各串任取长度，未截断的最佳常数仍是 $8/9$。只在总分上做截断时，Fibonacci 模型有另一条[最优常数公式](problems/binary-pattern-log-concavity/two-run/sums.md)。当条数不限、截断 $K$ 趋于无穷，最优常数趋于 $0.97277777728\ldots$。所有充分大的 $K$ 只需比较两个有理数，尚无显式起点。

对 $01$ 配 $100$ 或 $110$，单串在所有正奇数列都有 $G>1$。两条等长串相加后，单位权重下第 7、9 列第一次低于 1 的长度分别为 246127、178726。[Lean 证明](problems/binary-pattern-log-concavity/two-run/sums-critical.md)还给出奇数列的临界权重 $3/4$。[固定组合](problems/binary-pattern-log-concavity/two-run/sums-fixed.md)与[此类模式条数不限](problems/binary-pattern-log-concavity/two-run/sums-even.md)分别有大截断公式。

[局部卷积不等式](problems/binary-pattern-log-concavity/two-run/local-convolution.md)还适用于任意具有区间支撑的非负序列。将容量为 $M$ 的行除以 $\binom Mi^\alpha$ 后，所得对数凹性对所有输入都能在卷积下保留，当且仅当 $0\le\alpha\le1$。见[双端定理](problems/binary-pattern-log-concavity/two-run/power-convolution.md)和 [Lean 充要条件](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerRange.lean)。

## 与已有结果的关系

Elizalde、Rivera Jr. 和 Zhuang 在 2024 年给出的生成函数已能推出 $k=1$ 的极限，从而排除 $r=1$ 时一切大于 $8/9$ 的常数。他们的双射还把本文的定量下界转移到同时避免 $123$ 和 $132$ 的排列的大下降数分布。2026 年 9 月，Xiaojian Zeng 对同一组事件研究了固定其余位置的条件计数，在两个自由位置的情形得到了锐因子 $2$。[原论文定理 3.5 与引理 3.6](https://arxiv.org/html/2408.15111v1#S3.SS3) · [Zeng 的手稿](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex)

2026 年 12 月 1 日，FlareZ123/sniper 已给出正支撑、二项求和公式和支撑内部的严格对数凹性。由该项目的端点公式与一致渐近估计，还可推出所有充分大长度的 $8/9$ 界。对 $k\ge2$，结合第三列展开确定逼近方向，同样可推出充分大长度的 $61/64$ 界。本文证明这一锐界对每个长度都成立，排除了全部可能的有限例外。附证具体给出了从已有铺砖递推到全范围锐界所需的加强估计。[严格对数凹证明与铺砖递推](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [端点公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md) · [一致渐近估计式 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

截至 2026 年 12 月 7 日，在已查阅的公开材料中，尚未找到早于本项目 v0.2.0、对每个长度和正支撑下标给出 $8/9$ 锐界的证明。[首次发布锐界的项目版本](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.2.0)

[复算说明](problems/binary-pattern-log-concavity/README.md) · [引用信息](CITATION.cff)

随便让AI做的，AI说 $8/9$ 和 $61/64$ 的证明通过Lean验证后就交了，如果有错误还请多多指正，定理的命名纯粹瞎命名的，不要骂我ヽ(*≧ω≦)ﾉ。
