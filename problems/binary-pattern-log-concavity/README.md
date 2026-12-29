# 二进制串中 10 与 011 总出现次数的对数凹差

设 $b_{n,k}$ 是长度为 $n$、以 1 结尾、恰有 $k$ 次模式 `10` 或 `011` 的二进制串数。按起始位置计数，允许重叠。例如，`1011` 的前两位和末三位各贡献一次。

[中文首页](../../README.zh-CN.md) · [English](../../README.md) · [研究结果与 Lean 证明索引](RESULTS.md) · [多模式导读](two-run/overview.zh-CN.md) · [逐项贡献分类](../../CONTRIBUTIONS.zh-CN.md#fibonacci) · [修订稿 PDF](paper/ronova.zh-CN.pdf) · [English PDF](paper/ronova.pdf)

[路径匹配与子集的编码示例](matchings.zh-CN.md) · [English walkthrough](matchings.md) · [验证编码与还原](verify_matchings.py)

**贡献边界。** [先行工作](two-run/PRIOR_ART.md#binary)给出普通严格性、固定列首项和候选上限。本轮沿用前向差分方法，另对[锐界多项式](two-run/review.zh-CN.md#r9)核过前 75 个正奇数列的全部串长。[统一奇列证明](../../CONTRIBUTIONS.zh-CN.md#fibonacci)同时覆盖所有正奇数列。由它和偶数列估计推出[截断最优性与全部逼近序列](../../CONTRIBUTIONS.zh-CN.md#cutoff)。

**[跨模式长度的统一定理](two-run/envelope.md)** 同时比较四个方向、所有允许的额外长度、串长和保留分数。额外模式每出现一次，串的权重就乘以 $z\ge0$。下面按权重和截断范围列出结论。

| 范围 | 结论与复核 |
|---|---|
| 任意正截断，$0\le z\le\zeta$ | [两项公式](two-run/envelope-exact.md)同时适用于所有最短模式长度，最大端点为 $\zeta=4.413436023838113\ldots$。[含端点的证明](two-run/envelope-endpoint.md)用解析估计与整数证书。[有限串的 Lean 证明](Lean/Patterns/EnvelopeUnit.lean)覆盖 $0\le z\le1$ |
| 任意正截断，$0\le z\le9/2$ | [最优值和全部取等位置](two-run/envelope-endpoint.md)给出任意非负目标的严格界判据。普通严格对数凹性只需检验首个保留奇数列。[早期小目标证明](two-run/envelope-low.md)覆盖 $0\le\eta\le1/8$ |
| 任意正截断，所有 $z\ge0$ | [有限归约](two-run/envelope-effective.md)包括负最优值。[全权重定理](two-run/global-activity.md)给出共用的有限模式长度和分数表。最短额外长度为 3、截断为 2 或 3 时，最优串长会[无穷次切换](two-run/envelope-steps.md) |
| 固定正权重，充分大截断 | [最坏模式与临界权重](two-run/envelope-phases.md)用解析证明和有理区间证书 |
| 固定截断和权重，充分大串长 | [逐行判据](two-run/envelope-eventual.md)用一个正根决定普通严格对数凹性。[任意实目标](two-run/eventual-targets.md)另有完整判据 |

## Ronova 定理 · 最优统一常数

令 $d_n=\lfloor(2n-2)/3\rfloor$。对每个 $n\ge1$，计数的正支撑恰为 $0\le k\le d_n$。取任意正整数 $r$，令 $j$ 为不小于 $r$ 的最小奇数，$F_m$ 为从 $F_0=0,F_1=1$ 开始的斐波那契数。对所有 $r\le k\le d_n$，归一化对数凹差满足

$$
G_{n,k}=(k+1)\frac{b_{n,k}^2-b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}>C_r=1-\frac{j}{F_{j+3}^2}.
$$

每个有限长度都满足严格不等式。固定 $k=j$、让 $n$ 趋于无穷，$G_{n,j}$ 趋于 $C_r$，其他列与 $C_r$ 之间有统一的正间距。因此 $G_{n,k}>C$ 对所有上述 $n,k$ 成立，当且仅当 $C\le C_r$。当 $k=d_n\ge1$ 时，右邻计数为零，$G_{n,k}=k+1$，$k>d_n$ 时普通对数凹差为零。[任意截断的证明](main-theorem.md#all-cutoffs)

例如，取 $r=1$ 时得到 $8/9$，取 $r=2,3$ 时得到 $61/64$，取 $r=4,5$ 时得到 $1-5/F_8^2=436/441$。三组截断的极值列分别为 $k=1,3,5$。

**证明的贡献。** 先行稿的固定列公式给出各截断的常数上限。本版解析证明给出所有有限长度的严格下界。对奇数 $k$，牛顿不等式与带权 Cassini 估计把问题归结为一个铺砖加权和的下界。结合正偶数下标的 $G_{n,k}>1$ 和奇数列下界的严格递增性，即得通式。Lean 从原始串计数证明了全部正整数截断的严格下界和最优性。[解析证明](main-theorem.md#all-cutoffs) · [先行固定列公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Lean 截断定理](Lean/Patterns/CutoffOptimal.lean)

$8/9$ 的常数上限可由 Elizalde、Rivera Jr. 与 Zhuang 在 2024 年的生成函数推出。Zeng 在 2026 年 9 月给出按事件位置条件化的不等式。[xzwwwwww/math 的定理 1.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)、FlareZ123/sniper 及 [Schubr 的定理 1.1](https://research.luminaryoddities.org/big-descent-log-concavity-pattern-avoiding-permutations/v/1) 已给出普通严格对数凹性。Ronova 是项目自定名称。主定理页逐项对照了这些结论和本文的定量加强。[原生成函数](https://arxiv.org/html/2408.15111v1#S3.SS3) · [Zeng 的条件不等式](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex) · [先行严格对数凹证明](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

## 推论 · 排列大下降数的定量下界

由 Elizalde、Rivera Jr. 与 Zhuang 的引理 3.6，上述下界同样适用于同时避免 123 和 132 的排列按大下降数的计数。由此得到其猜想 4.6 对这一等价类要求的普通对数凹性。排列与二进制串之间的双射引用原论文，Lean 证明从二进制串逐位计数的定义出发。[期刊论文](https://doi.org/10.1007/s00026-026-00805-1) · [开放预印本](https://arxiv.org/abs/2408.15111)

## 证明与复核材料

| 材料 | 内容 |
| --- | --- |
| [中文主定理](main-theorem.md#all-cutoffs) · [English proof](proof.en.md#all-cutoffs) · [求解记录](求解记录.md) | 任意截断的最佳常数与唯一极值列，以及游程计数、二阶子式和带权 Cassini 估计 |
| [计数定义](Lean/Patterns/WordModel.lean) · [下界](Lean/Patterns/OptimalBound.lean) · [最优性上界](Lean/Patterns/SharpWitness.lean) · [第三列与 $61/64$ 的最优性](Lean/Patterns/ThirdColumn.lean) · [统一常数的 Lean 证明](Lean/Patterns/Optimal.lean) | 从逐位计数证明 $8/9$ 与 $61/64$ 的下界，并刻画两个范围内所有可行的实常数 |
| [任意截断](Lean/Patterns/CutoffOptimal.lean) · [固定列极限](Lean/Patterns/CutoffLimit.lean) | 有限长度严格界、奇数列极限及实数下确界 |
| [分布的其他性质](Lean/Patterns.lean) · [公理审计](Lean/Audit.lean) | 正支撑、严格与取等的完整范围，以及原有定理和新增截断定理的逐项公理依赖 |
| [整数验证程序](verify.py) | 用字符串枚举、显式公式和递推交叉复核，并逐点检查斐波那契通式 |

## 任意长度的两段模式

[统一定理及证明](two-run/任意长度的最优常数.md)研究 $10$ 和 $0^a1^b$，其中 $a,b\ge1$。例如 $0001,0011,0111$ 的最优统一常数都是 $47/49$。原整数形式的[全部有限下界与截断下确界](Lean/Patterns/StripOriginal.lean)以及[四方向的加权推广](Lean/Patterns/StripFamily.lean)均已形式化。[证明路线](two-run/uniform.md) · [文献与贡献边界](two-run/PRIOR_ART.md)

## 多模式的定量理论

[中文总览](two-run/overview.zh-CN.md) · [英文导读](two-run/README.md) · [按问题查找全部定理](RESULTS.md) · [形式化入口与测试](Lean/README.md)

| 方向 | 结论与证明 |
| --- | --- |
| 归一化与卷积 | [局部不等式](two-run/local-convolution.md)给出[双端幂次的充要条件](two-run/power-convolution.md)。卷积对所有容量均保留二项式幂归一化后的对数凹性，当且仅当幂次属于 $[0,1]$。[Lean 证明](Lean/Patterns/ConvPowerRange.lean) |
| 双模式，$0\le z\le1$ | [四方向统一界](two-run/uniform.md)覆盖所有额外长度至少为三的模式。[长度三的八组模式](Lean/Patterns/WeightedThreeAll.lean)还有[首个反例的取整公式](two-run/weighted-three.md) |
| 双模式，$z>0$ | [固定列极限的四列规则和特殊权重](two-run/positive-pairs.md)。在固定正权重和充分大截断下，[有限最小点的分界](two-run/density.md)在额外长度 16，临界权重最低的是长度 57 |
| 给定间隙求权重 | 对每个固定目标 $0\le\eta<1$ 和充分大的截断，[可行正权重构成开区间](two-run/activity.md)。[三位模式](two-run/hermite.md)的两个临界余量为 7 和 20 |
| 多个模式 | [三模式的全部截断](two-run/triple-cutoffs.md)、[第一列下无界的反例](Lean/Patterns/Multiple.lean)、[嵌套链全长分类](two-run/chains-uniform.md)、[任意集合的中间列判据](two-run/bulk-laws.md)。[嵌套链的 Lean 证明](two-run/nested-lean.md)包括联合计数、支撑、固定列极限与有限取值 |
| 带权嵌套链 | [正权重分界](two-run/weighted-caps.md)和[四模式的平方根规律](two-run/cap-window.md)有解析证明和精确证书 |
| 独立计分 | [逐系数卷积与余量下界](two-run/convolution-lean.md)、逐串截断和总分 4 的反例已有 Lean 证明。[总分大截断下的最优常数](two-run/sums.md)采用解析证明 |
| 多条串的组合 | [等长双串的临界权重和第 7、9 列转折](two-run/sums-critical.md)已有 Lean 证明。另见[固定组合](two-run/sums-fixed.md)和[第二类任意条数的截断](two-run/sums-even.md) |

## 复算

从本题目录运行。Python 3.10 及以上版本使用标准库，扩展验证还会调用支持 128 位整数的 GNU C++17 编译器。Lean 与 Mathlib 固定为 4.28.0。以下为 Bash 命令。

~~~sh
set -e
python3 verify_matchings.py
python3 verify.py --max-n 200
python3 verify.py
python3 two-run/check_proof.py
python3 two-run/check_extensions.py
cd Lean
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Patterns/*.lean | sort -u)
lake build
for test in *Test.lean
do
  lake env lean "$test"
done
lake env lean Audit.lean
~~~

[独立测试清单](Lean/README.md#tests)按主题列出每个测试。最后一条命令输出各声明的公理依赖。[持续集成](../../.github/workflows/verify.yml)将每条报告按顺序与预期清单比对。对于 Lean 自动折行的长报告，检查程序只合并已知公理列表中逗号后的固定换行，仍会拒绝额外警告、依赖变动和遗漏。

Python 默认枚举到 $n=15$，把显式公式与递推核对到 $n=80$。每个正支撑下标 $k$ 取该处最强的截断 $r=k$，以整数交叉相乘验证 $G_{n,k}>C_k$。截至 $n=200$ 共有 13,200 个这样的 $(n,k)$，默认上限 $n=1000$ 共有 332,667 个。后一次核对还包括 167,833 个支撑外等号、166,167 个正偶数下标的加强界，以及 331,669 个 $k\ge2$ 的 $61/64$ 不等式。

本题的证明推导、代码和形式化工作在 OpenAI Codex 辅助下完成。
