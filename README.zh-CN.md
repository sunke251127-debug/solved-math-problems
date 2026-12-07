<a name="数学问题与证明"></a>

# 二进制串模式计数的最优常数 8/9 与 61/64（Ronova 定理）

[English](README.md) · **简体中文**

**Ronova 定理给出每个长度、每个正支撑下标上的锐下界。** 记 $b_{n,k}$ 为长度 $n$、以 $1$ 结尾，且连续模式 $10$ 和 $011$ 合计出现 $k$ 次的二进制串数，出现位置允许重叠。对所有 $n\ge1$ 和 $1\le k\le\lfloor(2n-2)/3\rfloor$，归一化对数凹差满足

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)>\frac{8}{9}.
$$

每一对有限参数都严格超过 $8/9$。固定 $k=1$ 让 $n$ 趋于无穷，左端就趋于 $8/9$，因此全体参数的下确界恰为 $8/9$。**对每个正偶数下标，还有更强的估计 $G_{n,k}>1$。**

**只排除 $k=1$，最佳统一常数就升到 $61/64$。** 对每个长度和每个合法的 $k\ge2$，都有 $G_{n,k}>61/64$。固定 $k=3$，令串长趋于无穷，便从上方逼近这个界。先行稿的固定列公式给出极限 $1-3/F_6^2=61/64$。本版证明所有有限长度均严格超过该值。奇数 $k\ge5$ 还满足 $G_{n,k}>24/25$，因此只有第三列能逼近 $61/64$。 [全范围证明](problems/binary-pattern-log-concavity/main-theorem.md#tail-bound) · [端点公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

## 证明与形式化

证明把计数写成一个二项系数数组的对角线。牛顿不等式估计同一行上相邻系数的变化。带权 Cassini 不等式控制另一方向，并解释偶数下标为什么能得到更强的界。Lean 从单词中逐位统计模式的定义验证了锐界。附证沿用在先的铺砖递推，保留牛顿不等式中的次数因子，也可推出全范围结论。[中文证明](problems/binary-pattern-log-concavity/main-theorem.md) · [铺砖附证](problems/binary-pattern-log-concavity/tiling-proof.md) · [Lean 定理](problems/binary-pattern-log-concavity/Lean/Patterns/Optimal.lean) · [论文 PDF](https://github.com/sunke251127-debug/solved-math-problems/releases/download/v0.3.3/binary-pattern-log-concavity.pdf)

带权 Cassini 引理可由 Johnson、Kontoyiannis、Madiman 于 2008 年证明的系数变号性质与经典 Cassini 恒等式推出。本文把它用于上述两个锐界。 [2008 年原文，式 (32) 与引理 4.3](https://arxiv.org/pdf/0805.4112v1#page=19)

## 与已有结果的关系

Elizalde、Rivera Jr. 和 Zhuang 在 2024 年给出的生成函数已能推出 $k=1$ 的极限，从而排除一切更大的常数。他们的双射还把本文的定量下界转移到同时避免 $123$ 和 $132$ 的排列的大下降数分布。2026 年 9 月，Xiaojian Zeng 对同一组事件研究了固定其余位置的条件计数，在两个自由位置的情形得到了锐因子 $2$。[原论文定理 3.5 与引理 3.6](https://arxiv.org/html/2408.15111v1#S3.SS3) · [Zeng 的手稿](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex)

2026 年 12 月 1 日，FlareZ123/sniper 已给出正支撑、二项求和公式和支撑内部的严格对数凹性。由该项目的端点公式与一致渐近估计，还可推出所有充分大长度的 $8/9$ 界。对 $k\ge2$，结合第三列展开确定逼近方向，同样可推出充分大长度的 $61/64$ 界。本文证明这一锐界对每个长度都成立，排除了全部可能的有限例外。附证具体给出了从已有铺砖递推到全范围锐界所需的加强估计。[严格对数凹证明与铺砖递推](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [端点公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md) · [一致渐近估计式 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

截至 2026 年 12 月 7 日，在已查阅的公开材料中，尚未找到早于本项目 v0.2.0、对每个长度和正支撑下标给出这一锐界的证明。[首次发布锐界的项目版本](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.2.0)

[复算说明](problems/binary-pattern-log-concavity/README.md) · [引用信息](CITATION.cff)

随便让AI做的，AI说通过Lean验证后就交了，如果有错误还请多多指正，定理的命名纯粹瞎命名的，不要骂我ヽ(*≧ω≦)ﾉ。
