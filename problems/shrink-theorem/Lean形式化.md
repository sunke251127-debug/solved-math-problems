# shrink 定理的 Lean 形式化

本项目使用 Lean 4.28.0 和 mathlib v4.28.0。入口为 [Ascent.lean](Lean/Ascent.lean)，公理审核清单为 [Audit.lean](Lean/Audit.lean)。在本目录的 Lean 子目录内运行

~~~text
lake exe cache get
lake build
lake env lean Audit.lean
~~~

2026 年 12 月 7 日，全项目构建通过。审计清单逐条检查了 37 项声明，全部只依赖 Lean 的标准公理 `propext`、`Classical.choice` 和 `Quot.sound`。其中包括精确计数、矩阵公式 (5)、对数双边界、非 P 递归性、非 D 有限性和复指数生成函数的无限阶定理。

## 从四个下标到计数

$A(n)$ 定义为有限集 $\mathrm{words}(n)$ 的基数。成员定理把集合与三个条件对应：长度为 $n$，满足上升序列的逐项上界，同时避免两个四项子序列。最后一个条件直接量化三个值 $a<b<c$，禁止 $[a,b,c,a]$ 和 $[a,b,c,b]$ 成为原词的子序列。[原始禁形](Lean/Ascent/Structure.lean) · [计数与成员定理](Lean/Ascent/Count.lean)

逐字计数器保存当前上界、末字，以及长度 1、2、3 的子序列集合。精确计数定理对任意长度证明其结果等于 $A(n)$。纪录分块进一步忘去已用标签的绝对数值。每个指定长度都存在一个双射，把真实纪录后的合法续接与两个整数参数决定的规范词对应起来。跨越下一纪录时，两参数的变化也有逐词的充要条件。[逐字计数](Lean/Ascent/Automaton.lean) · [标签重命名](Lean/Ascent/StructureRelabel.lean) · [跨纪录转移](Lean/Ascent/StructureTransition.lean)

从空词写下首个 $0$ 后，二元阶段只记上升次数和末位。当某步首次选到大于 $1$ 的值，转入上述纪录状态。定理 `count_by_records` 将两段接在一起，对每个 $n$ 都给出 $A_{n+1}$。压缩版本还把块按实际使用的较小值数、长度和上升数归类。每一类的大小恰为可选标签的二项式系数乘以块形数。[二元阶段与总数](Lean/Ascent/BinaryPhase.lean) · [纪录计数递推](Lean/Ascent/RecordCount.lean) · [压缩块纤维计数](Lean/Ascent/CompactRecords.lean)

### 生成函数的系数如何对应

压缩消去相邻重复。定理 `Compression.count_binomial` 证明，长度 $k+1$ 的每个压缩词都在长度 $n+1$ 的计数中贡献 $\binom nk$ 次。形式幂级数里的同一步写为代入 $X=z/(1-z)$，即用一个非空常值段替换每个字母。[压缩与二项式变换](Lean/Ascent/Compression.lean) · [形式幂级数代入](Lean/Ascent/Inflation.lean)

固定初始二元前缀的上升数 $r$ 后，转移只涉及 $0<e$ 且 $b+e\le r$ 的有限状态。矩阵的终止项和转移项都直接使用已证明的块形计数。矩阵解取遍 $b+e=r$ 的各个初始状态，再按前缀长度取系数。上升数为 $r>0$ 的交替前缀有 $2r$ 和 $2r+1$ 两种长度，对应式 (5) 中的 $X^{2r}(1+X)$。Lean 将这个无穷和定义成逐系数的有限和。[初始前缀](Lean/Ascent/CompactBinary.lean) · [有限矩阵](Lean/Ascent/CompactTransfer.lean) · [式 (5) 的总等式](Lean/Ascent/MatrixGF.lean)

## 增长界的组合证据

- 下界直接构造合法词。先写 $(01)^{2m}$，接着写 $m$ 个各含 $k$ 个新值的递增块。同一前缀的不同选择给出不同的词，不同前缀的延长也不相交，得到 $\binom{m}{k}^{m}\le A_{(k+4)m}$。重复末字给出从任一长度到下一长度的单射。[分支计数](Lean/Ascent/Lower.lean) · [补长单射](Lean/Ascent/Padding.lean)
- 上界将非二元词分成二元前缀和若干严格递增游程。在每一位记录该值是否首次出现、以后是否还会出现。需要重复时，它必是已出现且仍待再次出现的值中的最小者。一旦知道当前游程的新值集合，就可以按升序放回新值，利用这两个标志恢复重复位。解码器的正确性给出每类词的二项式界。[重复位解码](Lean/Ascent/RepeatCode.lean) · [游程解码](Lean/Ascent/RunDecode.lean) · [合计各类](Lean/Ascent/Upper.lean)

设 $t$ 为长度减去不同值数。把各类相加并取最大项，就得到某个 $0\le t\le n$，使

$$
A_n\le 2^{6n}\binom{(t+2)(t+4)+n}{n-t-2}.
$$

Lean 中的下标使用自然数截断减法。在分游程的非二元情形，词至少使用三种值，下标就是尾部不同标签的个数。[组合上界](Lean/Ascent/Upper.lean)

## 加强式中的常数

对 $n>1$ 且 $\log n\ge72$，令 $H_n=n\log n-2n\log\log n$。左右两边的误差可以分别取 $35n$ 和 $33n$，

$$
H_n-35n\le\log A_n\le H_n+33n.
$$

上界对全部重复位置数 $t$ 作统一估计。下界选取接近 $\log n$ 的整数块长 $k$，以及 $m=\lfloor n/(k+4)\rfloor$，再用重复末字的单射补足到长度 $n$。[实数估计](Lean/Ascent/Growth.lean) · [套用到原题计数](Lean/Ascent/Asymptotic.lean)

## 两个生成函数的收敛性

对任意复数 $z\ne0$，普通生成级数的通项 $A_nz^n$ 的模趋于无穷。指数生成函数 $E(z)=\sum_n A_nz^n/n!$ 在每个复点绝对收敛。对任意非负常数 $C$、自然数 $D$ 和给定半径 $R_0$，正实轴上有 $r\ge R_0$ 满足 $E(r)>\exp(Cr^D)$，这就排除了任何有限阶增长界。[复收敛域与解析性](Lean/Ascent/AnalyticRadius.lean) · [超越任意有限阶界](Lean/Ascent/Series.lean)

## 排除固定阶线性递推的离散证明

设 $b_n=A_n/n!$。对整数 $R>1$ 考察 $b_mR^m$ 取得最大值的位置。增长界保证，对于任意固定幂 $d$ 和常数 $c$，可以选到任意大的 $R$ 以及超过 $cR^d$ 的最大值位置 $m$。[大指标最大项的存在性](Lean/Ascent/GrowthPeaks.lean)

若 $b_n$ 满足多项式系数递推，在次数最大的非零系数中选下标最小的 $j$，到 $n=m-j$ 处检查递推。下标大于 $j$ 的项由最大值性质获得至少一个 $1/R$ 因子；下标小于 $j$ 的系数次数至少少一，得到 $O(R^d/n)$ 因子。取足够大的 $R$ 和 $n/R^d$，其余项的绝对值之和严格小于第 $j$ 项的绝对值，等式不可能成立。若 $A_n$ 有这样的递推，除以 $n!$ 并将连续整数的乘积吸收到各项系数里，又会得到 $b_n$ 的非零多项式系数递推。[最大项判据](Lean/Ascent/PeakCriterion.lean) · [多项式与阶乘归一化](Lean/Ascent/NonP.lean)

定理 `no_recurrence` 将判据用于原题的 $A_n$。它允许任意有限阶、任意实系数多项式，以及任意指定的起始下标。定理 `ogf_not_dfinite` 对实际形式幂级数应用普通导数，证明每组不全为零的系数多项式给出的微分算子作用后仍为非零。由微分算子构造系数递推时，另以多项式单项测试算子，证明所得递推非平凡。[原题的两个排除定理](Lean/Ascent/Nonrecurrence.lean) · [微分算子与系数递推](Lean/Ascent/Differential.lean)
