# 卷积不等式与独立计分的 Lean 证明

**证明和归属分开记录。** [Wang–Yeh 的逐系数端点与双端标量情形](convolution-prior.md)已有相应推导。这里说明一般偏移、严格性、余量和逐串截断的形式化。只截总分时，下面的反例不等于一般渐近定理的形式化。[Johnson 全支撑应用](johnson.md)另有两份 [Lean 证明](../Lean/Patterns/ConvJohnson.lean)。[贡献分类](../../../CONTRIBUTIONS.zh-CN.md#marked)

[英文证明](convolution.md)中的逐系数不等式、余量加强式和两种严格性已经在 Lean 4.28.0 中形式化。本文说明如何从一般定理读回二进制串的计数问题。[只在总分上施加大截断](sums.md)的渐近最优性仍使用解析证明。

## 1. 加强式

非负数列 $a$ 的正支撑是一个整数区间，允许有限、无限、单点和空支撑。令 $s\ge0$，$0\le c\le1$。正下标处的假设为
$$
(i+s+1)a_{i-1}a_{i+1}\le(i+s+1-c)a_i^2 .
$$
设
$$
D_{s,c}(a,0)=a_0^2,\qquad
D_{s,c}(a,i)=a_i^2-\frac{i+s+1}{i+s+1-c}a_{i-1}a_{i+1}\quad(i\ge1).
$$
这是上述不等式两边的差除以 $i+s+1-c$。对另一数列 $b$ 及偏移 $t$ 作相同假设，常数 $c$ 相同。定义 $H_n(x)=\sum_{i=0}^n a_i b_{n-i} x^i$。有逐系数不等式
$$
D_{s+t,c}(H(x),n)\ \succeq\
\sum_{i=0}^n D_{s,c}(a,i)D_{t,c}(b,n-i)x^{2i}.
$$
所以在 $x=1$ 时，独立和的余量至少为两个输入余量的卷积。若两个输入在正支撑的每个正下标都满足严格不等式，输出也严格。若 $0<c<1$ 且两个输入的正支撑各至少有两个元素，即使输入只满足弱不等式，输出在正支撑的每个正下标也严格。

Lean 中所有名称带前缀 `Patterns.Conv`。用任意非负函数 $f$ 作用于指数来表示逐系数比较，即把 $x^d$ 换成 $f(d)$，再作线性求和。特别地，取 $f(d)=\mathbf1_{\{d=L\}}$ 可读出给定次数的结论。原不等式的两侧直接交叉相乘。$n=0$ 的余量等式单独验证。

| 结论 | 证明入口 |
|---|---|
| 假设、正支撑与局部余量 | [Bound、Strict、IntervalRow、defect](../Lean/Patterns/ConvBound.lean) |
| 任意非负测试函数下的弱界和加强式 | [Bound.test、Bound.defect_test](../Lean/Patterns/ConvCoefficients.lean) |
| 余量卷积下界、区间支撑与两种严格性 | [Bound.defect_convolve、convolve_interval、Bound.strict_of_strict、Bound.strict_of_diverse](../Lean/Patterns/ConvSum.lean) |
| 任意有限条数、实数正倾斜、逐个删掉低分 | [batch_controlled、trim_controlled](../Lean/Patterns/ConvBatch.lean) |
| 八组长度三模式，允许每条串独立选 $z\in[0,1]$ | [ScoredWord.controlled、ScoredWord.gap_gt](../Lean/Patterns/WeightedMixtures.lean)。[单位权重接口](../Lean/Patterns/ConvPattern.lean)仍保留 |

## 2. 有限代数证明

[割线引理](../Lean/Patterns/ConvSecant.lean)先对左右两列凹的比值证明 $M_{ik}$ 关于两坐标非减，$\lambda_{ik}$ 关于第一坐标非减、第二坐标非增。令 $T(i,k)=L_{i+1,k}$，沿用[英文证明第 2 节](convolution.md#2-a-monotone-array)的符号。[递推单调性](../Lean/Patterns/ConvCurve.lean)可以完全不用概率语言来证明。

给定 $0\le a\le b$，归纳证明以下两条更强的比较，每一项的下标都要求在上三角内，
$$
\begin{aligned}
b\lambda_{i+1,k}\le a&\ \Longrightarrow\
 aT(i,k)+(b-a)M_{i+1,k}\le bT(i+1,k),\\
b\lambda_{i,k}\le a&\ \Longrightarrow\
 bT(i,k)\le aT(i,k+1)+(b-a)M_{i,k}.
\end{aligned}
$$
以第一条为例。递推一步后，新权重为 $a'=a\lambda_{ik},\ b'=b\lambda_{i+1,k}$，满足 $b'\lambda_{i,k+1}\le a'\le b'$。用 $M_{ik}\le M_{i+1,k},M_{i,k+1}$，将 $(a-a')M_{ik}$ 上界为 $(a-b')M_{i+1,k}+(b'-a')M_{i,k+1}$，再用归纳假设即可。第二条的权重同理交换。取 $a=b=1$ 即得两个单调性。

[对称矩阵](../Lean/Patterns/ConvFlow.lean)给出分配方程和边界。$c=0$ 时比值在正下标上为常数，分配系数直接取 $\mathbf1_{\{n<i+k\}}$。[取等序列](../Lean/Patterns/ConvProfile.lean)由实际递推构造。[相邻总分的恒等式](../Lean/Patterns/ConvTransport.lean)与[两个边界修正](../Lean/Patterns/ConvBoundary.lean)合成[精确差值分解](../Lean/Patterns/ConvSlack.lean)。

最后，用任意输入逐项除以相应取等序列。商列的对称乘积满足[向中心单调](../Lean/Patterns/ConvLayer.lean)。[一次分解](../Lean/Patterns/ConvDecompose.lean)先去掉最外层的常数，再把剩余的两个下标同时减一。[归纳与交换](../Lean/Patterns/ConvExtend.lean)处理两个输入，并保留每一对层的贡献。偶次项的最内层给出乘积余量，奇次项的一对非零层给出开区间 $0<c<1$ 的严格性。

## 3. 从二进制串出发

[tuples](../Lean/Patterns/ConvTuples.lean) 直接枚举多条末位为 1 的二进制串。每条串都用原始 `patternScore` 统计重叠的 $10,011$。不同串之间没有跨界命中。若条数是 $m$，各串要求得分至少为 $d$，则最后的下标 $k$ 表示实际总分 $md+k$。证明先把这一枚举化成逐行卷积，再使用[原始任意截断定理](../Lean/Patterns/CutoffOptimal.lean)。

[ConvFibonacci](../Lean/Patterns/ConvFibonacci.lean) 的三个直接结论如下。

- `tuple_gap_gt` 给出任意有限长度列表、正余分 $k$ 的严格下界。令 $j$ 是不小于 $d+1$ 的最小奇数，下界为 $1-j/F_{j+3}^2$，缩放因子为 $md+k+1$。
- `tuple_gap_sInf` 证明当条数与各串长度都能变化时，这个下界正是下确界。只用一条串就能逼近。
- `fixed_tuple_sInf` 证明 $d=0$ 时，即使条数固定为任意正整数，最优常数仍是 $8/9$。把其余各串取为长一的单字串即可。该证明允许各串长度不同。

[ConvWitness](../Lean/Patterns/ConvWitness.lean) 中的 `three_counts` 与 `three_below_cutoff` 从同一枚举定义验证三条长度 400 的串。先证明快速自然数求和等于原计数，再由内核计算。总分 4 的间隙严格小于 $436/441$，所以不能把单串的总分截断直接搬到独立和上。

对[八组模式的混用](../Lean/Patterns/WeightedMixtures.lean)，每一项可单独取方向、两段长度分配、额外命中权重 $z\in[0,1]$、倾斜、删去的低分数和是否使用次数偏移。要求 $c\in[0,1]$ 且不超过每项相应的单串常数。有负常数的情形不能省去这条条件。额外命中权重只作用于第二种模式，正倾斜作用于总得分。[独立测试](../Lean/WeightedThreeAllTest.lean)把额外命中权重 $2/3$ 和 0、倾斜 2 与 $1/2$ 组合起来，得到共同下界 $7/8$。

## 4. 复现

在本目录运行以下命令。

~~~sh
python3 verify_convolution.py
cd ../Lean
lake build
lake env lean ConvolutionTest.lean
lake env lean Audit.lean
~~~

[独立测试](../Lean/ConvolutionTest.lean)只导入统一入口。新增 129 条公开定理列入[公理审计](../Lean/Audit.lean)，包括加强式、截断最优值和具体反例。Python 检查中有 5,544 项额外的偶次系数下界，取非整数偏移、有理常数和不同截断。Lean 证明不依赖这些样例。
