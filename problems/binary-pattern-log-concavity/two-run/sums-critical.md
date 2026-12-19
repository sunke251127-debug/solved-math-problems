# 两条等长串的奇数列分界

比较[四个方向](pattern-families.md)中的第二类。基础模式取 $01$，额外模式取 $1^a0^b$，$a,b\ge1$，$p=a+b-2\ge1$。每次额外命中乘以权重 $0<z\le1$。两条串末位各为 1，长度同为 $n$，独立计分，再把分数相加。只需两条额外模式的长度相同，两段如何切分可以各自选择。设 $R_n$ 为单串计数多项式，总分多项式为 $R_n^2$。下文使用
$$
G(P,k)=(k+1)\left(1-\frac{[t^{k-1}]P\,[t^{k+1}]P}{([t^k]P)^2}\right).
$$
只在分母正且 $k\ge1$ 时比较。$G<1$ 表示乘上阶乘后的系数没有对数凹性。这里的例子仍满足普通的严格对数凹性。

固定列的系数二项卷积是常用恒等式。本页的阈值及有限转折顺序还要比较有符号的指数项及有限计数。两个等长分量的结论不自动推广到任意组合。[贡献与文献](../../../CONTRIBUTIONS.zh-CN.md#two-ii)

充分大奇数列的分界 $4z=3p^2$ 可由[二项卷积中三个指数的比较](review.zh-CN.md#r15)读出。逐列根序、有限转折、反转先后以及此后是否保持，另需下面的估计。

## 1. 两条串会改变哪些列

[单串定理](pattern-families.md)保证每个正奇数列都有 $G(R_n,k)>1$。令 $g_k=\lim_{n\to\infty}G(R_n^2,k)$。对两条串有以下结论。

* 所有正偶数列都有 $g_k>1$。
* 若 $4z\le3p^2$，所有正奇数列也都有 $g_k>1$。
* 若 $4z>3p^2$，即 $p=1$ 且 $z>3/4$，则所有充分大的奇数列都有 $g_k<1$。只要某个奇数列 $g_k\le1$，此后每一个奇数列都严格小于 1。

这里先固定 $k$ 再令 $n\to\infty$。每个严格符号都对该列所有充分大的有限长度成立。关于 $k,n$ 同时增大的结果见[固定组合](sums-fixed.md)。[任意条数的完整优化](sums-even.md)说明，在上述临界权重的两侧，两条等长串究竟何时决定最优奇数列。

单位权重 $p=z=1$ 时，两条串各自可以选 $01,100$ 或 $01,110$。奇数列中恰好从 $k=7$ 起有 $g_k<1$，且
$$
g_7=\frac{6486985}{6487209}.
$$
下表确定了前五个正奇数列在**所有有限长度**上的符号。每一列只从支撑起点算起。

| 总分 $k$ | 起点 $n$ | $G(R_n^2,k)>1$ | $G(R_n^2,k)<1$ |
|---:|---:|---:|---:|
| 1 | 2 | 全部 | 无 |
| 3 | 4 | 全部 | 无 |
| 5 | 5 | 全部 | 无 |
| 7 | 7 | $n\le246126$ | $n\ge246127$ |
| 9 | 8 | $n\le178725$ | $n\ge178726$ |

这五列均无等号。在 $178726\le n\le246126$，第 9 列已经低于 1，第 7 列仍高于 1。因而从第一个不利的固定列极限，不能读出各列在有限长度上的转折顺序。

## 2. 从固定列到二项卷积

设 $c_0=1,\ c_1=p+1,\ c_{j+2}=p c_{j+1}+z c_j$。由单串的固定列首项，
$$
[t^k]R_n^2\sim \frac{n^k}{k!}\,Q_k,\quad
Q_k=\sum_{i=0}^k\binom ki c_i c_{k-i},\qquad
g_k=1-k\frac{Q_{k-1}Q_{k+1}-Q_k^2}{Q_k^2}.
\tag{1}
$$
这里的二项卷积可用经典的指数生成函数乘法或二项式展开计算。Fibonacci 型二项卷积的相关文献见[检索记录](PRIOR_ART.md)。以下需要比较的是相邻三项的差及其符号。

令 $d,-h$ 为特征方程的两根，即 $d-h=p,\ d h=z,\ d>1,\ 0<h<1$。写
$$
D=(d+h)^2,\quad H=(1+d)(1-h)=p+1-z,\qquad
S_j=(1+d)^2 d^j+(1-h)^2(-h)^j.
$$
由初值及递推，
$$
c_i=\frac{(1+d)d^i-(1-h)(-h)^i}{d+h},\qquad
Q_i=\frac{2^i S_i-2H p^i}{D}.
$$
若 $Q_i=\sum_s A_s x_s^i$，有恒等式
$$
Q_{k-1}Q_{k+1}-Q_k^2
=\sum_{s<t} A_s A_t(x_s-x_t)^2(x_s x_t)^{k-1}.
$$
代入 $2d,-2h,p$，两端与中间点的距离都是 $d+h$，得到
$$
\boxed{\displaystyle
Q_{k-1}Q_{k+1}-Q_k^2
=\frac{2^k H}{D}\big[2H(-2z)^{k-1}-p^{k-1}S_{k-1}\big].}
\tag{2}
$$
因为 $S_j>0$，正偶数列结论立即成立。对奇数 $k$，式 (2) 为正当且仅当
$$
2H>(1+d)^2\left(\frac p{2h}\right)^{k-1}
   +(1-h)^2\left(\frac p{2d}\right)^{k-1}. \tag{3}
$$
有 $2H<(1+d)^2$ 以及 $p/(2d)<1$。利用
$3p^2-4z=(p-2h)(3p+2h)$，
若 $4z\le3p^2$，右侧第一项就大于左侧。否则右侧沿奇数列严格减至零，得到第 1 节的分界。

在 $p=z=1$ 时，$c_i=F_{i+2},\ H=1,\ S_{k-1}=L_{k+3}$，其中 Lucas 数满足 $L_0=2,\ L_1=1,\ L_{j+2}=L_{j+1}+L_j$。此时比较的是 $2^k$ 与 $L_{k+3}$。在 $k=5$ 有 $32<47$，在 $k=7$ 有 $128>123$。直接得到 $(Q_6,Q_7,Q_8)=(1574,5094,16486)$。

## 3. 每个奇数列的临界权重

取 $p=1$。对于每个奇数 $k\ge7$，存在唯一 $z_k\in(3/4,1)$，使
$$
g_k>1\quad(0<z<z_k),\qquad
g_k=1\quad(z=z_k),\qquad
g_k<1\quad(z_k<z\le1).
$$
$z_k$ 沿奇数列严格递减至 $3/4$。若 $l=k-1,\ c=\log(5/2)$，则
$$
\boxed{\displaystyle z_k=\frac34+\frac c{l}+
  \frac{3c^2/4+6c/5}{l^2}+O(l^{-3}).}
\tag{4}
$$
$k=1,3,5$ 在整个权重区间上都有 $g_k>1$。

**唯一性。** 只需比较 $1/2\le h\le(\sqrt5-1)/2$。此时 $d=1+h,\ z=h(1+h)$。将 (3) 除以 $H$，写 $R=(2+h)/(1-h)$。右边变为
$$
R(2h)^{-l}+R^{-1}(2+2h)^{-l}.
$$
当 $l\ge2$，两项都严格递减。第二项显然，第一项的对数导数为
$1/(2+h)+1/(1-h)-l/h<0$，例如使用 $h<5/8$ 即可。$k=1$ 已由 (3) 直接排除。结合 $z=1$ 的两次比较和严格单调性，即得存在、唯一及对小列的结论。再用第 2 节同一个权重下从一列到下一奇数列的严格性和极限，即得 $z_k\downarrow3/4$。

**展开。** 写 $h=1/2+\epsilon$。等号时第二项是 $O(3^{-l})$，故
$$
l\log(1+2\epsilon)=\log(R/2)+O(3^{-l}).
$$
右边有界，先得 $\epsilon=O(l^{-1})$。又有
$\log(R/2)=c+(12/5)\epsilon+O(\epsilon^2)$。代回得
$$
\epsilon=\frac c{2l}+\frac{c^2/4+3c/5}{l^2}+O(l^{-3}).
$$
由 $z=3/4+2\epsilon+\epsilon^2$ 得 (4)。当给定权重恰为某个 $z_k$ 时，固定列极限等于 1，单靠这一极限无法判定该列有限长度的符号。

## 4. 有限长度怎样核验

设 $P_k(n)=[t^k]R_n^2$，$T_k(n)=kP_k(n)^2-(k+1)P_{k-1}(n)P_{k+1}(n)$。在支撑上 $T_k(n)=P_k(n)^2(G-1)$。当 $p=1$，$n\ge k+2$ 时，$T_k(n)$ 是关于 $n$ 的次数至多 $2k$ 的多项式。事实上对 $j\le k+1$ 用
$$
[t^j]R_n=\sum_{u\in\{j,j-1\},\,u\ge0}
  \sum_{0\le 2v\le u}\binom{u-v}v z^v\binom{n-1-u+v}j .
\tag{5}
$$
公式来自 $H_j+H_{j-1}$ 的铺砖展开。二项式上标非负，故每一项都是次数至多 $j$ 的多项式。短串若有负上标就将相应项视为零。支撑起点由单串支撑得 $3\lceil k/2\rceil+1\le2n$。

**有限差分判据。** 令 $f(t)=T_k(k+2+t)$，$\nabla f(t)=f(t+1)-f(t)$。若 $\nabla^d f$ 为常数且 $\nabla^i f(0)>0$ 对 $0\le i<d$ 成立，则一旦 $f(t)\le0$，此后永不增加。对 $d$ 归纳。常数情形显然。若 $d>0$，$f(0)>0$，首次变为非正时前一步差分为负。对 $\nabla f$ 使用归纳假设，知其自此保持负值。因此只须检查相邻两处的一正一负。如果第 $d$ 阶在零点也严格为正，从最高阶逐次累加即得 $f$ 恒正。

[独立验证](verify_sum_even.py)按 (5) 计算整数。对 $z=a/b$，先将第 $j$ 列乘 $b^j$，这使 $T_k$ 乘以 $b^{2k}$。在 $p=z=1$，$k=7$ 时，首个窗口从 $n=9$ 开始，前 14 个初始差分严格为正，第 14 阶等于 $-3075072$。再代入 $246126,246127$ 即可。$k=9$ 同理。短串逐个核对。另有以下可复算的例子。

| $z$ | 第一个 $g_k<1$ 的奇数 $k$ | 该列首个 $G(R_n^2,k)<1$ 的长度 |
|---:|---:|---:|
| $1$ | 7 | 246127 |
| $99/100$ | 7 | 1013860 |
| $9/10$ | 11 | 2645913 |
| $4/5$ | 23 | 3759664585428 |
| $19/25$ | 95 | 1450562177551536783896436652597405261530057795470 |

表中只固定该列来找长度。它不表示其他列中没有更早的转折。

## 5. Lean 与复现

下列公开结果均从 [Patterns.lean](../Lean/Patterns.lean) 导入，名称以前缀 `Patterns.Conv` 开始。

| 性质 | Lean 入口 |
|---|---|
| 任意两个固定列首项的卷积，包括可相加的阶乘偏移 | [Leading.product、Leading.gap_tendsto](../Lean/Patterns/ConvLeading.lean) |
| 两个幂组成的数列的二项卷积与行列式 | [square_powers、turan_square_powers、TwoDown.Roots.turan_formula](../Lean/Patterns/ConvBinet.lean) |
| 式 (3)、严格单调性及两侧极限判据 | [TwoDown.Roots.odd_column、decrease、persists、above_critical](../Lean/Patterns/ConvDownPhase.lean) |
| 从原始计数得到 $4z>3p^2$ 与 $p=1,\ z>3/4$ 的等价条件 | [TwoDown.Match.even、low、criterion、length_three](../Lean/Patterns/ConvDownLimit.lean) |
| 有限差分的单次变号判据 | [Differences.Degree.switch](../Lean/Patterns/ConvDifferences.lean) |
| 次数界及由内核验证的差分和相邻整数 | [TwoDown.delta_degree](../Lean/Patterns/ConvDownDegree.lean)、[TwoDown.transition₇、transition₉](../Lean/Patterns/ConvDownTest.lean) |
| 从原始计数得到单位权重下前五个奇数列的有限符号 | [TwoDown.small_odd、seven、nine](../Lean/Patterns/ConvDownWords.lean) |
| 固定列极限 $g_7$ 及 $k\ge7$ 的奇数列分类 | [TwoDown.seven_limit、odd_iff](../Lean/Patterns/ConvDownUnit.lean) |

[独立测试](../Lean/DownwardTest.lean)检查了两种模式的混用、临界权重、严格不等式和极限。新增 65 条公开定理全部进入[公理审计](../Lean/Audit.lean)。第 3 节的逐列临界权重、式 (4) 和第 4 节其他大整数转折点由本文及独立脚本处理，未列作 Lean 结果。

~~~sh
python3 verify_sum_even.py
cd ../Lean
lake build
lake env lean DownwardTest.lean
lake env lean Audit.lean
~~~
