# 固定得分范围，怎样找全最优串长？

[English](IntegerSearch.md) · [原模型与参照](Axis.zh-CN.md#model) · [多个权重共用的表](ScoreBands.zh-CN.md) · [Lean 导航](README.md#critical)

[整条权重轴共用的模式界](Uniform.zh-CN.md#finite)也适用于下文的选点公式，同时给出与权重无关的候选数上界。决定串长的根仍随权重变化。这些随权重变化的选点何时能由一张表替代，见[全轴判据](Ray.zh-CN.md#formula)。

**给定任一权重 $z\ge0$，只需比较有限多个串长，就能求出下确界，并找全达到它的中心。** 固定正整数 $P,K$，得分上限 $J$ 至少覆盖首个奇数 $j=K+\mathbf1_{2\mid K}$。仍考虑四个方向、所有实际参数 $p\ge P$、所有拆分和所有长度。只限制中心得分 $K\le k\le J$，计算邻项时保留原行。下文用 $\Gamma_J$ 表示这个下确界，$D$ 表示两项参照。

[算例](#example) · [为什么不会漏掉整段并列](#constant) · [Lean 选点公式](#search) · [程序与复核](#checks)

<a name="example"></a>

## 1　首次失效和最优可能出现在不同方向

在本目录运行。四个输入依次是 $P,K,J,z$。权重可写成整数、有限小数或分数。

~~~sh
python3 -B -E -S ../two-run/score_band.py 1 4 8 120
python3 -B -E -S ../two-run/score_band.py 2 4 7 35 --json
~~~

| 输入 | 最短的 $G<D$ | 取得 $\Gamma_J$ |
|---|---|---|
| `1 4 8 120` | III，$p=1,k=5,n=9$ | IV，$p=1,k=5,n=12$ |
| `2 4 7 35` | IV，$p=2,k=5,n=461$ | IV，$p=2,k=5,n=913$ |
| `1 2 3 637/128` | IV，$p=1,k=3,n=27$ | IV，$p=1,k=3,n=50$ |
| `16 5 7 55` | 无 | 只有极限 |

每个结果代表 $a+b=p+2$ 的全部 $p+1$ 种正整数拆分。若有严格失效，它也证明原问题的两项公式在该权重处失效，且 $\Gamma\le\Gamma_J<D$。若通过，仍需检查更高得分。[`--json`](../two-run/score_band.py) 还给出各方向和得分从哪个 $p$ 起已排除。

<a name="constant"></a>

## 2　把长串公式往前推一步

固定方向、拆分和得分，只让 $n$ 变化，称为一列。方向 I 到 IV 的 $(\epsilon,\rho,d)$ 分别为 $(1,1,0),(1,0,0),(0,0,0),(0,0,1)$。令 $B_i$ 为第 $i$ 行计数。对 $n\ge\epsilon+(i+\rho)p$，它等于关于 $n$ 的次数至多 $i+d$ 的多项式。若前一格仍为正长度，将公式延伸到这一格，多项式值与真实计数的差恰好为 $(-1)^{i+d}$。原因是只有各步都取最大平移的那一项越界，二项式的上标变成了 $-1$。见 [`Patterns.Weighted.LastShift.table_step`](Patterns/LastShiftRow.lean)。

若充分长的串恒有 $G=D$，[已知的必要条件](Patterns/LongPatternRigidity.lean)给出方向 IV、$k=j>P$、$p=P$。清分母后，[`Patterns.Weighted.LastShift.identity`](Patterns/LastShiftForm.lean) 给出三个延拓多项式的恒等式

$$
(k+1-D)\widetilde B_k^2=(k+1)\widetilde B_{k-1}\widetilde B_{k+1}.
$$

* 若 $p=1$，取 $n=k-1$，左邻行延拓值为零，中行延拓值为 1，与恒等式矛盾。
* 若 $p\ge2$，取 $n=(k+1)p-1$。左邻行与中行都等于正的真实计数。右邻行延拓值为 $B_{k+1}-1$，代入即得

$$
D-G(n)=(k+1)B_{k-1}/B_k^2>0.
$$

$p=2$ 时右邻行实际为零，也产生矛盾。于是任何从某处起恒等于参照的列都必须满足 $p\ge3$，且在上面指定的位置有严格失效，见 [`Patterns.Weighted.LastShift.flat_failure`](Patterns/LastShiftWitness.lean)。这足以排除恒等尾部成为全列最小值。证明适用于所有正整数参数，无需判断二阶项是否为零。

令 $s=k+d,\ h=\epsilon+(k+1+\rho)p$。给定整列的任一下界 $y\le D$，至多有 $h-1+2s$ 个正支撑长度达到它。对 $n\ge h$，清分母后只需数一个非零多项式的根。若 $y<D$，列极限至少为 $D$，已排除恒等。$z=0$ 由单位区间严格界直接处理。见 [`Patterns.Weighted.LastShift.count_all`](Patterns/LastShiftNumber.lean)。

<a name="search"></a>

## 3　选哪些整数

取任一 $U\ge z$，例如 $U=z$。由[长模式严格界](LongPattern.zh-CN.md)，只需取 $P\le p<B$。每列从 $H$ 起中行严格为正，且 $G(n)=A(n)/C(n)$，其中 $A,C$ 次数至多 $2s$，$C(n)=B_k(n)^2$。见 [`Patterns.Weighted.IntegerSearch.active`](Patterns/IntegerSearchSupport.lean) 和 [`Patterns.Weighted.IntegerSearch.bot_eval`](Patterns/IntegerSearchReflect.lean)。

$$
\begin{aligned}
 B&=\max(5,\lceil32(J+3)^2U\rceil),&
 H&=\max(h,\epsilon+k+\rho+s),\\
 \Delta(X)&=A(X+1)C(X)-A(X)C(X+1).
\end{aligned}
$$

保留 $1,\ldots,H$。再对 $\Delta$ 的每个实根 $x\ge H$ 加入 $\lfloor x\rfloor,\lfloor x\rfloor+1$。零多项式不加点。理由如下。

1. 若 $n>H$ 达到全列下界 $y\le D$，必有 $\Delta(n-1)\le0\le\Delta(n)$。由第 2 节，$\Delta$ 不恒零，否则从 $n$ 起全都取等。因此 $[n-1,n]$ 有根，候选中必含 $n$。见 [`Patterns.Weighted.IntegerSearch.nonzero_at_minimum`](Patterns/IntegerSearchStep.lean) 和 [`Patterns.Weighted.IntegerSearch.picked`](Patterns/IntegerSearchPicks.lean)。
2. 展开成单项式对。次数相同时交叉相减为零，不同时最高项抵消，故 $\deg\Delta\le4s-2$。每列至多保留 $H+2(4s-2)$ 个长度。见 [`Patterns.Weighted.IntegerSearch.cross_degree`](Patterns/IntegerSearchDegree.lean) 和 [`Patterns.Weighted.IntegerSearch.picks_count`](Patterns/IntegerSearchPicks.lean)。
3. 若有严格低于 $D$ 的值，因列极限至少为 $D$，不超过这个值的长度只有有限多个。其中的最小值必由上述候选达到。见 [`Patterns.Weighted.IntegerSearch.pick_lower`](Patterns/IntegerSearchColumn.lean)。

[`Patterns.Weighted.IntegerSearch.all_weights`](Patterns/IntegerSearchMinimum.lean) 证明，正支撑候选的值连同 $D$ 取最小，恰得 $\Gamma_J$，且全部有限取等中心都在候选中。这里用到[两个极限](ScoreBands.zh-CN.md#compact)保证 $\Gamma_J\le D$。计入每个拆分，[`Patterns.Weighted.IntegerSearch.search_count`](Patterns/IntegerSearchTable.lean) 和 [`Patterns.Weighted.LastShift.band_count`](Patterns/LastShiftTotal.lean) 分别给出以下两个上界，首行计候选中心，次行只计达到下确界的中心。

$$
\begin{aligned}
 \#\mathrm{candidates}&\le4B^2J\big(\max(1+(J+2)B,2J+2)+2(4(J+1)-2)\big),\\
 \#\mathrm{minimizers}&\le4B^2J\big((J+2)B+2(J+1)\big).
\end{aligned}
$$

* [`Patterns.Weighted.IntegerSearch.band_field`](Patterns/IntegerSearchField.lean) 证明，在给定权重处，$\Gamma_J$ 可写成两个次数至多 $J+1$ 的有理系数多项式之比，分母在该处为正。多项式的选择可以依赖权重。[`Patterns.Weighted.IntegerSearch.band_rational`](Patterns/IntegerSearchField.lean) 和 [`Patterns.Weighted.IntegerSearch.band_algebraic`](Patterns/IntegerSearchField.lean) 分别覆盖有理和实代数权重。
* [`Patterns.Weighted.IntegerSearch.full_iff`](Patterns/IntegerSearchAll.lean) 说明，要同时算准全局下确界和保留全部最优中心，充要条件是每个 $k>J$ 的合法中心都严格高于所得最小值。[`Patterns.Weighted.IntegerSearch.of_estimates`](Patterns/IntegerSearchAll.lean) 在[两项解析假设](Bulk.zh-CN.md#columns)下给出 $[0,U]$ 共用的得分界。即使没有这些假设，[`Patterns.Weighted.LastShift.unbounded_scores`](Patterns/LastShiftTotal.lean) 也说明，无穷多个全局最优中心必涉及无界得分。

<a name="checks"></a>

## 4　有理数程序怎样省去逐个枚举

[程序](../two-run/score_band.py)用 Python 标准库独立实现，未在 Lean 内验证。它对有理权重用整数差分代替实根选点。[单列程序](../two-run/verify_envelope_minimum.py)逐段找出相邻差的符号区间，从而得到最小值和并列。另对 $(G-D)B_k^2$ 直接找首个负值区间，得到首次失效。两次搜索都包含无界尾部。$z\le1$ 及 $k\le2$ 用已证严格界。

**批量排除长模式。** 用[计数式 (3)](../two-run/envelope-effective.md)写 $n=\epsilon+up+v$。$u=0$ 时放不下额外模式。对 $1\le u<k+1+\rho$ 取 $0\le v<p$，最后一块 $u=k+1+\rho$ 允许任意 $v\ge0$。第 $i$ 行只需保留平移 $\epsilon+bp$ 中 $b\le u$ 的项，最后一块已覆盖全部平移。剩下的二项式上标是非负整数 $(u-b)p+v$，下标至多 $2i+\rho+d$。故清分母后的比较式关于 $p,v$ 的总次数至多 $4k+2(\rho+d)$。

对 $p\ge2R-2$，前面各块用 $p=R+x+y$ 和 $v=x$ 或 $v=R-1+x$，覆盖全部余数。最后一块用 $p=R+x,v=y$。在这些非负整数变量上，若二元牛顿展开的常数项为正，其他系数均非负，就证明了整块严格通过。系数是原点处的混合前向差分。若检验失败，程序加倍 $R$，必要时退回已证的长模式界。

[专项测试](IntegerSearchTest.lean)核对 Lean 陈述。[程序测试](../two-run/check_score_band.py)含 480 次后缀自动机对照、9 组[得分至 3 的独立算法](ThirdOptimal.zh-CN.md)对照和上表算例。

~~~sh
lake build
lake env lean IntegerSearchTest.lean
python3 -B -E -S -X utf8 ../two-run/check_score_band.py
~~~
