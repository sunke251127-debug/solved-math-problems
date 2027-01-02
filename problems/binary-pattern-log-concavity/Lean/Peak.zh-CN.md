# 为什么长度 57 最早达到临界值？

[English](Peak.md) · [临界值的定义](Barrier.zh-CN.md#contact) · [连续密度公式](../two-run/density-shape.md) · [Lean 导航](README.md#critical)

对额外模式长度 $p+2$，把某个半径上连续密度首次达到 $1$ 的原始权重记作 $Z_p$。这只在 $p\ge14$ 时发生。以下讨论的是从字面计数的生成函数得到的连续密度。判定有限串何时取到下确界还需要[另一部分分析](../two-run/density-onset.md)。

| 排名 | 参数 | 额外模式长度 | 严格下界 | 严格上界 |
|---|---|---|---:|---:|
| 第一 | $55$ | $57$ | $1187190.2024$ | $1187190.20276$ |
| 第二 | $56$ | $58$ | $1187224.0945$ | $1187224.09485$ |
| 其余 | $p\ge14,\ p\notin\{55,56\}$ | $p+2$ | $1187300$ | |

[`Patterns.Density.Peak.bounds`](Patterns/PeakOrder.lean) 给出前两行。[`Patterns.Density.Peak.others`](Patterns/PeakOrder.lean) 排除所有其他参数。因此 $Z_{55}$ 唯一最小，$Z_{56}$ 唯一第二小。若只允许 $p\ge P$，由 [`Patterns.Density.Peak.first_iff`](Patterns/PeakOrder.lean) 和 [`Patterns.Density.Peak.second_iff`](Patterns/PeakOrder.lean) 得

$$
Z_{\ge P}=Z_{55}\iff P\le55,\qquad
Z_{\ge P}=Z_{56}\iff P=56.
$$

**如何使用。** 若 $z\le1187224.0945$，出现 $H_p(x,z)\le1$ 就迫使 $p=55$，见 [`Patterns.Density.Peak.only_first`](Patterns/PeakWindow.lean)。权重上限增至 $1187300$ 时只需再加入 $p=56$，见 [`Patterns.Density.Peak.dip_location`](Patterns/PeakWindow.lean)。更低的水平也有统一界。由 [`Patterns.Density.Peak.depth`](Patterns/PeakWindow.lean) 和 [`Patterns.Density.Peak.universal`](Patterns/PeakWindow.lean)，对任意 $p\ge1$、$d\ge0$、$0<x<1$、$z>0$，

$$
(1+d)H_p(x,z)\le1\quad\Longrightarrow\quad
z>1187190.2024\,\exp(5.89d).
$$

这一步把[参照与连续密度相差至少万分之一](Barrier.zh-CN.md#region)的范围扩大到 $P\le55,K\le209$。[回到有限串](Barrier.zh-CN.md#tail)仍须另给高得分估计。

<a name="proof"></a>

## 证明如何覆盖所有半径？

**先处理无限部分。** [光滑下界](Barrier.zh-CN.md#cost)在正整数 $p\le50$ 上递减，在 $p\ge51$ 上递增。[`Patterns.Density.Peak.outside`](Patterns/PeakOuter.lean) 只需检查 $36$ 和 $75$ 就把要精算的参数限制到 $37\le p\le74$。上界只需给出一个点，见 [55 的证人](Patterns/BulkWitness.lean)和 [`Patterns.Density.Peak.fifty_six`](Patterns/PeakSecond.lean)。下界则要排除每个可能的半径。

**换元。** 设 $U=x(1-x^p)/(1-x)$，$e=U/\sqrt{U^2+4zx^p}$，再取

$$
y=p(1-x),\quad a=y\frac{1-e}{1+e},\quad q=x^p,\quad s=1/p.
$$

假设 $(1+d)H_p\le1$。只需讨论 $z\le1187300\exp(5.89d)$。[`Patterns.Density.Peak.radius_depth`](Patterns/PeakDepth.lean)、[`Patterns.Density.Peak.tiny`](Patterns/PeakTail.lean) 和 [`Patterns.Density.Peak.tilt_le`](Patterns/PeakPrice.lean) 得到

$$
y\ge12+8d,\qquad q\le0.000003,\qquad 0<a\le2.
$$

[`Patterns.Density.Peak.identity`](Patterns/PeakPrice.lean) 给出精确权重。用 [`Patterns.Density.Peak.scaled_gap`](Patterns/PeakGap.lean) 保留几何尾项的一阶贡献，得到

$$
z=p^2\frac{a}{y(y-a)^2}x^{2-p}(1-q)^2,\qquad f(y,a)+qg(y,a)+7d\le0,
$$

$$
\begin{aligned}
f(y,a)&=8+\frac2a+2a+\frac{a^2}y+\frac{2a}{y^2}
 +\left(4+\frac{2y}a+\frac{2a}y\right)s-y-\frac4y,\\
g(y,a)&=\frac{(y-2)^2}a+\frac{(a-2)^2}y-\frac4a-\frac4y-5y+8+3a.
\end{aligned}
$$

<a name="row"></a>

## 一行证书怎样验证？

每行只给出有理数 $A,B,m$。例如 [`Patterns.Density.Peak.lower55`](Patterns/PeakRows47.lean) 取

$$
(A,B,m)=(12.412908656,\ 0.844715693,\ 1.056968748).
$$

令 $r=1-A/p$，$t=r^p$，$u=y-A$，$v=a-B$。试探点无需恰好可行，也无需精确求出驻点。[`Patterns.Density.Peak.support_le`](Patterns/PeakSupport.lean) 给出

$$
\begin{aligned}
z_0&=p^2\frac B{A(A-B)^2}r^{2-p},\\
\log(z/z_0)&\ge L=1-\frac Ba+1-\frac yA+2\left(1-\frac{y-a}{A-B}\right)\\
&\qquad +(p-2)\left(\frac u{p-A}+\frac{u^2}{4p^2}\right)-2.00001q.
\end{aligned}
$$

其中 $u^2$ 的正项来自[对平方根用对数切线](Patterns/PeakLog.lean)。令 $J=L+m(f+qg)$。由 $m\ge0.95$ 得 $L\ge J+5.89d$。记 $J_0=mf(A,B)+t(mg(A,B)-2.00001)$。

[`Patterns.Density.Peak.base_support`](Patterns/PeakSquare.lean) 和 [`Patterns.Density.Peak.tail_support`](Patterns/PeakSquare.lean) 使用 $b^2/a$ 的支撑平面及倒数的精确二阶余项。由 [`Patterns.Density.Peak.nearby`](Patterns/PeakTail.lean) 与 [`Patterns.Density.Peak.at_anchor`](Patterns/PeakTail.lean)，$|q-t|\le0.000003|u|$，且 $q\ge t-(t/r)u$。把这些不等式代入 [`Patterns.Density.Peak.step`](Patterns/PeakError.lean)，得到

$$
J\ge J_0+\alpha u+\beta v+Y u^2+V v^2-C|u||v|.
$$

[各系数](Patterns/PeakTerms.lean)都是试探数据的有理函数。这些数据须通过下列检验以及[其余符号和范围条件](Patterns/PeakCertificate.lean)。

$$
|\alpha|,|\beta|\le10^{-8},\qquad
Y\ge0.0005+C^2/4,\qquad V\ge1.05.
$$

由 [`Patterns.Density.Peak.complete`](Patterns/PeakQuadratic.lean) 配平方可知 $J\ge J_0-10^{-12}$，故

$$
z\ge z_0(1+J_0-10^{-12})\,\exp(5.89d).
$$

**最后一次比较。** [`Patterns.Density.Peak.certify`](Patterns/PeakCertificate.lean) 要求 $z_0(1+J_0-10^{-12})$ 严格大于所报下界。[逐行检验](Patterns/PeakArithmetic.lean)在 Lean 中化简有理数，不依赖产生试探点的程序。即使选择试探点时有舍入，只要行内全部不等式成立，就覆盖所有实数半径。

[37–46](Patterns/PeakRows37.lean) · [47–55](Patterns/PeakRows47.lean) · [56–64](Patterns/PeakRows56.lean) · [65–74](Patterns/PeakRows65.lean) · [排序定理](Patterns/PeakOrder.lean) · [回归用例](PeakTest.lean)
