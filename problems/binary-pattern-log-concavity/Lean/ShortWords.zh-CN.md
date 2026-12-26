# 最短失效串与恢复点

[English](ShortWords.md) · [模型与参照](Axis.zh-CN.md#model) · [两张有限表](FiniteAxis.zh-CN.md) · [Lean 导航](README.md#critical)

**短串定理。** 取任意正整数 $P,K$，任意权重 $z\ge0$。若某个中心计数为正且 $G<D$，称该观测失效。以下结果由 Lean 内核核验，覆盖四个方向、全部允许的模式拆分和中心得分。

| 串长 | 全权重结论 | Lean |
|---|---|---|
| $n\le7$ | 没有失效 | [`Patterns.Weighted.FiniteAxis.IntPoly.seven`](Patterns/FiniteAxisEight.lean) |
| $n=8$ | 最短失效串长恰为 8 当且仅当 $P=1,\ K\in\{2,3\},\ z>t$ | [`Patterns.Weighted.FiniteAxis.shortest_eight`](Patterns/FiniteAxisFirst.lean) |
| $n\le15$ | 若某一中心失效，则在每个更大权重它仍然失效 | [`Patterns.Weighted.FiniteAxis.irreversible`](Patterns/FiniteAxisFifteen.lean) |
| $n\ge16$ | 只有这些长度才可能在某个更大的有效权重之前失效 | [`Patterns.Weighted.FiniteAxis.before_valid`](Patterns/FiniteAxisFifteen.lean) |

<a name="onset"></a>

## 1　长度八的临界点

[`Patterns.Weighted.FiniteAxis.IntPoly.first_possible`](Patterns/FiniteAxisEight.lean) 将所有可能失效的八位串归到方向 IV，基本模式为 $10$，额外模式为 $100$ 或 $110$，实际参数 $p=1$，中心得分 $k=3$。三项加权计数为

$$
 b_2=20+35z,\qquad b_3=5+30z,\qquad b_4=3z+6z^2.
$$

系数中 $z^h$ 记录额外模式恰好出现 $h$ 次的串数。比较 $G$ 与奇数参照项，清除正分母后得到 [`Patterns.Weighted.FiniteAxis.eight_odd`](Patterns/FiniteAxisFirst.lean) 中的多项式，去掉正因子 100 得

$$
 F(z)=24z^5-276z^4-502z^3-259z^2-52z-4.
$$

[`Patterns.Weighted.FiniteAxis.quintic_root`](Patterns/FiniteAxisQuintic.lean)、[`Patterns.Weighted.FiniteAxis.quintic_pos_iff`](Patterns/FiniteAxisQuintic.lean)、[`Patterns.Weighted.FiniteAxis.quintic_enclosure`](Patterns/FiniteAxisQuintic.lean) 给出唯一正根 $t$，并证明 $F(z)>0$ 当且仅当 $z>t$。

$$
 \frac{13153526317580972003}{10^{18}} < t <
 \frac{13153526317580972004}{10^{18}}.
$$

在 $z>t$ 时，奇数项已经低于两个截断各自的常数项，故 [`Patterns.Weighted.FiniteAxis.eight_fails`](Patterns/FiniteAxisFirst.lean) 给出严格失效。在 $z=t$ 时这条观测与参照取等，长度不超过八的串仍通过。更长的串可以先失效，故这个 $t$ 只回答长度八的问题。

<a name="kernel"></a>

## 2　内核如何检查整条权重轴

[`Patterns.Weighted.FiniteAxis.shift_sum`](Patterns/FiniteAxisDifference.lean) 用帕斯卡恒等式把 $p$ 项的位移和化成两个计数的差。整数列表存储从常数项开始的系数。[`Patterns.Weighted.FiniteAxis.IntPoly.value_counts`](Patterns/FiniteAxisRows.lean) 证明列表求值等于允许重叠的原始计数。[`Patterns.Weighted.FiniteAxis.IntPoly.value_fib`](Patterns/FiniteAxisFib.lean) 把奇数项中的分母写成原权重的整系数多项式。令 $j$ 为首个不小于 $K$ 的奇数，置

$$
\begin{aligned}
 S &= b_k^2,\qquad H=(k+1)(S-b_{k-1}b_{k+1}),\\
 T_i&=(i+1)S-(i+2)H,\qquad L_j=P^j C_j(z/P^2),\\
 A &= T_K,\qquad B=T_j L_j^2-(j+1)^2 z^j S .
\end{aligned}
$$

[`Patterns.Weighted.FiniteAxis.IntPoly.compare_iff`](Patterns/FiniteAxisOdd.lean) 证明失效当且仅当 $A>0$ 且 $B>0$。若任一多项式各系数非正，就不可能失效。其余情形，若两者系数从低次到高次都能分成先非正、后非负两段，则每个多项式一旦为正便不再减小。[`Patterns.Weighted.FiniteAxis.IntPoly.check_sound`](Patterns/FiniteAxisSign.lean) 用霍纳法归纳证明这一点。这里只需要充分判据，判据未通过时不能据此宣告存在恢复点。

[`Patterns.Weighted.FiniteAxis.IntPoly.verify_sound`](Patterns/FiniteAxisCheck.lean) 将单个观测的检验扩展到[有限参数范围](FiniteAxis.zh-CN.md#box)。[`Patterns.Weighted.FiniteAxis.IntPoly.through_eight`](Patterns/FiniteAxisEight.lean) 还检验方向和得分的限制。[`Patterns.Weighted.FiniteAxis.through_fifteen`](Patterns/FiniteAxisFifteen.lean) 通过 Lean 内核归约完成剩余长度的整数检查。由 [`Patterns.Weighted.FiniteAxis.permanent`](Patterns/FiniteAxisFifteen.lean)，每个不超过 15 的串长上界给出的通过集都是含零初段。[`Patterns.Weighted.FiniteAxis.no_marks`](Patterns/FiniteAxisFifteen.lean) 表明这些短串不能在任何复核表上标记恢复点。

<a name="check"></a>

## 3　复核

[Lean 测试](ShortWordsTest.lean)检查根的两端、等号、两个得分截断，以及 $z=109/8$ 的实际失效。[独立程序](../two-run/critical-function/check_alternation.py)另从逐串计数核对有理数端点。命令从本目录运行。

~~~sh
lake build
lake env lean ShortWordsTest.lean
lake env lean FiniteAxisTest.lean
python3 -B -E -S -X utf8 ../two-run/critical-function/check_alternation.py
~~~
