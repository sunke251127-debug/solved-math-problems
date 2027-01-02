# 为什么能略去得分 1 和 2？

[English](LowScores.md) · [模型](Axis.zh-CN.md#model) · [有限表](FiniteAxis.zh-CN.md) · [最短失效串](ShortWords.zh-CN.md) · [Lean 导航](README.md#critical)

**严格比较。** 对任意正整数 $P,K$、任意权重 $z\ge0$，取四个方向中任一允许的有限中心。设实际模式参数 $p\ge P$，中心得分 $k\ge K$，中心计数为正。由 [`Patterns.Weighted.SingleScore.strict`](Patterns/SingleScoreStrict.lean) 和 [`Patterns.Weighted.ScoreTwo.strict`](Patterns/ScoreTwoStrict.lean)，

$$
 k\in\{1,2\} \quad\Longrightarrow\quad G>D(P,z,K).
$$

所以只需从 $k=\max(3,K)$ 开始查找失效或取等。参照仍用原来的 $K$，相邻计数也沿用原行。例如计算 $k=3$ 时必须保留得分 2 的计数。[`Patterns.Weighted.ScoreTwo.score_ge_three`](Patterns/ScoreTwoStrict.lean) 不要求串长或权重有上界。

<a name="infimum"></a>

## 1　下确界和最优串长

记 $V_K$ 为所有允许的有限中心给出的值，$L=\max(3,K)$。记 $D_K=D(P,z,K)$。固定 $P,z$ 后，[`Patterns.Weighted.ScoreTwo.lower_iff`](Patterns/ScoreTwoBounds.lean) 给出不需要事先假定有下界的等价式

$$
 u\le V_K\quad\Longleftrightarrow\quad u\le D_K\ \land\ u\le V_L.
$$

这里 $u\le V$ 指 $u$ 不超过集合中的每个数。正向使用列极限的尖锐性。任一大于参照的数都被某个有限中心严格改进。反向用上述严格比较补回低得分。因此两组值同时有下界或同时无下界。若下确界为实数，由 [`Patterns.Weighted.ScoreTwo.bounded_iff`](Patterns/ScoreTwoBounds.lean)、[`Patterns.Weighted.ScoreTwo.infimum`](Patterns/ScoreTwoBounds.lean) 和 [`Patterns.Weighted.ScoreTwo.glb_two`](Patterns/ScoreTwoOptimal.lean) 得到

$$
 \Gamma_{P,K}(z)=\min\{D_K,\Gamma_{P,L}(z)\},\qquad
 \Gamma_{P,2}(z)=\min\{3/4,\Gamma_{P,3}(z)\}.
$$

[`Patterns.Weighted.ScoreTwo.valid_test`](Patterns/ScoreTwoBounds.lean) 只检查 $D_K\le V_L$。由 [`Patterns.Weighted.ScoreTwo.optimizer_iff`](Patterns/ScoreTwoOptimal.lean)，原问题的有限最优中心恰为截断 $L$ 的有限最优中心中满足 $G\le D_K$ 的那些。若 $\Gamma_{P,L}(z)>D_K$，参照给出原下确界，但没有任何有限串长取到它。若两者相等，是否取到要看截断后的问题。

<a name="same"></a>

## 2　两种截断何时一致？

[`Patterns.Weighted.ScoreTwo.antitone`](Patterns/ScoreTwoCutoffs.lean) 证明 $E(P,3)\subseteq E(P,2)\subseteq E(P,1)$。得分截断 2 和 3 的首个保留奇数相同。权重满足 $z/P^2\ge3/8$ 时，奇数项已经低于 $3/4$，所以两个参照一致，见 [`Patterns.Weighted.ScoreTwo.shared_from`](Patterns/ScoreTwoCutoffs.lean) 和 [`Patterns.Weighted.ScoreTwo.same_test`](Patterns/ScoreTwoCutoffs.lean)。这个充分条件不要求精确求出分支切换点。

当 $P=1$ 时，剩余权重都在已有的严格安全区间 $[0,1]$ 内。因此 [`Patterns.Weighted.ScoreTwo.shortest_equal`](Patterns/ScoreTwoCutoffs.lean) 证明

$$
 E(1,2)=E(1,3).
$$

[`Patterns.Weighted.ScoreTwo.shortest_failure`](Patterns/ScoreTwoOptimal.lean)、[`Patterns.Weighted.ScoreTwo.shortest_first`](Patterns/ScoreTwoOptimal.lean)、[`Patterns.Weighted.ScoreTwo.shortest_contact`](Patterns/ScoreTwoOptimal.lean) 和 [`Patterns.Weighted.ScoreTwo.shortest_optimizer`](Patterns/ScoreTwoOptimal.lean) 进一步逐个中心给出等价。两种截断在每个非负权重有相同的失效中心、最短失效见证、取等中心和最优中心，保留全部并列。下确界可以不同。零权重时两者分别为 $3/4$ 与 $4/5$，都没有有限最优串。

<a name="proof"></a>

## 3　为什么需要两种比较？

写 $a,b,c$ 为相邻三项计数，$b>0$。若 $G\le D_K$，则 $p+2\le n$ 且 $c>0$。得分 1 在四个方向都与实际参数处的第一个奇数项比较。得分 2 在方向 I 的左邻含权重项，需要改与第三个奇数项比较。其余方向直接用常数项。清除正分母后，只需在相应长度范围证明下表中的表达式严格为正。

| 得分 | [方向](../two-run/critical-function/03-window-full.md) | 表达式 | Lean |
|---|---|---|---|
| 1 | I–IV | $2(p^2+z)b^2-3p^2ac$ | [`Patterns.Weighted.SingleScore.determinant_pos`](Patterns/SingleScoreStrict.lean) |
| 2 | I | $(11b^2-15ac)(p^3+2pz)^2+16z^3b^2$ | [`Patterns.Weighted.ScoreTwo.odd`](Patterns/ScoreTwoCompare.lean) |
| 2 | II–IV | $3b^2-4ac$ | [`Patterns.Weighted.ScoreTwo.flat`](Patterns/ScoreTwoCompare.lean) |

[`Patterns.Weighted.SingleScore.words`](Patterns/SingleScoreRows.lean)、[`Patterns.Weighted.ScoreTwo.four`](Patterns/ScoreTwoRows.lean) 和 [`Patterns.Weighted.ScoreTwo.formula_I`](Patterns/ScoreTwoRows.lean) 从原始计数推出二项式公式。扣除方向偏移后，按串长跨过的整倍模式参数分段。得分 2 共用 25 个区域，分别由 [`Patterns.Weighted.ScoreTwo.coverI`](Patterns/ScoreTwoCoverI.lean)、[`Patterns.Weighted.ScoreTwo.coverII`](Patterns/ScoreTwoCover.lean)、[`Patterns.Weighted.ScoreTwo.coverIII`](Patterns/ScoreTwoCover.lean) 和 [`Patterns.Weighted.ScoreTwo.coverIV`](Patterns/ScoreTwoCover.lean) 证明覆盖。在方向 II 的两个区域，[`Patterns.Weighted.ScoreTwo.II_three`](Patterns/ScoreTwoDirTwo.lean) 和 [`Patterns.Weighted.ScoreTwo.II_tail`](Patterns/ScoreTwoDirTwo.lean) 先分离非负平方项。余下部分展开后系数非负且常数项为正。[`Patterns.Weighted.ScoreTwo.comparison_pos`](Patterns/ScoreTwoStrict.lean) 合并各区。

## 4　复核

在本目录运行 [回归测试](LowScoresTest.lean)。[全参数双区间证明稿](../two-run/critical-function/25-axis.md)还使用外部解析估计和区间证书。

~~~sh
lake build Patterns.ScoreTwoOptimal Patterns.FiniteAxisFifteen
lake env lean LowScoresTest.lean
~~~
