# 在有限权重附近，最坏串长逐个走过无穷多个整数

[两项公式的最大公共区间](envelope-endpoint.md) · [跨长度统一定理](envelope.md) · [其他位置的分离界](envelope-separation.md) · [有理证书](verify_envelope_steps.py) · [第 3 列的 Lean 证明](../Lean/Patterns/ThresholdSwitches.lean) · [全部串长求解器](verify_envelope_minimum.py)

**An infinite sequence of switches.** Minimize the scaled gap over both base transitions, all extra two-run patterns of length at least three, all word lengths and all scores at least 2 or at least 3. In the interval $4.4\le z\le4.5$ the worst orientation is $10$ with $100$ or $110$, at score 3. Below and at a quartic threshold the infimum is only approached at infinity. Above it every integer word length from 283 onwards is the unique minimizer on some open interval. Switches accumulate at the threshold. The gap is negative throughout this example.

**比较范围。** 本页固定得分 3，改变权重并比较串长。将这一列的无穷次切换提升为跨模式结论，还需[排除其他列](envelope-separation.md)。[右端比值峰位论文](PRIOR_ART.md#rays)固定的是距支撑右端的距离。[命题、来源与验证范围](../../../CONTRIBUTIONS.zh-CN.md#switches)

[单列的局部展开](review.zh-CN.md#r2)与隐函数定理可给出充分大串长依次取胜。下文还要把起点落实到 283，确定全部相邻平局并排除其他串长、模式和列。最小值为负。这里研究极小点随权重的变化。

## 1. 精确结论

固定 $P=1,\ K\in\{2,3\}$。在所有四种方向、额外模式长度至少 3、所有串长、所有 $k\ge K$ 上取下确界 $\Gamma_{1,K}(z)$。取 **$22/5\le z\le9/2$**。令

$$
 \begin{aligned}
 D(z)&=\frac45\left(1-\frac{4z^3}{(1+2z)^2}\right),\\
 F(z)&=4z^4-10z^3-30z^2-16z-3 .
 \end{aligned}
$$

$F$ 只有一个正根 $\zeta$，且

$$
 4.413436023838113<\zeta<4.413436023838114 .
$$

* 若 $z\le\zeta$，则 $\Gamma_{1,K}(z)=D(z)$，在所有有限位置都严格。逼近它当且仅当最终只用 $10$ 配 $100$ 或 $110$、$k=3$，并且 $n\to\infty$。
* 若 $z>\zeta$，则 $\Gamma_{1,K}(z)<D(z)$，且只有上述方向、额外长度和列能取到。下面的六次式给出唯一正实根 $X(z)$。最坏串长为 $6+\lceil X(z)\rceil$。**若 $X(z)$ 恰为整数，下一串长也取等。** 代入原计数即得最优值。
* 当 $z$ 从 $9/2$ 降到 $\zeta$ 时，最坏串长从 283 起，依次为 $283,284,285,\ldots$，不跳过任何整数。每个整数都在某个开区间上独自胜出，切换点恰好相邻两个整数同时胜出。因而最优值作为权重的函数在这个紧区间上有无穷多个不可微点，**不是半代数函数**。

这里的最优值始终为负。该定理比较的是严格对数凹性失效后，反转最强的位置。

| 精确权重 $z$ | 使 $G$ 最小的串长 $n$ |
|---|---:|
| $4.4$ | 仅在 $n\to\infty$ 时逼近 |
| $4.41343602383812$ | 3,534,123,909,962,772 |
| $4.4134361$ | 313,293,239 |
| $4.42$ | 3,642 |
| $4.5$ | 283 |

例如 $\Gamma_{1,K}(9/2)=-125649346850/59373120667$。表中的小数都是指定的有理数。将其中第二个权重先四舍五入再比较会显著改变答案。 [精确端点定理](envelope-endpoint.md)还说明，$\zeta$ 正好是两项公式对所有截断、所有最短额外长度同时成立的最大权重。上方出现反例的结论不需要 $z\le9/2$。

## 2. 全部方向和列为何只剩一个候选

[统一分离界](envelope-separation.md)证明了，除方向 IV、$p=1,k=3$ 外，所有允许位置都有 $G>-2$。这个例外正是基本模式 $10$ 配 $100$ 或 $110$。固定此列令 $n\to\infty$ 的极限为 $D(z)$，由[两项公式](envelope-exact.md)也是全部列极限的下确界。它随 $z$ 严格下降，在 $22/5$ 处已等于 $-122348/60025<-2$。因此剩余比较只需考虑这一列，且任何逼近序列最终都在这一列。

## 3. 一个根决定全部整数

取 $x=n-6\ge0$。原计数为

$$
 b_{n,j}=\sum_{i=0}^{\lfloor j/2\rfloor}\binom{j-i}i z^i
                  \binom{n-j+i}{j+1},\qquad j=2,3,4 .
$$

记 $G_n=G_{n,3}$，令

$$
 \begin{aligned}
 S(x)&=(2z+1)x+8z,\\
 T(x)&=x(x+4)((x+5)z+x+2)\\
 &\quad\cdot\big((x+3)(x+4)z^2+3(x-1)(x+3)z+(x-1)(x-2)\big),\\
 P(x,z)&=(x+4)S(x+1)^2T(x)-(x+1)S(x)^2T(x+1).
 \end{aligned}
$$

此处 $P(x,z)$ 只表示相邻差的分子。直接约分给出

$$
 G_n=4\left(1-\frac{4T(x)}{5(x+1)(x+2)(x+3)S(x)^2}\right),\qquad
 G_{n+1}-G_n=\frac{16P(x,z)}
 {5(x+1)(x+2)(x+3)(x+4)S(x)^2S(x+1)^2} .\tag{1}
$$

写 $L=(2z+1)F$。以下三个多项式事实足以确定全部情形，

$$
 P(x,z)=L(z)x^6-\sum_{i=0}^5 c_i(z)x^i,\qquad
 c_i>0,\qquad L'c_i-Lc_i'>0 .\tag{2}
$$

[精确检查](verify_envelope_steps.py)从 (1) 的定义展开。$P$ 的次数至多为 $(8,5)$，用 $9\times6$ 个整数点作有理插值，最高两次消去。对每个待判正的 $d$ 次多项式 $A$，代入 $z=(44+45t)/(10+10t)$。$(10+10t)^d A(z)$ 的各项系数都严格为正，首尾两项也给出闭区间端点。这同时验证了 $L'>0$。$F$ 的系数只有一次变号，代入给出的两端有严格异号，故 $\zeta$ 唯一。

当 $z\le\zeta$，所有相邻差均为负，故严格下降到 $D(z)$。当 $z>\zeta$，方程等价于

$$
                 1=\sum_{i=0}^5\frac{c_i(z)}{L(z)x^{6-i}} .
$$

右侧关于 $x>0$ 从无穷严格降到零，关于 $z$ 也严格下降。因此有唯一根 $X(z)$，随 $z$ 连续严格下降。相邻差在此根前负、根后正，给出第 1 节的取整规则及严格低于 $D$ 的结论。$\zeta$ 右侧 $X(z)\to\infty$，而 $276<X(9/2)<277$，后者只需代入两个整数。这证明逐次切换。

若 $X(z)=m$ 为正整数，则 $P(m,z)=0$ 且 $\partial_z P(m,z)>0$，因为 (2) 中每个 $c_i/L$ 的导数严格为负。因此取等的两条有理函数在该处导数不同，最优值不可微。实轴上的半代数函数只有有限多个不可微点。例如对图像作[实代数分解](https://www.math.purdue.edu/~sbasu/raag_survey2011.pdf#page=4)，去掉有限多个端点、首项零点和无重因式的判别式零点后，各分支由隐函数定理给出。这就说明[给定权重的有限归约](envelope-effective.md)一般无法替换为对整段权重共用的有限张串长表。

## 4. 切换的累积速度与最优值的损失

由 (2) 可读出

$$
 c_5(z)=-152z^5+568z^4+1578z^3+1108z^2+318z+35,\qquad
 A=\frac{c_5(\zeta)}{L'(\zeta)}=23.86100362\ldots .
$$

令 $z_m$ 是 $6+m$ 与 $7+m$ 两个串长打平的权重，$m\ge277$。将六次式除以 $x^5$ 得 $L(z)X=c_5(z)+O(1/X)$。因此

$$
 X(z)=\frac{A}{z-\zeta}+O(1),\qquad
 z_m=\zeta+\frac{A}{m}+O(m^{-2}),\qquad
 z_m-z_{m+1}\sim A/m^2 .
$$

最后一个等价式由 $L(z)=\sum c_i(z)m^{i-6}$ 的隐函数在 $1/m=0$ 处解析得到。另有

$$
 D(z)-\Gamma_{1,K}(z)
 \sim\frac{8L'(\zeta)^2}{5(2\zeta+1)^4c_5(\zeta)}(z-\zeta)^2
 \qquad (z\downarrow\zeta).
$$

确实从一个最小位置开始把 (1) 累加到无穷。令 $N$ 为该位置的 $n-6$，则 $N=c_5(z)/L(z)+O(1)$。每项除去 $16/(5(2z+1)^4)$ 后为 $L/x^2-c_5/x^3+O(L/x^3+x^{-4})$，误差在根的右邻域一致。和为 $L/N-c_5/(2N^2)+O(N^{-3})$，即得上式。

**只保留部分串长。** 对任何无界串长集合，保留长度中从 283 起的每个数仍在开区间上独自最优，切换依次发生。令相邻长度比的上极限为 $\rho$，则上式左侧除以右侧的上极限为 1，下极限为 $4\rho/(1+\rho)^2$，$\rho=\infty$ 时取零。见[任意子集与二次渐近式](envelope-extremizers.md)第 6、7 节。

## 5. 两条独立复算路线

在本目录运行

```sh
python3 -B -E -S verify_envelope_steps.py
python3 -B -E -S verify_envelope_minimum.py
python3 -B -E -S verify_envelope_minimum.py IV 1 3 4.41343602383812
```

第一条检查分离引理用到的差分、(1)、(2) 以及表中每个有限最优串长前后的严格异号。它还通过逐位读串的自动机独立检查 238,292 个非例外位置。第二条验证通用单列算法。第三条用原二项式和及前向差分独立求解表中最大的串长，不使用上面的六次式。程序的参数依次为方向、$p$、$k$ 和精确权重。

## 6. Lean 证明的范围

从原始单词计数出发，[三个计数与相邻差](../Lean/Patterns/ThresholdWords.lean)给出 (1)，[六次多项式和系数](../Lean/Patterns/ThresholdPolynomial.lean)及[符号](../Lean/Patterns/ThresholdSigns.lean)证明沿串长和权重都至多一次过零。Lean 采用另一种归一化，除以 $z^5$ 后考察 $u=1/z$，各 $c_i(z)/z^5$ 随 $u$ 递增，$L(z)/z^5$ 随 $u$ 递减。

[相邻判据](../Lean/Patterns/ThresholdMinimum.lean)区分唯一最小与相邻取等。[切换定理](../Lean/Patterns/ThresholdSwitches.lean)证明每对相邻串长从 $(283,284)$ 起各有唯一切换点，每个串长从 283 起各有开区间独自取到最小值，并验证表中最大的整数算例。[临界值定理](../Lean/Patterns/ThresholdInfimum.lean)证明四次式非正时下确界为严格列极限，为正时有限取到且低于极限。[测试](../Lean/ThresholdTest.lean)从统一入口导入。

这些 Lean 结论针对方向 IV、$p=1,k=3$ 的全部串长。其余方向、模式和列的统一分离用解析证明和精确证书。不可微性与第 4 节的渐近式也使用解析证明。
