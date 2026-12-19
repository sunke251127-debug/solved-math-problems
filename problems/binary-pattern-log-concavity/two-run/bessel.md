# 无限参考与离散 Bessel 权重的卷积分类

**范围。** 本页回答 [Yu（2010）式 (2.9)](https://arxiv.org/pdf/1010.2043#page=8) 的特定双参考问题。共同参考的全区间等比检验可以用 [Krasikov（2004）定理 4 和式 (14)](https://arxiv.org/pdf/math/0401299#page=4)。等参考时 $\beta_2-\beta_1=(2a-3)/(4(2a+1)(2a+3))$ 已显示阈值。两个不同参考的匹配由第 4 节的低阶条件均值短算得到。任意输入的分类还需第 2 节的有限延拓与[同时去掉两侧截断](tilts.md)。见[单侧推论与双侧判别之别](review.zh-CN.md#r3)。任意参考序列的充要条件不在本页结论内。[逐项对照](../../../CONTRIBUTIONS.zh-CN.md#turan)

## 1. 完整结论

对 $i\ge0$，设 $(a)_0=1$、$(a)_i=a(a+1)\cdots(a+i-1)$。定义

$$
B_i(a,t)=\frac{t^i}{i!(a)_i},\qquad a,t>0.
$$

归一后这是阶数 $a-1$、尺度 $2\sqrt{t}$ 的离散 Bessel 分布。沿用[相对对数凹](tilts.md)的记号，$\mathcal L(F)$ 中的序列可以写成 $F_i u_i$，其中 $u$ 非负、对数凹且正支撑无空档。允许支撑向右无界、有限截断和单点支撑。所有卷积都是逐项有限和。

**定理 1**　设 $F=B(a,t)$、$G=B(b,s)$。则

$$
\boxed{\quad\mathcal L(F)*\mathcal L(G)\subseteq\mathcal L(F*G)
\iff a=b\ge\tfrac32\ \text{且}\ t=s.\quad} \tag{1}
$$

在 $a=b,\ t=s$ 时，全部列、全部输入的保持性等价于只检查一组输入的第 2 列。令 $z=6/(2a+3)$，取 $f_i=F_i z^i$、$g_i=G_i$，只需检查 $(f*g)_i/(F*G)_i$ 在 $i=1,2,3$ 上的对数凹不等式。若 $a<3/2$，这三项严格违反该不等式。

**定理 2**　加入 Poisson 边界。令 $W_0=1$，对 $x>0,0\le d<1$ 定义

$$
W_{i+1}(x,d)=W_i(x,d)\frac{x(1-d)}{(i+1)(1-d+id)}.
$$

对 $F=W(x,d)$、$G=W(y,e)$，保持性成立恰好在下列两种情形。

- $d=e=0$，此时 $W_i=x^i/i!$，两边尺度可以不同。
- $0<d=e\le2/5$ 且 $x=y$。

因为 $d>0$ 时 $W(x,d)=B((1-d)/d,x(1-d)/d)$，这同时给出 (1)。参考序列整体乘正常数不影响结论。

## 2. 从有限参考延伸到无限参考

设 $F_i>0$，$q_i=F_{i+1}/F_i$，$p_0=0$，$p_{i+1}=1/q_i$。如果 $p,q$ 均离散凸，$p$ 严格增加，$q$ 严格下降。对 $G$ 作同样假设。则[有限单参数判别](tilts.md)在所有正列依然成立。

关键是保留任意前 $K+3$ 项的同时构造满足条件的有限参考。直接补零可能破坏终点凸性。保留 $q_0,\ldots,q_{K+1}$，从 $q_K$ 沿斜率 $q_{K+1}-q_K<0$ 延长，在第一个非正位置 $M$ 改成零并终止。这样正向比值仍凸。在新加入的正比值区间内，三个相邻项等差，其倒数凸，与原来的最后两个正比值相接。所以反向条件也成立。按新比值重建序列并在 $M$ 以后补零，它与 $F$ 在 $0,\ldots,K+2$ 完全一致。

对另一参考同样延拓。将两输入的乘数分别截断到得到的有限区间，保留了第 $K,K+1,K+2$ 项卷积和三项单参数多项式。应用有限判别即得无限版本，无需交换无穷和与极限。

对 $F=B(a,1)$，
$$
p_i=i(i+a-1),\qquad q_i=\frac1{(i+1)(i+a)}.
$$
前者二阶差为 2，后者为两个正、递减、凸序列的乘积，也凸。因此任意 $a>0$ 均能使用上述化简。

## 3. 单参数递推与阈值

先取 $F=G=B(a,1)$。两侧同时乘一个等比因子不改变保持性。令

$$
P_j(z)=\sum_{i=0}^j F_iF_{j-i}z^i,\qquad H_j=P_j(1),\qquad V_j=P_j(z)/H_j.
$$

有 $V_0=1, V_1=(1+z)/2$，且对 $j\ge1$，

$$
V_{j+1}=\frac{1+z}{2}V_j-\beta_j(1-z)^2V_{j-1},
$$

$$
\beta_1=\frac1{4(2a+1)},\qquad
\beta_j=\frac{j(j+2a-2)}{4(2j+2a-3)(2j+2a-1)}\quad(j\ge2). \tag{2}
$$

单列 $\beta_1$ 是为了覆盖 $a=1/2$。下面给出不依赖特殊函数的验证。写 $D_i=i(i+a-1)$，$A_l=l(a+l-2)(a+l-1)(2a+l-2)$，$C_l=(a+l-2)(2a+2l-3)$。把

$$
A_l+D_iD_{i-1}-2D_iD_j+D_jD_{j-1}=C_l(D_i+D_j),\qquad i+j=l
$$

展开即得恒等式。乘 $F_iF_jz^i$ 求和并使用 $D_iF_i=F_{i-1}$（$i>0$），得
$$
A_lP_l+(1-z)^2P_{l-2}=C_l(1+z)P_{l-1},\quad l\ge2.
$$
在 $z=1$ 处先得到 $A_lH_l=2C_lH_{l-1}$，再除以 $A_lH_l$ 即得 (2)。

记 $T_j=V_j^2-V_{j-1}V_{j+1}$。这里可以精确识别经典工具。对 $z\ne1$，令 $x=(1+z)/(2(1-z))$，$p_j(x)=V_j(z)/(1-z)^j$。则 $p_0=1,p_1=x$ 且 $p_{j+1}=xp_j-\beta_jp_{j-1}$，与 Krasikov 的式 (5) 相同。若用参数 $(a-1,a-1)$ 的首一 Jacobi 多项式 $\widehat P_j$，须写 $p_j(x)=2^{-j}\widehat P_j(2x)$，见[归一化及一次项更正](PRIOR_ART.md#correction)。定理 4 的非减条件在此恰为 $a\ge3/2$。由其式 (14) 还原因子 $(1-z)^{2j+2}$，或直接展开递推式，得到
$$
T_1=\beta_1(1-z)^2,\qquad
T_{j+1}=(1-z)^2\big((\beta_{j+1}-\beta_j)V_j^2+\beta_j T_j\big).
$$
当 $a\ge3/2$ 时，$\beta_j$ 非减。首差为 $(2a-3)/(4(2a+1)(2a+3))$，对 $j\ge2$ 有
$$
\beta_{j+1}-\beta_j=
\frac{(2a-1)(2a-3)}{4(2j+2a-3)(2j+2a-1)(2j+2a+1)}.
$$
因此 $z\ne1$ 时所有 $T_j$ 严格为正，$z=1$ 时全为零。这里的严格性只指全区间等比检验。第 2 节把非严格结论传给全部输入乘数。在 $a=3/2$ 恰有 $\beta_j=1/16$ 和 $T_j=((1-z)^2/16)^j$。

若 $0<a<3/2$，
$$
16(2a+1)^2(2a+3)T_2
=(1-z)^2\left((2a-3)(2a+1)(1+z)^2+(2a+3)(1-z)^2\right).
$$
取 $z=6/(2a+3)>1$。用 $(2a+3)(1-z)=2a-3$，括号内的符号等于 $2a-3$ 的符号，故 $T_2<0$。这就证明了同一参考下的充要条件，并给出明确反例。

## 4. 两个参考为何必须匹配

条件均值的[必要性证明](tilts.md)只用了正的等差乘数 $1+u i$。无限支撑时同样成立，且 $\mu_0=0$，所以 $\mu_k=k\mu_1$。在定理 2 中 $F_1=x,G_1=y$，令
$$
L_k=(x+y)\sum_{i=0}^k i F_iG_{k-i}-kx(F*G)_k.
$$
必有 $L_k=0$。代入 $W_2=x^2(1-d)/2,\ W_3=x^3(1-d)^2/(6(1+d))$ 得
$$
L_2=xy(ye-xd),\qquad
L_3-(x+y)L_2=2xy\left(\frac{(xd)^2}{1+d}-\frac{(ye)^2}{1+e}\right).
$$
若 $xd=ye=0$，则 $d=e=0$。否则必须 $d=e>0$ 且 $x=y$，回到第 3 节。Poisson 情形直接用 $P_j(z)=(xz+y)^j/j!$，输出商行是等比数列。Poisson 的正反比值满足第 2 节的假设，因此全部输入也成立。

## 5. 与模式计数和已有工作的联系

固定以 1 结尾，单独统计 $10$ 或 $01$，计数分别为 $\binom{n}{2i+1}$ 和 $\binom{n}{2i}$。固定列并按 $n$ 的相应幂缩放，极限参考为 $1/(2i+1)!=B_i(3/2,1/4)$ 和 $1/(2i)!=B_i(1/2,1/4)$。这两种参考分别在分界点上和分界点以下。有限串的具体最优界需要另外论证。

离散 Bessel 分布本身、Jacobi 多项式的递推、单调递推系数的 Turán 方法和 Poisson 封闭都是已有工作。这里将完整区间的单参数判别与这些结构连接，得到对任意相对对数凹乘数的分类。详见[文献对照](PRIOR_ART.md)。

| 内容 | Lean 4.28.0 |
|---|---|
| 有限延拓和无限判别 | [相邻比](../Lean/Patterns/TiltRatios.lean)、[直线延长](../Lean/Patterns/TiltTail.lean)、[无限判别](../Lean/Patterns/TiltInfinite.lean) |
| 分界点 | [权重](../Lean/Patterns/BesselBase.lean)、[对角恒等式](../Lean/Patterns/BesselRecurrence.lean)、[归一化](../Lean/Patterns/BesselNormalize.lean)、[系数差](../Lean/Patterns/BesselJacobi.lean)、[Turán 递推](../Lean/Patterns/BesselTuran.lean)、[反例与充要条件](../Lean/Patterns/BesselThreshold.lean) |
| 双参数分类 | [条件均值](../Lean/Patterns/TiltInfiniteMean.lean)、[二次比值](../Lean/Patterns/BesselRates.lean)、[Poisson 边界](../Lean/Patterns/BesselPoisson.lean)、[刚性](../Lean/Patterns/BesselMixed.lean)、[独立参数](../Lean/Patterns/BesselPair.lean) |

Lean 的 jacobi 与 turan 均从 0 编号，对应本文 $\beta_1,T_1$。[独立 Lean 测试](../Lean/BesselTest.lean)包含阈值等号、严格反例和不同尺度。[有理数核对](verify_bessel.py)独立比较 1,904 个行列式、320 个有限延拓和 4,900 对不同参数组合。
