# 最优序列、任意串长子集与权重区间

[统一定理](envelope.md) · [精确端点](envelope-endpoint.md) · [有限串长切换](envelope-steps.md) · [逐行选择](open-length.md) · [计算器](sharp_bound.py)

**Extremizing sequences.** Allow any nonempty closed activity interval in $[0,9/2]$ and retain any unbounded set of positive word lengths. The sharp bound depends only on the upper activity endpoint. Except for one explicitly classified case it also ignores the length restriction. In that case only two neighbors in the retained set need to be tested, and the minimizers still switch infinitely often.

采用[两项公式](envelope-exact.md) (1)，固定整数 $P,K\ge1$ 及 $0\le l\le u\le9/2$。允许所有 $p\ge P$、四个方向、$l\le z\le u$、$k\ge K$。串长 $n$ 属于任意给定的无界正整数集 $\mathcal N$，只取中心权重为正的位置。记
$$
 D=D(P,u,K),\quad j=\min\{i\ge K:i\text{ 奇}\},\quad
 Q_i=(i+1)/(i+2),\quad
 B_j=Q_j(1-(j+1)u^j/C_j^2).
$$
列极限的下确界是 $D=\min(Q_K,B_j)$。定义 $\zeta=4.413436023838113\ldots$ 为 $4z^4-10z^3-30z^2-16z-3$ 的正根。下文只把 **$P=1,\ K\in\{2,3\},\ u>\zeta$** 称为例外。

**比较范围。** 先证明有限位置和列极限的严格分离，再考察任意无界保留集。等间距并非假设。关于稀疏子集的渐近式仍是解析结果。[命题、来源与验证范围](../../../CONTRIBUTIONS.zh-CN.md#subsets)

## 1. 何时取等，何时逼近

**通常情形。** 除例外外，下确界等于 $D$，严格不取等。对任意一列允许参数，$G_{n,k}\to D$ 当且仅当 $n\to\infty$，最终都是方向 IV（$10$ 配 $1^a0^b$），而且满足以下分类。

* 当 $u=0$，最终 $k=K$ 且 $p/n\to0$。
* 当 $u>0$，最终每一项都属于下表中允许的列。最后一栏的要求沿该列的所有项成立，出现有限次的列无须检查极限。

| 列 | 允许条件 | 逼近要求 |
|---|---|---|
| 奇数 $k=j$ | $B_j=D$ | 最终 $p=P$，且 $z\to u$ |
| 偶数 $k=K$ | $Q_K=D$ 且 $K$ 偶 | $z/p^2\to0$ 且 $p/n\to0$ |

两候选打平时可以交替。如果 $l>0$，第二行恰好要求 $p\to\infty,\ p=o(n)$。因此在 $l>0,\ Q_K<B_j$ 时，即使允许任意方向，固定一个有限模式长度也不能逼近最优值。

**例外情形。** 只取 $10$ 配 $100$ 或 $110$、$k=3$、$z=u$。令 $a=6+\lceil X(u)\rceil$，其中 $X$ 是[相邻差六次式的正根](envelope-steps.md)。取下列两个候选中确实存在的串长，
$$
 n_-=\max(\mathcal N\cap[6,a]),\qquad
 n_+=\min(\mathcal N\cap(a,\infty)).
$$
两处的 $G$ 取较小值就是**达到的最小值**，严格低于 $D$。记取到它的串长集合为 $S$，两处打平时都列入。所有最小点恰为上述模式、分数、权重和 $n\in S$。一列参数逼近最小值当且仅当最终只取上述模式与分数、$n\in S$，并且 $z\to u$。两个拆分可以交替。

尤其 $\mathcal N=\{n\ge N\}$ 时，取所有原最优串长 $m$，把各自换为 $\max(N,m)$ 再去重即可。因为相邻差从负转正，中间至多有一个零。这个结论包含并列和任意小的权重，见[从字面计数出发的 Lean 定理](../Lean/Patterns/EndpointTail.lean) `third_tail`，其中比较上端 $u>\zeta$ 与任意 $0\le z\le u$。例如 $u=9/2$ 时不加限制取 283，删去 $n<1000$ 取 1000，只留偶数则取 282。等差数列 $n=N+di$ 可用 `sharp_bound.py 1 3 9/2 --min-word 2 --stride 2` 之类的命令计算。

## 2. 通常情形中先筛掉方向与列

通常情形的两种逼近均可在 $\mathcal N$ 内取 $z=u$。[精确端点定理](envelope-endpoint.md)给出 $D\le g_k<G$，只有 $P=1,K=1,u>\zeta$ 时须单独排除 IV、$p=1,k=3,z>\zeta$，该列 $G>-4$ 而 $D<-5$。故 $g_k\to D$ 必要。固定列公式中的两根比在 $0\le z/p^2\le9/2$ 上一致小于 1，故 $k\to\infty$ 时 $g_k\to1$ 一致成立。也可用递推 $A_{r+2}\ge(p^2+z)A_r$ 逐步估计行列式与质量平方之比，每两步至多乘 $(9/11)^2$。而 $D\le Q_K<1$，因此只需分析有界列号，可固定 $k$ 及方向取子列。

若 $r=k+\rho$ 奇且方向不是 IV，[精确公式证明](envelope-exact.md)第 2 节的
$1-ra\ge Q_r(1-(r+1)a)$ 至少留出 $1/(r+2)$ 的差距。若 $r$ 偶且方向不是 IV，有 $g_k\ge Q_k$。只能检查 $k=K,\ g_k\to Q_K=D$。当 $p\to\infty$ 时这三个方向都有 $g_k\to1$，所以固定 $p$，令 $z$ 收敛，必须在极限参数达到 $Q_k$。

检查同一证明中的平方估计。达到 $Q_k$ 必须 $\epsilon=1,\ \Delta_r<0,\ k=r=2h$ 且 $z>0$。$p>1$ 时用 $p A_{2h-1}\ge A_{2h-1}$ 已有严格性，$h>1$ 时 $A_{2h-1}>z^{h-1}(p+1)$，也严格。只剩 $p=1,\ h=1$，平方为零迫使 $z=2/3$。此时必有 $P=1,\ K=2,\ u\ge2/3$，但 $B_3$ 至多为 $u=2/3$ 时的
$\frac45(1-4(2/3)^3/(1+4/3)^2)<3/4$，矛盾。

于是最终都是 IV。该方向的 $g_k=Q_k(1+(-1)^k(k+1)L_k(t))$，其中 $t=z/p^2$，$L_k(t)=t^k/A_k(t)^2$，$A_0=A_1=1,\ A_{i+2}=A_{i+1}+t A_i$。$L_k$ 严格递增，因为 $kA_k-2t A_k'$ 各系数非负且常数为 $k$。偶数列只可能为 $K$ 且必须 $t\to0$。在奇数列上，$g_{k+2}>g_k$。事实上，奇数 $k$ 和 $1\le v\le(k+1)/2$ 满足
$$
 \frac{[t^v]A_{k+2}}{[t^{v-1}]A_k}
 =\frac{\binom{k+2-v}{v}}{\binom{k+1-v}{v-1}}
 =\frac{k+2-v}{v}\ge\frac{k+3}{k+1}.
$$
故 $A_{k+2}\ge\frac{k+3}{k+1}tA_k$。对 $t>0$，被减掉的正项每两步至多乘 $(k+2)/(k+4)<1$。$t=0$ 时直接用 $Q_k$ 递增。故奇数列只可能为 $j$，且 $t\to u/P^2$。$u>0$ 时整数性迫使最终 $p=P$，$u=0$ 时只可能 $k=K$。

## 3. 排除有界串长，包括消失的支撑

若 $n$ 有界，固定一组 $n,k$，$p\ge n$ 时额外模式不会命中，故只需有界多个参数 $p$。对 $p\ge2$，无双格项在每个支持位置都为正，可取权重的收敛子列，连续性和有限严格性排除逼近。对 $p=1$ 也一样，唯一需要另查的情形是 $z\downarrow0$ 且 $b_{n,k}$ 在零权重处消失。此时 $k$ 必为偶数且 $D=Q_k$，因为奇数列若 $u>0$ 必须 $z\to u$，而 $u=0$ 的序列本来就要求中心在零权重处有正支撑。

由[生成函数](density-shape.md)对 $p=1$、IV 展开，
$$
 b_{n,k}=\sum_{i=0}^{\lfloor k/2\rfloor}
   \binom{k-i}i z^i\binom{n-k+i}{k+1}.
$$
取消失阶 $i=2k+1-n>0$。右邻列若为零则 $G=k+1$。若右邻列存在，左右两列的消失阶分别为 $\max(0,i-2),i+2$。$i=1$ 时相邻乘积比趋于零。$i\ge2$ 时令 $m=k-i$，该比值趋于
$$
 \frac{\binom{m+1}{i-2}\binom{m-1}{i+2}}{\binom mi^2}
 =\frac{m+1}{m}\frac{i(i-1)}{(i+1)(i+2)}
   \frac{(m-i)(m-i-1)(m-i-2)}{(m-i+1)(m-i+2)(m-i+3)}
 <\frac{k+1}{k+2}.
$$
最后用 $m\ge i+3$。所以极限严格高于 $Q_k$，证得 $n\to\infty$ 必要。

## 4. 串长和模式长度的相对速度

当 $p/n$ 不趋于零，截短至 $\min(p,n)$ 后可沿子列使比值趋于 $c\in(0,1]$。此时原参数 $p\to\infty$，所以必有 $D=Q_k$。由[原方向 IV 的积分严格界](open-length.md)第 3 节，相邻乘积比的极限严格低于 $(k+1)/(k+2)$，矛盾。反之，$p=o(n)$ 时同页第 4 节一致给出 $G=g_k+O_k(p/n)$。代入第 2 节的充要极限即得结论。这里积分估计和展开可用于任意固定有界权重区间，双格项的有限和只改变常数，$A_k(t)\ge1$ 保证展开分母不消失。

**逐行推论。** 通常情形下， 其他三个方向及其余列与 $D$ 存在固定正间隔。对每个充分大的 $n$，方向 IV 可以用落在允许分支上的参数逼近 $D$。因此[偶数截断逐行选择定理](open-length.md)的全部选择及取整规律，在允许四种方向时保持成立。对奇数截断 $K$ 且 $u>0$，充分大 $n$ 时唯一选择为 IV、$k=K,p=P,z=u$（拆分任意）。这是因为逼近先迫使 $p=P,z\to u$，固定 $p$ 时 $G$ 的权重导数收敛到 $g_K'(z)<0$，见同页第 4 节。$u=0$ 时充分大 $n$ 也取 $p=P$。此时 $G=Q_K+(K+1-Q_K)(p+2)/n+O_K(p^2/n^2)$，任何无界的 $p=o(n)$ 都更差，余下有界整数直接比较一次项即可。

## 5. 例外情形的证明

除 IV、$p=1,k=3$ 外，所有允许位置的下界至少为 $D$。确实，[精确端点证明](envelope-endpoint.md)在其余每一列给出 $G>g_k\ge D$，对较小的 $z$ 也成立。该例外列在 $z=u$ 时最终严格递增趋于 $D$，故在任何无界子集上都有某个有限值严格低于 $D$。固定 $z=u$ 的最小值规则随即来自[相邻差的符号](envelope-steps.md)。$n<6$ 没有支撑，$n=6$ 有支撑时 $G=4$。

**权重的严格单调性。** 当 $n\ge7$ 时，这一列的 $G$ 在整条非负权重轴上严格下降。令 $x=n-6,\ y=x-1,\ a=2x+8,\ c=(x+3)(x+4)(x+5)$，记
$$
 S(z)=x+az,\qquad
 T(z)=((x+5)z+x+2)\big((x+3)(x+4)z^2+3(x-1)(x+3)z+(x-1)(x-2)\big).
$$
由字面计数，$G=4-16x(x+4)T(z)/(5(x+1)(x+2)(x+3)S(z)^2)$。对 $t>z\ge0$ 直接展开，
$$
\begin{aligned}
 \frac{T(t)S(z)^2-T(z)S(t)^2}{t-z}
 & =x(2y^3+28y^2+90y)\\
 &\quad +(t+z)(2y^4+39y^3+260y^2+539y+60)\\
 &\quad +tza(2y^2+58y+120)\\
 &\quad +c\big(x^2(t^2+tz+z^2)+2xatz(t+z)+a^2t^2z^2\big)>0.
\end{aligned}
$$
这也证明 $n\ge7$ 时零权重处有支撑，且只有取上端 $u$ 才可能取等。[Lean 定理](../Lean/Patterns/EndpointWeight.lean) `third_strict_anti` 允许两个权重的拆分不同。

若 $G$ 趋于最小值，最终必在这一列。串长若有趋于无穷的子列，沿该子列用 $z=u$ 作下界，极限至少为 $D$，矛盾。余下串长有界，严格单调性、连续性和有限性恰给出第 1 节的充要条件。反向由有限个连续函数在上端取相同的值即得。

## 6. 删去任意串长后仍有无穷次切换

在 $\zeta<u\le9/2$ 内，**任意无界集合 $\mathcal N$ 中每个至少为 283 的成员都会在一个开区间上独自最优**。当 $u$ 降向 $\zeta$ 时，最优串长按从小到大的顺序逐个经过这些成员。两个相邻保留长度各自胜出的区间恰在一个切换点相接，那里二者并列，最优值不可微。这里相邻指在 $\mathcal N$ 内相邻，两数之差可以任意大。

第一句直接来自全体串长上的结论。其余结论还须排除同一对候选反复切换。对 $6\le b<d$ 写 $G_d-G_b$ 为从 $b$ 到 $d-1$ 的相邻差之和。由[相邻差公式](envelope-steps.md) (1)、(2)，各项有如下形式，$x=n-6$，
$$
 G_{n+1}-G_n=L(z)w_x(z)R_x(z),\qquad
 R_x=x^6-\sum_{i=0}^5(c_i/L)x^i,\quad
 w_x=\frac{16}{5(x+1)(x+2)(x+3)(x+4)S_x(z)^2 S_{x+1}(z)^2}.
$$
这里 $z>\zeta$，$L=(2z+1)F(z)>0$，$S_x(z)=x+(2x+8)z$。每个 $R_x$ 对权重有严格正导数。给定权重时，随 $x$ 增加其符号先负后正，至多有一个零。而
$$
 (\log w_x)'=-\frac2{z+x/(2x+8)}-\frac2{z+(x+1)/(2x+10)}
$$
随 $x$ 严格增加。因而当 $\sum w_x R_x=0$ 时，
$$
 \sum w'_x R_x=\sum w_x R_x\big((\log w_x)'-\lambda\big)\ge0,
$$
其中 $\lambda$ 取在负项和正项的对数导数之间，若全为零则任取。因此 $G_d-G_b$ 在每个零点的导数都严格为正，两条曲线至多相交一次。

任意相邻的两个保留长度 $283\le b<d$ 分别有独自胜出的区间，连续性给出唯一交点。相邻差先负后正保证交点处所有 $n<b$ 或 $n>d$ 的值严格更大。交点附近只需比较这两条曲线，因为无约束最小点在二者之间，边界处的相邻并列也不影响这个局部结论。由严格导数得到不可微。切换点只能聚到 $\zeta$，因为 $X(z)$ 在与 $\zeta$ 分开的闭区间上有界。由此，哪怕只保留平方数、素数或二的幂，最优值随权重的函数仍[不是半代数函数](envelope-steps.md)。

## 7. 哪些删法保留二次渐近式？

令 $\Gamma_{\mathcal N}(u)$ 为例外情形的下确界。记 $n_i$ 为保留集合从 283 起的递增枚举，$x_i=n_i-6$，定义相邻长度的最大渐近比
$$
 \rho=\limsup_{i\to\infty} x_{i+1}/x_i\in[1,\infty].
$$
写 $\varepsilon=u-\zeta>0$，令
$$
 A=\frac{c_5(\zeta)}{L'(\zeta)},\qquad
 B=\frac{8L'(\zeta)^2}{5(2\zeta+1)^4c_5(\zeta)}.
$$
它们正是[全部串长的两个常数](envelope-steps.md)。则
$$
 \boxed{\quad
 \limsup_{\varepsilon\downarrow0}\frac{D-\Gamma_{\mathcal N}(u)}{B\varepsilon^2}=1,
 \qquad
 \liminf_{\varepsilon\downarrow0}\frac{D-\Gamma_{\mathcal N}(u)}{B\varepsilon^2}
        =\frac{4\rho}{(1+\rho)^2} .\quad}                                      \tag{1}
$$
$\rho=\infty$ 时右端取零。因此**保留原来的二次等价式恰当且仅当 $n_{i+1}/n_i\to1$**。等差数列和平方数保留原式，只取二的幂时下极限为 $8/9$，只取阶乘时下极限为零。事实上 (1) 两端之间的每个实数都是聚点。

**证明。** 把 $s=1/(n-6)$ 看成实变量，记 $f(s,u)=G_n(u)-D(u)$，其中 $D(u)=\frac45(1-4u^3/(1+2u)^2)$。第 5 节的有理式在 $(0,\zeta)$ 附近解析，且 $f(0,u)=0$。由[相邻差公式](envelope-steps.md)比较 $s^2,s^3$ 的系数，得到
$$
 f_s(0,u)=-\frac{16L(u)}{5(2u+1)^4},\qquad
 \tfrac12 f_{ss}(0,\zeta)=\frac{8c_5(\zeta)}{5(2\zeta+1)^4}=BA^2 .
$$
确实，相邻差就是 $f(s/(1+s),u)-f(s,u)$，在 $u=\zeta$ 处一次项消去。于是
$$
 f(s,u)=B\big((As-\varepsilon)^2-\varepsilon^2\big)
          +O\big(s(\varepsilon+s)^2\big).
$$
当 $\varepsilon\downarrow0$ 时最优串长必趋于无穷，因为极限权重处每个有限位置严格高于 $D$，在其右边又总能严格低于 $D$。最小点必须有 $s=O(\varepsilon)$，否则沿 $s/\varepsilon\to\infty$ 的子列上式为正。另一方面，集合 $\mathcal S=\{1/x_i:i\ge1\}$ 中距 $t=\varepsilon/A$ 最近的点也满足 $s<2t$，因为其中有任意小的正数。分别代入实际最小点和这个最近点，两边夹得
$$
 \frac{D-\Gamma_{\mathcal N}(u)}{B\varepsilon^2}
     =1-\frac{\operatorname{dist}(t,\mathcal S)^2}{t^2}+O(\varepsilon).
$$
在相邻两点 $1/x_{i+1},1/x_i$ 的闭区间上，相对距离在端点为零，在中点最大，恰为 $(x_{i+1}-x_i)/(x_{i+1}+x_i)$。取极限即得 (1) 及整段聚点结论。

**切换权重。** 设 $u_i$ 是 $n_i,n_{i+1}$ 打平的权重，则
$$
 u_i-\zeta=\frac A2\left(\frac1{x_i}+\frac1{x_{i+1}}\right)+O(x_i^{-2}).
$$
这里不要求间距有界。把 $f(s,u)-f(s',u)$ 除以 $s-s'$，所得函数在 $s=s'$ 也解析，首项为 $BA^2(s+s')-2BA\varepsilon$，余项 $O((s+s'+\varepsilon)^2)$。在零点附近解出 $\varepsilon$ 即得。这个推导避免了在两个串长非常接近时直接相减造成的误差放大。
