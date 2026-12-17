# 长串的统一锐界与最优截断，含 Lean 证明

[四个方向](pattern-families.md)共用同一个条件。设额外模式长度为 $p+2$，其中 $p\ge2$。每次额外命中乘实权重 $z\in[0,1]$，每次基础或额外命中都计一分。保留重叠，串的末位为 1。

| 方向 | 基础与额外方向 | $r$ | $s$ | $N$ | $\epsilon$ |
|---|---|---:|---:|---:|---:|
| I | $10$ 上升 | $k+1$ | $k$ | $n-1$ | 1 |
| II | $01$ 下降 | $k$ | $k$ | $n-1$ | 1 |
| III | $01$ 上升 | $k$ | $k$ | $n$ | 0 |
| IV | $10$ 下降 | $k$ | $k+1$ | $n$ | 0 |

**定理。** 令 $C_0=1,\ C_1=p+\epsilon,\ C_{r+2}=p C_{r+1}+z C_r$，令 $b_k$ 为串长 $n$ 时第 $k$ 列总权重。当 $k\ge1$ 且
$$
 \boxed{N\ge 2p s(s+1)}
$$
时，$b_k>0$，并且
$$
 C_r^2(s+1)b_{k-1}b_{k+1}<s C_{r-1}C_{r+1} b_k^2. \tag{1}
$$
即 $s!b_k/C_r$ 严格对数凹。若按 $s+1$ 或 $k+1$ 放大 $1-b_{k-1}b_{k+1}/b_k^2$，两种放大差均严格超过相应的固定列极限。在包含长度条件的区域内再加任意截断 $k\ge K\ge1$，下确界仍等于第 $K,K+1$ 列极限的较小者。取下确界时，长度条件随当前列变化。

**原方向的例子。** 单位权重、基础模式 $10$、上升的额外模式长 4 时，$p=2$。第一列从 $n=9$ 起属于本定理的范围。此行的前三项为 $3,39,126$，有 $G_{9,1}=2(1-3\cdot126/39^2)>47/49$。原来的[长串证明](长串范围的统一估计.md)要求 $n\ge33$。对于基础模式 $10$ 和上升的任意长度，旧条件是 $n-1\ge4p(k+1)^2$，本页改为 $n-1\ge 2pk(k+1)$。这是足够条件，尚未求最小起点。

**形式化范围。** [RunFamily](../Lean/Patterns/RunFamily.lean)从[字面串定义](../Lean/Patterns/WeightedWords.lean)证明表中四组的支撑、(1)、逐列严格界、截断严格界和精确下确界。[RunOriginal](../Lean/Patterns/RunOriginal.lean)把 I 型单位权重接回原整数计数。原递推 $C_k$ 的下标比这里少一。对所有 $p,n,k$ 的原方向逐列命题，Lean 证明其可归约到
$$
 p\ge2,\quad k\ge1,\qquad
 \max(p+2,2k+3)\le n\le 2pk(k+1)
$$
的整数比较。[第一列定理](first-score.md)进一步把这里的 $k\ge1$ 改为 $k\ge2$，[四位证明](weighted-four.md)再把 $p\ge2$ 改为 $p\ge3$。[统一证明](uniform.md)用插入不等式和带权 Cassini 界处理该范围，已在 [Lean](../Lean/Patterns/StripOriginal.lean) 中闭合原整数命题。

## 1. 同时产生相邻两列

以下证明一般的[加权铺砖不等式](weighted-kernel.md)在所述长度区间的情形。允许 $0\le\epsilon\le1$，相邻两个下标一起增加 1，要求 $r,s\ge1$ 且 $|r-s|\le1$。记
$$
 U=x+\cdots+x^p,\quad Q_0=1,\quad Q_1=U+\epsilon,\quad
 Q_{j+2}=UQ_{j+1}+zx^p Q_j,\qquad
 M(j,l)=\sum_v [x^v]Q_j\binom{N-v}l.
$$
特别地 $C_j=Q_j(1)$，表中 $b_k=M(r,s)$。

置 $X_0=0$。从 $\{0,1,\ldots,p\}$ 以权重 $\epsilon,1,\ldots,1$ 抽取 $D_1$，令 $X_{j+1}=X_j+D_{j+1}$。给定 $X_j,D_{j+1}$ 后，下一步按以下规则抽取。
$$
 q_j=zC_j/C_{j+2},\qquad
 D_{j+2}=\begin{cases}
   p-D_{j+1}&\text{概率 }q_j,\\
   \text{从 }1,\ldots,p\text{ 独立均匀重抽}&\text{概率 }1-q_j.
 \end{cases}
$$
因此反射时 $X_{j+2}=X_j+p$。重抽时利用 $(1-q_j)C_{j+2}=pC_{j+1}$，得到 $\mathbb E x^{X_j}=Q_j(x)/C_j$。又 $C_{j+2}\ge(p^2+z)C_j$ 给出 $q_j\le1/5$。Lean 中的 [E](../Lean/Patterns/RunProcess.lean) 对 $(X_j,D_{j+1})$ 取有限加权和，[marginal](../Lean/Patterns/RunMarginal.lean) 核对与 $M$ 的精确对应。

## 2. 一阶差严格为正

写 $\mu=(p+1)/2$，$\delta_j=\mu-\mathbb E D_{j+1}$。有 $0\le\delta_0\le1/2$，$\delta_{j+1}=q_j(1-\delta_j)$，故 $0\le\delta_j\le1/5$ 对 $j\ge1$ 成立。

由 $p^2 q_{j+1}=z(1-q_j)(1-q_{j+1})$，相邻两式相减给出
$$
 4|q_{j+2}-q_{j+1}|\le |q_{j+1}-q_j|.
$$
故 $(j+3)|q_{j+2}-q_{j+1}|\le1/4$，从 $3/20\le1/4$ 起归纳。结合
$$
 |\delta_{j+2}-\delta_{j+1}|
 \le |q_{j+1}-q_j|+\tfrac15|\delta_{j+1}-\delta_j|
$$
即有 $(j+1)|\delta_{j+1}-\delta_j|\le1/2$。前两步用区间界，此后用 $1/4+(j+3)/(10(j+2))\le1/2$。

定义
$$
 H_{j,l}=X_j+(l+1)D_{j+1}+l,\qquad h_{j,l}=\mathbb E H_{j,l}.
$$
于是
$$
 h_{r,s}-h_{r-1,s-1}
 = p+2-2\delta_r+(s-1)(\delta_{r-1}-\delta_r)\ge p+1, \tag{2}
$$
因为 $s-1\le r$。见[均值](../Lean/Patterns/RunMean.lean)与[相邻步的差](../Lean/Patterns/RunDrift.lean)。

## 3. 一个乘积余项恒等式

置 $t=1/N$，定义
$$
 W_l(x)=\prod_{i=0}^{l-1}(1-(x+i)t),\qquad
 Y_{j,l}=\mathbb E W_l(X_j)=\frac{l! M(j,l)}{C_j N^l}.
$$
最后一个等式只需用于三组相邻下标。由 $N\ge2ps(s+1)$ 可得 $(r+1)p+s+1\le N$，二项式无截断。

以下取 $(j,l)=(r-1,s-1)$ 或 $(r,s)$。对 $0\le x\le jp,\ 0\le d\le p$ 有
$$
 (x+l-1)t\le 1/2,\qquad (x+d+l)t\le1 .
$$
第一式在 $l\ge1$ 时用 $jp+l-1\le (l+1)p+l-1\le p l(l+1)$，在 $l=0$ 时用 $N\ge4p$。定义
$$
 E_l(x,d)=W_{l+1}(x+d)-W_l(x)(1-(x+(l+1)d+l)t).
$$
直接相减得 $E_0=0$ 及
$$
 E_{l+1}=(1-(x+d+l+1)t) E_l+ W_l(x)(l+1)d(d+1)t^2.
$$
在上式的适用范围归纳，对给定目标 $l$ 只需从 0 走到 $l$。每一步旧乘积的末因子至少为 $1/2$，故
$$
 0\le E_l\le W_l(x)\,l(l+1)d(d+1)t^2. \tag{3}
$$
见[乘积证明](../Lean/Patterns/RunProduct.lean)。同时由一阶乘积下界和 $\mathbb E X_j\le j(p+1)/2$，
$$
 Y_{j,l}\ge 1-lt\left(\mathbb E X_j+(l-1)/2\right)
 \ge 1-l(l+1)pt\ge1/2 .
$$
只需控制平均值，逐条路径上的 $W_l$ 不必都超过 $1/2$。见[长度条件](../Lean/Patterns/RunZone.lean)。

## 4. 用一次反射控制协方差

令 $f$ 在所需取值区间的 Lipschitz 常数为 $L$。写 $A_j(f)=\operatorname{Cov}(D_{j+1},f(X_j))$，$B_j(f)=\operatorname{Cov}(D_{j+1},f(X_{j+1}))$。反射规则恰给出
$$
 A_0(f)=0,\qquad A_{j+1}(f)=-q_j B_j(f).
$$
取 $e=\mathbb E D_{j+1}$，把 $B_j$ 拆成 $A_j(f(\cdot+e))$ 及一个差分项。后者绝对值至多 $L\operatorname{Var}(D_{j+1})\le Lp^2/4$，因为
$$
 |(D_{j+1}-e)(f(X_j+D_{j+1})-f(X_j+e))|\le L(D_{j+1}-e)^2.
$$
从 $q_j\le1/5$ 归纳即得 $|B_j(f)|\le5Lp^2/16$，$|A_j(f)|\le Lp^2/16$。特别地，$f(x)=x$ 时展开 $X_{j+1}$ 的方差，得到
$$
 \operatorname{Var}(X_j)\le 3jp^2/8 .
$$
若 $f$ 非增，还得到
$$
 -3jLp^2/8\le\operatorname{Cov}(X_j,f(X_j))\le0 ,
$$
只需减去常数 $f(\mathbb E X_j)$。见[协方差界](../Lean/Patterns/RunVariance.lean)。

## 5. 两个相邻比值

在 (3) 中代入路径取值并取期望。$W_l$ 非增，Lipschitz 常数至多为 $lt$，由 $j\le l+1$ 得
$$
 -7l(l+1)p^2 t/16\le\operatorname{Cov}(H_{j,l},W_l(X_j))
 \le l(l+1)p^2 t/16 .
$$
因此
$$
 -\frac{l(l+1)p^2t^2}8
 \ \le\ \frac{Y_{j+1,l+1}}{Y_{j,l}}-1+h_{j,l}t
 \ \le\ l(l+1)(7p^2/8+p(p+1))t^2.
$$
利用 (2) 比较相邻两项。左比值减右比值至少为
$$
 (p+1)t-s(s+1)(2p^2+p)t^2\ge t/2>0 .
$$
消去 $Y$ 中的正因子即得 (1)。见[严格比值比较](../Lean/Patterns/RunRatio.lean)及[回到二项式计数](../Lean/Patterns/RunLong.lean)。应用已形式化的[固定列极限和最小极限](../Lean/Patterns/WeightedFamily.lean)，取逼近列后让 $n$ 增大，最终必满足长度条件。这就证明下确界。

## 6. 有限行离极限有多远

令 $T=s+1$ 或 $k+1$，表示选用的放大倍数。记
$$
 G=T(1-b_{k-1}b_{k+1}/b_k^2),\qquad g=\lim_{n\to\infty} G,\qquad
 A=T-g=\frac{T}{s+1}\frac{s C_{r-1}C_{r+1}}{C_r^2}>0,
$$
$$
 d=h_{r,s}-h_{r-1,s-1},\qquad E=s(s+1)(2p^2+p).
$$
在本页的长串条件下，还有更强的结论
$$
 \boxed{G-g\ \ge\ A\left(\frac{d}{N}-\frac{E}{N^2}\right)
               \ \ge\ \frac{A}{2N}.} \tag{4}
$$
首项系数是精确的。固定模式、权重和列号后，
$$
 \boxed{\lim_{n\to\infty}n(G-g)=A d.} \tag{5}
$$

写 $Q_-=Y_{r,s}/Y_{r-1,s-1}$，$Q_+=Y_{r+1,s+1}/Y_{r,s}$。第 5 节从两个方向比较，得到
$$
 |Q_--Q_+-dt|\le Et^2.
$$
又 $W_s(X_r)\le W_{s-1}(X_{r-1})$ 逐路径成立，故 $0<Q_-\le1$。精确分解 $G-g=A(Q_--Q_+)/Q_-$，结合 (2) 和上式立即给出 (4)。对固定参数，$Q_-\to1$，$N(Q_--Q_+)\to d$。$n-N$ 为 0 或 1，得到 (5)。

**算例。** 对 $10,0011$ 的第一列，$z=1$，$C_1,C_2,C_3=3,7,17$，$\delta_2=39/238$。因此 $d=437/119$，$A=51/49$，有
$$
 \lim_{n\to\infty} n\left(G_{n,1}-47/49\right)=1311/343 .
$$
也可以直接取 $N=n-1$，当 $N$ 足够大时 $b_0=3,\ b_1=7N-17,\ b_2=(17N^2-145N)/2+O(1)$。代回定义给出同一系数。另一个比较是 I 型 $z=0$，所有正列的极限都为 1，误差系数却为 $k(p+2)$，随模式长度变化。

[两个比值的界](../Lean/Patterns/RunGain.lean)、[夹逼极限](../Lean/Patterns/RunLimit.lean)、[精确分解](../Lean/Patterns/RunFactor.lean)、[有限修正和一阶极限](../Lean/Patterns/RunRate.lean)均已形式化。[独立 Lean 测试](../Lean/RunLongTest.lean)同时算出了 $47/49$ 与 $1311/343$。

## 复现

在本目录运行 `python3 -B verify_long_walk.py`，程序以有理数计算有限联合分布，独立比较多项式系数、均值差、方差和相邻比值。覆盖 60 组 $(p,\epsilon,z)$ 和 5,760 个位置，包括 $\epsilon=3/8$ 的非字面边界情形。另有 [Lean 边界算例](../Lean/RunLongTest.lean)和[逐条公理审计](../Lean/Audit.lean)。
