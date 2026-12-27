# 一个固定中心可以有任意多个正根

[English](many-roots.md) · [短模式的符号判据](small-pattern-sign.zh-CN.md) · [四个方向的计数](global-tail.md) · [独立整数复核](verify_many_roots.py)

<a name="result"></a>
## 1　结论

取末位为 1 的二进制串，模式允许重叠。一个中心固定基本模式、额外模式、字长 $n$ 和得分 $k$。基本模式是 $10$ 或 $01$，额外模式是总长度 $p+2$ 的两个非空游程。这里两个模式的游程方向可以独立选择。记 $b_j=b_{n,j}(z)$ 为两个模式合计出现 $j$ 次的串的总权重，额外模式的每次出现贡献因子 $z$。写

$$
 \Delta=b_k^2-b_{k-1}b_{k+1},\qquad
 G=(k+1)\Delta/b_k^2,\qquad
 F_\eta=(k+1-\eta)b_k^2-(k+1)b_{k-1}b_{k+1}.
$$

**定理。** 任给正整数 $d_*$，可以选取同一组 $p,k,n$，使四个方向和每种拆分的 $b_k$ 在 $z\ge0$ 上都为正，且 $\Delta$ 恰为 $d_*$ 次，有 $d_*$ 个互异正实根。因而所有根都是单根，系数严格正负交替，普通对数凹的成立集有 $\lfloor d_*/2\rfloor+1$ 个分支。

更强地，以下构造对整个常数范围 $|\eta|\le(k+1)/N$ 同时成立。每个 $F_\eta$ 都是 $d_*$ 次，全部根都是互异的正实根。因此对于任意预先给定的有界实数区间，可以让其中每个水平都与 $G$ 恰好相交 $d_*$ 次。

**与双区间定理的区别。** 本文固定一个中心，令 $G$ 和常数比较。[双区间定理](critical-function/25-axis.md)把所有允许的中心取交，参照 $D_K(z/P^2)$ 也随权重变化。本页的多个分支不构成该定理的反例。

<a name="four"></a>
## 2　可直接复算的四次例子

取基本模式 $01$，额外模式 $0^{9}1^{9}$，$p=16,k=18,n=64$。三行的非零系数为

| 得分 | $[z^0]$ | $[z^1]$ | $[z^2]$ |
|---|---:|---:|---:|
| 17 | 1620279811079752344 | 36077582618112 | 52080 |
| 18 | 1118769038951619464 | 8199450595080 | 120 |
| 19 | 601557728853596664 | 1254033620424 | 0 |

代入上式，$\Delta$ 的次数为 4。在下列五个整数处的符号依次为

| $z$ | $0$ | $10^5$ | $10^6$ | $10^9$ | $10^{13}$ |
|---|---:|---:|---:|---:|---:|
| $\Delta$ | $+$ | $-$ | $+$ | $-$ | $+$ |

四个开区间各含一根，次数已用完。任意其他正长度拆分也给出同一张表。[复核脚本](verify_many_roots.py)从模式前缀状态逐位计数，再与二项式公式和表中九个数比较。

<a name="construction"></a>
## 3　统一构造

记 $d_*=2m+e$，$e=0,1$，$a=m+1$。以下界只为简化证明，未追求最小参数。任选满足下式的整数

$$
 \ell\ge1024a^2,\quad p=\ell+2,\qquad
 H=\begin{cases}\lfloor\ell/2\rfloor & e=0,\\ \ell-1 & e=1,\end{cases}
 \quad X=m\ell+H,\quad N=X+2,\quad k\ge1024N^3,\quad n=2k+X.
 \tag{1}
$$

四个方向按 [I、II、III、IV](envelope.md) 取
$(\epsilon,\rho,d)=(1,1,0),(1,0,0),(0,0,0),(0,0,1)$。令 $Y=X-\rho-d$，$x_i=Y-i\ell$，$h=x_m$。于是

$$
 \ell/3\le h<\ell,\quad
 h\le\ell-3\ (e=0),\qquad h\in\{\ell-2,\ell-1\}\ (e=1).
$$

把权重写成 $z=(2k)^\ell\lambda/k$。依次把左、中、右三行除以 $(2k)^{Y+2},(2k)^Y,(2k)^{Y-2}$，记为 $L,B,U$。乘积比 $LU/B^2$ 不变。对 $0\le i\le m$ 记

$$
 w_i=\frac{\lambda^i}{i!\,x_i!},\qquad
 A_i=\frac1{(x_i+1)(x_i+2)},\qquad C_i=x_i(x_i-1).
$$

**三行估计。** 对 $\lambda\ge0$，三行中第 $i$ 项分别介于下列相应量的 $1-\varepsilon$ 倍与 $1+\varepsilon$ 倍之间，$\varepsilon=1/(32N)$。

$$
               A_iw_i,\qquad w_i,\qquad C_iw_i.               \tag{2}
$$

若 $e=1$，左行还多一项，同样估计下的基准值为 $w_{m+1}=\lambda^{m+1}/(m+1)!$。除此以外各行没有其他项。

*证明。* 取行偏移 $t=-1,0,1$，置 $s=k+t+d$。由[双格展开 (4)](global-tail.md)，用 $i$ 个双格、边界指标 $b=0,\ldots,\epsilon$ 的项，在乘 $z^i$ 前为

$$
 \binom{r-i}{i}\,\left[v^j\right]\,(1-v)^{-s-1}(1+v+\cdots+v^{p-1})^q,
 \quad r=k+t+\rho-b,\quad q=r-2i,\quad
 j=x_i-2t+b-\epsilon.
 \tag{3}
$$

负余量或负单格数给零。先取 $b=\epsilon$，写 $j=x_i-2t$。式 (1) 保证所列各项 $q\ge0$，且 $0\le j\le N$。额外的左项有 $j=0$ 或 $1$，故 $j!=1$。更高指标余量为负。

在 $s+1+q$ 个部件中，每个只准取零或一给下界，去掉上限给上界。方括号内的系数因此夹在
$\binom{s+1+q}j$ 和 $\binom{s+q+j}j$ 之间。把铺法数除以 $k^i/i!$，把两个界除以 $(2k)^j/j!$。乘积至多有 $2N$ 个因子，每个在 $1\pm4N/k$ 内，因为 $i,j\le N$，$|r-k|\le2$ 且 $|s+q-2k|\le2N+4$。由伯努利不等式和几何级数，有

$$
 1-8N^2/k\quad\le\text{product}\le\quad (1-8N^2/k)^{-1}
$$

若 $\epsilon=1$，另一项余量小一，同样上界还要乘 $j/(2k)$，$j=0$ 时该项消失。由 $k\ge1024N^3$，总相对误差小于 $\varepsilon$。约去权重及三行的缩放即得 (2)。这也确定了三行的次数。偶数目标还需核对行列式最高次没有抵消，见第 5 节。

<a name="separation"></a>
## 4　相邻两项相等的权重相隔很远

令 $\lambda_i$ 为 $w_i=w_{i+1}$ 的正解，即

$$
 \lambda_i=(i+1)\frac{x_{i+1}!}{x_i!}\quad(0\le i<m),
 \qquad \lambda_m=\frac{m+1}{h!}\quad(e=1).
$$

奇数目标的最后一个解只用于控制额外的左项。任何相邻两解都满足

$$
              \lambda_i/\lambda_{i-1}\ge N^{16}.             \tag{4}
$$

对 $1\le i<m$，把阶乘比写成 $\ell$ 个因子，每个至少为 $1+\ell/x_i\ge1+1/a$，另有因子 $(i+1)/i$。对 $i=m\ge1,e=1$，有 $(h+\ell)!/(h!)^2\ge\binom{2h}h\ge2^h$。因此两种情形都至少为 $(1+1/a)^{\ell-2}$。取 $b=\lfloor\ell/(32a)\rfloor\ge32a$。利用 $(1+1/a)^a\ge2$，$\ell-2\ge16ab$ 和
$2^b\ge(b+1)^3\ge32a^2(b+1)\ge N$ 即得 (4)。其中第一步幂与多项式的比较从 $b=32$ 归纳。

取 $\mu_0=0$，$\mu_i=N^8\lambda_{i-1}$，$1\le i\le m$。当 $m\ge1$ 时

$$
 \mu_0<\lambda_0<\mu_1<\lambda_1<\cdots<\lambda_{m-1}<\mu_m .
$$

在 $\mu_i$ 仅保留第 $i$ 项，在 $\lambda_i$（$i<m$）仅保留第 $i,i+1$ 项。由 $w_{j+1}/w_j=\lambda/\lambda_j$，每个舍去的基准权重至多为所保留权重的 $N^{-8}$ 倍，包括可能多出的左项。$\lambda=0$ 时直接代入。每行至多舍去 $N$ 项，又有 $N^{-2}\le A_i\le1$ 和 $1\le C_i\le N^2$，故舍去项相对误差至多 $N^{-5}$。结合 (2)，实际三行与保留的基准和的比都在 $1\pm\delta$ 内，$\delta=1/(16N)$。

<a name="signs"></a>
## 5　正负交替和根数

在 $\mu_i$ 处，

$$
 \frac{LU}{B^2}\le\left(\frac{1+\delta}{1-\delta}\right)^2 A_i C_i
 \le (1+8\delta)(1-3/N)\le 1-2/N ,
$$

因为 $1-A_i C_i=(4x_i+2)/((x_i+1)(x_i+2))\ge3/N$。

在 $\lambda_i$（$i<m$）处，记 $u=x_i/x_{i+1}\ge1+1/a$。两个基准权重恰相等。由 $A_i\ge(1-3/x_i)x_i^{-2}$、$C_i=(1-1/x_i)x_i^2$，得

$$
\begin{aligned}
 \frac{LU}{B^2}
 &\ge (1-4\delta)\frac{(A_i+A_{i+1})(C_i+C_{i+1})}{4}\\
 &\ge (1-4\delta)(1-12/\ell)\left(1+\frac{(u-u^{-1})^2}{4}\right)\\
 &\ge 1+\frac1{8a^2}\ \ge\ 1+2/N .
\end{aligned}
$$

末行用 $N\ge\ell/3$、$\ell\ge1024a^2$，所以前两个因子的乘积至少为 $1-13/\ell$，第三个至少为 $1+1/(4a^2)$。所以对所有 $|\eta|\le(k+1)/N$，$F_\eta$ 在 $\mu_i$ 处为正，在 $\lambda_i$（$i<m$）处为负，得到 $2m$ 个不同的正根。若 $e=1$，左行多出的最高次使 $F_\eta$ 的 $2m+1$ 次系数严格为负，最后再添一个正根。$m=0$ 时直接从零点处的正号到无穷远处的负号。逐行次数给出上界 $2m+e$，从而根数达到次数，无重根或其他根。乘开线性因子即得系数严格交替。固定目标次数及 $\ell$，让 $k$ 增大即可覆盖任意给定的有界水平区间。

<a name="eight"></a>
## 6　从八位模式起的统一二次例子

还有一族参数小得多的例子。令 $p\ge6$，$\ell=p-2$，$k\ge11$，$r=k+\rho$，$T=2k+\rho+d$，$n=T+\ell$。每种方向和拆分的 $\Delta$ 均为二次式且有两个互异正根。此处的串长按方向选取。

令 $b_k=B+bz$，$b_{k-1}=L+cz$，$b_{k+1}=U$。代入 (3) 可得

$$
\begin{aligned}
 B&=\binom{T+\ell}{\ell}, & b&=r-1-\epsilon, & U&=\binom{T+\ell}{\ell-2},\\
 L&=\binom{T+\ell}{\ell+2}-b,\quad
 & c&=(r-2-\epsilon)\binom{T-2}2+\epsilon(T-3).
\end{aligned}
$$

左常数项的余量恰为 $p$，须扣除一个有界部件达到 $p$ 的 $b$ 种选择。其余余量均小于 $p$。常数项由[零权重严格比较](../Lean/Patterns/AxisWords.lean)为正，二次项为 $b^2>0$。在 $z=B/b$ 只需 $(Lb+cB)U>4B^2b$。令 $L_0=L+b$。因 $T\ge22,\ \ell\ge4,\ b\ge9$，直接比较相邻二项式得

$$
\begin{aligned}
 \frac{L_0U}{B^2}
 &=\frac{T(T-1)}{(T+1)(T+2)}
       \frac{\ell(\ell-1)}{(\ell+1)(\ell+2)}\ge\frac{77}{230},\\
 \frac{cU}{Bb}
 &\ge\frac{b-1}{b}\frac{(T-2)(T-3)}{(T+1)(T+2)}
       \frac{\ell(\ell-1)}{2}\ge\frac{760}{207}.
\end{aligned}
$$

又有 $L_0\ge\binom{T+4}6\ge100T\ge100b$。中间一步从 $T=22$ 归纳，每增加一步至少增加 $\binom{26}5\ge100$。因此
$$
 \frac{(Lb+cB)U}{B^2b}
 \ge \frac{99}{100}\frac{77}{230}+\frac{760}{207}>4 .
$$
这证明了统一结论。作为单独的复核，取 $\ell=4,11\le k\le15$。四个方向中 $(Lb+cB)U-4B^2b$ 的最小值依次为
$104922675,908069400,2972293665,7533922560,16685433479$。
得分下限不能再降。方向 III、$p=6,k=10$ 时判别式为 $-3069478800$。更具体地，
$$
 324\Delta(z)=(162z-146556)^2+3069478800>0 .
$$
在 $k=11$ 已有

$$
              \Delta(z)=148681000-256750z+100z^2 ,
$$

在 $0,1024,2048$ 依次为正、负、正。

<a name="scope"></a>
## 7　复核范围

上面的全参数构造是数学证明。[整数脚本](verify_many_roots.py)核对短证据，并在 $1\le d_*\le12$、$k=400$、$\ell=4d_*$ 时复核四个方向的变号。一般构造尚未完成形式化。本页是 AI 辅助研究稿，尚未经独立同行评审。

**四次例子的 Lean 稿。** [行走公式](../Lean/Patterns/ManyRootsWalk.lean)利用余量小于两倍宽度，只需一次容斥。[九个系数](../Lean/Patterns/ManyRootsTable.lean)用整数归约计算。[四根定理](../Lean/Patterns/ManyRootsQuartic.lean)对全部拆分给出四个开区间，并在整个非负轴上证明行列式为首项系数乘四个一次因子。见[示例](../Lean/ManyRootsTest.lean)。

**二次族的 Lean 稿。** [统一下界](../Lean/Patterns/ManyRootsMargin.lean)保留常数项的贡献。[全部方向和拆分](../Lean/Patterns/ManyRootsTwo.lean)的定理给出两个正根和精确分解。[得分为十](../Lean/Patterns/ManyRootsTen.lean)的例子说明下限已最优。
