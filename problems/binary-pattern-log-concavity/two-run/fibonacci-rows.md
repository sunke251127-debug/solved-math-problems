# 原 Fibonacci 模型的逐行选列定理

固定长为 $n$、末位为 1 的二进制串，计分 $N_{10}+N_{011}$，允许重叠。$011$ 换成 $001$ 结论不变。令 $b_{n,k}$ 为第 $k$ 列计数，在每个非空截断 $K\le k\le\lfloor(2n-2)/3\rfloor$ 中最小化
$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right).
$$
[任意截断定理](../main-theorem.md)已说明把所有有限行合在一起取下确界时，决定常数的是不小于 $K$ 的首个奇数。这里固定每个有限长度。奇数截断始终取截断本身。偶数截断恰好换列一次，从截断本身转到下一个奇数，永不并列。第 7 节还给出整行相邻差值的全部符号。

**比较范围。** 本页在一行内选择列。[固定列极限](PRIOR_ART.md#binary)提示奇偶差别，但不决定换列所在的整数。[固定右端距离的比值峰位](PRIOR_ART.md#rays)优化的是另一变量。下文一般结论用分析及证书，Lean 已核验 $1\le K\le11$ 的所有行和取整准则。[命题、来源与验证范围](../../../CONTRIBUTIONS.zh-CN.md#fib-rows)

## 1. 整数公式

对任意正偶数 $K$，定义 $N(K)$ 为使所有 $n\ge N(K)$ 都以 $K+1$ 为唯一最小列的最小正整数。记 $k=K$，$L_j=F_j+2F_{j-1}$ 为 Lucas 数（$j\ge1$）。置
$$
\begin{aligned}
d&=5k^2+5k+1,\\
A&=(11k+7)L_{2k+6}+(15k+13)F_{2k+6},\\
B&=9325k^5+28925k^4+33890k^3+18210k^2+4312k+316,\\
C&=2375k^6+12500k^5+21350k^4+16375k^3+6065k^2+1415k+272 .
\end{aligned}
$$
则
$$
\boxed{\displaystyle
N(2)=26,\qquad
N(k)=\left\lceil \frac A{10d}+\frac{5B-C\sqrt5}{475d^2}\right\rceil
\quad(k\ge4,\ k\text{ 偶}).} \tag{1}
$$
而且 $n=N(k)-1$ 的唯一最小列为 $k$。分母只有多项式量级，分子含指数增长的整数。计算 (1) 无需浮点数。若 $p=95dA+10B,\ q=2C,\ D_0=950d^2$，则只需返回
$$
1+\left\lfloor\frac{p-\lfloor\sqrt{5q^2}\rfloor-1}{D_0}\right\rfloor .
$$

| $k$ | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $N(k)$ | 26 | 77 | 329 | 1690 | 9339 | 53643 | 316300 | 1901781 | 11608906 | 71720697 |

**逐行定理。** 任意正截断 $K$，只要截断后的行非空，最小列唯一，且为
$$
\boxed{\operatorname*{arg\,min}_{K\le l\le \lfloor(2n-2)/3\rfloor}G_{n,l}
=\begin{cases} K+1& K\text{ 偶且 } n\ge N(K),\\ K&\text{其余情形}.\end{cases}}
$$
其中左侧用单个整数表示唯一的最小列。证明分三段，边界互相覆盖。

1. $1\le K\le199$，所有允许的串长。第 5 节用[整数证书](verify_fibonacci_rows.py)比较各列，其中 $K\le11$ 还由 [Lean 直接证明](../Lean/Patterns/FibTrace.lean)。
2. $K\ge200,\ n\ge10^{10}K^5$。第 2 至 4 节给显式误差证明，偶数 $K$ 的 $N(K)-1$ 已在此范围。
3. $K\ge200,\ n\le10^{10}K^5$。[短行比较](fibonacci-middle.md)证明从 $K$ 起严格递增。靠近最高分用[反向计数的差分证书](verify_fibonacci_edge.py)，其余部分用[四个积分的有理区间证书](fibonacci-integrals.md)。

## 2. 每一列在无穷远处的展开

下文用 $j$ 作列号。令 $r=j+2,\ m=j+3,\ c_j=F_{j+3}$。在长度 $r$ 的所有单格、双格铺砖中等概率选择一种，以 $T_j$ 表示砖块总数。由[计数恒等式](../tiling-proof.md)，令 $x=1/n$ 有
$$
b_{n,j}=\frac{c_j n^j}{j!}P_j(x),\qquad
P_j(x)=\mathbb E\prod_{\ell=0}^{j-1}(1-(T_j+\ell)x).
$$
这里只在 $n\ge j+2$ 使用多项式公式。写 $\mu_j=\mathbb ET_j,\ V_j=\operatorname{Var}T_j$。由零点附近的对数展开，
$$
\log P_j(x)=-X_jx+Y_jx^2+O_j(x^3),
$$
$$
X_j=j\mu_j+\binom j2,\quad
Y_j=\tfrac12\left(j(j-1)V_j-j\mu_j^2-j(j-1)\mu_j-\frac{j(j-1)(2j-1)}6\right).
$$
令 $\nabla^2 X_j=X_{j-1}-2X_j+X_{j+1}$，$\mathcal G_j(x)=G_{1/x,j}$ 按此式延拓。记 $R_j=c_{j-1}c_{j+1}/c_j^2$，有
$$
\begin{aligned}
\mathcal G_j(x)&=j+1-jR_j\frac{P_{j-1}(x)P_{j+1}(x)}{P_j(x)^2}
=g_j+U_jx+V_j^*x^2+\cdots,\\
g_j&=1+(-1)^j j/c_j^2,\quad U_j=jR_j\nabla^2X_j,\\
V_j^*&=-jR_j\left(\nabla^2Y_j+\tfrac12(\nabla^2X_j)^2\right).
\end{aligned} \tag{2}
$$

令 $s=\sqrt5,\ \theta=(s-3)/2,\ y_j=\theta^{j+3},\ t_j=y_j/(1-y_j)$。铺砖按双格数计权的多项式为
$$
\frac{\lambda_+(v)^m-\lambda_-(v)^m}{\sqrt{1+4v}},\qquad
\lambda_\pm(v)=\frac{1\pm\sqrt{1+4v}}2.
$$
用 $v\,d/dv$ 对其对数求一、二阶导数并取 $v=1$，得到双格数的均值和方差。再由 $T_j=r-\text{双格数}$ 得
$$
\begin{aligned}
\mu_j^0&=m(1+1/s)/2-3/5,\qquad V_j^0=m/(5s)-2/25,\\
\mu_j&=\mu_j^0+mt_j/s,\qquad
V_j=V_j^0+2mt_j/(5s)-m^2t_j(1+t_j)/5,\\
R_j&=1+5y_j/(1-y_j)^2 .
\end{aligned} \tag{3}
$$
最后一式也可由 Cassini 恒等式直接得到。

## 3. 永久换列确实由相邻两列决定

本节取任意 $k\ge200$。以下绝对界的详细核算在[误差附录](fibonacci-error.md)。令 $c=2+1/s$。在 $0\le x\le1/(10^6 k^5)$，
$$
\mathcal G_k'(x)<4k,\qquad
\frac{d}{dx}(\mathcal G_{k+h}(x)-\mathcal G_k(x))>1
\quad(h=1,2). \tag{4}
$$
特别地，任一奇数 $k$ 的 $g_k$ 严格小于 $g_{k+1},g_{k+2}$，故在 (4) 的区间它都胜过接下来的两列。

现取 $n\ge10^{10}k^5$，$j$ 为 $k,k+1$ 中的奇数。对 $j<l<5k$，从 $j$ 出发每次前进两列，必要时最后前进一步。使用 (4) 合法，因为 $10^6(5k)^5<10^{10}k^5$。所以 $G_{n,l}>G_{n,j}$。对于 $l\ge5k$ 的有支撑列，由[路径修正](switches-finite.md)与奇数列极限的单调性，
$$
G_{n,l}\ge g_l+\frac{l-4}{n-l-\lceil(l+2)/2\rceil+1}
\ge g_j+\frac{5k-4}{n}
>g_j+\frac{4j}{n}>G_{n,j}.
$$
末步对 $\mathcal G_j$ 使用 (4)。这就排除了无穷尾部。

若 $k$ 偶，令 $\delta=g_k-g_{k+1}=k/F_{k+3}^2+(k+1)/F_{k+4}^2$。在 $x=0$，$\mathcal G_{k+1}-\mathcal G_k=-\delta$。由附录中的 $\delta<1/(2\cdot10^{10} k^5)$ 与 (4)，差在 $(0,\delta)$ 恰有一个根 $x_*$，且在整个 (4) 的范围内不再变号。因此实数换列点 $R=1/x_*$ 满足 $R>2\cdot10^{10}k^5$。以下证明其取整值为 (1)，并且不发生整数并列。

## 4. 从实根到整数公式

取 $k\ge200$ 为偶数，$y=\theta^{k+3}<0,\ \varepsilon=|y|$。置
$$
a=U_{k+1}-U_k,\qquad b=V_{k+1}^*-V_k^*,\qquad
D=5((k+1)\theta-k),\qquad E=10((k+1)\theta^2-k).
$$
在 $X_j,Y_j$ 中将均值与方差换成 (3) 的 $\mu_j^0,V_j^0$，得到 $X_j^0,Y_j^0$。则 $\nabla^2 X_j^0=c$。记
$$
\begin{aligned}
e_j&=((j-1)(j+2)/\theta-2j(j+3)+(j+1)(j+4)\theta)/s,\\
F&=(k+1)\theta(5c+e_{k+1})-k(5c+e_k),\\
Z_j&=-j(\nabla^2Y_j^0+c^2/2),\quad G=Z_{k+1}-Z_k.
\end{aligned}
$$
由 (2)、(3)，$\delta$ 的前两项为 $Dy+Ey^2$，$a$ 的前两项为 $c+Fy$，$b$ 的首项为 $G$。特别要保留 $\delta$ 的二阶项，因为它在分母中。先把 $R$ 近似成 $a/\delta+b/a$，再代入这些展开。[误差附录](fibonacci-error.md)给出
$$
\left|R-\left(\frac{c}{D}\theta^{-k-3}+\frac FD-\frac{cE}{D^2}+\frac Gc\right)\right|
< 9\cdot10^{11} k^{11}\varepsilon. \tag{5}
$$

化简二次域中的有理函数，
$$
\frac cD=-\frac{5(11k+7)+(15k+13)s}{50d},
\qquad
\frac FD-\frac{cE}{D^2}+\frac Gc=\frac{5B-Cs}{475d^2}. \tag{6}
$$
[代数证书](verify_fibonacci_rounding.py)以两个有理数表示一个域元素。清除分母后两式次数均不超过 8，在九个整数处精确核对。

令 $\phi=(1+s)/2$。$\theta=-\phi^{-2}$，因而 $\theta^{-k-3}=-\phi^{2k+6}$。将 (5) 中的第一项替换成它与共轭项之和，恰得 $A/(10d)$。因为 $\overline\theta=\theta^{-1}$ 且 $|\overline{c/D}|<1$，改变量小于 $\varepsilon$。因此 (1) 中待向上取整的实数 $\xi$ 满足
$$
|R-\xi|<10^{12} k^{11}\varepsilon. \tag{7}
$$

**取整的安全距离。** 令 $a_0=\lfloor q\sqrt5\rfloor$。由于 $\sqrt5$ 无理，
$a_0^2+1\le5q^2\le(a_0+1)^2-1$。用平方差分解，$q\sqrt5$ 离两端点都至少 $1/(2a_0+2)$。$\xi=(p-q\sqrt5)/D_0$ 离每个整数都至少
$$
\frac1{D_0(2a_0+2)}>\frac1{2\cdot10^9 k^{10}},
$$
其中 $D_0\le35000 k^4,\ q\le5000k^6,\ a_0<3q$。由 $10^{22} k^{21}(2/5)^{k+3}<1$，(7) 严格小于这个距离。故 $R$ 与 $\xi$ 落在相同的两个相邻整数之间，且都不可能是整数。[Lean 舍入引理](../Lean/Patterns/FibRound.lean)还对任意正 $q,D_0$ 证明了这一距离准则下的整数比较。

## 5. 覆盖所有小截断的整数证书

对 $K\le199$，不用渐近估计。[验证程序](verify_fibonacci_rows.py)采用以下等式和次数界。写
$$
B_j=b_{n,j},\quad A_j=(j+1)(B_j^2-B_{j-1}B_{j+1}),\qquad
Q_{j,k}=A_k B_j^2-A_j B_k^2.
$$
在两列均有支撑时，$Q_{j,k}$ 的符号为 $G_{n,k}-G_{n,j}$ 的符号。若 $1\le j<k$，当 $n\ge k+3$ 时，它是关于 $n$ 的次数至多 $2(j+k)$ 的多项式。初始位置取 $L=\max(k+3,\lceil(3k+2)/2\rceil)$。若有更短的两列正支撑行，逐行单独比较。

1. 奇数 $j<199$ 与 $j+1,j+2$ 比较，$j=199$ 与 $200,\dots,499$ 分别比较。初始前向差分 $\Delta^iQ_{j,k}(L)$ 直到次数上界都严格为正。故从 $L$ 起各项都正。
2. 偶数 $j=2,4,\dots,198$ 与 $j+1$ 比较。初始前向差分按阶数先正后负。由[单次变号引理](../Lean/Patterns/SignWindow.lean)，只需核对 $N(j)-1,N(j)$ 两处的符号严格为正、负。此步直接使用 (1) 输出的整数及单和式，无需枚举到指数大的长度。
3. $k\ge500$ 有支撑时，$n\ge751$。令 $t=F_{503}^2$，则 $g_k\ge 1-501/t$。由路径修正有
   $G_{n,k}\ge1-501/t+496/(n-750)$。只需检查
   $$
   ((t-501)(n-750)+496t)B_{199}^2-t(n-750)A_{199}>0.
   $$
   该式次数至多 399，在 $n=751$ 处的前 400 个差分严格为正。

第一、三步由传递性使每个保留的首个奇数严格胜过所有更靠右的列。第二步完成偶数截断的判定。程序总计检查 448,897 个初始差分。为加快运算，它由 $Q_{r+2}(x)=x(Q_{r+1}(x)+Q_r(x))$ 及 $\sum_n b_{n,j}x^n=x^j Q_{j+2}(x)/(1-x)^{j+1}$ 递推小行，$Q_r$ 在这里为单格、双格的铺砖多项式。每列另有三个位置与单和式核对。

## 6. Lean 证明覆盖什么？

* [原计数与加强界](../Lean/Patterns/FibRowBase.lean)从原来的 `wordCount` 和 `scaledGap` 推出逐列修正，并证明第 11 列严格胜过所有 $k\ge32$。
* [前段比较](../Lean/Patterns/FibRowLow.lean)与[五次换列](../Lean/Patterns/FibThreshold.lean)直接在内核验证差分。[整行比较](../Lean/Patterns/FibRowWinner.lean)给出所有较小奇数截断及这五个偶数截断的唯一极小列。
* [整数取整定义和主定理](../Lean/Patterns/FibTrace.lean)把 $1\le K\le11$ 合并为单一定理，并在任意 $K\ne2$ 下证明满足给定误差的实数与公式具有相同的正整数比较。[回归测试](../Lean/FibRowTest.lean)覆盖阈值两侧和更大的公式求值。
* 上述 Lean 证明没有假设解析误差界。$K\ge12$ 的一般证明依据本页、[取整误差](fibonacci-error.md)和[短行比较](fibonacci-middle.md)。

## 7. 整行在哪些位置下降

令 $M(n)=\#\{i\ge1:N(2i)\le n\}$。对一行有支撑的相邻正分数，严格下降的位置恰为
$$
\{k:G_{n,k+1}<G_{n,k}\}=\{2,4,\ldots,2M(n)\}.
$$
其余位置全部严格上升。也就是说，前段逐项交替升降，后段逐项上升。这比只确定每个截断的下确界多给出了同一行内每一对相邻列的次序。

证明只需要再说明 $N(2i)$ 严格递增。事实上它还**严格对数凸**，相邻比从 $77/26$ 严格增加到 $\phi^4=(7+3\sqrt5)/2$。令
$$
b=\frac{\phi^{-2}}{1+\phi^{-2}},\qquad A_0=\frac{c\phi^6}{5(1+\phi^{-2})},\qquad
T_k=\frac{A_0\phi^{2k}}{k+b}.
$$
这是 (5) 括号内的第一项。对偶数 $k\ge200$，由 (5)、附录中 $|F/D-cE/D^2|\le5000 k^2$ 和取整误差，
$$
|N(k)-T_k|<5001 k^2,\qquad
|N(k)/T_k-1|<k^{-4}.
$$
后一式由 $T_k>(5/2)^{k+3}/(10k)$ 直接得到。又
$$
\frac{T_k T_{k+4}}{T_{k+2}^2}=1+\frac4{(k+b)(k+4+b)}>1+\frac2{k^2}.
$$
乘上 $(1-k^{-4})^2/(1+k^{-4})^2$ 后仍大于 1。$k=2,4,\ldots,198$ 的 99 次比较由[同一个整数程序](verify_fibonacci_rows.py)直接核对。取比的极限即得结论。相邻位置的符号现在由对截断 $K=k$ 的唯一最小列判定，且 $N(k)$ 本身已有 $k+1$ 列支撑。

下降次数也有精确的对数尺度。令 $a=4\log\phi,\ H=A_0/2$。从 $N(2i)\sim H e^{ai}/i$ 得
$$
M(n)=\frac{\log n+\log\log n-\log(aH)}a+O(1).
$$
更精确地，减去右侧显式主项后的上极限为 0，下极限为 $-1$。在 $n=N(2i)$ 和 $n=N(2i+2)-1$ 分别达到这两个极限，中间主项单调而 $M$ 不变。
