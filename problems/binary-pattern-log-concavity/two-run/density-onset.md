# 从唯一密度回到最坏的整数列和串长

本页完成[分类定理](density.md)的有限长度部分。沿用[密度函数](density-shape.md)的记号，包括 $D,\mu,V,H$ 以及实数 $b=c-m$。本页将一阶修正写成 $\mathcal C$，和组合计数 $C_i$ 区分。

## 1. 两端的严格性

先固定 $p,z$，令 $k$ 趋于无穷，$n$ 取任意支持该分数的串长。正根振幅为
$$
 A(x)=\frac{x^\epsilon}{1-x}
 \left(\frac{x}{1-x}\right)^d\lambda^\rho
 \frac{\lambda+\epsilon}{\lambda-\nu}.
$$
当 $y=n/k$ 在允许的内部时，由 $\mu(x)=y$ 确定唯一 $x$。这是因为 $V>0$，而 $\mu$ 的两端为 $3/2$ 与无穷（$p=1$），或 2 与无穷（$p\ge2$）。

有三条估计。

1. 内部闭区间上 $G_{n,k}=H(x)+O(1/k)$，且有任意固定阶的光滑系数展开。
2. 当 $y$ 趋于上述下端时 $G_{n,k}\to\infty$，包括只差几个位置的最后几列。
3. 当 $y\to\infty$ 时，令 $\beta=k/n$，则
$$
 G_{n,k}-g_k=\big(1+2(D\log\lambda)(1)+o(1)\big)\beta>0. \tag{1}
$$

前两条对 $p\ge2$ 见[长度展开](length-saddle.md)第 1 至 4 节和[正权重延拓](positive-pairs.md)第 3 节。对 $p=1$ 的内部仍可用长度展开，因为 $x$ 在正紧区间上，根的模比与 1 隔开，几何因子控制非局部积分。其右端由[三位模式的展开](row-saddle.md)第 5 节处理。该处的双格权为 1 或 $z$，对固定正权重高分端的模界只需调整正的常数。

第三条要在微小尺度上减去精确极限，否则有限的 $1/k$ 展开不足以判定符号。具体地，若 $n\le k^6$，用[长度展开](length-saddle.md)第 5 节中 $G$ 本身的七阶展开，令 $n\to\infty$ 得到 $g_k$ 的同阶式再相减。高阶项共 $O(\beta/k)$，余项 $O(k^{-8})=o(\beta)$。主项为
$H(x)=1+(1+2(D\log\lambda)(1))\beta+O(\beta^2)$。
若 $n\ge k^6$，用该节二项式乘积的解析延拓，$G$ 关于 $1/n$ 在 0 的一阶导数为 $k(1+2(D\log\lambda)(1))+O(1/k)$，其余项的导数为 $O(k^5/n)$。两种论证在 $p=1$ 时照用，因为此处只在 $x=1$ 的邻域要求谱隙，核的次数仍为 $O(k)$。由 (1) 得到低分端严格性。

这里使用了[大幂系数法](https://algo.inria.fr/flajolet/Publications/book.pdf#page=601)。用这种思路处理对数凹性可参阅 [Zhang 关于幂级数的研究](https://link.springer.com/article/10.1007/s40993-022-00370-5)。本问题比较同一次数下三个相邻幂的系数，还要处理三个幂的振幅和整数串长。

## 2. 权重有界时的跨长度一致性

证明[共同阈值](density.md)时还需 $p$ 无界。取 $z$ 有固定上界 $U_*$。对 $z\le1$ 直接用[全长下界](uniform.md)，以下只需 $1\le z\le U_*$。对 $p\ge2$，[长度展开](length-saddle.md)的全部一致估计仍有效，将其中的 $4zx^p/U^2$ 上界换为 $4U_*$，根的模比上界换成
$(\sqrt{1+4U_*}-1)/(\sqrt{1+4U_*}+1)<1$。小复邻域相应缩小，导数界常数允许依赖 $U_*$。$p=1$ 时权重在正紧区间，第一节的估计也一致。固定列极限满足
$$
 g_k=\frac{k+1}{k+1+d}(1+O(k q_0^k)),\qquad q_0<1 , \tag{2}
$$
由 $W_i(1)$ 的两根式可取统一 $q_0$，因为 $(\lambda+\epsilon)/(\lambda-\nu)\ge1/2$ 且另一振幅与它的模比不超过 1。

若一致结论失败，取 $k\to\infty$ 的反例序列 $G_{n,k}\le g_k$。沿子列，$p$ 固定或趋于无穷。固定 $p$ 时，可再令权重收敛。若 $U_*<Z_{55}$，内部由 $H>1$ 排除，两端由第 1 节排除。

设 $p\to\infty$。高分端仍由上面的第二条排除。若 $x$ 收敛到 $(0,1)$ 内一点，则 $P$ 及导数趋于 $x^2/(1-x)^2$ 的对应量，$H\to2/x>1$。最后考察 $x\to1$，记 $\sigma_0=-p\log x$。

* 若 $\sigma_0\to0$，用[模式长也增长时的左端证明](length-growing.md)第 3.1 节，按第 1 节相减。将小参数换为 $p\beta$，有 $G-g_k=(c_p+o(1))p\beta$，其中 $c_p=(1+2(D\log\lambda)(1))/p\ge1$。该页所用 $\lambda/p$ 的根式在 $p(1-x)=0$ 的统一复邻域仍有谱隙，二项式下标除以 $p$ 后仍不超过 $k+O(1)$。
* 若 $\sigma_0\to s\in(0,\infty)$，令 $B=1/(\exp(s)-1)$，则 $H\to(2-sB)^2/(2-s^2B(1+B))$。分母为正，因为 $s^2 B(1+B)<1$，分子减分母为 $2(1-sB)^2+s^2B>0$。
* 若 $\sigma_0\to\infty$，则 $H\to2$。后两个极限均可直接代入[密度公式](density-shape.md) (1)，以 $(1-x)\mu,(1-x)^2V$ 取极限。此时 $e\to1$，且因 $1-e=O(x^p/U^2)$，乘上至多二次的 $p(1-x)$ 仍趋于零。

这排除所有反例序列。再用[固定列比较](positive-pairs.md)即可得到共同阈值以下的结论。若 $p,z$ 固定且 $z<Z_p$ 或 $p\le13$，第 1 节已经足够。

## 3. 内点处的一阶修正

现取 $p\ge14,\ z\ge Z_p$，设 $x_*$ 是唯一内点最小值对应的半径，$h=H(x_*)\le1$，$y_*=\mu(x_*)$。记 $\mathcal H(y)=H(x)$，$\mathcal D=-(\mu/V)D$，则
$$
 \ell=\log A-\tfrac12\log(V/\mu),\qquad
 \mathcal C(y)=H-H^2/2-(\mathcal D^2-\mathcal D)\ell.
$$
在 $y_*$ 的闭邻域由[长度展开](length-saddle.md) (5) 得到
$$
 G_{n,k}=\mathcal H(y)+\mathcal C(y)/k+\mathcal E(y)/k^2+O(k^{-3}). \tag{3}
$$
各显式系数光滑。下文不对离散余项作微分。

令 $J=DV,\ L=D^2V$。在 $x_*$ 有 $\mu J=2V^2$，$D(\mu/V)=-1$，$D^2 H=6V-h L/V$。于是
$$
 T=\frac{hL}{2V^2}=\frac{2VL}{J^2},\quad
 A_*=\frac{\mathcal H''(y_*)}{2}=\frac{3-T}{V}>0,\quad
 \mathcal C_*=\mathcal C(y_*)=h-\frac{h^2}2-\frac52+T-\frac{h}{V}D^2\log A . \tag{4}
$$
这里用了 $\ell=\log A+(\log H-\log\mu)/2$。为避免对根式反复求导，记 $d_0=3e^2-1$，再用[密度页](density-shape.md)的 $W,w,f,b,j,g$，有
$$
\begin{aligned}
 J&=W(1+2t)+e j-3bw f+b^3 f d_0,\\
 L&=W(1+6W)+e g-4b j f+3w^2 f-6b^2w f d_0+b^4 f(d_0^2-6e f),\\
 E&=D^2\log((1+e)/2)=u e w+b^2 f(1-2e),\\
 D^2\log A&=(1+d)W+(\rho-\epsilon)(V-W)+E+\epsilon D^2\log(1+\lambda).
\end{aligned} \tag{5}
$$
最后一行来自 $\lambda/(\lambda-\nu)=(1+e)/2$。

## 4. 为什么取整不会让下一列反超

关键不等式为
$$
 \boxed{\mathcal C_*+A_*/4<0.} \tag{6}
$$
先给出它的推论。在 $y_*$ 的小固定邻域，$\mathcal H(y)-h\gg(y-y_*)^2$。用 (3) 和最靠近 $k y_*$ 的整数比较，局部最小点必有 $|n-k y_*|=O(1)$，因为二次损失至多是 $O(|y-y_*|/k+k^{-2})$。在这个范围配方，令
$$
 q_k=k y_*-\frac{\mathcal C'(y_*)}{2A_*},\qquad
 D_*=\mathcal E(y_*)-\frac{\mathcal C'(y_*)^2}{4A_*}.
$$
局部最小值为
$$
 h+\frac{\mathcal C_*}k+
 \frac{D_*+A_*\,\mathrm{dist}(q_k,\mathbb Z)^2}{k^2}+O(k^{-3}). \tag{7}
$$
所有最小串长都在 $\lfloor q_k\rfloor,\lceil q_k\rceil$ 中，且距 $q_k$ 至多 $1/2+O(1/k)$。从 $k$ 到 $k+1$，(7) 的增量至少为
$(-\mathcal C_*-A_*/4)/k^2+O(k^{-3})$，所以严格增加。

若 $h<1$，其余密度由唯一性、紧性和第 1 节排除，(7) 低于所有 $k\ge K$ 的固定列极限。若 $h=1$，内部其他闭区间仍有正间隔，低分端须与 $g_k$ 比较。由 (2)，前三种方向只需 $\mathcal C_*<0$。方向 IV 有 $g_k=1-1/k+O(k^{-2})$，所以 $\mathcal C_*<-1$ 时仍取 (7)，$\mathcal C_*>-1$ 时每个有限位置严格超过本列极限。第 6 节将排除相等情形。这样在有限串胜出的每种情形，最坏列恰为 $K$，因为每个足够大的 $k$ 都有 (7) 且这些局部最小值严格增加。

## 5. 证明 (6) 的有理区间证书

先从 (5) 得
$$
 -D^2\log A\le b^2 f(2e-0.99x). \tag{8}
$$
除方向 II 外，直接用 $D^2\log(1+\lambda)\ge0$ 和 $-E\le b^2 f(2e-1)$。方向 II 满足
$$
 -D^2\log A=V-2W-E-D^2\log(1+\lambda).
$$
这里 $V-2W-E=2e b^2 f+e^2w-W\le2e b^2 f$，且
$$
 D^2\log(1+\lambda)\ge\frac{\lambda}{1+\lambda}(V-W)
 \ge 0.99x\, b^2 f .
$$
最后一步用 $\lambda\ge U=t(1-x^p)$ 以及 $\sigma>5$。

为把无穷区间变为一个有界长方体，令
$$
 r=\frac{1+t}{bu},\quad
 M=\frac{\mu}{bu},\quad
 U_2=\frac V{b^2u},\quad U_3=\frac J{b^3u},\quad U_4=\frac L{b^4u},\qquad B=e(1+e).
$$
有 $0<u<0.28$，$0<x<1$。由[小区间估计](density-shape.md) (4)，
$$
 1+1.99 r\le M\le1+2r,\quad
 U_2=B+a+e w',\quad a=u r^2 x,\quad w'=w/(b^2u)\in[0.97a,a].
$$
利用 $h=uM^2/U_2\le1$ 得 $u r^2<1.03$。若 $u\ge0.05$ 则 $r<5$。若 $u<0.05$，则
$$
 U_2\le4.06,\qquad
 U_3\ge B(d_0-3u w')>2.8,\qquad M U_3=2U_2^2.
$$
仍得 $r<6$。

在长方体 $[0,0.28]\times[0,6]\times[0,1]$ 上，[证书](verify_density.py)的 `correction` 按以下公式计算。这里方括号表示区间，$\ell_0=a u r(1+x)$，$g_0=a(ur)^2(1+4x+x^2)$。
$$
\begin{aligned}
 U_3&\in \ell_0(1+e[0,1])+B(d_0-3u w'),\\
 U_4&\le (1+e)g_0+B(d_0^2-6euB+3(uw')^2-6u w'd_0).
\end{aligned}
$$
第一行用 $0\le j\le W(1+2t)$，第二行用 $0\le g\le W(1+6W)$ 并删去非正项。舍弃不满足 $d_0>2uM,\ h\le1,\ M U_3=2U_2^2$ 的盒子，用等式再相交收紧 $U_3$ 和 $h$。把 $U_4$ 的上界代入 $T=2U_2 U_4/U_3^2$，只需检查
$$
 h-\frac{h^2}2-\frac52+
 h(2e-0.99x)B/U_2+T+
 (3-T)\frac{u r^2(1-x)^2}{4U_2}<0.
$$
确实，$1/V=u r^2(1-x)^2/U_2$，而 $V=\mu^2/h\ge4$，所以代入 $T$ 的上界仍是上界。该检查用 3,187 个终端盒子完成，其中 1,417 个直接判负，其他盒子由必要条件排除。全程用向外舍入的整数端点。

## 6. 临界值的排序和方向 IV

只在 $h=1$ 时比较。记 $F=\mu^2-V,\ Q=2V^2-\mu J$，在 $F=0$ 处 $Q=\mu DF$。第 2 个等式 $Q=0$ 标出唯一接触点。在这个点 (4) 变成
$$
 \mathcal C_{\rm IV}=\frac{L}{2V^2}-\frac{2W+E}{V}-2 .
$$
[同一证书](verify_density.py)中 `critical_data` 直接计算 $F,Q,\mathcal C_{\rm IV}$ 及[密度函数证明](density-shape.md)式 (2) 中权重的分子分母。为统一控制长模式，计算时使用
$$
 v=1/p,\qquad s=(t+1/2)/p,\qquad x=\frac{s-v/2}{s+v/2},\qquad q=x^p .
$$
把 $\mu,V,J,L$ 各除以 $p,p^2,p^3,p^4$，$F,Q$ 相应除以 $p^2,p^4$。权重写成
$$
 \frac{(1-e^2)(s-v/2)^2(1-q)^2}{4e^2v^2 q}.
$$
用交叉相乘比较，可允许区间下端 $v=0$ 或 $q=0$。

**区间如何包住唯一解。** 先取一个 $e$ 区间。对于整个区间，用两个 $s$ 端点分别验证 $F<0$ 和 $F>0$。因 $F$ 对 $t$ 严格递增，$F=0$ 在其中给出连续曲线。再对 $e$ 的左右端点分别细化 $s$ 包围，验证左端 $Q>0$，右端 $Q<0$。连续性给出解，前一页证明了唯一性。最后在整个解盒上比较权重并判断 $\mathcal C_{\rm IV}+1$ 的符号。浮点初值只用于建议区间，两端变号与后续比较均由有理不等式确认。

* 对 $14\le p<256$，逐个检验。唯一低于 1,187,224 的是 $p=55$，权重在 $(1\,187\,190.198,1\,187\,190.207)$。$\mathcal C_{\rm IV}+1$ 在 $p\le98$ 时为负，在 $p\ge99$ 时为正。最近的两项在 $p=98$ 时小于 $-0.000092$，在 $p=99$ 时大于 $0.001344$。
* 对 $p\ge256$，将 $v\in[0,1/256]$ 均分成 256 个闭区间，全部解盒有 $0<s<0.086$。此时 $q\le\exp(-1/s)<10^{-5}$，由 $\log((1-y)/(1+y))\le-2y$ 取 $y=v/(2s)$ 即得。用整个 $[0,10^{-5}]$ 代替 $q$ 仍可验证上述变号、权重大于 1,187,224 和 $\mathcal C_{\rm IV}+1>0$。

相邻的 $p=56$ 给出 $Z_{56}<1\,187\,225$。这些比较连同 (6) 完成[分类定理](density.md)。程序的运行入口是 `python3 -B -E -S verify_density.py`，区间四则运算见[整数实现](triple/rigorous.py)。
