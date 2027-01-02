# 长度 16 的分界与唯一临界密度

本页证明[最优常数分类](density.md)中关于连续密度的结论。后一页[有限长度与取整](density-onset.md)把连续最小值转成原始整数问题。这里始终固定 $p\ge1$ 和 $z>0$，比较不同权重时另作说明。

[Lean 中的首次接触定理](../Lean/Barrier.zh-CN.md#contact)用保持 $e$ 不变、减小半径的方法给出临界权重的存在性和唯一性。它适用于任意指定的模式长度集合，还给出[显式上下界](../Lean/Barrier.zh-CN.md#witness)和[最先达到的两个长度](../Lean/Peak.zh-CN.md)。下文进一步讨论取到低谷的半径及其二阶导数。

## 1. 从字面命中计数到两个导数

记 $U=x+\dots+x^p$，$0<x<1$。按[原计数模型](pattern-families.md)，$k\ge1$，有
$$
 B_k(x)=\sum_{n\ge1}b_{n,k}x^n
 =\frac{x^\epsilon}{1-x}\left(\frac{x}{1-x}\right)^{k+d} W_{k+\rho}(x),
 \qquad W_0=1,\quad W_1=U+\epsilon,\quad
 W_{i+2}=U W_{i+1}+zx^p W_i.
$$
这是把二项式核 $\binom{n-j}{s}$ 对 $n\ge j$ 求和，再用等比级数的 $s$ 阶导数。两根记为 $\lambda>0,\nu<0$，则
$$
 (\lambda-\nu)W_i=(\lambda+\epsilon)\lambda^i-(\nu+\epsilon)\nu^i,\qquad
 P(x)=\lim_{k\to\infty}B_{k+1}(x)/B_k(x)=\frac{x\lambda}{1-x}.
$$
因为 $\lambda+\nu=U>0$，第二根的模严格较小。Lean 逐步证明了[求和](../Lean/Patterns/DensitySeries.lean)、[两根展开](../Lean/Patterns/DensityDominant.lean)、[字面计数的极限](../Lean/Patterns/DensityWords.lean)和[导数公式](../Lean/Patterns/DensityCalculus.lean)。

令 $D=x\,d/dx$，在本页中
$$
\begin{aligned}
 t&=\frac{x}{1-x},& R&=\frac{x^p}{1-x^p},&
 W&=t(1+t),& Y&=R(1+R),\\
 c&=(p-2)/2,& m&=t-pR,& w&=W-p^2Y,& b&=c-m,\\
 e&=\frac{U}{\sqrt{U^2+4zx^p}},&
 f&=e(1-e^2),& u&=1-e.
\end{aligned}
$$
不带下标的 $b$ 是一个实参数。$m,w$ 分别是对 $\{0,\ldots,p-1\}$ 赋权 $x^i$ 后的均值与方差。因此 $Dm=w,\ 0\le m\le t,\ m\le(p-1)/2$。最后一式由配对 $i,p-1-i$ 得到。还有
$$
 w\le m(1+m),\qquad m(1+m)-w=pR(p-1-2m).
$$
记 $\mu=D\log P$，$V=D\mu$，$H=\mu^2/V$。直接求导得
$$
 De=-bf,\qquad
 \mu=2+t+c(1-e)+em=2+t+m+bu,\qquad
 V=W+ew+b^2 f>0. \tag{1}
$$
尤其四个方向共用 $H$。$x\uparrow1$ 时 $H\to1$，$x\downarrow0$ 时 $H\to\infty$。

## 2. 哪些长度允许 $H<1$？

先将 $e$ 当成独立参数。给定 $0<h\le1$，设 $F=\mu^2-hV$。对固定 $0<e<1$，$F$ 随 $t$ 严格增加。实际上
$$
 w_t=(1+2t)-p^2(1+2R)R_t\le(1+2t)m_t,
$$
因为 $m_t=1-pR_t\ge0$，$p(1+2R)-(1+2t)=p-1-2m\ge0$。故
$$
 F_t\ge 2\mu-h(1+2t)
     + e m_t\left[2\mu-h(1+2t)+2h b(1-e^2)\right]>0 .
$$
这里 $b\ge-1/2,\ \mu\ge3/2+t$。在 $t=0$ 和 $t\to\infty$ 两端有
$$
 F(0,e)=(2+c(1-e))^2-h c^2 f,\qquad F(t,e)\longrightarrow+\infty.
$$
第二式在 $h=1$ 时也成立，因 $m,w$ 有界且 $\mu\ge t+3/2$。

对 $p=1,2$ 直接有 $F(0,e)>0$。对 $p\ge3$ 记
$$
 \Phi_p(e)=\frac{(1+4/(p-2)-e)^2}{e(1-e^2)}.
$$
给定 $e$，能否使 $H<h$ 恰取决于 $\Phi_p(e)<h$。对 $3\le p\le13$，
$$
 (15/11-e)^2-f =
 (e-4/5)^2(e+8/5)+(e-4/5-57/550)^2+
 \frac{449}{15125}-\left(\frac{57}{550}\right)^2>0.
$$
而 $p=14,\ e=5/6$ 时 $(4/3-e)^2-f=-1/216$，且 $\Phi_p(e)$ 随 $p$ 严格下降。这个长度分界及长模式的显式证人已经由 [Lean](../Lean/Patterns/DensitySharp.lean)直接在 $B_{k+1}/B_k$ 的极限上证明。

## 3. 临界权重的存在性

以下 $p\ge14$。若 $F\le0$，则 $b>0$。否则 $|b|\le1/2$，而
$(2+t+em)^2>W+em(1+m)+1/4$ 由 $m\le t$ 直接展开，矛盾。
若 $h>\min\Phi_p$，使 $F(0,e)<0$ 的 $e$ 构成一个开区间，因为
$(1+4/(p-2)-e)^2-h f$ 在 $0<e<1$ 上严格凸且两端为正。对区间内的每个 $e$，由第 2 节有唯一 $x_h(e)\in(0,1)$ 使 $F=0$。对应的权重是
$$
 z_h(e)=\frac{1-e^2}{4e^2}\frac{U(x_h(e))^2}{x_h(e)^p}. \tag{2}
$$
对固定 $e$，右端作为 $x$ 的函数的对数导数为 $-2b$，在 $0<x\le x_h(e)$ 严格为负。$x_h(e)$ 在区间两端趋于 0，故 $z_h(e)$ 趋于无穷。记
$$
 Z_p(h)=\min_e z_h(e),\qquad Z_p=Z_p(1).
$$
于是 $z<Z_p(h)$ 时处处 $H>h$，相等时 $H\ge h$ 且可取等号，更大的权重给出 $H<h$ 的点。

特别地，$z>Z_p$ 时有内点最小值 $h(z)<1$。保持最小点的 $e$ 不变、增加 $z$ 会使 $x$ 减少，从而 $F$ 变负，所以 $h(z)$ 随 $z$ 严格下降。对任意 $h>\min\Phi_p$ 且 $h\le1$，权重超过 $Z_p(h)$ 即有 $h(z)<h$，而 $h(z)>\min\Phi_p$ 始终成立。这就给出大权重极限。

## 4. 把所有可能的低点限制在小区间

以下为唯一性和取整界准备定量估计。令
$$
 \sigma=\frac{p}{1+2t},\qquad A_0=2+t+m.
$$
**若 $F\le0$，必有 $\sigma>5$。** 为证明它，先把 (1) 按 $u=1-e$ 展开，
$$
 \frac{F}{ub^2}=
 \frac{B}{u}+2A+hC-2h+(1+3h)u-hu^2,\qquad
 A=\frac{A_0}{b},\quad C=\frac{w}{b^2},\quad
 B=\frac{A_0^2-h(W+w)}{b^2}. \tag{3}
$$
下式由 $t=m+pR$ 展开可验。
$$
 A_0^2-W-w=2(1+m)(2+m)+(p+2)pR .
$$
故 $B\ge2m^2/b^2$。用 $B/u+(1+2h)u\ge2\sqrt{(1+2h)B}$ 得
$$
 b\ge 2+t+(1+\sqrt6)m,\qquad
 p/2\ge3+t+(2+\sqrt6)m.
$$
这里用了 $h\le1$ 及 $\sqrt{2(1+2h)}/h\ge\sqrt6$。先得 $\sigma>1$。由 $x=(p-\sigma)/(p+\sigma)$ 和 $p\ge14$，
$$
 x^p\le \exp(-2\sigma),\quad
 x^{p-i}\le \exp(-5\sigma/3)\quad(0\le i\le2),\qquad
 \frac{pR}{t}\le\frac{2\sigma \exp(-5\sigma/3)}{1-\exp(-2\sigma)}.
$$
最后一个上界在 $\sigma\ge1$ 递减，先用 $\sigma>1$ 得 $m>t/2$，代回得 $\sigma>3$。再用 $\sigma>3$ 得 $m>0.95t$，代回得 $\sigma>5$。

**$\sigma>5$ 上的导数界。** 记
$$
 j=Dw=W(1+2t)-p^3Y(1+2R),\qquad
 g=Dj=W(1+6W)-p^4Y(1+6Y).
$$
在这段区间里
$$
 m\ge0.99t,\quad 0.97W\le w\le W,\quad
 j>0,\quad g>0,\quad m j>w^2 . \tag{4}
$$
为核对常数，置 $E=\exp(-5\sigma/3),\ q=x^p<1/20000$。有
$$
 \frac{p^2Y}{W}=\frac{4\sigma^2 x^{p-1}}{(1+\sigma/p)^2(1-q)^2}
 \le\frac{4\sigma^2 E}{(1-q)^2}<0.03 .
$$
将右侧乘 $\sigma^2(1+6Y)$ 仍小于 1，得到 $g>0$，因为 $(1+2t)^2\le1+6W$。另一方面
$$
 m j-w^2=t^2W-pRW(1+2t)-t p^3 Y(1+2R)+2Wp^2Y+p^4 R^2Y.
$$
两个负项的绝对值之和除以 $t^2W$ 至多
$$
 \frac{4\sigma E}{1-q}+
 \frac{8\sigma^3 E(1+2R)}{(1-q)^2}<1 .
$$
以上只用了 $x^{p-i}\le E$ 和 $1/t=2\sigma/(p-\sigma)$。所有数值界在 $\sigma=5$ 直接放大即可，$\sigma^i E$ 对 $i\le4$ 已递减，$\exp(25/3)>4000$。这也给出 $j>0$。

## 5. 唯一性和二阶非退化

固定 $z$，以 $\log x$ 为自变量。$\sigma>5$ 是一个区间，且其上 $b>0$，因为 $m\le t$ 且 $p\ge14$。由 (4)，$m$ 递增且对数凸，$w$ 递增且凸。$R$ 为正指数和，也递增且对数凸。由于 $Dm=w,\ Dw=j$，$1/b$ 同样递增且对数凸。因此 $A$ 和 $B$ 递增且对数凸，$C$ 递增且凸。对 $B$ 要使用
$$
 b^2 B=(1-h)A_0^2+h\left[2(1+m)(2+m)+(p+2)pR\right]
$$
以及正的对数凸函数在乘法和加法下封闭。

由 (1)，$D\log u=b e(1+e)>0$ 且严格递减。所以 $\log x$ 关于 $\log u$ 递增且凸。改用 $\log u$ 后，$A,B$ 仍对数凸，$C$ 仍凸，$B/u$ 也对数凸。式 (3) 最后两项的二阶导数是
$$
 u(1+3h-4hu)>0.
$$
因此 (3) 关于 $\log u$ 的二阶导数严格为正。凡有 $F=0, DF=0$，该点就是这个区间内唯一的零点，且 $D^2F>0$，第 4 节排除了区间以外的非正值。反之，在 $z=Z_p(h)$ 时必有内点接触，所以触点唯一，$D^2H>0$。这同时证明 $Z_p$ 可以由 $H=1,DH=0$ 唯一确定，且 $z>Z_p$ 时 $H$ 的全局最小点唯一且二阶非退化。

还有一个在[取整证明](density-onset.md)中要用的限制。在触点，$0=DF=W F_t-b f F_e$，由第 2 节知 $F_e>0$。写成
$$
 h b^2(3e^2-1)>2b\mu+h w,\qquad
 3e^2-1>2\mu/b\ge2(1-e)
$$
即得 $0<u<0.28$。
