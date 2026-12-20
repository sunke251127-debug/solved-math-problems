# 何时首个奇数列的一阶条件足以排除全部长串

2026-12-20 · [两段定理](03-return.md) · [两根展开](03-return-moments.md) · [有界密度](03-return-middle.md)

**定理。** 取 $P,K\to\infty$，$j$ 为首个保留奇数，$m=j+1,\ L=\log(4m)$。设 $0<h\le L+6/L$，其中 $h=2m\operatorname{arsinh}(1/(2\sqrt\Lambda)),\ \Lambda=z/P^2$。当 $d_j(P,\Lambda)\ge0$ 时，对充分大的 $P,K$ 一致有
$$
 n-\epsilon>4pr,\quad p\ge P,\ k\ge K
 \quad\Longrightarrow\quad G>D_K(\Lambda)
$$
（只比较正中心）。如果 $d_j=0$，方向 IV、$p=P,k=j$ 的二阶修正严格为正。反之 $d_j<0$ 时该列全部充分长的串严格低于参考值。

证明按子列进行。下文假设有违例序列，沿子列固定方向及奇偶性。$u/r=(n-\epsilon)/(pr)$ 有界的情形已由[有限密度命题](03-return-middle.md)排除，所以只需 $u/r\to\infty$。使用[两根展开第 2 节](03-return-moments.md)的 $t=s/(u-r/2)\to0$，并写 $\lambda=z/p^2$。

## 1　一阶项的精确形式

对实际奇数 $r$，令 $m_r=r+1,\ \sigma=\operatorname{arsinh}(1/(2\sqrt\lambda)),\ x=\tanh\sigma,\ y=m_r\sigma$。置
$$
 E_r=\frac{\cosh^2\sigma}{\sinh^2 y},\qquad
 T_r=\frac{d\log(1+E_r)}{d\log\lambda}
   =\frac{x(m_r\coth y-x)}{1+(1-x^2)\sinh^2 y}.
$$
归一铺砖单格质量取 1，双格取 $\lambda$。记无前缀的平均单格数为 $\mu_i$。由[铺砖两矩](03-recovery-kernel.md)，
$$
 \mu_i=(i+1)x\{\tanh\ \text{或}\ \coth\}((i+1)\sigma)-x^2
$$
（偶、奇分别取第一、第二个函数）。令 $J_r=(\mu_{r+1}-\mu_{r-1})/2$，则 $0<J_r\le2x$，由 $0<(\,a\tanh a\,)'<2$。又 $(\mu_{r-1}+\mu_{r+1}-2\mu_r)/2=-T_r$，由质量 Cassini 取单格质量的对数导数。定义
$$
 d_{r,s}=p+1-sT_r+J_r,\qquad d_r=d_{r,r+1}.
$$
对实际含前缀的相邻比，
$$
 \left.\frac{d\log R}{dt}\right|_0\le-\frac{d_{r,s}}{sp}
 \le-\frac{d_r}{sp}.                                             \tag{1}
$$
无前缀时首式为等号。证明如下。无前缀的归一长度代价期望为 $i/2+v\mu_i/2$，其中 $v=1/p$。用 $u=s/t+r/2$ 展开下降幂，$\log R$ 的一次项乘 $-sp$，得到
$$
 p+1+\{(s-1)\mu_{r-1}+(s+1)\mu_{r+1}-2s\mu_r\}/2 .
$$
当有前缀时，$\mu_i$ 要替换成
$$
 \mu_i+\beta_i(\mu_{i-1}-\mu_i-p),\qquad
 \beta_i=\frac{v C_{i-1}}{C_i+v C_{i-1}},\quad C_i=C_i(0)
$$
（使用[两根展开](03-return-moments.md)的记号）。奇数 $r$ 时 $\beta_r$ 大于两个相邻值，因 $C_{i-1}/C_i$ 在奇数行大于 $1/\xi$、在偶数行小于 $1/\xi$，见该文式 (1)。同时 $\mu_{r-1}-\mu_r<-x$ 而偶数行的差大于 $-x$。故中心的附加项小于两侧附加项，由此得 (1)。$s\le r+1$ 给最后一步。

当 $p=P,r=j$ 时 $d_r$ 正是[奇列一阶项](04-critical.md)，它随 $\Lambda$ 严格下降至 $P-j$。若 $h\to\infty,\ h=O(L)$，由显式式子
$$
 m T_j=(1+O(h^2/m^2+\exp(-h)+1/m))\,2mh\exp(-h),\qquad
 d_j=P+1-mT_j+O(h/m).                                            \tag{2}
$$
当 $h$ 有界则 $T_j=h/\sinh h+o(1)$，在零处取连续值。这些估计来自 $x=\tanh(h/(2m))$，可在 (2) 的相对误差内直接保留 $x$ 的三次余项。特别地 $d_j\ge0$ 强制
$$
 P\ge(1/2-o(1))L
$$
（先将 $h$ 放大到 $L+6/L$），而 $h$ 有界时更有 $P\gtrsim m$。当 $j>P$，根 $W$ 大于 $200P^2$，因为固定 $\Lambda=200$ 时 $mT_j$ 指数小。若 $P$ 比 $L$ 小很多，根可能有 $h(W)\ge L+3$。后一情形并不需要在该点使用上述长度定理，见第 5 节。

## 2　先剔除指数小的列与偶数行

令 $y_0=(r+1)\operatorname{arsinh}(1/(2\sqrt\lambda))$，此处也允许偶数 $r$。若 $y_0\ge10\log r$，则[长串估计式 (2) 至 (4)](03-window-tail.md)已经给出 $G>D_k(\lambda)$。确实偶数 $r$ 无须限制，奇数 $r$ 将 $\lambda$ 提高至多 $\exp(0.44/p)$ 倍后，$y_0$ 仍至少为 $9\log r$（由 $\operatorname{arsinh}$ 的凹性）。故
$$
 (r+1)^2\frac{\sinh(2y_0/(r+1))}{\sinh(2y_0)}=o(1),
$$
用单调性在 $9\log r$ 代入即可。这里用的是该文前两节的条件判断，不需要其全局权重上界。

因此只剩 $y_0\le10\log r$。偶数 $r$ 时可直接由同一长串估计在所有权重下排除。下面 $r$ 为奇数，故 $r\ge j$。

## 3　从精确一阶符号到一小段上的严格比较

以下在 $y_0=O(\log r)$ 且 $(1+y_0)/p^2\to0$ 的条件下，证明
$$
 d_r\ge0,\quad 0<t\to0
 \quad\Longrightarrow\quad \log R(t)<\log R(0).                 \tag{3}
$$
并且 $\log R$ 在零点二阶导数严格负。用[两根展开式 (4)](03-return-moments.md)
$$
 \ell(t)=\log R(t)=B(t)+J(t)+{\cal E}(t),\qquad
 J(t)=\log(1+E_r(\lambda\exp(-2a(t)))),\quad a(t)=\log\phi(\tau(t)).
$$
这里 $T=T_r(\lambda\exp(-2a))$，$y=m_r\operatorname{arsinh}(\exp(a)/(2\sqrt\lambda))$。则
$$
 J'=-2T a',\qquad J''=-2Ta''+4(\partial_{\log\lambda}T)(a')^2 .
$$
有 $a'(0)=-1/(2p)$，$a''(t)=1/12+o(1)$，由 $\tau=t+O(t^2/p)$ 和 $\log(\sinh w/w)=w^2/6+O(w^4)$ 即得，各阶导数可在固定小圆盘求得。统一有
$$
 T\asymp (1+y)\exp(-2y),\qquad
 |\partial_{\log\lambda}T|\le C(1+y)T .
$$
可从 $T$ 的表达式看出，$\sigma=y/m_r=o(1)$，$x\coth y$ 在 $y$ 小时与 $1/m_r$ 同阶，$y$ 大时与 $y/m_r$ 同阶。对数导数用 $\partial_{\log\lambda}\sigma=-x/2$，且 $\sinh,\coth$ 的对数导数乘 $y$ 分别为 $O(1+y)$ 和 $O(1)$，分子中的 $x^2$ 与首项之比至多 $x/m_r$。因此
$$
 |{\cal E}^{(i)}|\le (\log r)^D(r^{-2}+T/r),\quad i=0,1,2.
$$

取足够小的固定 $\delta>0$。在 $0\le t\le\delta/\sqrt{1+y_0}$ 内只需考虑 $t=o(1)$，有 $y/y_0\to1$ 且 $(1+y)(a')^2\le C'\delta^2+o(1)$。由以上估计及 $B''=-(1/2+o(1))/r$ 得
$$
 \ell''\le-c(1/r+T)<0 .                                         \tag{4}
$$
在 $t\ge\delta/\sqrt{1+y_0},\ t\to0$ 有 $p t\to\infty$，所以 $a'\ge t/20$，并且 $(\log r)^D/r=o(t)$。于是 $\ell'\le-c'(1/r+tT)<0$。结合 (1) 得 (3)。这里的积分只沿着 $[0,t]$，区间内估计的一致性也可由选取任意坏点子列得到。

## 4　比较其他模式与其他分数

**情形一，$h\to\infty$。** 从 $y_0\le10\log r$、$\lambda\le\Lambda\le m^2/h^2$ 得 $r=O(m\log r)$，故 $\log r=O(L)$。于是由 $p\ge P\gtrsim L$，有 $(1+y_0)/p^2\to0$。还要核实 $d_r\ge0$。先固定 $\Lambda$，将奇数指标连续化，记 $b=r+1\ge m,\ x=\tanh\sigma,\ \sigma=h/(2m)$。此时
$$
 D_b=P+1-bT_{b-1}+J_{b-1}.
$$
这里的 $D_b$ 只表示一次项。对 $b\sigma\ge h/2\to\infty$，$bT_{b-1}$ 的对数导数至多 $2/b+o(1/b)-(2-o(1))\sigma\le-\sigma$。事实上取 $T$ 的分子 $b\coth(b\sigma)-x$ 对数导数上界为 $1/(b-x)$，分母对数导数为 $(2-o(1))\sigma$。而
$$
 J_{b-1}=\tfrac12 x[(b+1)\tanh((b+1)\sigma)-(b-1)\tanh((b-1)\sigma)] .
$$
求导并对两项用中值定理，得 $|J_{b-1}'|\le Cx\sigma (1+b\sigma)\exp(-2b\sigma)=o(\sigma b T_{b-1})$。故一次项在 $b\ge m$ 严格递增。再用真实整数行中 $d_r$ 随权重递减及 $p\ge P$，即得 $d_r(p,\lambda)\ge d_j(P,\Lambda)\ge0$。由 (3) 排除。

**情形二，$h$ 有界。** 与[有限密度定理第 1 节](03-return-middle.md)相同，全参数量级界允许只考虑 $p/P,\ r/m$ 有界。此时 $p\gtrsim m,\ \lambda\gtrsim r^2$，$y_0$ 有界。$r=j$ 时由单调性 $d_r\ge0$，用 (3)。当 $r>j$ 时，即使 $d_r<0$，由 (1) 有 $\ell'(0)\le1/p$，由 (4) 有 $\ell''<-c$。因而
$$
 \ell(t)\le\ell(0)+O(p^{-2})=\ell(0)+O(m^{-2}).
$$
这不足以抵消奇数行之间的距离。事实上令 $A_b(\Lambda)=b E_{b-1}(\Lambda)$（$b$ 偶），则
$$
 A_{r+1}(\lambda)\le A_{r+1}(\Lambda)
             \le\frac{m}{r+1} A_m(\Lambda).
$$
第二步用 $\sinh z/z$ 递增。记 $O_i$ 为第 $i$ 个奇数参考量，$A_m\gtrsim m$，从定义
$$
 O_r(\lambda)-O_j(\Lambda)
 \ge A_m\left(\frac m{m+1}-\frac m{r+2}\right)
 \gtrsim A_m/m .
$$
而 $G(0)\ge O_r(\lambda)$，由[固定列比较](01-zeta2.md)或[质量公式 (1)](03-return-moments.md)直接可知。这里 $A_{r+1}(\lambda)\gtrsim r$。改动 $\ell$ 引起的最坏向下误差至多 $O((r+A_m)/m^2)$，小于上述间隔。故此情形也无违例。

这证明了全部长串严格比较。若 $d_j=0$ 且 $h\le L+6/L$，在临界列 $r=j$ 必有 $y_0=h/2$。式 (1) 首项为零，(4) 在零点严格负。由 $t=sp/n+O(n^{-2})$（固定 $P,K$），$G-D$ 在 $1/n$ 处的二阶系数严格正。

## 5　根在返回区间以外时

对 $j>P$，若 $h(W)\ge L+3$，无需用 $d_j=0$ 时的二阶判号。此时 $W>200P^2$，已由有限密度的严格违例排除，且 $W<V$。一般 $W<V$ 时也一样。若 $W\ge V$，则 $h(W)\le h_V<L+6/L$，前面关于 $d_j=0$ 的结论完全适用。在 $z>W$ 时若仍有 $h>L+3$，有限密度本身已经严格失效。$h\le L+3$ 时参考值为奇数项，$d_j<0$ 给出充分长串严格违例。以上说明两段定理不要求 $P$ 总在 $\log K$ 以上。
