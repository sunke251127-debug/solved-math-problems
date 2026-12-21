# 七号起点无长串根时的完整分类

2026-12-21 · [低分数定理](07-search-low.md) · [两种移位](07-search-inner.md) · [整数及有理数程序](two_search_band.py) · [记录](verification/two_search_band.txt)

## 1　全轴结论

在所有实际 $p\ge7,\ k\ge K$、四方向、全部正支撑有限串长上，
$$
 \boxed{\qquad E(7,K)=[0,\infty)\qquad(K=1,2,3,5,7).\qquad}
$$
这些参数下没有有限中心取等。结合[截断 4 的短串](07-search-more.md)与[截断 6 的迟发短串](07-search-seven.md)，得到以下完整分类。

| $K$ | $E(7,K)$ | 端点的有限取等 |
|---|---|---|
| 1、2、3、5、7 | $[0,\infty)$ | 无 |
| 4 | $[0,T(7,4)]$ | III，$p=7,k=4,n=12$ |
| 6 | $[0,T(7,6)]$ | III，$p=7,k=6,n=16$ |

两个有限端点分别为[短串方程](07-search-more.md)的唯一正根，$T(7,4)$ 在 840 与 841 之间，$T(7,6)$ 在 31656 与 31657 之间。表中的拆分允许同方向等价。这里的全轴分类限定于 $j(K)\le7$。另有[长串根结论](07-search-seven.md)及其[延伸](07-search-bridge.md)覆盖 $8\le K\le27$。

关键进展是对下列无穷带证明
$$
            G>D(7,z,7)\qquad \text{对所有 }z\ge0 .
$$
低分数仍使用各自允许的截断，特别是实际 $k=4,6$ 不需要比较 $D(7,z,7)$。

| 实际 $p$ | 实际 $k$ | $A$ | $B$ | $z_0$ |
|---|---|---|---|---|
| 7 至 14 | 至少 75 | $27/5000$ | 110 | 31657 |
| 15 至 25 | 至少 16 | $27/5000$ | $\lfloor7z_0/2000\rfloor$ | $\lfloor\zeta_{\rm all}(p)\rfloor$ |
| 至少 26 | 至少 16 | $3/1000$ | 2429 | 404940 |

下面对每行证明全权重估计 $-G\le Az+B$。在 $z_0$ 处，程序逐行检验 $Az_0+B<-O_7(7,z_0)$。于是由 $-O_7(7,z)/z$ 递增，$z\ge z_0$ 时 $G>O_7(7,z)\ge D(7,z,7)$。首行较小权重已有[低分数定理二](07-search-low.md)。其余两行使用[全局端点公式](03-window-full.md)，取起点 $p$ 或 26，利用基准的单调性。这里实际使用[奇列整数程序](critical.py)求出 15 至 26 的 $\zeta_{\rm all}$ 下侧有理界，取其整数部分。对于表外实际参数，在所给五个截断分别使用低分数定理一。最后由固定列极限逼近得到等号。

## 2　证明框架

沿用[长度比证明](07-search-growth.md)第 2 节的 $i>j,\ d=i-j,\ N=k+1,\ h=1/N,\ D=d/N,\ \ell=p-2$，另记 $\xi=1/d$。按[配对证明](07-search-transport.md)把首边 $e,f$ 分开，比较
$$
 T=a_i c_j+a_j c_i-2b_i b_j,\qquad
 NT\le A d^2 M b_{i-1}b_j+\frac{B\theta d^2}{N}b_i b_j .             \tag{1}
$$
其中 $M=\max(1/i,1/(R-j+1))$，$R=\lfloor(k+\rho)/2\rfloor$。当 $p\le25$，
$$
     \theta=\frac{1-b_{i+1} b_{j-1}/(b_i b_j)}{D}
            \ge\max\left(\frac95,\frac{4(1+\xi)}{1+2D+4h}\right)
$$
在完整中行上计算。若 $p\ge26$，始终用方差估计对应的 $\theta=4$。同一实际参数的所有分支使用同一种求和式。支撑外的零项及同下标按原文处理。对 (1) 先合并首边再逐反对角线相邻抵消，即得全权重界。

## 3　支撑边缘

沿用[配对证明](07-search-transport.md)第 5 节和[边缘比较](07-search-score.md)第 4.3 节。写
$$
 \delta_p=1-\frac{3}{2(p-1)(p-2)}.
$$

### 3.1　右邻新增的双格

设 $q=-1$，只需 $X\ge2,\ q'\ge1$。写 $W=X+\ell$。之前的二项式比给出
$$
 f_1(W)\frac{D_{s+1,0}(X-2)}{D_{s,1}(W)}
 \le\frac{1}{p^2\delta_p^2}\frac{W^2}{(W+2)(W+3)}.
$$
这里在[原来的二项式比](07-search-transport.md)中用 $B_0/A_0\ge(1+(s+1)/W)^p$，再用[双曲正弦估计](07-search-mid.md)第 2.1 节的 $\sinh(py)\ge p\delta_p e^y\sinh y$。其中 $y=\tfrac12\log(1+(s+1)/W)$。

* 若 $d=1$，$q'\le2,\ Y\ge W-1$，故由原比较有
  $f_{q'}(Y)\le(1+1/s)^2(1+2/W)f_1(W)$。末个线性因子被上述分式吸收。
* 若 $d\ge2$，则 $Y-W\ge(d-1)\ell-1$。令
  $a_*=\min(q'-1,\lceil1+2d/(p-1)\rceil)$。$S^{q'-1-a_*}$ 的系数对称且单峰，中点不超过 $Y-W$，因为 $q'\le2d$。因此 $x^{W-Y}S^{q'-1-a_*}\preceq U$。其余 $a_*$ 个 $S$ 换成 $U$，如[移位证明](07-search-inner.md)式 (4) 的增长比较，有
  $f_{q'}(Y)\le(1+(a_*+1)/s)^2 f_1(W)$。由于 $p\ge7$，$a_*+1\le2+\lceil d/3\rceil\le d+1$。

在[边缘比较](07-search-score.md)的第一式中使用 $R-j+1\le d+1,\ i\ge k/2$，以及 $q'/m'=q'/(q'+j)\le2d/(i+d)$。合并后有
$$
 \frac{N^2p^2(R-j+1)T}{d^2 b_{i-1} b_j}
 \le\frac{8(1+1/k)^2}{\delta_p^2}
 \begin{cases}
  2(1+1/k)^2/(1+2/k),&d=1,\\
  (1+1/d)(1+(d+1)/k)^2/(1+2d/k),&d\ge2 .
 \end{cases}
$$
第二行用
$$
 \frac{(1+(d+1)/k)^2}{1+2d/k}
      =1+\frac2k+\frac{(d-1)^2}{k(k+2d)}\le1+\frac2k+\frac18
$$
及 $1+1/d\le3/2$。这里 $d\le(k+2)/2$。两行的最终上界均随 $k,p$ 非增，程序在各行最小参数检查其不超过 $ANp^2$，即得 (1)。

### 3.2　左邻新增的双格

设 $X=-2,-1$。由[原边缘比较](07-search-score.md)，
$$
 \frac{NiT}{d^2 b_{i-1} b_j}\le
   \frac{\ell^2(\ell-1)}{\binom{N+\ell}{\ell-2}}\le A .
$$
右侧分式随 $N,\ell$ 递减。最后一步和上一节一同由函数 **edges** 检验。

## 4　反向乘积

现在 $q,X\ge0$。设 $n_0$ 是该行 $N$ 的下限。取[配对证明](07-search-transport.md)第 3.2 节的 $H(q,X)$，在其中的二次式中配方，得
$$
 H(q,X)\ge p^2\left(1-\frac{3s}{(p^2-1)(s-1)}\right)
       \ge H_0=p^2\left(1-\frac{3(n_0-1)}{(p^2-1)(n_0-2)}\right).
$$
设 $\tau=a_jc_i/(b_i b_j)\ge1$。在本节写
$$
   u=q',\quad v=q+1,\quad x=u/N,\quad y=v/N.
$$
由[移位证明](07-search-inner.md)式 (4)，
$$
          \tau\le\frac{u(m+1)}{v m'}(1+a_*/N)^2,\qquad
          a_*\le d/2 .
$$

**$d=1$。** 此时 $a_*=0$。按该文第 3 节，除 $e=1,f=0,q\le2$ 外均有 $T\le0$。余下 $u=q+3,\ m'=m+2$，取
$$
      P_i=\frac{q(m+1)}{(q+1)m},\qquad
      P_j=\frac{(q+3)(m+3)}{(q+4)(m+2)} .
$$
同下标乘积给出 $T/(b_i b_j)\le \tau+P_i P_j/\tau-2$。右端随 $\tau\ge1$ 递增，故
$$
 \frac{T}{b_i b_j}\le\frac{(q+3)(m+1)}{(q+1)(m+2)}
                   +\frac{q(m+3)}{(q+4)m}-2 .
$$
当 $q=0,1,2$ 时依次至多为 $1,1/5,0$，因为 $m\ge3$。前两种有 $R-j+1=2,3$，且 $i\ge(N-q-2)/2,\ m+1\ge N/2$。由[长度比证明](07-search-growth.md)式 (4)，只用 (1) 右侧首项即够，所需条件为
$$
               AH_0(n_0-2)\ge16,\qquad AH_0(n_0-3)\ge72/5 .
$$

**$d\ge2$。** 取 $u-v=2d+e-f-1\le Cd,\ R-j+1\le(u+b)/2$。有 $m'\ge m+1$。如[保留二项式比](07-search-third.md)第 2 节，把 $\sqrt\tau$ 上估为 $\sqrt{u/v}(1+d/(2N))$，得
$$
       \frac{T}{d^2 b_i b_j}\le\frac{(C+(x+y)/2)^2}{uv}.
$$
可用下列三个分支，其中 $x-y\ge gh$。

| 条件 | $g$ | $b$ | $C$ |
|---|---|---|---|
| $f=0$ | 3 | 2 | 2 |
| $f=1,\ d\le4$ | 2 | 3 | $7/4$ |
| $f=1,\ d\ge5$ | 8 | 3 | 2 |

按同一证明，把 (1) 化成下列充分条件，
$$
 \frac{AH_0}{2(y+h)}
   \max\left(x,\frac{x(1-y-h)}{x+bh}\right)
       +Bxy\theta \ge (C+(x+y)/2)^2 .
$$
当 $p\le25$，用 $\theta\ge\max(9/5,2/(x+bh))$，这是[长度比证明](07-search-growth.md)式 (2) 的直接推论。其余用 $\theta=4$。程序函数 **reverse** 对 $0<y\le x\le1$ 按有理矩形二分，用
$h\le\min(1/n_0,y,(x-y)/g)$ 及 $x/(x+bh)\ge1/(1+b)$。末行 $p\ge26$ 只须在 26 检验。

## 5　正向乘积

设 $\tau=a_i c_j/(b_i b_j)\ge1$，回到 $x=(X+1)/N$。此处沿用[长度比证明](07-search-growth.md)式 (10) 的 $H_*$。

### 5.1　实际 $p\ge26$

用该文第 5.3 节的 Vandermonde 展开，取 $w=x/(p-1),\ \eta=1/425$，
$$
 H_*\ge25^2\sum_{a=0}^{10} c_a
 \prod_{b=0}^{a-1}\frac{1-(b+1)/17}{w+b\min(w,\eta)},
 \qquad c_0=\frac12,\qquad c_a=\frac{\binom{26}{a+2}}{25^{a+2}}\quad(a\ge1).
$$
程序函数 **large** 核对 $w^2(AH_*+4B)\ge16$。对 $w\le\eta$ 只保留 $a\ge2$ 的项，在 $\eta$ 处下估。对 $w\ge1/12$ 单用 $4B$。中间闭区间用有理数二分。

### 5.2　实际 $7\le p\le25$

按[移位证明](07-search-inner.md)第 4 节的 (5) 至 (7) 取 $\mathcal L,C^2,T_*$，第 5.1 节下估 $H_*$。用 $M\ge1/i$，(1) 的充分条件为
$$
 AH_*+B\theta
       \ge C^2(\ell-\xi)^2/x^2-\mathcal L/(D^2T_*).               \tag{2}
$$
本节同时使用第 2 节的 $\theta$ 下界与以下改进。

若 $x<\ell h$，任何首边在 $i+1$ 的长度余量均至多 $X+1-\ell<0$，从而 $\theta=1/D$。其余取
$$
 \begin{aligned}
 t&=D+h,\qquad r_*=\frac{h}{t}=\frac{\xi}{1+\xi},
       \qquad Z_a=x-(\ell-a)h,\qquad a=1,\ldots,\ell,\\
 u_a&=\frac{(1-h)(\ell-r_*)-(2+r_*)Z_a}
            {(Z_a+(\ell-r_*)t)(1+Z_a)},\qquad v_*=\frac{\ell+r_*}{1-h}.
 \end{aligned}
$$
若 $u_a$ 全正，置 $Q(t)=(1+tv_*)^2\prod_{a=1}^\ell(1-tu_a)$。由[长度平移比较](07-search-growth.md)式 (6)、(7)，对首边 $e',f'$，相邻比
$$
         \frac{b_{i+1,e'}}{b_{i,e'}}\bigg/
         \frac{b_{j,f'}}{b_{j-1,f'}}
$$
在分子乘积非零时不超过 $Q(t)$。确实第 $a$ 个增长步的下标为 $X-\ell+e'-e+a\le N Z_a$，长度差至少为 $(\ell-r_*)Nt$，有界部件数之差最多为 $(2+r_*)Nt$。附加两个有界部件的因子仍可用长度差上界 $(\ell+r_*)Nt$，其余推导同[移位证明](07-search-inner.md)式 (9)。将首边相加得到
$$
                      \theta\ge (1+\xi)\frac{1-Q(t)}t .
$$
这个下界也允许 $d=1$。

程序函数 **small_direct** 检验 (2)。$x\le1/4000$ 时单用 $AH_*$，做法同[保留二项式比](07-search-third.md)第 3.3 节。$x\ge\ell/3$ 时用 $B\theta\ge9B/5$。中间关于 $x,D$ 的矩形，按[移位证明](07-search-inner.md)第 6 节第 1、2 点计算有理上、下界。其中 $Z_a$ 用 $x$ 的上界减去 $(\ell-a)h$ 的下界，$t$ 的下界用 $D_{\min}(1+\xi_{\min})$。若横跨 $x=\ell h$，较小一侧的相邻乘积之比为零，较大一侧的上界可以通用。实际 $p=7$ 或 $15\le p\le25$，分别取 $d=1,\ldots,7$ 和 $\xi\in[1/16,1/8],[0,1/16]$。其余取 $\xi\in[0,1]$。

若两个乘积都不超过 $b_i b_j$，已有 $T\le0$。这完成了 (1) 的全部情形。

## 6　复核

在本目录运行以下命令，仅需 Python 标准库。

~~~sh
python -B -E -S -X utf8 two_search_band.py
~~~

[记录](verification/two_search_band.txt)给出每组的参数、反向与正向乘积各自的分片数与最小比值下界，单位为百万分之一。末行模式参数 26 一次处理所有更大的模式参数。
