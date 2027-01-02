# 格点平滑反演的交替余项

[二阶平滑及计数](03-discrete-grid.md) · [整数核对](central_rem.py) · [计算记录](verification/central_rem.txt)

本页的代数恒等式适用于任意整数序列下标上的实值函数。它让有限格距比较可以在给定阶数得到单侧误差，参数不必先趋近于零。这里给出独立推导，未作优先权断言。

## 1　算子定理

记 $T$ 为整数步长的平移，$\Delta=T+T^{-1}-2$ 是二阶中心差分。令 $\mathsf S_q$ 为 $q$ 个 $[0,1]$ 均匀变量之和的密度，取 $\mathsf S_1=\mathbf 1_{[0,1)}$。定义对称有限平均
$$
 J_d(T)=\sum_{a\in\mathbb Z}\mathsf S_{d+1}((d+1)/2+a)T^a,\qquad d\ge0 .
$$
特别地，$J_0=J_1=1$。定义中心阶乘多项式和归一系数
$$
 H_d(X)=\prod_{i=0}^{d-1}\left(X+\frac{d-1}{2}-i\right)
 =\sum_{j=0}^{\lfloor d/2\rfloor}(-1)^j e_{d,j} X^{d-2j},\qquad
 c_{d,j}=\frac{(d-2j)!}{d!}e_{d,j}.
$$
由配对可知 $e_{d,j}$ 是正根平方的第 $j$ 个初等对称函数。

**定理。** 对 $0\le m\le\lfloor d/2\rfloor$ 有精确恒等式
$$
 \boxed{\displaystyle
 1=\sum_{j=0}^{m-1}(-1)^j c_{d,j}\Delta^j J_{d-2j}
       +(-1)^m\Delta^m K_{d,m}(T).} \tag{1}
$$
$K_{d,m}$ 是系数非负的对称 Laurent 多项式，次数半径至多 $\lfloor d/2\rfloor-m$，质量 $K_{d,m}(1)=c_{d,m}$。当 $m=\lfloor d/2\rfloor$ 时最后一项就是相应求和项。

因此只要 $\Delta^m B$ 在有关位置非负，前 $m$ 项近似 $B$ 的余项就有确定符号 $(-1)^m$。如 $\Delta^{m+1}B$ 也非负，余项绝对值还受下一项控制。两个条件只需在相应有限平移范围内成立。

## 2　证明

写 $d=2n+\epsilon,\ \epsilon\in\{0,1\},\ \alpha=(1+\epsilon)/2$。对次数至多 $r$ 的多项式 $P$，记
$$
 \mathcal E_r(P)=(1-T)^{r+1}\sum_{a\ge0}P(a+\alpha)T^a .
$$
这是至多 $r$ 次的多项式，因其高次系数为消失的差分。若形式分母取 $(1-T)^{r+1}$ 时分子的一个项为 $T^b$，则乘自变量 $X$ 后，分母改为 $(1-T)^{r+2}$，该项贡献
$$
 (b+\alpha)T^b+(r+1-b-\alpha)T^{b+1}.
$$
由 $T\,d/dT+\alpha$ 直接得到。$0\le b\le r$，所以两个系数都非负。特别地，用两次这样的运算乘 $X^2$ 保持分子系数非负。

令
$$
 Q_{d,m}(X)=\sum_{j=m}^n(-1)^{j-m}e_{d,j} X^{d-2j}.
$$
有 $Q_{d,0}=H_d$，且
$$
 Q_{d,m}=X^2Q_{d-2,m}+\left(\frac{d-1}{2}\right)^2 Q_{d-2,m-1}\quad(m\ge1),
$$
越界项置零。这来自 $H_d=(X^2-(d-1)^2/4)H_{d-2}$。又
$$
 H_d(a+\alpha)=d!\binom{a+n+\epsilon}{d},\qquad
 \mathcal E_d(H_d)=d! T^n .
$$
于是对 $d$ 归纳，$\mathcal E_{d-2m}(Q_{d,m})$ 的系数全部非负。置
$$
 K_{d,m}=\frac{T^{-(n-m)}}{d!}\,\mathcal E_{d-2m}(Q_{d,m}).
$$

由基数样条的容斥表达式，对与 $d$ 同奇偶的 $r$，
$$
 J_r=\frac{T^{-\lfloor r/2\rfloor}}{r!}\,\mathcal E_r(X^r).
$$
这在 $r=0$ 时也直接成立。将 $Q_{d,m}=e_{d,m} X^{d-2m}-Q_{d,m+1}$ 代入，得到
$$
 K_{d,m}=c_{d,m} J_{d-2m}-\Delta K_{d,m+1},
$$
最后一步用 $\Delta=(1-T)^2/T$。从末端向前即见对称性及质量，次数半径满足所述界。由 $K_{d,0}=1$ 逐次代回得到 (1)。证毕。

## 3　用于模式计数的版本

沿用[平滑引理](03-discrete-grid.md)的 $B_{h,l}, f_{h,l}, d=h+l,\ v=1/p$。令 $px\in\mathbb Z$，取 $T$ 为自变量平移 $v$。若 $2m\le l$，则
$$
 \Delta^m B_{h,l}(x)=v^{2m}B_{h,l-2m}(x-mv)\ge0 .
$$
把 (1) 的各平均项按平滑恒等式化为连续函数，所有阶数都在**同一个平移点** $t=x-(d-1)v/2$ 计算，因 $m+(d-2m-1)/2=(d-1)/2$。从而
$$
 \boxed{\displaystyle
 (-1)^m\left\{B_{h,l}(x)-
 \sum_{j=0}^{m-1}(-1)^j c_{d,j}v^{2j} f_{h,l-2j}(t)
 \right\}\ge0 .} \tag{2}
$$
若 $m=\lfloor d/2\rfloor$ 且 $2m\le l$，把末项也加入就得到等式。对更高阶一般要求 $2m\le l$，仅有 $2m\le d$ 不保证差分符号。

前三个系数在有定义的次数上分别为
$$
 c_{d,0}=1,\qquad c_{d,1}=(d+1)/24,\qquad
 c_{d,2}=(d+1)(5d+7)/5760.
$$
例如 $l\ge6$ 时直接有
$$
 0\le B_{h,l}(x)-f_{h,l}(t)+\frac{d+1}{24}v^2 f_{h,l-2}(t)
 \le\frac{(d+1)(5d+7)}{5760}v^4 f_{h,l-4}(t).
$$
这比仅使用 $f_{h,l}(t)$ 的二阶误差更小，也允许在有限步长直接计算。乘上正的铺砖和权重系数逐项求和，仍保持不等号。

[独立核对](central_rem.py)使用公共分母 $2^d d!$，以非负系数递推构造各个核，再对照差分恒等式。次数 $0\le d\le481$、阶数到 10 或可用末阶，共核对 1,118,790 个系数位置。另对整数计数执行 24,614 次部分和检验。定理本身没有次数上限。
