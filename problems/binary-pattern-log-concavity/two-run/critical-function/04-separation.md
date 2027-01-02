# 临界权重的代数次数和不同奇数列的分离

[临界奇数列](04-critical.md) · [不并列与二阶非零](04-rigidity.md) · [常数与恒等式核验](separation.py)

## 1　结论

取整数 $P\ge1,\ L=P+1$，偶数 $m>L$，记
$$
 \lambda_{m,L}=\frac{z_m(P)}{P^2}
 =\frac{r}{(1-r)^2},\qquad r=e^{-2s}\in(0,1) .
$$
这里讨论的是一阶修正变号的权重。它与逐列严格界、所有截断的边界各自有不同定义。

**定理。** 一致于 $2\le L<m$，有
$$
 \frac{m(\log\log m)^3}{(\log m)^4}
 \ll [\mathbb Q(z_m(P)):\mathbb Q]\ll m .
$$
对任意允许的两个整数对 $(m,L),(n,H)$，若 $\max(m,n)\ge10^{14}$，则
$$
 \lambda_{m,L}=\lambda_{n,H}
 \quad\Longrightarrow\quad (m,L)=(n,H).
$$
特别地，固定 $P$ 时两个不同奇数列若有同一临界权重，两列的 $m,n$ 都小于 $10^{14}$。对于相邻两列，无须任何大小限制，[单独的四次消元](04-rigidity.md)已经排除全部并列。这里没有枚举上述大范围内所有不相邻的列。改变 $P$ 时所比较的量是**除以 $P^2$ 后**的权重。

由[奇数列的增长律](04-critical.md)，决定 $Z_{\rm odd}(P)$ 的 $m$ 与 $P$ 同阶。故 $Z_{\rm odd}(P)$ 的代数次数趋于无穷，不能以次数有统一上界的有理系数方程逐项刻画。

## 2　高次下界

令 $d=[\mathbb Q(r):\mathbb Q]$。由 $r/(1-r)^2=\lambda$ 得
$$
 \tfrac12 d\le[\mathbb Q(\lambda):\mathbb Q]
 =[\mathbb Q(z_m(P)):\mathbb Q]\le d .
$$
由[临界三次式与高度估计](04-rigidity.md) (3)、(4)，
$$
 d\le3m+2,\qquad
 \log M(r)\le d\frac{\log(16m^2)}{m-3}.
$$
这里 $M$ 为本原最小多项式的 Mahler 测度。$m\ge1024$ 时，该文已用初等法证得 $d\ge9$。

以下加强使用 Paul Voutier (1996) [An effective lower bound for the height of algebraic numbers，第 3 页 Theorem](https://arxiv.org/pdf/1211.3110#page=3)。对非零且不是单位根的代数数 $r$，$d\ge2$ 时有
$$
 \log M(r)>\frac14\left(\frac{\log\log d}{\log d}\right)^3 .
$$
此处 $0<r<1$，假设成立。函数 $\log v/v$ 先增后减，因此在 $9\le d\le3m+2$ 上，$\log\log d/\log d$ 的最小值在两端之一。充分大时为大端点。这给出所述数量级下界。这一段使用了外部定理，前篇的唯一性证明则完全独立。

为给出一个明确的充分阈值，当 $m\ge10^{14}$ 时 $\log m>32$，$\log(3m+2)<1.05\log m$，$\log\log(3m+2)>3.3$，且 $d=9$ 一端的值更大。另有 $\log(16m^2)<2.1\log m$。代入并用 $m-3>0.99m$，
$$
 d>\frac{0.99(3.3)^3}{4\cdot2.1(1.05)^3}\frac{m}{(\log m)^4}
 >3.6\,\frac{m}{(\log m)^4}>28\sqrt m . \tag{1}
$$
最后一步在 $10^{14}$ 用 $\log(10^{14})<33$ 即够，其后 $\sqrt m/(\log m)^4$ 递增。

## 3　共同权重迫使低次方程

以下用 $v$ 表示不定元，$r$ 只表示真实临界点。令 $F_{m,L}(v,t)$ 为[前篇 (3)](04-rigidity.md) 的双三次多项式。关键有两个代数事实。

* 它关于 $t$ 在 $\mathbb Q(v)$ 上不可约。
* 若 $T$ 是其任一根，则从这个三次扩张到 $\mathbb Q(v)$ 的范数为
$$
 R_L(v)=\frac{(L-1)v+L+1}{(L+1)v+L-1}.
$$

第二条直接用首尾系数之比。为证明第一条，先把 $A_m(x,y)$ 看成 $x$ 的二次式，
$$
 (y+L+2m)x^2-y(m^2+1+2my)x+y^2(m^2 y-L).
$$
三个系数互素，判别式为
$$
 y^2\left((m^2+1)^2+4L(L+2m)-4(m^2-1)(m+L)y\right).
$$
括号为非常数一次式，因此判别式在 $\mathbb Q(y)$ 中不是平方。由 Gauss 引理，$A_m$ 在 $\mathbb Q[x,y]$ 中不可约。把它重新看成 $y$ 的三次式，则在 $\mathbb Q(x)$ 上不可约。再取 $x=((1-v)/(1+v))^2$，域扩张次数为 2，不可能包含原不可约三次式的一个根，所以三次式仍不可约。用可逆分式线性变换 $y=((1-v)/(1+v))(1+t)/(1-t)$ 得结论。

现在设 $n\ge m$，两归一化权重相同。因 $r/(1-r)^2$ 在 $(0,1)$ 上严格增加，实数 $r$ 相同，分别有
$$
 F_{m,L}(r,r^m)=F_{n,H}(r,r^n)=0 .
$$
令 $q=\lceil\sqrt n\rceil$。将 $0,m/n,2m/n,\ldots,qm/n$ 的小数部分放进 $q$ 个等长区间，有两个同区。相减后可取
$$
 1\le b\le q,\quad 0\le a\le q,\quad c=bm-an,\quad |c|\le n/q .
$$
设 $c_+=\max(c,0),\ c_-=\max(-c,0)$。取
$$
 \mathcal R(v)=
 \operatorname{Res}_{w}\left(F_{n,H}(v,w),\
 \operatorname{Res}_{t}\left(F_{m,L}(v,t),v^{c_-}t^b-v^{c_+}w^a\right)\right).
$$
在 $v=r$ 处取 $t=r^m,w=r^n$ 可知 $\mathcal R(r)=0$。内结式关于 $v$ 次数至多 $3b+3|c|$，关于 $w$ 次数至多 $3a$。故
$$
 \deg_v\mathcal R\le9(a+b+|c|)\le27\sqrt n+18. \tag{2}
$$

**为何这不是恒零式。** 若恒零，则在 $\mathbb Q(v)$ 的代数闭包中有两根 $T,W$ 使 $T^b=v^c W^a$。设两根生成的复合扩张次数为 $e$。对其取域范数，
$$
 R_L(v)^{be/3}=v^{ce}R_H(v)^{ae/3}.
$$
两边的 $R$ 在 $v=0$ 均有限非零，故 $c=0$。因 $b>0$，等式要求 $a>0$ 且两个一次分式的零点相同，故 $L=H$。各零点为单零点，又得 $a=b$。由 $bm=an$ 得 $m=n$。若原两对不同，这就矛盾。因此 $\mathcal R$ 非零，(2) 迫使共同的 $r$ 的次数至多 $27\sqrt n+18$。在 $n\ge10^{14}$ 时与 (1) 矛盾，定理得证。
