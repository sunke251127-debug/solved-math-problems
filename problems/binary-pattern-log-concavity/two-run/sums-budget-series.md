# 固定条数的最优长度比与高阶展开

证明[定理 C](sums-budget.md)。取 I 或 III，保持 $M=r+1\ge2$ 固定。由[严格比较](sums-budget-proof.md)，充分大的列 $k=K$ 取
$$
W(y)^r W(\lambda y),\qquad W(y)=A e^{dy}+B e^{fy},\quad d>0>f,\quad |f|<d .
$$
使总均值为 $k$ 后，前 $r$ 项的各均值趋于 $b$，最后一项的均值为 $k-rb+o(1)$。故 $\Delta y\to x_b$，$d\lambda y\sim k$，
$$
\lambda/k\to 1/(\theta x_b),\qquad
h=1/k,\qquad x=\frac{k}{\theta(\lambda+r)}\to x_b .
$$
注意这里用 $x$ 参数化长度比，有限 $k$ 时它一般不同于 $\Delta y$。

## 1. 一个有限二项和

令 $s=d(\lambda+r)$。计算第 $j=k-1,k,k+1$ 阶原点导数，除以 $A^{r+1}s^j$，得到
$$
\sum_{\ell=0}^r \binom r\ell\omega^\ell
\left[
(1-hx\ell)^j+
\omega\left(\frac{f\lambda+dr-\Delta\ell}{s}\right)^j
\right],\qquad \omega=B/A .
$$
第二个括号内的底数在 $x_b$ 的固定小邻域一致趋于 $f/d$。它的 $j$ 次幂连同任意固定阶的 $x$ 导数都是 $O(e^{-\delta k})$，必要时减小 $\delta$。第一部分的各项非负且 $\ell=0$ 的项为 1。所以忽略第二部分对间隙及其导数只有指数小的影响。

将 $\binom r\ell\omega^\ell (1-hx\ell)^{1/h}$ 归一化为概率，取两个独立同分布变量 $L,L'$。由相邻的阶乘比，间隙为
$$
\begin{aligned}
G&=1-hD_r(x,h)+O(e^{-\delta k}),\\
D_r(x,h)&=\frac{x^2}{2}\mathbb E
\frac{(L-L')^2}{(1-hxL)(1-hxL')}.
\end{aligned}\tag{36}
$$
确实，置 $a_\ell=1-hx\ell$，相邻三个导数给出 $(k+1)-k\,\mathbb E a_L\,\mathbb E(1/a_L)$，再用
$2(\mathbb E a_L\,\mathbb E(1/a_L)-1)=\mathbb E[(a_L-a_{L'})^2/(a_L a_{L'})]$。

由 $\log(1-hx\ell)/h$ 在零点的可去奇性，$D_r$ 在 $(x_b,0)$ 实解析。$h=0$ 时 $L$ 为参数 $r,P(x)$ 的二项变量。因此
$$
D_0(x):=D_r(x,0)=r x^2 P(x)(1-P(x))=r E(u(x)).
$$
唯一最大点为 $x_b$，$D_0''(x_b)=-re/2<0$，这里撇号对 $x$ 求导。由解析隐函数定理，$D_r$ 在该点附近有唯一的最大点分支 $x(h)$，其幂级数收敛。由二阶导数的指数小误差，原间隙在此邻域严格凸，实际最优点距 $x(h)$ 至多 $O(e^{-\delta' k})$。所有全局最优点最终都在此邻域，故最优长度比唯一，也得到任意阶展开。这里的唯一性按共同放缩及交换串的次序理解。

## 2. 计算前三阶

写 $D_r=D_0+hD_1+h^2D_2+O(h^3)$。以下期望取于未扰动的二项变量 $I$，其参数为 $r,P(x)$。令
$$
g=1-\frac{h x^2 I^2}{2}
  +h^2\left(\frac{x^4 I^4}{8}-\frac{x^3 I^3}{3}\right),\quad
A_j=\mathbb E\frac{I^j g}{1-hxI}.
$$
$g$ 是 $(1-hxI)^{1/h}e^{xI}$ 截至二次的展开。由 (36)，
$$
D_r=x^2(A_0 A_2-A_1^2)/(\mathbb E g)^2+O(h^3).
$$
逐阶相乘及相除即可。为便于复算，令 $m_j=\mathbb E I^j$，则
$$
\begin{aligned}
m_0&=1,\qquad m_{j+1}=rP\,m_j-m_j',\qquad P'=-P(1-P),\\
A_j&=m_j+h(x m_{j+1}-x^2 m_{j+2}/2)\\
 &\quad+h^2\big(x^2 m_{j+2}-5x^3m_{j+3}/6+x^4m_{j+4}/8\big)+O(h^3).
\end{aligned}
$$
第一行是二项概率的对数导数 $rP-I$。先求导，最后代入 $P(x_b)=1/2-1/x_b$ 及 $e=x_b^2/4-1$。所得等式为
$$
\begin{aligned}
D_1(x_b)&=-r(r-1)e^2,\\
v=x'(0)&=-D_1'(x_b)/D_0''(x_b)
        =-x_b(r x_b-2r+2)/2,\\
D_2(x_b)+v D_1'(x_b)/2
 &=\frac{r e}{3}\big[1+(4-3r)e+3(r-1)(r-2)e^2\big].
\end{aligned}
$$
[符号核对](verify_budget_series.py)用有理系数的 $r,x,x^{-1},P$ 多项式验证这些恒等式，保留 $r$ 为变量。将 $x=x_b+vh+O(h^2)$ 代回，利用 $D_0'(x_b)=0$ 以及 $\lambda=k/(\theta x)-r$，即得[式 (24)](sums-budget.md)。

## 3. 两条串没有偶次修正

当 $r=1$，改用 $t=-\log(1-hx)/h$。归一化后 $L$ 取 1 的概率恰为 $P(t)$，于是
$$
D_1^{\rm pair}(t,h)=\frac{4\sinh^2(ht/2)}{h^2}P(t)(1-P(t)).
$$
这个式子关于 $h$ 是偶函数。唯一解析最优分支 $t(h)$ 也必为偶函数，故 (36) 中 $1-G$ 的全部代数阶只有奇次项。特别地，
$$
C_{K,2}=1-\frac{e}{K}-\frac{e(1+e)}{3K^3}+O(K^{-5}).
$$
Fibonacci 情形的三次项系数为 $-0.010202676795\ldots$。[有理数检查](verify_sum_budget.py)还在 $K=40,80,160$ 逐个包围整个长度比区间上的候选最小值。这些计算不用于指定定理的有效起点。
