# 支撑边缘与很短的串

[记号](01-zeta2.md) · [一般鞍点法](03-saddle.md) · [有理数核对](discrete_small.py)

**结论。** 在四方向中，若 $p\ge381288,\ k\ge100,\ n/k\le p/96,\ z\le73p^2$，则有限支持中心满足
$$
 R=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}< Q_k=\frac{k+1}{k+2}.
$$
它比 $G>D(p,z,k)$ 略强。权重均非负。右邻列为零时显然，以下假定 $n\ge r+s+2\ge2k+2$。

## 1　一个足够小的扰动

用 $L(x)=x/(1-x),\ U(x)=(1-x^p)L(x)$，记 $\xi,\nu$ 为方程 $X^2-U X-zx^p=0$ 的正根和另一根。令
$$
 {\cal R}=L\xi,\quad
 {\cal A}=\frac{x^\epsilon}{1-x}L^d \xi^\rho
             \frac{1+\epsilon/\xi}{1-\nu/\xi},
 \qquad
 \beta_j=\frac{\nu+\epsilon}{\xi+\epsilon}(\nu/\xi)^{r+j}.
$$
由[计数公式](01-zeta2.md)，$\sum_n b_{n,k+j}x^n={\cal A}{\cal R}^{k+j}(1-\beta_j)$，$j=-1,0,1$。取 $0<x<1,\ y=1-x,\ h=py\ge180$。对复数 $|\tau|\le1/10$，令 $w=x\exp(\mathrm i y\tau)$。有
$$
 \left|\frac{1-w}{y}-1\right|\le0.12 x,\quad
 |w^p|<10^{-65}x^2,\quad
 \left|\frac{z w^p}{U(w)^2}\right|<10^{-60}x^2 .
$$
第一式直接展开指数。后两式用 $|w|^{p-2}\le x^2\exp[-(0.9-4/p)h]$，再用 $73 h^2(1.12)^2\exp[-(0.9-4/p)h]/(1-10^{-60})^2<10^{-60}$。因而 $D(w)=\xi(w)/L(w)$ 满足 $|D(w)-1|<10^{-58}x^2,\ |\nu/\xi|<10^{-58}x^2$，平方根取在 1 附近的解析分支。

令 $\mathcal L(\tau)=\log({\cal R}(w)/{\cal R}(x))$，在零点取零，$M=y x(\log{\cal R})'(x)$。展开得
$$
 \mathcal L=2\mathrm i y\tau-2\log((1-w)/y)+\log D(w)-\log D(x)
          =\mathrm i M\tau -V\tau^2/2 + E(\tau).
$$
两项 $\log D$ 的差的模小于 $10^{-56}x^2$，另外 $|\mathcal L-2\mathrm i y\tau|\le0.4x$。由 Cauchy 系数界，前两阶与 $2\log L$ 的差以及高阶余量满足
$$
 |M-2|,\ |V-2x|\le10^{-40}x,\qquad
 |E(\tau)|\le500x|\tau|^3\quad (|\tau|\le10^{-4}). \tag{1}
$$
又 $|{\cal A}(w)/{\cal A}(x)|\le10$ 在半径 $1/10$ 上成立。这里 $|L(w)/L(x)|\le\exp(0.1)/0.88$，且 $\epsilon=1$ 时 $w(1+1/\xi)=w+(1-w)/D$ 距 1 小于 $10^{-55}$。由 Cauchy 界，在半径 $10^{-4}$ 上该比值距 1 至多 $101|\tau|$。同理 $|\beta_j|\le2\cdot10^{-40(k-1)}$，因为 $\epsilon=0$ 时前因子就是 $\nu/\xi$，$\epsilon=1$ 时乘 $1-w$ 后分母远离零。

当 $x\downarrow0$，$x(\log{\cal R})'\to2$。当 $x=1-180/p$，由 (1)，该量大于 $p/96$。故可取一个 $x$ 使
$$
 n/k=x(\log{\cal R})'(x)=M/y,\qquad h\ge180.
$$
令 $B=kx$，注意它在本页只是分界用的实参数。

## 2　$B\le10^{20}$ 时只需普通二项式

对 $j=-1,0,1$ 置 $i=r+j,\ m=r+s+2j$。把 $U$ 换成 $L$ 并取零权重所得基准为 $b^0_j=\binom n m$，$\epsilon=1$ 时用了 Pascal 恒等式。用 $U\le L$ 以及 $L^i-U^i\le i x^p L^i$ 的逐系数比较得
$$
 b^0_j-i\binom{n-p}{m}\le b_{n,k+j}\le
 \sum_{g=0}^{\lfloor i/2\rfloor}\binom{i-g}g z^g\binom{n-pg}{m-2g}.
$$
上界在 $\epsilon=1$ 的第二项用 $\binom{i-1-g}g\le\binom{i-g}g$。负上标按零处理。

设 $q=m/n,\ X=1-q,\ H=pq$。若 $X=0$，计数恰为基准。否则 $H\ge190$，且由 (1) 和 $n/k=M/y$ 得 $kX\le(1+10^{-39})kx+2\le2\cdot10^{20}$。二项分布 $\mathrm{Bin}(n,q)$ 在其众数 $m$ 的概率至少为 $1/(8\sqrt m)$，因为方差至多 $m$，Chebyshev 给出 $2\sqrt m$ 范围内质量至少 $3/4$。把 $\mathrm{Bin}(n-pg,q)$ 在 $m-2g$ 处的概率按 1 放大，得到
$$
 \frac{z^g\binom{n-pg}{m-2g}}{\binom n m}
 \le 8\sqrt m\,\eta^g,\qquad
 \eta=zq^2 X^{p-2}\le 73 H^2\exp[-(1-5/p)H] X^3<10^{-75}X^3 .
$$
因 $i<2k,\ m<3k$，上侧相对误差至多
$$
 8\sqrt{3k}\big(\exp(2k\eta)-1\big)
 \le56\cdot10^{-75} k^{3/2}X^3 < 10^{-20}/k .
$$
下侧误差至多 $i X^p<10^{-20}/k$，这里同样先提出 $X^3$。基准比值不超过 $(2k+1)2k/((2k+2)(2k+3))<1-1.95/k$，误差不足以破坏所需的严格界。

## 3　$B\ge10^{20}$ 时的定量积分

在圆 $|w|=x$ 上提取系数，令实数 $\tau=\arg(w)/y,\ \omega=\sqrt B\,\tau$。去掉公共正数和关于 $j$ 成等比的因子后，三行变成实部在 $0\le\omega\le\pi\sqrt B/y$ 上的积分 $I_j$。在局部，积分核为
$$
 \exp\{k(\mathcal L-\mathrm i M\tau)\}\,
 \frac{{\cal A}(w)}{{\cal A}(x)}
 \exp(j\mathcal L)(1-\beta_j).
$$
取 $C=1+1/(2k)$。因 $C^2\ge(k+2)/(k+1)$，由算术几何平均只需
$$
 B[I_0-C(I_1+I_{-1})/2]>0. \tag{2}
$$

在 $0\le\omega\le24$，暂略去 $\beta_j$，由 (1)
$$
 \begin{aligned}
 \left|\exp\{k(\mathcal L-\mathrm i M\tau)+\omega^2\}-1\right|
       &<0.0008,\\
 \left|B(1-C\cosh\mathcal L)-(2\omega^2-x/2)\right|
       &<10^{-6}\omega^2 .
 \end{aligned}
$$
首式用 $500\cdot24^3/\sqrt B+10^{-40}\cdot24^2$。次式用 $|\mathcal L|\le2.1|\tau|,\ |\mathcal L-2\mathrm i\tau|\le(10^{-40}+1.1|\tau|)|\tau|$ 及 $\cosh$ 二次项后的误差不超过 $|\mathcal L|^4$。因此 (2) 的积分核与 $\exp(-\omega^2)(2\omega^2-x/2)$ 相差小于 $0.01(1+\omega^2)\exp(-\omega^2)$。后者误差的积分小于 $0.02$。主项在整个正半轴的积分为 $\sqrt\pi(1-x/2)/2>0.4$。

对 $24\le\omega\le10^{-4}\sqrt B$，由 (1) 可用 $10(1+10\omega^2)\exp(-0.94\omega^2)$ 控制绝对值，主项在 $[24,\infty)$ 的尾也由同一式控制，每一项积分小于 $10^{-10}$。恢复 $\beta_j$ 后额外损失小于 $100 k^{3/2}10^{-40(k-1)}$。

最后置 $a=10^{-4}\sqrt B$。对 $\omega\ge a$ 不分开两根。$W_{r+j}$ 有非负系数，且实轴上 $H_i(x)\le \xi(x)^i$。由生成函数中的 $L^{k+j+d}$ 和 $1/(1-w)$，实轴归一化后完整行的模至多
$$
 2\left(1+4x\sin^2(y\tau/2)/y^2\right)^{-k/2}
 \le 2(1+0.4\omega^2/k)^{-k/2}.
$$
故 (2) 这部分的损失至多
$$
 6B\int_a^\infty(1+0.4\omega^2/k)^{-k/2}\,d\omega
 \le (18 B/a)\exp(-0.18a^2)<10^{-10}.
$$
积分前乘 $\omega/a$，再用 $a^2/k\le10^{-8}$ 即得。总余量仍严格为正。[常数脚本](discrete_small.py)用有理数检验放大方向和关键数值。证明不需要对 $k$ 与 $p$ 的相对增长速度附加条件。
