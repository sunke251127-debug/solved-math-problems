# 中小参数高列的支撑边缘

[行公式](01-zeta2.md) · [二项式比较与反演](03-discrete-short.md) · [有理数核对](window_short.py) · [直接计算](check_window_short.py)

记 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2,\ Q_k=(k+1)/(k+2)$，只讨论正中心。以下给出三段上界，结论均为 $R<Q_k$，从而 $G>D(P,z,k)$。

| 实际参数 | 列 | 串长 | 允许权重 |
|---|---:|---:|---|
| $p\ge30$ | $k\ge160$ | $n/k\le2.6$ | $0\le z\le1006p^2$ |
| $8\le p<30$ | $k\ge800$ | $n/k\le2.04$，$17\le p<30$ 放宽至 $2.26$ | $0\le z\le1006p^2$，$p=8$ 时收紧为 $z\le4330$ |
| $8\le p<30$ | $161\le k<800$ | $n/k\le2.6$ | $841\le z\le C(p)$，$C$ 见[有限表](03-log-grid.md) |

第一行沿用[逐列支撑边缘](03-column-high.md)第 1 节。改变参数后仍有同一组扰动界。具体地，代 $x=0.24,\ w=x\exp(0.2),\ p=30$ 放大可得
$$
 w^p/x^2<3\cdot10^{-12},\qquad
 1006p^2 w^{p-2}(1+w)^2/((1-w^p)x)^2<6\cdot10^{-8},
 \qquad 5010^2\cdot1006p^2(1/4)^{p-4}<0.022 .
$$
这三式右界对更大的 $p$ 仍有效，因为 $w(31/30)^2<1$。该证明中从小扰动到 $R<1-1.001/k$ 或 $R<(1+0.52/k)^{-2}$ 两步独立于固定列参照值，均足够推出 $R<Q_k$。第三行沿用[等比插值](03-log-grid.md)，取未缩放的计数，所有区间直接和 $Q_k$ 比较。[记录](verification/check_window_short.txt)共 857,779,710 段。以下证明第二行。

## 短弧参数

右邻列为零时结论显然。否则 $n\ge r+s+2$。沿用[短串记号](03-discrete-short.md)的 $L,U,\xi,\nu,\mathcal R=L\xi,\mathcal A,\beta_j$。记 $x_0=0.02$（$8\le p\le16$）或 $x_0=0.12$（$17\le p<30$），写 $0<x\le x_0,\ y=1-x$，并记
$$
 w=x\exp(\mathrm i y\tau),\quad
 D=\xi/L,\qquad \ell(\tau)=\log(\mathcal R(w)/\mathcal R(x)),
$$
其中对数从 $\tau=0$ 解析延拓。对任意实数 $\tau$ 周围半径 $0.14$ 的复圆盘，$|w|\le e^{0.14}x$，令 $q=zw^p/U(w)^2$。取 $x=x_0$，前组用 $(p,z)=(8,4330)$ 或 $(9,1006\cdot81)$，后组用 $(17,1006\cdot17^2)$ 放大得
$$
 |w^p|<10^{-8}x^2,\qquad |q|\le0.00169x^2 .
$$
这里 $e^{0.14}\,0.12(10/9)^2<1$。由 $\xi/U=1+(\sqrt{1+4q}-1)/2$，开方取靠近 1 的支。绝对值级数或有理化给 $|(\sqrt{1+4q}-1)/2|\le |q|/(1-4|q|)$。故
$$
 |D-1|,\ |\nu/\xi|<0.0017x^2,\qquad |\log D|<0.0018x^2 .
$$
置 $M=yx(\log\mathcal R)'(x)$，把 $\ell$ 的二次项写为 $-V\tau^2/2$。对 $\log D$ 在每一实点用 Cauchy 估计，并将 $2\log(L(w)/L(x))$ 展成
$2\mathrm i y\tau+2\sum_{a\ge1}x^a(\exp(\mathrm i ay\tau)-1)/a$，得到
$$
 \begin{aligned}
 |M-2|&\le0.013x^2,& |V-2x|&\le0.184x^2,\\
 |\ell-\mathrm i M\tau|&\le1.012x\tau^2,&
 |\ell-\mathrm iM\tau+V\tau^2/2|&\le0.453x|\tau|^3 .
 \end{aligned}                                                   \tag{1}
$$
在第二行使用实轴导数的上界，故不要求 $|\tau|<0.14$。最后一个常数来自 $(1+x)/3+0.0018x/0.14^3$。当 $x\downarrow0$ 时 $M/y\to2$，在 $x=x_0$ 时分别大于 2.04 和 2.26。取 $n/k=M/y$，并写 $B=kx$。

## $B\le100$

记 $m=r+s,\ l=n-m\ge2,\ X=(l+2)/n$。由 $k\ge800$、两组相应的 $n/k$ 上界及 (1)，
$$
 X\le0.021\ \text{或}\ 0.12\ \text{（分组）},\quad kX\le101.2,\quad zX^{p-3}<0.000018,\quad k^2 zX^{p-1}<0.185 .
$$
与基准行 $\binom{n}{m+2j}$ 比较，三行的相对值均在 $[1-iX^p,\exp(i zX^{p-2})]$，$i=r+j$。这由[逐列支撑边缘](03-column-high.md)的无放回抽样上界直接得到。保留基准比值中来自未选位置的因子，有
$$
 R_0\le \frac{l(l-1)}{(l+1)(l+2)}
 \le 1-\frac{10}{3(l+2)}\le1-\frac{1.47}{kX}.
$$
用 $i\le1.003k$ 和 $-\log(1-u)\le2u$（$0\le u\le1/2$）得
$$
 kX\log R\le -1.47+2.006(0.185+2\cdot101.2^2\cdot0.12^7)<-1.05.
$$
故 $\log R<-1/(k+1)<\log Q_k$。

## $B\ge100$

令 $\omega=\sqrt B\,\tau$，$C=1+1/(2k)$。与[短串反演](03-discrete-short.md)第 3 节一样，只需去掉关于 $j$ 的正等比因子后有 $B[I_0-C(I_{-1}+I_1)/2]>0$。先略去第二根，被积函数为
$$
 \Re\!\left[\exp\{k(\ell-\mathrm i M\tau)\}
 \frac{\mathcal A(w)}{\mathcal A(x)}H\right],\qquad H=B(1-C\cosh\ell).
$$
对所有 $|\tau|\le\pi/y$，有 $\Re\ell\le-0.29x\tau^2$。对 $|\tau|\le0.6$ 可加强为 $-0.93x\tau^2$。用
$$
 -\Re(2\log(L(w)/L(x)))=\log(1+4x\sin^2(y\tau/2)/y^2)
$$
及 $\log(1+h)\ge h/(1+h/2)$，长弧用 $\sin u\ge2u/\pi$，短弧用 $\sin u\ge u-u^3/6$，再扣掉至多 $0.092x^2\tau^2$ 的实部误差即可。

除去 $L(w)^{r+s-2k}/(1-w)$ 后，幅度的其余因子为
$D(w)^{r-k}\{1+\epsilon(1-w)(D(w)^{-1}-1)\}/(1-\nu/\xi)$，三个因子各距 1 不超过 $3\cdot10^{-5}$。纯二项式部分的幅度比是特征函数，均值给出距 1 至多 $(1+x)|\tau|$。所以总幅度比的模小于 $1.0002$，距 1 小于 $0.0002+0.113|\omega|$。

令 $H_0=2\omega^2-x/2$。由 (1) 有 $|\ell|\le2.44|\tau|$，$|\Re\ell|\le1.012x\tau^2$。当 $|\tau|\le0.6$ 时在 $\ell$ 与 $2\mathrm i\tau$ 间沿直线积分，用 $|\sinh u|\le|u|\exp(|\Re u|)$，再用 $|1-\cos(2\tau)-2\tau^2|\le2\tau^4/3$ 得
$$
 |H-H_0| \le 0.002\omega^2+0.032|\omega|^3+0.0067\omega^4,\qquad
 |H|\le 0.06+15\omega^2 .
$$
第二式对整个实积分区间有效，直接在 0 与 $\ell$ 之间积分两次。对 $0\le\omega\le6$，(1) 和实部界给出指数函数与 $e^{-\omega^2}$ 的差至多
$e^{-0.93\omega^2}(0.01104\omega^2+0.0453\omega^3)$。故这部分和高斯主项 $e^{-\omega^2}H_0$ 的积分差小于
$$
 \int_0^\infty e^{-0.93\omega^2}
 \big[1.001(0.002\omega^2+0.032\omega^3+0.0067\omega^4)
 +(2\omega^2+0.06)(0.0002+0.113\omega+0.01104\omega^2+0.0453\omega^3)\big]\,d\omega <0.36.
$$
从 6 起两种被积函数的模相加至多 $18\omega^2 e^{-0.29\omega^2}$，积分小于 $0.006$。又 $|\beta_j|\le2(3\cdot10^{-5})^{k-1}$，由 $|\exp(\pm\ell)|<5$ 和积分区间长度 $\pi\sqrt B/y$，恢复第二根所需误差小于 $0.0001$。而高斯主项在正半轴的积分 $\sqrt\pi(1-x/2)/2>0.83$。这就证明了所需的严格比较。

[有理数记录](verification/window_short.txt) · [有限计算记录](verification/check_window_short.txt)
