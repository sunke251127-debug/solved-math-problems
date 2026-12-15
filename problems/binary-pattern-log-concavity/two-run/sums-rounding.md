# 总分间隙的局部比较与最优条数取整

本页继续[总分截断证明](sums.md)。先给出独立于计数模型的局部计算，再利用单串方差比较。所有渐近式均对固定的非空有限类型集合成立。

## 1. 中心三项的展开

设 $S$ 是独立整数变量之和，均值为整数 $k$。令 $V=\kappa_2,\ T=\kappa_3,\ U=\kappa_4$，其中 $\kappa_j$ 是总分布的第 $j$ 阶累积量。记
$$
\Phi(\xi)=\mathbb E e^{\xi(S-k)},\qquad P_j=\Pr(S=j),\qquad
R=P_{k-1}P_{k+1}/P_k^2 .
$$
假设[单分量估计 (A)](sums-analytic.md)中关于对数和实角的两项成立。取乘积和对数后总分布也满足同一组估计。特别地，各固定阶的 $\lambda_j=\kappa_j/V$ 一致有界。

令 $V\to\infty$，$z_0=V^{-1/2}$。对 $l=0,\pm1$ 作傅里叶反演。换元 $\theta=u/\sqrt V$，在 $|u|\le V^{1/30}$ 内将 $\exp(-il\theta)\Phi(i\theta)$ 除以 $\exp(-u^2/2)$。展开后的 $z_0^j$ 系数，$0\le j\le6$，为
$$
Q_j(u,l)=[z_0^j]\exp\left(-ilu z_0+
 \sum_{m=3}^8\frac{\lambda_m(iu)^m z_0^{m-2}}{m!}\right).
$$
对应的对数 Taylor 余项为 $O(z_0^7|u|^9)$，指数中非常数部分在此区域一致有界。对指数函数使用六阶 Taylor 公式及有限多项式乘法，除去保留项后至多为 $O(z_0^7(1+|u|^{48}))$。区域外原积分和保留项的高斯积分均指数小于任意固定负幂。$Q_j$ 具有 $j$ 的奇偶性，故若 $Z$ 为标准正态变量，
$$
\sqrt{2\pi V}\,P_{k+l}
=1+\sum_{j=1}^3 V^{-j}\,\mathbb E Q_{2j}(Z,l)+O(V^{-7/2}).
\tag{9}
$$
设 $a_l,b_l,c_l$ 为三个期望，记 $\Delta f=f_{-1}+f_1-2f_0$。用 $\mathbb E(iZ)^{2j}=(-1)^j(2j-1)!!$ 直接得到
$$
\begin{aligned}
a_l&=-l^2/2-l\lambda_3/2+\lambda_4/8-5\lambda_3^2/24,\\
\Delta a&=-1,\qquad \Delta(b-a^2/2)=-\lambda_4/2+\lambda_3^2,\\
\log R&=-1/V+(-\lambda_4/2+\lambda_3^2)/V^2+
           \Delta(c-ab+a^3/3)/V^3+O(V^{-7/2}).
\end{aligned}
$$
[符号复核](verify_sum_expansion.py)也直接重算这些多项式。对 $R$ 取指数即得[主文](sums.md)的 (8)。当 $V\asymp k$，更精确地有
$$
\begin{aligned}
G&=1/H+\frac{\mathcal B(H,L_3,L_4)}k
      +\frac{\mathcal C(H,L_3,\ldots,L_8)}{k^2}+O(k^{-5/2}),\\
H&=V/k,\qquad L_j=\kappa_j/k,\\
\mathcal B(H,L_3,L_4)
 &=1/H+L_4/(2H^3)-L_3^2/H^4-1/(2H^2).
\end{aligned}\tag{10}
$$
这里只需要 $\mathcal C$ 在 $H>0$ 光滑，已由 (9) 得到。保留这一阶是为了比较相邻的两个整数选择。

## 2. 两个非常接近的总分布

下面给出控制严格不等式所需的一致差值估计。设两分布都有均值 $k$，满足上述解析假设，$V_1,V_2\asymp k$。对某个 $0\le E_0\le1$，再假设
$$
\begin{aligned}
\log\Phi_1(\xi)-\log\Phi_2(\xi)&=O(E_0) \quad(|\xi|\le\epsilon),\\
\Phi_1(i\theta)-\Phi_2(i\theta)&=O(kE_0e^{-c k})\quad
(\epsilon'\le|\theta|\le\pi)
\end{aligned}
\tag{11}
$$
第二式对任意固定小 $\epsilon'>0$ 成立，$c$ 可依赖 $\epsilon'$。则
$$
G_1-G_2=(k+1)(1/V_1-1/V_2)+O(E_0/k^2).
\tag{12}
$$
即使 $E_0$ 小于任何给定的 $k$ 的负幂，这个估计也可用。

**证明。** 对每个分布取积分
$$
(I_0,I_1,I_2)=\int_{-\pi}^\pi (1,-i\sin\theta,1-\cos\theta)\Phi(i\theta)\,d\theta .
$$
三者都是实数，
$$
G=(k+1)\big[2I_2/I_0-(I_2/I_0)^2+(I_1/I_0)^2\big].
$$
记 $B_0(V)=\sqrt{2\pi/V},\ B_1(V)=0,\ B_2(V)=B_0(V)/(2V)$，$J_j=I_j-B_j(V)$。需要的估计为
$$
\begin{array}{c|cc}
 &j=0,1&j=2\\\hline
|J_j|&O(k^{-3/2})&O(k^{-5/2})\\
|J_{j,1}-J_{j,2}|&O(E_0 k^{-5/2})&O(E_0 k^{-7/2}).
\end{array}
$$
在小弧内对两个对数作线性插值，以 $s$ 为插值参数。插值函数仍满足实部 $\le-c k\theta^2$。取 $\theta=u/\sqrt k$，并写 $V_s,T_s$ 为插值的量。在 $|u|\le k^{1/30}$ 内，其指数为
$$
e^{-V_s u^2/(2k)}
\left(1+\frac{T_s(iu)^3}{6k^{3/2}}+O(k^{-1}(|u|^4+|u|^6))\right).
$$
由第一条 (11) 和 Cauchy 估计，$V_s',T_s'=O(E_0)$。对上式按 $s$ 求导，括号内余项的导数为 $O(E_0 k^{-2}(|u|^4+|u|^6))$。具体地，若剥去二次项后的对数为 $A_s$，则 $A_s=O(|u|^3/\sqrt k)$，$A'_s=O(E_0|u|^3/k^{3/2})$。从 $e^{A_s}A'_s$ 中扣除 $A'_s$ 的三次项就给出此界。前面的高斯因子求导只增添 $O(E_0 u^2/k)$ 倍。

对 $I_0,I_2$，三次项因奇偶性消失。对 $I_1$，常数项消失且正弦多出 $|u|/\sqrt k$。用 $1-\cos\theta=\theta^2/2+O(\theta^4)$，扣除相应高斯积分，就得到表中的阶。小弧内的其余部分对插值导数仍有 $O(E_0)e^{-c u^2}$ 的界，远弧用 (11) 第二式。最后 $I_0\asymp k^{-1/2}$，两个 $I_0$ 之差为 $O(E_0 k^{-3/2})$。代入比值，$I_2/I_0-1/(2V)$ 在两个分布之间相差 $O(E_0 k^{-3})$，$I_1/I_0$ 与 $I_2/I_0$ 本身均为 $O(1/k)$ 且差为 $O(E_0 k^{-2})$。这证明 (12)。

## 3. 接近最优的构型

以下设 $r>1$，并称上确界为 $r$ 的类型为候选类型。用下标 $\alpha$ 表示它们。在其唯一的最大点，记
$$
\mu_\alpha=\mu(y_\alpha),\qquad
h_{j,\alpha}=(\partial^j h)(y_\alpha),\qquad
h_{2,*}=\min_\alpha h_{2,\alpha},\qquad
b_*=-\tfrac12(1-1/r)^2+h_{2,*}/(2r^3).
$$
先选一个取到 $h_{2,*}$ 的类型作为主类型。将所有分量换成主类型相同的 $W$ 分布，条数取 $m=k/\mu_*+O(1)$，单个均值 $k/m$。对一般的 $W$ 分布，归一到每单位均值的方差、三阶及四阶累积量分别为
$$
h,\qquad h^2+\partial h,\qquad h^3+3h\partial h+\partial^2 h.
\tag{13}
$$
故由 (10) 和 $\partial h(y_*)=0$，可逼近的上界为
$\gamma_*+b_*/k+O(k^{-2})$。只需研究满足这一上界的集合，允许固定的 $O(k^{-2})$ 余量。严格地说，可将余量常数固定得比上述上界所需的常数大 1。若某个一致结论失效，就有一列 $k\to\infty$ 的此类反例。

先按[主文](sums.md)倾斜到总均值 $k$。设 $\delta=r-V/k$。已知 $V\asymp k$ 且 $\delta\to0$。取每个候选类型的 $\mu_\alpha$ 附近足够小的固定闭区间。若分量属于候选类型、均值 $u_i$ 在相应区间且长度足够大，将其列入组 $\mathcal A_\alpha$。记其余分量的总均值为 $u_0$。由 (5)、(6)、最大点的非退化性和有限类型数，
$$
k\delta\ \ge\
c\left[u_0+\sum_\alpha\sum_{i\in\mathcal A_\alpha}
\big((u_i-\mu_\alpha)^2+1/n_i\big)\right].
\tag{14}
$$
确实，$h$ 在两端的极限都为 1，区间外有固定损失。区间内有限个短串也有固定损失。区间内的长串先用 (6)，再用 $r-H(u)\ge c(u-\mu_\alpha)^2$。

令 $q_\alpha=k^{-1}\sum_{i\in\mathcal A_\alpha}u_i$。对组内分量，(6) 可逐阶求导，故与同均值 $W$ 分布的各固定阶累积量之差为 $O(1/n_i)$。对其余分量，总累积量为 $O(u_0)$，用 (A) 和 (5) 即可。组内分量至多 $O(k)$ 个，Cauchy–Schwarz 给出 $\sum|u_i-\mu_\alpha|=O(k\sqrt\delta)$。从 (13) 得
$$
L_3=r^2+O(\sqrt\delta),\qquad
L_4=r^3+h_{2,*}+\sum_\alpha q_\alpha(h_{2,\alpha}-h_{2,*})
                   +O(\sqrt\delta).
$$
用 (10)，并注意 $1/(r-\delta)\ge1/r+\delta/r^2$，得到
$$
G\ge\gamma_*+\frac{b_*}{k}+\frac{\delta}{r^2}
+\frac{\sum q_\alpha(h_{2,\alpha}-h_{2,*})}{2r^3 k}
-O(\sqrt\delta/k+k^{-2}).
$$
与上界比较并吸收平方根项，
$$
\delta=O(k^{-2}),\qquad
\sum q_\alpha(h_{2,\alpha}-h_{2,*})=O(k^{-1}).
\tag{15}
$$
因此方差离上界只差 $O(1/k)$。除 $h_2$ 最小的类型外，其余候选组每组只有 $O(1)$ 条串。

[并列分析](sums-ties.md)第 1 节证明有相同 $r,h_2$ 的候选分布总能通过缩放自变量和乘常数互相得到。将这些组视为同一组。于是主组唯一，其条数为 $m=k/\mu_*+O(1)$，因为 (14) 给出各组内 $|u_i-\mu_\alpha|$ 之和为 $O(1)$。只有一个候选类型时，可直接略过并列分析。


## 4. 同一组内的均值可以取成相同

把每一组换成同均值的 $W$ 分布，再将组内的均值取平均，记为 $\bar u_\alpha$。删去各组外的分量，将删去的总均值 $u_0$ 均摊给主组，使主组最终均值为 $\bar u_*+u_0/m$。令
$$
E_0=u_0+\sum_\alpha\sum_{i\in\mathcal A_\alpha}
             \big(1/n_i+(u_i-\bar u_\alpha)^2\big).
$$
由 (14)、(15)，$E_0=O(1/k)$。换后仍有总均值 $k$，记总方差为 $V'$。以下证明对原有限串集合有 $G>G'$。

首先，$V'-V\ge cE_0$。由 (6)，换成同均值 $W$ 时得到 $c/n_i$ 的增量。在各最大点处，
$$
V_0'(\mu_\alpha)=r,\qquad
V_0''(\mu_\alpha)=h_{2,\alpha}/(\mu_\alpha r^2)<0.
$$
这里 $V_0$ 视为均值的函数。因此在各组的小区间上，一致的严格凹性给出至少 $c\sum(u_i-\bar u_\alpha)^2$ 的方差增量。组外原方差至多为 $(r-c)u_0$，将其均值加回主组的方差增量为 $(r+o(1))u_0$。

其次，两分布满足 (11)。在固定小复圆盘上，换成同均值 $W$ 的误差由 (6) 控制。$W$ 的中心化对数母函数关于均值的前两阶导数有界。组内平均时一阶项相消，其余由平方差之和控制。删去和补回均值的误差分别由 (A)、(5) 和有界一阶导数控制。这就给出 (11) 第一式。

对远弧，组内每个分量的中心化特征函数的模都有统一上界 $q<1$。换成同均值 $W$ 的单项误差为 $O(1/n_i)$，由[低端展开 (D)](sums-analytic.md)在复紧集上的一致性即可得到。逐个替换，其他组内因子的乘积是 $O(e^{-c k})$。做平均时沿各均值从 $\bar u_\alpha$ 到 $u_i$ 的线段，考虑乘积对同一插值参数的导数。在平均点，一阶导数为零。二阶导数至多为
$$
C q^{M-2}\left(\sum|u_i-\bar u_\alpha|\right)^2
\le C M q^{M-2}\sum(u_i-\bar u_\alpha)^2 ,
$$
其中 $M$ 为各组总条数，与 $k$ 同阶。删去一项的误差至多为 $2\pi u_i$，用 $|e^{ix}-1|\le |x|$ 即可。补回均值也只需有界一阶导数。此两步中都有足够多的其他因子提供 $O(e^{-c k})$。这证明了 (11) 第二式。

现在 (12) 给出
$$
G-G'=(k+1)\frac{V'-V}{VV'}+O(E_0/k^2)
     \ge c' E_0/k>0 .
\tag{16}
$$
最后严格性来自非空主组中 $1/n_i>0$。这是证明有限长度不取到的关键。

反过来，任意固定有限乘积 $\prod W_\alpha(y_i x)$ 在给定列的间隙都能由原始串逼近。取 $n_i=\lfloor Ny_i\rfloor$，对所有串用同一倾斜 $1/N$，按 (7) 逐项收敛，常数因子在间隙中消去。$N\to\infty$ 时即得，无须在原问题里允许独立倾斜。

## 5. 一种候选类型时的取整

现在只需比较 $W^m$。记第 $k$ 列的间隙为 $g(k,m)$。取 $y$ 使 $\mu(y)=k/m$，代入 (10)、(13)，
$$
\begin{aligned}
g(k,m)&=\frac1{h(y)}+\frac{b(y)}k+\frac{C(y)}{k^2}+O(k^{-5/2}),\\
b(y)&=-\frac12(1-1/h)^2-\frac{\partial h}{2h^2}
          +\frac{\partial^2 h}{2h^3}-\frac{(\partial h)^2}{h^4}.
\end{aligned}
$$
这里 $C$ 在 $y_*$ 附近光滑。令 $l=m-k/\mu_*$ 有界。则
$$
\log(y/y_*)=-\frac{\mu_* l}{rk}+O(k^{-2}),\quad
(\partial b)(y_*)=\frac{h_3-rh_2}{2r^3}.
$$
二阶 Taylor 展开、配方，便有
$$
g(k,m)=\gamma_*+\frac{b_*}k+
 \frac{C(y_*)-A\eta^2+A(l-\eta)^2}{k^2}+o(k^{-2}).
\tag{17}
$$
其中 $A,\eta$ 正是[主文](sums.md)的 (3)。在 $l$ 的有界范围内余项一致。离 $k/\mu_*+\eta$ 最近的整数距离至多 $1/2$，向下、向上取整之外的整数距离至少 1。因此对所有充分大的 $k$ 只需比较两个候选。二者间的先后由原始系数精确比较，不用渐近式替代。

## 6. 从固定总分到截断

令 $D_k$ 为固定总分 $k$ 的下确界。第 4、5 节给出
$$
D_k=\gamma_*+\frac{b_*}k+\frac{C(y_*)-A\eta^2+e_k+o(1)}{k^2},
\qquad 0\le e_k\le A/4 .
$$
并列情形在[另页](sums-ties.md)证明同一结论。故
$$
D_{k+1}-D_k\ge \frac{-b_*-A/4+o(1)}{k^2}>0 ,
$$
最后一步来自主文 (4)。这样 $C_K^\Sigma=D_K$ 对所有充分大的 $K$ 成立，且所有有限和严格大于这一常数。式 (1)、(2) 得证。
