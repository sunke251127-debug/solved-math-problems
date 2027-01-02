# 很小的单格参数和已经衰减的第二根

2026-12-21 · [小倾斜全范围](19-tilt.md) · [两根和相位](18-integrals.md) · [几何项与余弧](18-error.md)

取[小倾斜定理](19-tilt.md)中的参数，$K<10^{18}$，并设
$$
             1/8\le t\le6,\quad H\le2,\quad e\le.0011,\quad y>40 .
$$
本页证明 $G>D$。这里实际 $r$ 可以无上界，$r>36000$，$u=1/r,\ q=\sqrt u<.0053$。沿用[双根积分](18-integrals.md)中 $J_i^\pm,I_i^\pm,T,U,C,Z,B,R,\nu$ 等记号，特别是 $R=T\exp(a\zeta+eZ)$ 只在本页表示主根行比的乘子。令 $\theta=qh,\ \zeta=\mathrm i\theta$。

## 1　主根的实弧

设
$$
 f=\exp(-\omega h^2/2),\qquad L=\int_0^\infty f\,dh=\sqrt{\pi/(2\omega)},
 \qquad C_*=\frac{2-R-R^{-1}}{2u}.
$$
证明以下粗界即可。
$$
 .98L<I_0^+<1.002L,\quad I_i^+<2L\ (|i|=1),\qquad
 \int_0^{\pi/(qH)}\Re(J_0^+ C_*)\,dh>.52L.                           \tag{1}
$$

先取 $0\le h\le10$。由[中心化的实虚部](18-kernel.md)及 $G_0-H/2\le1.314$，
$$
 -\omega h^2/2\le\Re B\le-\omega h^2/2+.5u h^4,\qquad
 |\Im B|\le.44 q h^3 .
$$
用到 $1-\operatorname{sinc}^2(H\theta/2)\le\theta^2/3$ 及 $\log(1+x)\ge x-x^2/2$。又
$$
 |U-1|\le3\theta,\quad |U-1+b\zeta|\le4.5\theta^2,\quad
 |Z+b\zeta|\le4.6\theta^2,\quad
 \Re Z\le0,\quad |\log C|\le.000002.
$$
前两项按有限和逐项展开，第三项用 $dZ/dU=C$ 及 $|dC/dU|<.000002$。实部符号来自 $|U|\le1$ 及 $|\sinh S|\ge\sinh|\Re S|$。上述 $U,Z,C$ 的界在整条实弧都成立。

将 $J_0^+$ 写为
$$
   T^\ell C\exp(B+e(Z+b\zeta)/u)
           ((1-\nu)\exp(eZ)+\nu\exp(-a\zeta)).
$$
由 $\nu\le.017$，末括号模不超过 1，实部至少 $1-.09\theta^2$，虚部模不超过 $.055\theta$。因此
$$
 \begin{gathered}
 f(1-.00002-.006 h^2)\le |J_0^+|
       \le 1.00001 f(1+.56 u h^4)<1.18 f,\\
 |\arg J_0^+|\le A(h)=.00001+.026h+.0053h^2+.0025h^3,\\
 \Re J_0^+\ge f(1-.00002-.006 h^2-.59 A(h)^2).
 \end{gathered}                                                     \tag{2}
$$
这里 $\ell\le2,\ |\arg T|\le G_0\theta+.44\theta^3$，上界用了 $0\le.5u h^4\le.139$ 时的指数弦线。由 $|T|^{-1}\le\sqrt{1+\theta^2}$，两个邻行增加的模因子都小于 $1.003$。

再写 $L_1=\log R$，其线性项为 $M\zeta$，$1.062<M<5.4$。由以上估计
$$
 |L_1-M\zeta|\le.55 u h^2,\qquad
 \left|C_*-\frac12 M^2 h^2\right|
 \le .55 M qh^3+.16u h^4+.05(M+.03)^4 u h^4 .                       \tag{3}
$$
确实 $|L_1|<.29$，故 $\cosh L_1$ 的二次以上余项不超过 $.05|L_1|^4$。

以 $f/L$ 在正半轴取矩 $\mu_0=1,\ \mu_1=\sqrt{2/(\pi\omega)},\ \mu_j=(j-1)\mu_{j-2}/\omega$。把 $\omega$ 换成下界 $.724$，可逐项核对以下数值。
* 式 (2) 末行扣除的多项式在乘 $1,h^2$ 时积分均值分别小于 $.011,.047$。
* 式 (3) 的右边除以 $M^2$ 再乘 $1.18$，积分均值小于 $.011$。这里用了 $(M+.03)^4/M^2<31$。

式 (2) 中正项的半轴积分截到 $10$，损失的零阶和二阶矩都小于 $10^{-11}$。故在 (1) 的第三个下界中，可用 $M^2L((1-.047)/2-.011-10^{-11})>.524L$，其余界也有余量。

**余弧。** 由 $|R-1|\le6\theta$ 及 $|R^{-1}|\le1.01(1+\theta)$，有 $|C_*|\le19h^2(1+\theta)$。第一式可将 $T$ 视为几何分布的特征函数，另用 $|\exp(a\zeta+eZ)-1|\le a\theta+e|Z|$。故所有三行和差分的模均不超过
$$
       25(1+h^2)(1+qh)|T|^r .
$$
在 $10\le h\le20$ 以 $|T|^r\le\exp(-.35h^2)$ 估计。在 $h\ge20$ 用 $(1+.29h^2/192)^{-96}$，对数下降率至少为 $72/h$。合计小于 $10^{-8}$。这就完成 (1)。

## 2　第二根及参考列

对三行均有
$$
               E_i |I_i^-|\le 20L\exp(-2y).                         \tag{4}
$$
事实上 $|\Re Z|\le\min(4.6\theta^2,2.01)$，$y_i\le.001101r$，由在两界相交处比较对数并用凹性，
$$
   \exp(y_i|\Re Z|)\le (1+.29\theta^2)^{.03 r}.
$$
$E_i\le\exp(2e-2y)$，其余振幅模不超过 $1.1(1+qh)$（含标记上的 $\exp(2\sigma)$）。于是 (4) 可用 $(1+.29h^2/192)^{-.47\cdot192}$ 的零阶和一阶积分。例如在 $h\le10$ 用 $\exp(-.12h^2)$，之后用对数下降率大于 $23/h$。

写 $B_i=I_i^++(-1)^{r+i}E_i I_i^-$。由 (1)、(4)，$B_0>.97 L,\ 0<B_{\pm1}<2.01L$，故 $G>-10r$。若 $D<-10r$ 已完成。否则用 $D\le O(m',\sigma_*)$，其中 $m'=j(K)+1,\ \sigma_*=\operatorname{arsinh}(P/(2\sqrt z))$。当 $m'\sigma_*\ge1$，有 $z\le P^2m'^2/4$。否则由 $\sinh(m'\sigma_*)<1.18m'\sigma_*$ 得
$$
     \frac{4z}{1.4P^2(m'+1)}
      \le\frac{m'^2\cosh^2\sigma_*}{(m'+1)\sinh^2(m'\sigma_*)}
      \le 10r+1 .
$$
因 $m'\le r+2$，两种情形下 $z\le4P^2r(m'+1)$。又 $pF\ge p-1\ge P/2$，所以
$$
 e^{-2}=1+4z/(pF)^2\le1+64r(m'+1),\qquad
             r<10^{20} y^2
$$
（此处 $e^{-2}$ 表示单格参数的倒数平方）。最后一步用 $m'\le10^{18}$。故 $r\exp(-2y)<3\cdot10^{-12}$。由 (1)、(4)，
$$
   r\left(B_0-\frac{B_{-1}+B_1}{2}\right)
      >.519L>\tfrac12 B_0 .
$$
对两个正邻行取算术几何平均，得到
$G>(k+1)(1-1/(4r))/r>Q_k$。这也证明了此处的严格比较。
