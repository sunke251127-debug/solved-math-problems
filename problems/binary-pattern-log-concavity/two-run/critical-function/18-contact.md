# 较小实际模式的高列接触与导数

2026-12-21 · [模型](03-window-full.md) · [较低实际列](17-rows.md) · [双根积分](18-integrals.md) · [积分余项](18-error.md) · [区间运算](18-kernel.md)

## 1　结论和变量

仍取[四方向](03-window-full.md)中的任一种，$p\ge P\ge2,\ k\ge K,\ N=n-\epsilon$，$r=k+\rho,\ s=k+d$，设中心和两邻列都正。若邻列有零，则 $G=k+1$ 已经严格。用[格距方程](10-integral.md)的解
$$
 H(N+1)=rM,\quad H=t/p,\quad a=t/2,\quad
 G_0=H/(1-e^{-H}),\quad b=a\coth a-G_0,\qquad M=G_0+a-be .
$$
本页的 $e$ 是倾斜参数，指数用自然底数或 $\exp$。置
$$
 \begin{gathered}
 \lambda=z/p^2,\quad X_i=(i/p-1/2)t\quad(1\le i\le p),\qquad
 F=\frac1p\sum_i\exp(-X_i)=\frac{2\sinh(t/2)}{p(\exp H-1)},\\
 \sigma=\operatorname{arsinh}\frac F{2\sqrt\lambda},\quad e=\tanh\sigma,\quad
 m=r+1,\quad y=me,\quad
 Y=m\sigma,\quad A=\frac{\cosh^2\sigma}{\sinh^2Y},\quad
 \mu=y\coth Y-e^2,\quad \alpha=A/(1+A).
 \end{gathered}                                                     \tag{1}
$$
权重为正。$H=0$ 的式子用于取极限。令 $j=j(K)$，$m'=j+1$，$D=D(P,z,K)$ 及 $W=W_j(P)$ 如[低列页](17-rows.md)。定义
$$
  O(m,\sigma)=Q_r(1-m A),\qquad Q_r=m/(m+1),\qquad
  \sigma_*=\operatorname{arsinh}\frac{P}{2\sqrt z}.
$$
故 $D\le O(m',\sigma_*)$，后者用 $m',\sigma_*$ 代入 (1)。

**定理。** 对 $z\le W$，在以下范围
$$
     2\le p\le24,\quad k\ge192,\quad 0<t\le6,\quad H\le2,\qquad
                    e\le.08,\quad y\le40,                         \tag{2}
$$
若有 $G=D$，则 $p=P$、$r$ 为奇数、$F<1$，且 $G-D$ 在此点的左导数严格负。这里不要求邻居长度比较。

关键的计算不等式见[积分页](18-integrals.md)。将
$$
     g=\frac{G-O(m,\sigma)}{1+A}
$$
看作当前倾斜半径下的量。点号表示固定整数参数和 $t$，对 $z$ 求对数导数，故 $\dot \sigma=-e/2,\ \dot A=\mu A$。在做这个微分时，取系数的相位固定。以下各条都只在微分的基点满足格距方程时使用。

* $r$ 偶时 $G>Q_r$。
* $r$ 奇时 $g>0$。若 $F<1$ 且 $y>y_0$，其中 $p=2,\ t>3$ 时 $y_0=25/16$，其余 $y_0=15/8$，则
  $$
  \begin{array}{ll}
   (\mu(1-\alpha)-1/2)g-\dot g>0, &t\ge1/8,\\
   \mu(1-\alpha)g-\dot g>(5/8)yt, &t\le1/8.
  \end{array}                                                       \tag{3}
  $$
  在 $t=1/8$ 两行独立核验。

## 2　比较不同奇列的斜率

$r$ 偶时直接严格。以下 $r$ 奇，因而 $m\ge m'$。令
$$
 B_m(\sigma)=Q_r m A,\qquad S_m=B_m\mu .
$$
这两个函数都随 $\sigma$ 下降，见[奇列斜率](09-axis.md)。取等时
$$
 B_{m'}(\sigma_*)\le Q_r-G=B_m(\sigma)-(1+A)g<B_m(\sigma).           \tag{4}
$$
若 $pF\ge P$，则 $\sigma\ge\sigma_*$，由 $O$ 关于奇列和权重的单调性即有 $G>D$。又 $pF>p-1$，因为 $1\le i\le p-1$ 的项对称配对给和至少 $p-1$。故只须 $p=P$ 且 $F<1$。在 $F<1$ 时 $\sigma\le\sigma_*\le\sigma/F$。

**斜率引理。** 若 $y\ge3/2$ 且 (4) 成立，记 $\mathcal D=G-O(m,\sigma)=(1+A)g$，则
$$
        S_{m'}(\sigma_*)\le S_m(\sigma)-(\mu-1/2)\mathcal D .         \tag{5}
$$

证明。把 $\mu$ 也加上列下标。若 $\mu_{m'}(\sigma_*)\le\mu$，(4) 立即给出 (5)。否则由 $\mu_{m'}$ 严格递增（若 $m'=2$ 则恒为 1），存在 $\sigma'<\sigma_*$ 使 $\mu_{m'}(\sigma')=\mu$。有
$$
             \sigma'\ge\sigma,\qquad Y'=m'\sigma'\ge Y .
$$
第一式用固定 $\sigma$ 时 $m\coth(m\sigma)$ 随 $m$ 增加。第二式用固定 $Y$ 时 $m\tanh(Y/m)$ 随 $m$ 增加，而 $\tanh^2(Y/m)$ 随 $m$ 减少。于是令 $e'=\tanh\sigma'$，从 $\mu$ 相等可知 $m'e'\ge me$。并且
$$
 Y'-Y\ \ge\ y\left(\frac{\sigma'}{e'}-\frac{\sigma}{e}\right)
                   \ \ge\ \log\frac{\cosh\sigma'}{\cosh\sigma}.
$$
末步将比值对 $e$ 求导，用
$e^3/(e-(1-e^2)\operatorname{artanh} e)\le3/2$，由幂级数即得。因此 $\sinh Y'/\sinh Y\ge\cosh\sigma'/\cosh\sigma$，即 $B_{m'}(\sigma')\le B_m(\sigma)$。再用
$$
 \frac{d\mu_{m'}}{d\sigma_*}\le-\tfrac12\,\frac{d\log B_{m'}}{d\sigma_*}.
$$
确实右减左等于 $m'\xi^2\coth(m'\sigma_*)+m'^2\xi/\sinh^2(m'\sigma_*)+\xi(1-2\xi^2)>0$，$\xi=\tanh\sigma_*$。由此
$$
 S_{m'}(\sigma_*)\le B_{m'}(\sigma_*)\left(\mu+
 \tfrac12\log\frac{B_m(\sigma)}{B_{m'}(\sigma_*)}\right).
$$
用 $\log x\le x-1$ 及 (4) 得到 (5)。

在取等点 $-zD'_-\le S_{m'}(\sigma_*)$，包含参照换支的情况。故
$$
 \frac{z(G-D)'_-}{1+A}
 \le\dot g-(\mu(1-\alpha)-1/2)g .                                 \tag{6}
$$

## 3　用长串界排除小 $y$

继续假设取等，$F<1,\ p=P$。首先有
$$
                 m'+1>F^2(m+1).                                   \tag{7}
$$
若 $m'/m>F$ 已成立。否则 $m'\sigma_*\le (m'/(mF))Y$，用 $\sinh$ 的凸性及 $\cosh\sigma_*\ge\cosh\sigma$ 得 $B_{m'}(\sigma_*)/B_m(\sigma)\ge F^2(m+1)/(m'+1)$，故由 (4) 得证。特别地 $m'>47$，因为 $F>1/2,\ m\ge193$。故 $j>P$，且由 $z\le W$ 及[一次项公式](08-tail.md)
$$
           m'\mu_{m'}(\sigma_*)\alpha_{m'}(\sigma_*)\le p+1+2\xi .    \tag{8}
$$

若 $y\le y_0$，则 $\sigma\le1.0001y/m$ 且 $\xi<.021$。写 $\psi(s)=2s/\sinh(2s)$ 及 $v=m'/m$。由 $\alpha_{m'}\ge\operatorname{sech}^2(m'\sigma_*)$、$\xi/\sigma_*>.9998$ 得
$$
    m'\mu_{m'}\alpha_{m'} \ \ge\ .999 m v\,\psi(1.0001v y_0/F).
$$
因 $\psi$ 递减，可将 $F$ 换为下界 $f$。由 (7) 有 $v>f^2-1/193$。函数 $v\psi(cv)$ 在正轴先升后降，导数由 $2-2cv\coth(2cv)$ 判号。故只需检验 $v=f^2-1/193,1$ 两端。下表末列为取 $m=193$ 后的共同严格下界。

| $p$ | $y_0$ | $f$ | 下界 |
|---|---:|---:|---:|
| $2,\ t>3$ | $25/16$ | $1/2$ | 4 |
| $2,\ t\le3$ | $15/8$ | $.61$ | 4 |
| $3$ | $15/8$ | $2/3$ | 7 |
| $4$ 至 $7$ | $15/8$ | $3/4$ | 12 |
| $8$ 至 $12$ | $15/8$ | $7/8$ | 20 |
| $13$ 至 $24$ | $15/8$ | $12/13$ | 26 |

第二行用 $F=(1+\exp(-t/2))/2$。所有数值只需在 $[0,10]$ 用指数的 80 次 Taylor 展开加误差 $10^{-20}$。这与 (8) 矛盾，故 $y>y_0$。

## 4　很小倾斜的剩余误差

$t\ge1/8$ 时 (3)、(6) 已证明定理。以下 $0<t\le1/8$。由 Jensen 不等式 $F\ge\exp(-t/(2p))$，所以 $\sigma_*\le\exp(1/32)\sigma$。从 $D\le O(m,\sigma_*)$ 及沿对数权重的斜率上界有
$$
   g\le m\mu\alpha\,\log F^{-2}\le m\mu\alpha\,t/p .                 \tag{9}
$$
此处 $\xi\le e/F<.083$，由 (7) 有 $m'/m>.938$。直接代入 $\mu,\alpha$，
$$
 \begin{aligned}
 m\mu\alpha &\le1.007\,2m^2 e/\sinh(2Y),\\
 m'\mu_{m'}\alpha_{m'}&\ge.999\,2m'^2\xi/\sinh(2m'\sigma_*)
          \ \ge\ .999\,2m^2\xi/\sinh(2m\sigma_*).
 \end{aligned}
$$
末步因为 $m'\sigma_*>.938 y>1$。用 $Y\le1.003y$、$y>15/8$、$2m(\sigma_*-\sigma)<.064y$ 得
$$
 \frac{m\mu\alpha}{m'\mu_{m'}\alpha_{m'}}
       <1.06\exp(.064 y),\qquad
 \frac{m\mu\alpha}{p}<1.68\exp(.064 y)<1.25 y .
$$
最后一式用 (8) 及 $15/8\le y\le40$ 的两个端点。于是 $g<(5/4)yt$，代入 (3) 第二行和 (6) 得证。
