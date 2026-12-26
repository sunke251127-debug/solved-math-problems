# 长串三行比的二阶展开，分离方向、行号和模式长度

2026-12-20 · [低密度两根式](03-return-moments.md) · [长串的唯一胜出列](03-phase-long.md) · [全权重形状](03-phase.md)

本页只取奇数行 $r$，令 $b=r+1$ 为偶数。方向偏移为
$$
 \rho=r-k,\quad c=b-s,\qquad
 (\epsilon,\rho,c)=(1,1,2),(1,0,1),(0,0,1),(0,0,0)
$$
分别对应 I、II、III、IV。写 $u=(n-\epsilon)/p,\ v=1/p,\ \lambda=z/p^2$。横坐标选择
$$
 t=\frac{s}{u-r/2},\quad x=1-vt,\quad
 \tau=-\log(x)/v,\quad
 \phi(w)=\frac{vw}{\exp(vw)-1}\frac{\sinh(w/2)}{w/2},\quad
 \Phi=\phi(\tau).
$$
这里 $\tau$ 是以前有限和的**积分近似**，不再是那一有限和。$\Phi=x(x^{-p/2}-x^{p/2})/t$。连续延拓到 $v=0$ 或 $t=0$。置
$$
 H=\frac{b\Phi}{\sqrt\lambda},\qquad
 E=\frac1{\sinh^2(H/2)},\quad T=\frac{H}{\sinh H},\quad
 J=\log(1+E).
$$
下面 $H>0$，但将 $J$ 提出后各归一量在 $H=0$ 有极限。$R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$。实数 $t$ 的插值直接对[三行公式 (3)](03-return-moments.md)中下降幂求值。$0\le t\le1/4$ 时无需截断，$t=0$ 取列极限。

## 1　结论

对 $H\le C\log b$、$0\le t\le1/4$、$p\ge2$，有
$$
 \log R=J+\frac{\beta_\epsilon}b+
             \frac{\kappa_\epsilon+c B}{b^2}
              +O\!\left(\frac{(1+\log b)^D}{b^3}\right),           \tag{1}
$$
$$
 \begin{aligned}
 B&=-\frac{(1+t/2)^2}{x}
       +\frac{t^2}x\,T\,\frac{\phi''(\tau)+v\phi'(\tau)}{\Phi},\\
 \beta_\epsilon&=B-4\epsilon v\frac{\exp(\tau/2)}{\Phi}\,T .
 \end{aligned}                                                    \tag{2}
$$
$\kappa_\epsilon$ 与 $c$ 无关。它是 $(v,t,H)$ 的光滑函数，任意指定有限阶导数至多为 $(1+H)$ 的多项式量级，且
$$
 |\kappa_1-\kappa_0|\le C_1 v .                                    \tag{3}
$$
$\beta_\epsilon$ 本身及固定阶 $t,v,H$ 导数均有界。式 (1) 的误差可按固定次幂的 $\log b$ 损失对 $t$ 和 $H$ 作任意预先指定的有限阶微分，包括 $H\le1$ 时改对 $H^2$ 微分。本页的误差微分不使用非整数 $b,p$ 的计数插值。只在主项和系数内对 $v$ 作微分。

特别地，若 $p\to\infty,\ t\to0$，则 $B=-1+o(1)$。对方向 IV 令 $a=\log\Phi$，固定 $p,b,\lambda$，即沿 $H=b\Phi/\sqrt\lambda$ 取 $t$ 导数，有
$$
 \begin{aligned}
 (\log R)'&=-2T a'-(1+o(1))/b,\\
 (\log R)''&=-2T a''-2H T_H(a')^2+O(1/b),\\
 a'(0)&=-1/(2p),\qquad a''=1/12+o(1).
 \end{aligned}                                                     \tag{4}
$$
这里 $J_H=-2/\sinh H$，$H^i|\partial_H^iT|$ 有界。用 (2) 直接微分即可。$a$ 的展开见[一阶符号证明](03-return-long.md)。注意小 $H$ 时 $J$ 可以无界。

## 2　整行归一化

令 $A=s/t,\ F_d=\binom{A/v}d v^d$。行偏移 $j=-1,0,1$，采用[三行公式 (3)](03-return-moments.md)及其中的 $Y_j$。提出 $F_{s+j}$ 后，另提出倾斜因子 $\exp(-\tau Y_j)$。归一化倾斜质量是
$$
 \exp(-j\tau/2)Z_{r+j}(\tau),\qquad
 Z_i(w)=C_i(w)+\epsilon v\exp(w/2)C_{i-1}(w),
$$
其中 $C_i(w)=\sum_g\binom{i-g}g\phi(w)^{i-2g}\lambda^g$。记该概率分布下的期望为 $\mathbb E_j$。剩余因子的对数是
$$
 -\left(S_{1,j}-\tau\right)Y_j-\sum_{d\ge2}S_{d,j}Y_j^d/d,\qquad
 S_{d,j}=\sum_{i=0}^{s+j-1}(A-iv)^{-d}.
$$
令 $a_d(q)=t^d/(1-vtq)^d$。区间 $[0,1]$ 等距求和（或逐小段 Taylor 展开）得
$$
 S_{d,j}=s^{1-d}\left(\int_0^1a_d+
 \frac{(a_d(0)-a_d(1))/2+j a_d(1)}s+
 \frac{(a_d'(1)-a_d'(0))/12+j(j-1)a_d'(1)/2}{s^2}
 +O(s^{-3})\right).
$$
积分前三个值为 $\tau,t^2/x,t^3(1+x)/(2x^2)$。设
$$
 P_j(Y)=-\left(-\frac{v t^2}{2x}+\frac{jt}{x}\right)Y-\frac{t^2}{2x}Y^2 .
$$
将上述求和公式代入剩余对数，$1/s$ 的系数是 $P_j(Y)$。记 $1/s^2$ 系数为 $Q_j(Y)$，取 $d=1,2,3$ 中对应三项即可，它是至多三次的多项式。因此剩余因子先取期望再取对数给
$$
 \frac{\mathbb E_j P_j}s+
 \frac{\mathbb E_j Q_j+\frac12\operatorname{Var}_j(P_j)}{s^2}
 +O((1+\log b)^D/b^3).                                            \tag{5}
$$
核对一致性时令 $q$ 为单格数，$|Y_j|\le 2+q$。在 $q\le(\log b)^2$ 上逐项展开，有固定阶导数的余项界为 $O((1+q)^D/b^3)$。其余尾部由 $\mathbb E_j2^q\le b^{O(1)}$ 控制，见[两根展开](03-return-moments.md)第 2 节。这里用积分值 $\tau$ 后原余因子仍有常数上界，因为 $\log(1-y)\le-y$ 且 $S_{1,j}-\tau=O(1/b)$。固定次 $t$ 导数最多损失 $b$ 的固定次幂，因所有乘积因子离零有界。$H\ge1/2$ 时对 $H$ 微分可在倾斜分布中直接求导，每次也至多损失 $b$ 的固定次幂。$H\le1$ 时把各行除以最大的双格幂，剩下关于 $H^2$ 的非负系数多项式，常数项为正。对尾部逐项微分，绝对值可用 $H=2$ 的非负和乘多项式因子控制。这里 $H=2$ 总质量与常数项的比有界，由下一节双曲式或 $\binom{r-g}g$ 的阶乘上界即得。中心奇数行的最高双格幂的系数还含单格数为 1 的项，已提出的倾斜不会使其消失。这说明除法以及尾部估计在 $H=0$ 附近也保留所需导数。

## 3　收集相邻差分

记 $\Delta f=f_{-1}+f_1-2f_0$。几何因子给出
$$
 \Delta\log F_{s+j}=-\log(1+1/s)-\log(1+vt/(sx)).
$$
其余部分用以下精确式，求 $w$ 导数时固定 $\lambda$。令 $H_w=H\phi(w)/\Phi,\ \sigma_w=\operatorname{arsinh}(H_w/(2b))$，偶偏移 $j$ 用 $f_j(u)=\sinh u$，奇偏移用 $f_j(u)=\cosh u$。则
$$
 \frac{Z_{r+j}(w)}{\lambda^{(r+j)/2}}=
 \frac{f_j((b+j)\sigma_w)+
   \epsilon v\exp(w/2)\frac{H}{b\Phi} f_{j-1}((b+j-1)\sigma_w)}
      {\cosh\sigma_w}.                                           \tag{6}
$$
这是铺砖递推的两根解。固定 $\tau$，对 (6) 的对数作 $1/b$ 展开。零阶为 $\log f_j(H_w/2)$，一阶为
$$
 \frac{j H_w}2\frac{f_j'(H_w/2)}{f_j(H_w/2)}
 +\epsilon v\exp(w/2)\frac H\Phi\frac{f_{j-1}(H_w/2)}{f_j(H_w/2)}.     \tag{7}
$$
取 $\Delta$ 后，首项给 $J$，一次项给 $\beta_\epsilon-B$。在 (5) 中计算 $\mathbb E_jY_j^d$，只需把 $\exp(-jw/2)Z_{r+j}(w)$ 求 $(-\partial_w)^d$ 后除回原函数，再代 $w=\tau$。因此二阶系数也由 (5)、(6) 和几何因子唯一指定，无须展开成很长的有理式。

说明误差界。$H\le1$ 时，若 $j=0$ 则除去 (6) 右端的 $H$，成为离零有界的光滑偶函数，所有比值和 $\Delta$ 后除去 $J$ 的项对 $H^2$ 光滑。若 $H\ge1$，把 $f_j$ 写成主指数乘 $(1\pm\exp(-2u))/2$。关于 $1/b$ 的任意固定阶导数代入 $0\le1/b\le 1/b_{\rm actual}$，除去主指数后均至多为 $1+H$ 的固定次幂，因为 $H=O(\log b_{\rm actual})$。对主指数取对数后也如此。$w$ 取 $\tau$ 的固定小实邻域即可。Taylor 余项、系数和所需的导数界由此得到。

零阶矩满足
$$
 \Delta\mathbb E_jY_j=2T\phi'/\Phi,\quad
 \Delta(j\mathbb E_jY_j)=1,\quad
 \Delta\mathbb E_jY_j^2=1/2-2T\phi''/\Phi .
$$
由 $\tanh u-\coth u=-2/\sinh(2u)$，对零阶的 $\exp(-jw/2) f_j(H_w/2)$ 微分得到。代回 $\Delta\mathbb E_j P_j$，加上几何因子首项 $-1/x$，得 $B$。这里的“零阶”指取 $1/b$ 的常数系数。用 $1/s=1/b+c/b^2+O(b^{-3})$ 得到 (1) 中唯一的 $c$ 依赖。

最后验证 (3)。在 $H\le1$ 时由光滑性和前缀带 $v$ 即得。对 $H\ge1$，若先只保留 (6) 中的主指数，则前缀在行对数中增加
$$
 \log\left(1+\epsilon v\exp(w/2)\frac{H}{b\Phi}\exp(-\sigma_w)\right),
$$
完全不依赖 $j$，故对 $\Delta\log Z$ 的贡献为零。它也不改变 (5) 二阶分子中的零阶矩。在一阶分子 $\mathbb E_j P_j$ 的 $1/b$ 系数中，它仅给均值和方差各加一个公共常数。零阶均值在仅保留主指数时为 $j/2$ 加公共常数，所以对 $\mathbb E_jY_j^2$ 的一阶影响关于 $j$ 至多仿射。$P_j$ 的一次项系数也是仿射，二次项系数与 $j$ 无关。故该影响的 $\Delta$ 仍为零。把次指数加回来，所有涉及前缀的差额都带 $v$，并受 $(1+H)^D\exp(-H)$ 乘常数控制。即得 (3)。同样的计算给出后文所需的有限阶导数控制。
