# 无界倾斜下的统一短串比较，实际模式参数至少 55

2026-12-21 · [格点反演](08-integral.md) · [原有限段](08-short.md) · [原无界段](08-integral-tail.md) · [有理端点](short_scale.py) · [复算](verification/short_scale.txt)

## 1　结论

取四方向的 $p\ge55,\ k\ge34,\ 0<\lambda=z/p^2\le100k^2$。假定 $G(n)\le1$，于是右邻列为正。[倾斜方程](08-integral-tail.md)的支撑论证对这里的 $p,k$ 同样成立。沿用该页记号
$$
 \begin{gathered}
 N=n-\epsilon,\qquad X=\exp(-H),\quad H=t/p,\qquad G_0=H/(1-X),\quad
 g=G_0-H,\quad\omega=G_0g,\\
 \alpha=t/(\exp t-1),\quad\eta=\alpha(t+\alpha),\quad W=\omega-\eta,\\
 b=t/2-G_0+\alpha,\quad e=(1+4\lambda\eta/g^2)^{-1/2},\quad f=e(1-e^2),\\
 M=G_0+t/2-be,\qquad V=\omega+e W+b^2 f,\qquad H(N+1)=rM .
 \end{gathered}
$$
这里 $W$ 只表示方差差，$r=k+1$ 在方向 I，其他方向 $r=k$。$s=k+1$ 在方向 IV，其他方向 $s=k$。

**定理。** 设 $t\ge64,\ be\ge1$。则 $G(n)>0$ 且 $\lambda>10^{14}$。若还满足 $G(n+1)\ge G(n)$，则
$$
             \lambda G_\lambda(n)>-0.62G(n).                     \tag{1}
$$
若该中心在全局安全点取等，则 $G(n)<0.30$，从而 $\lambda G_\lambda(n)>-0.19$。导数始终保持整数参数不动。

以下用一个共同分界
$$
                   R(t)=26\cdot64^3\exp((t-64)/20).
$$
这样可以让 $H$ 任意大。全程有 $G_0/t=1/(p(1-\exp(-t/p)))<0.027$，在 $t=64,p=55$ 检验即可。于是
$$
 0.47t<b\le t/2,\quad M\ge 2G_0-\alpha>1.99G_0,\quad
 M<0.53t,\quad X\le\omega\le1,\quad t\eta<10^{-19}\omega,\quad
 \omega\le V\le tM .
$$
末项用 $f\le2(1-e)$。另有 $n\ge2r+1$，由 $k+1$ 列非零。

## 2　低于分界时 $G>1$

取 $r\le R(t)$。由 $1-e\le2\lambda\eta/g^2$、$g\ge X$ 得
$$
 M\le 2G_0+201R(t)^2 t^3\exp(-t+2H)\le2G_0+0.000014 X .
$$
故 $\rho=n/p$ 满足
$$
          1.99r/t\le\rho,\qquad n\le(2+0.000014X)r/(1-X).
$$
下界用 $n\ge rM/H-1,\ H/r\le G_0/r$。若 $r<100$，可直接用 $G_0\ge1+H/2$ 得 $M-H/r\ge2-\alpha$，同样成立。

置 $D=r+s,\ D_d=D+2d$，$d=-1,0,1$。以下借用[精确二项式分解](08-short.md)第 2 节，先把三行分别除以 $\binom n{D_d}$，暂不加单格长度上限及首边修正。得到
$$
 Z_d=\sum_l a_l(d),\qquad
 a_l(d)=\binom{r+d-l}l z^l
       \frac{\binom{n-pl}{D_d-2l}}{\binom n{D_d}},
 \qquad a_0(d)=1 .
$$
上、下标在支撑外按零处理。每个非零项有 $0\le l\le\rho<0.0681r$。首边修正只会降低 $Z_d$，中心行相对每一项的损失至多 $l/(r-l)\le1.08l/r$。有单格超长时，固定一个坏单格后上标再减 $p$，故损失可用并集界。

**同一行的矩。** 令 $l\ge1,\ y=n-p(l-1),\ w=D_d-2l$。只需讨论该项非零。则 $w>1.7r$ 且
$$
 q=\frac{w}{y-2}\ge\frac{2r-5}{n}\ge a(1-X),\qquad
 a=\frac{2-5/r}{2.000014}.
$$
第一式用 $p(2r-5)>2n$，故比值随 $l$ 增长。提取两个下降因子，再对余下 $p-2$ 个因子分别取界，得
$$
 \begin{aligned}
 l\,a_l(d)/a_{l-1}(d)
 &\le 100r^3p^2\,\frac{\binom{y-p}{w}}{\binom y{w+2}}\\
 &\le110r^3 p^2 q^2(1-q)^{p-2}.
 \end{aligned}                                                    \tag{2}
$$
这里 $((w+2)/w)^2<1.10$。因 $p a(1-X)>2$，右侧在 $q\ge a(1-X)$ 上递减。可以代入左端点。超长单格的损失比例至多 $r(1-a(1-X))^p$，因为中心行去掉 $2l$ 及首边修正的一位后，下标与上标之比仍至少是 $(2r-5)/n$。

先按下表给 $(1-q)^{p-2}$ 上界 $\exp(-\gamma t)$，**代入的下界也用于单格损失**。

| 条件 | $\gamma$ |
|---|---:|
| $r<1000,\ 64\le t\le128$ | $0.74$ |
| $r<1000,\ t\ge128$ | $0.46$ |
| $r\ge1000,\ 128\le t\le180$ | $0.84$ |
| $r\ge1000,\ t\ge180$ | $0.60$ |

当 $H\le5$ 时，$-\log(1-a+a\exp(-H))/H$ 随 $H$ 非增，由分子凹且在零点为零即知。取 $a\ge0.926$ 或 $a\ge0.9974$，第一行取 $H\le128/55$，其余行用 5 即可。若 $H>5$，改用 $q\ge(2r-5)/n$。由 $n\ge2r+1$ 和 $n(1-X)\le(2+0.000014X)r$ 得 $1/n\le1.000007 X$，从而 $1-q\le6.1X$。此时仅需后两种较弱的指数 $0.46,0.60$。由于 (2) 的右侧随 $q$ 递减，代入 $(2r-5)/n$ 时前因子仍可按 $p^2q^2\le t^2$ 计算，若该代入值超过 $H$，改在 $H$ 处取界或直接用 $H>5$。

四行分别在 $t=64,128,128,180$ 处检查 $110r^4t^2\exp(-\gamma t)<0.002$，前两行用 $r\le1000$，后两行用 $r\le R(t)$。各式随 $t$ 递减。于是每个 $Z_d\le\exp(0.002/r)<1+0.003/r$，实际中心至少 $1-0.001/r$，仅用 $l=0$ 的项已足够。

**余下的 $1000\le r\le R(t),\ 64\le t\le128$。** 为保留 $p$ 较小时的指数，在 (2) 中用
$$
 (1-a+aX)^{p-2}\le X^{p-2}\exp\big((1-a)p(\exp H-1)\big).
$$
$\left(\exp H-1\right)/H<4$。当 $r\ge10^5$ 时 $1-a<0.000036$，其余时 $1-a<0.0026$。所以 (2) 的上界可取
$$
 A=(r/R(t))^2 A_*(t),\qquad
 A_*(t)=115 R(t)^3 t^2\left(\frac{\exp(t/55)-1}{t/55}\right)^2\exp(-t)<0.086 .
$$
事实上指数修正与 110 的积在两种情形分别小于 115、500，第二种再用 $500r<115R(t)$。因此逐行有 $a_l(d)\le A^l/l!$。首边对中心的损失至多 $1.08 A\exp A/r<0.103/r$，超长单格损失小于 $0.0001/r$，后者使用上表第一行的指数。故实际中心至少 $Z_0-0.104/r$。

用[相邻行的对数凹差](08-short.md)控制两邻和。在所有因子正的区间，$a_l(d)$ 的对数凹且在 $l>0$ 时递减。确实两个正导数的和仍至多 $4l/r$，负贡献的模至少 $2(p-2)l/n$。对 $l\le\rho X/6$，有 $D_d/n\le1-0.97X$，因为 $n\ge(2-\alpha)r/(1-X)-1$、$D_d\le2r+3$、$r\ge1000$ 且 $X>0.097$。故 $n-D_d-(p-2)l>0.8nX$，全区间 $-1\le d\le1$ 均在支撑内，中心对数导数 $L_l$ 满足 $|L_l|<3l/(\rho X)\le1/2$。于是由 $2(\cosh L_l-1)\le L_l^2\exp(|L_l|)$，
$$
 a_l(1)+a_l(-1)-2a_l(0)\le
   36(l/(\rho X))^2 A^l/l! .
$$
对更大的 $l$，保持 $a_l(1)\le a_l(0)$，在右边支撑终止时仍成立，故同一上界也由 $a_l(-1)$ 直接给出。于是
$$
 \frac{Z_-+Z_+}2-Z_0\le
       40\exp(2H)\frac{(A+A^2)\exp A}{\rho^2}<0.01/r .
$$
末式先用 $\rho\ge1.99r/t,\ A/r\le A_*(t)/R(t)$，再代 $t=64$。相应上界递减，由 $(\log((\exp H-1)/H))'\le1$ 及 $3/20+4/64+4/55<1$ 即可核对。

合并全部情形，利用 $Z_0\ge1$，邻行几何均值不超过算术均值，得到实际相邻比
$$
 R_{\rm row}\le \frac{D(D-1)}{(D+1)(D+2)}
       \left(\frac{1+0.01/r}{1-0.104/r}\right)^2
       <(1-1.8/r)(1+0.25/r).
$$
所以 $G>1$，低于分界的各行均已排除。

## 3　同一个反演界处理 $r>R(t)$

用[原无界段](08-integral-tail.md)第 3 节的 $x,\theta=x/t,\ w=\mathrm i\theta,\ \sigma=1/\sqrt{rV},\ h=t\sigma,\ y=x/h,\ c=M\sigma$。特别有
$$
 L_*=\frac{r\omega}{t^2}>1487,\quad h<0.026,\quad c<0.53h,\quad
 r>t^3,\quad 0<H\sigma=h/p<0.00048 .                              \tag{3}
$$
对固定 $t$，$\omega$ 在 $p=55$ 时最小。在 $r=R(t)$ 上，$L_*$ 的对数导数至少 $0.01$。事实上
$-\partial_t\log\omega=(\coth(H/2)-2/H)/p\le\min(1/p,t/(6p^2))$。在 $[64,100]$ 用第二界，其后用第一界。故只须代入 $t=64$。

采用[原有限段](08-short.md)第 3 节的 $T,Q,D,S_\pm,\delta,E,F,\Psi,A,U$ 等符号，点号固定 $x,p,e$，冻结 $c,h$。以下只列出需要重新控制的常数。在 $|x|\le1/2$ 上，$Q$ 仍为单格特征函数，$|Q|\ge|T|\ge(1+\theta^2)^{-1/2}$。和[连续主根](07-short.md)第 4 节相同，
$$
 |D|>0.968,\quad |E|\le1.02e,\quad |F|\le1.055 f,\quad
 |1-3E^2|\le2.1,\quad |b_w|\le1.001b .
$$
最后一个不等式用 $|R_w-G_0|\le\omega|w|$ 及 $|\alpha_w-\alpha|\le\eta|w|$，其中 $R_w=H/(1-X\exp(Hw))$。仍有 $|R_w|\le G_0,\ |\omega'_w|\le2G_0\omega$。代入该有限段的三个导数恒等式，
$$
       |\Psi''|\le1.11 V,\quad |\Psi'''|\le1.4t V,\quad
       |E-e|\le0.53|x| f .
$$
三阶项中无 $F$ 的部分至多 $(2\cdot0.027\cdot2.02+10^{-17})t\omega$，含 $F$ 的部分除以 $tb^2 f$ 后至多
$3\cdot1.001^2\cdot1.055/(bt)+1.001^3\cdot1.055\cdot2.1/2$。同样
$$
 |\dot\Psi|\le1.02M|w|,\qquad
 |\dot\Psi+(\omega+eW)w|\le1.11G_0 V|w|^2 .
$$
确实 $|R_w-G_0-\omega w|\le G_0\omega|w|^2$，单格截断额外代价至多 $10^{-18}\omega|w|^2$，而 $0.53tf\le1.11 b^2 f$。

**前缀与主根误差。** 在 $A=T^{s+1-r}((1-\delta)(1+E)/(1+e)+\delta/\sqrt D)$ 中只用 $0\le\delta\le1$。因为 $|\partial_x D|\le1$，$|D^{-1/2}-1|\le0.53|x|$。又 $|T-1|\le G_0 |w|$，所以 $|A-1|\le0.60|x|$。点微分满足
$$
 |\dot\delta|\le G_0/4,\qquad |\dot A|\le0.4G_0 |x| .
$$
这里 $\dot T/T,\dot Q/Q$ 的模至多 $1.001\omega |w|$，$\dot E=F\dot Q/Q$，$\dot D=2e^2Q^2\dot Q/Q$。除 $\dot\delta$ 外各项共至多 $4|w|$，而 $\dot\delta$ 所乘的差至多 $0.53(1+0.385)|x|$，用 $f\le0.385$。

令 $\phi(y)=\exp(-y^2/2),\ \psi(y)=\exp(-0.38y^2)$。沿用[连续主根的指数线段积分](07-short.md)，
$$
 |U-\phi|\le h(0.60|y|+0.25|y|^3)\psi,\qquad
 |\dot U|\le G_0(1.11y^2|U|+0.4h|y|\psi).                        \tag{4}
$$
这是因为 $|r(\Psi-Mw)+y^2/2|\le1.4h|y|^3/6$，$h|y|\le1/2$。中央差和一阶差乘子维持[连续证明式 (6)](07-short.md)的四个界。具体地 $|\Psi-\mathrm i c y|\le0.56c h y^2$，$|\Psi|\le1.28c|y|\le0.68|x|\le0.34$，双曲函数级数余项的常数 $0.085,0.17$ 不变。

**外弧和次根。** 对 $|\theta|\ge1/(2t)$ 且 $|H\theta|\le\pi$，
$$
 |T|^{-2}=1+4\omega\,\frac{\sin^2(H\theta/2)}{H^2}
  \ \ge\ 1+0.4\omega\theta^2,\qquad
 |T|^{-2}\ge1+0.999\omega/(4t^2).
$$
后一式先取最小角度，再用 $\sin y\ge y-y^3/6$。因此 $|T|^{r-7}\le\exp(-0.121 L_*)$。按[整行积分的外弧界](08-integral-tail.md)第 5 节，有 $|F_d|+|\dot F_d|\le50r(G_0+|\theta|)|T|^{r-1}$，因为 $|T|,|Q|\le1$、两者的对数点导数分别至多 $2G_0,3G_0$。计入 $1+y^2\le1+rt^2\theta^2,\ c^{-2}\le rt^2,\ \sqrt{rV}\le\sqrt r\,t$ 与三行系数后，各个外弧积分至多
$$
 r^8\exp(-0.121L_*)\int_{1/(2t)}^\infty
        (1+\theta)^3(1+0.4\omega\theta^2)^{-3}\,d\theta
          < r^9\exp(-0.121L_*)<10^{-10}.
$$
前因子可用 $1600r^{7/2}t^6<r^8$。积分用 $d_1=0.4\omega$，以 $4(2t+1/d_1)\theta(1+d_1\theta^2)$ 放大分子，得到 $2(2t+1/d_1)/d_1<r$，用 $\omega\ge\exp(-t/55)$ 即可。末步固定 $t$ 先取 $r=R(t)$，再用 (3) 后的增长率及 $\log R(64)<16$。

在主弧次根比平方至多 $1-2e/3$，见[连续两根界](07-short.md)。由 $e\ge2/t$，振幅模至多 3、点导数模至多 $10G_0$，与[原无界段第 5 节](08-integral-tail.md)相同。故次根误差小于 $r^{10}\exp(-r/(2t))<10^{-10}$。高斯项在 $|y|>1/(2h)$ 的零至二阶尾矩也小于 $10^{-10}$，先提出 $\exp(-1/(16h^2))$ 即可。

## 4　传回相邻的整数长度

用[原有限段第 4 节](08-short.md)的平移积分 $J,B,L$，由 (4) 及上述误差有
$$
\begin{array}{c|ccc}
 &J&B&L\\ \hline
 a=0\text{ 时距 }(1,1,0)\text{ 的误差}&0.035&0.211&0.082\\
 a=0\text{ 时点导数的模除以 }G_0&1.28&7.23&3.21\\
 \text{一阶平移导数的模}&0.87&2.10&1.18\\
 \text{二阶平移导数的模}&1.14&4.33&2.02
\end{array}
$$
为便于独立核对，取[原高斯矩](07-short.md) $\mu_i,\nu_i$，令
$$
 X_i=\mu_i+0.026(0.60\nu_{i+1}+0.25\nu_{i+3}),\qquad
 Y_i=1.11X_{i+2}+0.4\cdot0.026\nu_{i+1}.
$$
令 $T_i(X)=(X_i,X_{i+2}+1.4\cdot0.026X_{i+3},X_{i+1}+0.65\cdot0.026X_{i+2})$。四行的界依次用 $T_0(X)-(1,1,\mu_1)$，$T_0(Y)+(0,2.04(X_2+0.65\cdot0.026 X_3),1.1 X_1)$，$T_1(X),T_2(X)$，每项另外加 $0.0001$。

在 $0\le a\le H\sigma$，有 $J>0.962,\ |B|<1.214,\ |L|<0.085$。按商的微分公式，记
$$
 Z_0=B/J-(c B/J)^2/4+(L/J)^2.
$$
则 $Z_0(0)>0.75,\ |\dot Z_0(0)|<10G_0,\ |Z_0''(a)|<17$，撇号为平移导数。全部端点比较见[有理脚本](short_scale.py)。由 $G(n)=(k+1)c^2Z_0(0)$ 已有严格正性。若右邻长度不低于该点，[单侧整数比较](08-short.md)给
$$
      \lambda G_\lambda(n)\ge
       -\frac{G(n)}{2b}\frac{10G_0+17H/2}{0.75}>-0.62G(n).
$$

**小实际权重排除。** 若 $\lambda\le10^{14}$，则 $b^2 f\le4\cdot10^{14}t^4\exp(-t+2H)<0.001$，故 $V<2.001$，而 $M\ge1.99$。于是
$G(n)\ge(M^2/V)Z_0(0)>1$，矛盾。

**更大权重的密度见证。** 若 $\lambda>10^{14}$，取 $p'=\lceil\sqrt{z/10^{10}}\rceil\ge100p\ge5500$。有 $0.9996\cdot10^{10}<z/(p')^2\le10^{10}$。在 $p'$ 上取 $t=33.09$，由[密度公式](03-density.md)可用高列极限逼近本页定义的 $M^2/V$（半径 $\exp(-t/p')$）。直接代入有
$$
 G_0<1.0031,\quad 0.9175<e<0.9181,\quad 15.54<b<15.55,\quad
 M^2/V<0.30 .
$$
因最短模式约束允许 $p'$，故在全局安全点取等的有限中心有 $G(n)<0.30$。此时右邻长度也合法且不低于该点，代入 (1) 即证。

~~~sh
python -B -E -S -X utf8 short_scale.py
~~~
