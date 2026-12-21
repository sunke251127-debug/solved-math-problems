# 连续模型的后段长度无需驻点检验

2026-12-21 · [连续行与左端必要条件](07-structure.md) · [既有长串比较](03-grid.md) · [有理常数](two_derivative.py) · [核验记录](verification/two_derivative.txt)

**定理。** 在 [四个方向](03-window-full.md) 的连续极限 $v=1/p=0$，取 $k\ge124$，$\lambda\ge200$。若 $u\ge3r/4$，则
$$
                 G^0_{k}(u,\lambda)>D_k(\lambda).                \tag{1}
$$
其中 $r=k+1$（方向 I）或 $k$（其余），$s=k+1$（方向 IV）或 $k$（其余）。故任取 $124\le K\le k$，在 $p=P$ 的归一化权重 $\lambda=\Lambda$ 上，$G^0=O_j(\Lambda)=D_K(\Lambda)$ 的必要条件已在此段被排除。若 $0<\lambda\le\Lambda$ 且 $\lambda\ge200$，同理由 $D_k(\lambda)\ge D_K(\Lambda)$ 得到严格比较。

本页按 $G^0$ 与实际参考的大小排除，不主张仅靠 $G^0-\lambda G^0_\lambda>1.30$ 和 $G^0\le0.895$ 可以排除。没有把 $v=0$ 的估计直接用于有限 $p$ 的格点。

## 1　同一个倾斜下的三个核

连续行见[公式 (3)](03-leading.md)。以 $H_i$ 记 $i$ 格的铺砖测度。单格长度为 $[0,1]$ 上的均匀数，双格长度为 1、质量为 $\lambda$。不同砖的长度相互独立，所有铺法求和。若总代价记作 $X_i$，则
$$
 F_{i,l}(u)=\int (u-X_i)_+^l/l!\ dH_i,\qquad
 G^0=(k+1)(1-R),\qquad R=\frac{F_{r-1,s-1}F_{r+1,s+1}}{F_{r,s}^2}.
$$
取 $t>0$，给铺砖测度乘 $\exp(-t(X_i-i/2))$ 后归一。记
$$
 \phi=\frac{\sinh(t/2)}{t/2},\quad b=\frac t2\coth(t/2)-1,\quad
 c=1-\phi^{-2},\quad
 \sigma=\operatorname{arsinh}\frac{\phi}{2\sqrt\lambda},\quad e=\tanh\sigma .
$$
单格贡献 $V=t(U-1/2)$，其中 $U$ 的新密度正比于 $\exp(-tU)$，$0\le U\le1$。对 $\phi$ 的对数微分给出 $\mathbb EV=-b,\ \operatorname{Var} V=c$。写
$$
 C_i=\sum_{g\le i/2}\binom{i-g}g\lambda^g\phi^{i-2g},
 \quad \mu_i=\partial_{\log\phi}\log C_i,
 \quad Z_i=\sum_{\nu=1}^{q_i}V_\nu+b\mu_i .
$$
求和从 $g=0$ 起。$C_i$ 是倾斜质量，$q_i$ 是单格数，均值 $\mu_i$，给定 $q_i$ 后各 $V_\nu$ 独立同分布。$Z_i$ 已中心化。

取 $t$ 使
$$
                     t(u-r/2)+b\mu_r=s.                         \tag{2}
$$
左侧从 0 严格递增，且在 $t=s/(u-r/2)$ 处至少为 $s$。这里 $b$ 递增，$\phi$ 递增，$\mu_r$ 的对数参数导数是方差。特别地 $0<t\le4s/r<4.04$。下文的核比较只用 $t\le4.04$。

令 $d=-1,0,1$，
$$
 \delta_d=dt/2-b(\mu_{r+d}-\mu_r),\qquad
 K_d(x)=\exp(x)(1-x/s)_+^{s+d},\qquad K=K_0,
 \quad J_d=\mathbb E K_d(Z_{r+d}+\delta_d).
$$
由 (2) 有 $s-t(u-X_{r+d})=Z_{r+d}+\delta_d$。还原倾斜给出
$$
 F_{r+d,s+d}=
 C_{r+d}\exp(t(u-(r+d)/2)-s)\frac{(s/t)^{s+d}}{(s+d)!}\,J_d,\qquad
 R=\frac{s}{s+1}\frac{C_{r-1}C_{r+1}}{C_r^2}\frac{J_-J_+}{J_0^2}. \tag{3}
$$
目标是 $J_-+J_+<2J_0$。以下直接估计两邻行相对中心行的变化量，以保留 $1/s$ 尺度上的严格余量。

## 2　相邻行的单格数交错

写 $m=r+1,\ y=m\sigma,\ \mu=\mu_r$。由 $C_{i+1}=\phi C_i+\lambda C_{i-1}$ 或[铺砖矩公式](03-recovery-kernel.md)，
$$
 \mu_i=(i+1)e
 \begin{cases}
  \tanh((i+1)\sigma),&i\text{ 偶},\\
  \coth((i+1)\sigma),&i\text{ 奇}
 \end{cases}
 -e^2 .
$$
把 $C_i$ 视作 $\phi$ 的多项式，将共轭纯虚根配对，单格数的分布即
$$
 q_i\ \stackrel{\rm law}=\ (i\bmod 2)+2\sum_{a=1}^{\lfloor i/2\rfloor}
 {\rm Bernoulli}(p_{i,a}),\qquad
 p_{i,a}=\frac{\phi^2}{\phi^2+4\lambda\cos^2(a\pi/(i+1))},
$$
各 Bernoulli 变量独立。由 $\operatorname{Var} q_i\le2\mu_i$，
$$
 \mathcal V=\operatorname{Var} Z_r\le X\mu,\qquad X=c+2b^2.       \tag{4}
$$

**从任一奇行改到相邻偶行**，去掉一个必选单格后，其余 Bernoulli 参数可全向上改。奇行为 $i$，到 $i-1$ 用 $p_{i-1,a}\ge p_{i,a}$，到 $i+1$ 用 $p_{i+1,a+1}\ge p_{i,a}$，后者另将 0 提高到 $p_{i+1,1}$。这是因为余弦在有关区间递减。每对相邻行的参数改变量之和是 $(1+\mu_{\rm even}-\mu_{\rm odd})/2$。

置 $T=|\mu_{r-1}+\mu_{r+1}-2\mu_r|/2$。由 $C_r^2-C_{r-1}C_{r+1}=(-\lambda)^r$ 取对数导数（对相邻比取导数），可得
$$
 \frac{\mu_{r-1}+\mu_{r+1}-2\mu_r}2=(-1)^r T,\qquad
 T=\begin{cases}
 \mu/(1+(1-e^2)\sinh^2 y),&r\text{ 奇},\\
 \mu/((1-e^2)\cosh^2 y-1),&r\text{ 偶}.
 \end{cases}                                                    \tag{5}
$$
故不论中心行奇偶，两对相邻行所需的参数改变量总和恰为 $1-T$。于是 $0\le T\le1$，且每对改变量都在 $[0,1]$，给出 $|\mu_{r\pm1}-\mu_r|\le1$。

另有 $0\le\mu_{r+1}-\mu_{r-1}\le2.4e$。事实上 $a\coth a$ 的导数在 $(0,1)$，可用 $\sinh(2a)>2a$ 和 $1-\exp(-2a)<2a$ 验证。$a\tanh a$ 的导数在 $a\tanh a=1$ 处取最大值 $a<1.2$，用 $\exp(2.4)>11$ 即得。故
$$
 \delta_-<0<\delta_+,\quad \delta_+-\delta_-\in[t-2.4be,t],
 \quad |\delta_++\delta_-|=2bT,\quad |\delta_\pm|\le t/2+bT .    \tag{6}
$$

## 3　用中心化控制换行的代价

若 $f$ 有三阶有界连续导数，增删独立的中心化单格 $V+b$ 使 $\mathbb E f$ 的变化绝对值至多 $c\|f''\|_\infty/2$。对一个中心化的双单格块
$$
 Y_p={\rm Bernoulli}(p)(V_1+V_2)+2bp
$$
还有
$$
 \left|\partial_p\mathbb E f(x+Y_p)\right|
 \le X\|f''\|_\infty+2bc\|f'''\|_\infty .                       \tag{7}
$$
证明时写 $w=x+2bp,\ \xi=V_1+V_2+2b$，$\mathbb E\xi=0,\ \mathbb E\xi^2=2c$。期望分成
$$
 (1-p)f(w)+p f(w-2b)+p\,L(w-2b),\qquad
 L(a)=\mathbb E[f(a+\xi)-f(a)].
$$
前两项的导数等于 $2b$ 乘两端导数的加权平均与区间平均之差，绝对值至多 $2b^2\|f''\|_\infty$。其余用 $\|L\|_\infty\le c\|f''\|_\infty$ 及 $\|L'\|_\infty\le c\|f'''\|_\infty$。这证明 (7)。固定其余独立块再积分即可逐块使用。变动是双向绝对值界。

本页需要的核导数上界如下，均乘了对应的 $s^{a/2}$。
$$
 \begin{array}{c|ccc}
 s^{a/2}\|\cdot^{(a)}\|_\infty&a=2&a=3&a=4\\\hline
 K&1.03&1.82&3.20\\
 K_\pm&1.04&1.86&-
 \end{array}
$$
为核对这些常数，令 $L_n(x)=\exp(x)(1-x/n)_+^n$，$n\ge123$。由 Gamma 积分，傅里叶变换模为 $A_n(1+w^2)^{-(n+1)/2}$，$A_n=\exp(n)n!/n^n$。令 $I_a$ 为此模乘 $|w|^a$ 后在实线的积分除以 $2\pi$，反演给 $\|L_n^{(a)}\|_\infty\le I_a$。由 Beta 积分、Gamma 对数凸性和 Stirling 上界，
$$
 I_0=\frac{A_n}{2\sqrt\pi}\frac{\Gamma(n/2)}{\Gamma((n+1)/2)}
 \le\sqrt{\frac n{n-1}}\exp(1/(12n))<1.005 .
$$
用 $I_2=I_0/(n-2),\ I_4=3I_2/(n-4),\ I_3^2\le I_2I_4$ 即可。对两邻取 $n=s+d$，$K_d(x)=\exp(-d)(1+d/s)^{s+d}L_n(x+d)$。外因子的对数至多 $1/(2(s-1))$，由二阶 Taylor 界得。再用 $s/n\le124/123$。

在 $J_\pm$ 中仅将中心化变量 $Z_{r\pm1}$ 换成 $Z=Z_r$，仍保留原来的 $\delta_\pm$。用 (7)、两份单格及参数改变量总和 $1-T\le1$，两项相加的误差乘 $s$ 后至多
$$
               E_0=1.04(c+X)+2bc\cdot1.86/\sqrt s .             \tag{8}
$$

## 4　中心行的平移比较

有 $K_-=K-K',\ K_+=K+(1-x/s)K'$。置 $h_* = t/2+bT$，$\Delta=\delta_+-\delta_->0$。令 $M=\Delta+(\delta_-^2+\delta_+^2)/2\ge\Delta+\Delta^2/4$。由 $K'(0)=0,\ K''(0)=-1/s,\ K'''(0)=-2/s^2$ 和第 3 节的导数界，
$$
 \begin{aligned}
 s|\mathbb E K'(Z)|&\le 1.82\,\mathcal V/(2\sqrt s),\\
 s\mathbb E K''(Z+w)&\le-1-2w/s+1.60(\mathcal V+w^2)/s,\\
 -xK'(x)&\le1.03x^2/s .
 \end{aligned}
$$
将两个 $K(Z+\delta_\pm)$ 在 $Z$ 处展开到一次，余项分别用 $\int_0^{\delta_\pm}(\delta_\pm-w)K''(Z+w)\,dw$。再对 $K'(Z+\delta_+)-K'(Z+\delta_-)$ 从 $\delta_-$ 到 $\delta_+$ 积分，余下的一项是 $-(Z+\delta_+)K'(Z+\delta_+)/s$。用 (6)、(8) 即得
$$
 \begin{aligned}
 s(J_-+J_+-2J_0)
 \le {}&-M(1-1.60\mathcal V/s)+E_0
 +1.82 b T\mathcal V/\sqrt{s}+1.03(\mathcal V+h_*^2)/s\\
 &+(2h_*^3/3+2h_*^2)/s
 +1.60(h_*^4/6+2h_*^3/3)/s .
 \end{aligned}                                                  \tag{9}
$$
这里 $-2w/s$ 按绝对值积分，对负向平移的 Taylor 余项同时反转积分方向和权重符号。

## 5　常数与结论

在 $0<t\le4.04$ 有 $e<0.065,\ b/t<0.272,\ c/t<0.18$。前两项只要在 $t=4.04,\lambda=200$ 估计，$\phi$ 递增且 $(b/t)'=c/t^2$。对 $t\le2$，$\phi^2=2(\cosh t-1)/t^2\le1/(1-t^2/12)$ 由相邻项比得到。其余用 $1/50$ 步长和 $c$ 的单调性。[有理数程序](two_derivative.py)给指数取 32 阶、$\phi^2$ 取至第 18 个非常数项，尾部用首个比值的等比级数上界。

下面四列常数依次是 $\mu/s,\ T,\ T\mu$ 的上界和 $\Delta/t$ 的下界。
$$
 \begin{array}{c|rrrr}
 &L&T_0&U_0&d_0\\\hline
 e\le0.024&0.033&1&1.001&0.984\\
 e>0.024&0.0666&0.032&0.093&0.957
 \end{array}
$$
小 $e$ 用 $\mu\le me+1$，来自 $\coth y-1\le1/y$。由 (5)，奇行
$$
 T\mu\le (m\sinh\sigma/\sinh y)^2\le1,
$$
偶行 $T\mu\le (m\sinh\sigma)^2/(\sinh^2 y-\sinh^2\sigma)\le m^2/(m^2-1)<1.001$。大 $e$ 时 $y\ge me>3$，$\coth y<1.005$，$\mu\le1.005me$。两种分母均大于 $(1-e^2)\sinh^2y-1\ge98(y/3)^2$，因为 $\sinh3>10$。由此及 $\mu\le1.005y$ 得表中两项。其余用 $m\le s+2,\ s\ge124$ 及 (6)。

写 $B=0.272,\ C=0.18,\ x=C+2B^2t,\ h=1/2+BT_0$。由 (4) 有 $\mathcal V/s\le xtL$，$1-1.60xtL>0$，$h_*\le ht$。因此 (9) 右侧除以 $-t$ 后至少为
$$
 \begin{aligned}
 &(d_0+d_0^2t/4)(1-1.60xtL)
 -1.04(C+x)-2BCt\cdot1.86/11.1\\
 &\qquad-1.82BxtU_0/11.1-1.03(xL+h^2t/124)\\
 &\qquad-(2h^3t^2/3+2h^2t)/124
 -1.60(h^4t^3/6+2h^3t^2/3)/124 .
 \end{aligned}
$$
这是关于 $t$ 的凹多项式，二、三次系数均负。两组的两个端点代入均大于 $0.05$，见[整数及有理检查](verification/two_derivative.txt)。故 $J_-+J_+<2J_0$，从而 $J_-J_+<J_0^2$。

最后用 (3)。偶行有 $C_{r-1}C_{r+1}/C_r^2\le1$，给 $G^0>Q_k$。奇行有
$$
 C_{r-1}C_{r+1}/C_r^2=1+\lambda^r/C_r^2
 \le 1+E,\qquad E=\frac{\lambda^r}{(\sum_g\binom{r-g}g\lambda^g)^2},
$$
由 $\phi\ge1$ 即得。于是 $G^0>(k+1)(1-sE)/(s+1)\ge O_r(\lambda)$，后一步代入三组 $(r,s)$ 即见。奇行的 $r$ 正是从 $k$ 起的首个奇数。由 $D_k=\min(Q_k,O_r)$（奇行）及 $D_k\le Q_k$（偶行），得到 (1)。

~~~sh
python -B -E -S -X utf8 two_derivative.py
~~~
