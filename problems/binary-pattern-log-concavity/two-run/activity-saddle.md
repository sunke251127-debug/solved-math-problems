# 增长权重下，两个特征根怎样决定第一处失效

本页证明[定量权重定理](activity.md)的第二和第三行。固定 $p\ge2,\ 0\le\eta<1,\ \eta\le h_p$。常数允许依赖 $p,\eta$。写
$$
 \tau=k/\sqrt z,\quad A(x)=A_p(x),\quad
 L(k,x,\tau)=\log\frac{4k}{H_0(x)-\eta}-\tau A(x),\qquad
 t_0(k)=\max_{0<x\le1}\frac{\log(4k/(H_0(x)-\eta))}{A(x)} .
$$
这里 $A_2(x)=1+x$。在一行的三个位置使用同一个权重 $z$，所有带 $\tau$ 的量均按中心列 $k$ 定义。记
$$
 R_{n,k}=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2},\qquad
 \Delta_k=\log(1-\eta/(k+1)).
$$
在支撑内部，失效的充要条件是 $\log R_{n,k}\ge\Delta_k$。最右列直接满足严格界。

## 1. 连续近似和可能失效的位置

当 $p\ge3$，$A$ 的最小点 $x_p$ 唯一且 $A''(x_p)>0$。对于 $\tau\sim(\log k)/a_p$，$L$ 的最大点只能在 $x_p$ 附近。事实上 $\log(4/(H_0-\eta))$ 有上界，而 $A$ 在该邻域外有固定的正间隔。在邻域内 $L_{xx}<0$，最大点距 $x_p$ 为 $O(1/\log k)$。因此
$$
 t_0(k)=\frac{\log k+\log(4/(H_0(x_p)-\eta))}{a_p}+O(1/\log k).
$$
若 $p=2$，$H_0=4/x-4+x$。此时
$$
 L=\log k-\tau-\log\tau+\log(\tau x)-\tau x+O(x),
$$
其中最后一项在 $[0,1]$ 有界，在零点解析。取 $\tau=\log k-\log\log k+O(1)$，用 $\log s-s$ 的唯一最大点 1，可得
$t_0+\log t_0=\log k-1+o(1)$。这里先在 $\tau=\log k-\log\log k\pm 3$ 处比较最大值符号，继而在两者之间令最大值为零。在临界位置 $x\log k\to1$。

下面证明一个定位结论。若 $k\to\infty$ 时有失效且 $\tau\ge t_0(k)-o(1)$，则一定有
$$
 k+\rho\ \text{为奇数},\quad
 \tau=t_0(k)+o(1),\quad
 \begin{cases}x\to x_p,&p\ge3,\\x\log k\to1,&p=2,\end{cases} \tag{1}
$$
此处 $x$ 由 $n/k=\mu_0(x)$ 决定，失效时这个方程一定可解。先给出粗定位，第 2 节再证明精确的 (1)。

**有界权重。** 不可能有这样的反例序列。$z\le1$ 时用[全长下界](uniform.md)，固定列极限一致趋于 1。对其余有界权重取收敛子列，用[两端估计](density-onset.md)。内部 $H$ 严格大于 $\eta$，包括 $\eta=h_p<1$ 时，因为[固定参数的函数](density-shape.md)对 $t>0$ 满足严格的 $F(t,e)>F(0,e)$。当目标为零时，内部严格性直接来自 $\mu,V>0$。

**无界权重。** 取子列使 $z\to\infty$。暂用完整的鞍点 $\tilde x$，即 $\mu(\tilde x,z)=n/k$。若 $\tilde x\to0$ 或等于支撑边界，见[高分端证明](activity-edge.md)。该页排除了 $p\ge3$，对 $p=2$ 只留下 $\tau=O(\log k),\ \tilde x\log k$ 在正紧区间内。此时 $\mu-\mu_0=O(\tilde x/\sqrt z)$，故 $x$ 存在且 $x/\tilde x\to1$。

若 $\tilde x$ 与 0 隔开，主根单独给出
$$
 \log R_+=-\frac{\mu^2}{kV}+O(k^{-2}),\qquad
 \mu^2/V=H_0(\tilde x)+o(1)\ge1+o(1). \tag{2}
$$
这里的 $R_+$ 取自三个系数积分的主根小弧部分。如[长度展开](length-saddle.md)第 2、3 节，令 $y=1-\tilde x$，把角度缩放为 $y/\sqrt k$。由于
$$
 \lambda=\sqrt z\, x^{p/2}\exp\!\left(\operatorname{arsinh}\frac{A(x)}{2\sqrt z}\right),
$$
局部高阶对数导数按 $y$ 的对应幂缩放后一致有界，$y^2 V\asymp1$。几何因子使固定倍数 $y$ 以外的非负系数积分指数小，积分的宽度因子为 $O(y)$。三列用中心列同一条圆，二次差分中的首项是 $-\mu^2/(kV)$。

第二根与主根的模比在正实点贡献
$\exp(-2k\operatorname{arsinh}(A/(2\sqrt z)))$。在小弧内，若 $\tau/\log k\to\infty$，缩小固定弧宽后相对贡献为 $O(\exp(-c\tau))$。若 $\tau=O(\log k)$，在高斯变量模不超过 $k^{1/12}$ 的弧上该指数为 $-\tau A(\tilde x)+o(1)$，振幅比有界，弧外高斯尾仍小于任意负幂。这些估计在 $\tilde x\uparrow1$ 时仍成立。因此要抵消 (2) 与 $\Delta_k$ 的差，必须有 $\tau=O(\log k)$ 且 $\tau A(\tilde x)\le\log k+O(1)$。这排除 $p=2$ 的整段，也排除 $p\ge3$ 时 $x_p$ 的任意固定邻域之外。剩余情形 $x$ 存在且与 $\tilde x$ 相差 $O(1/\sqrt z)$。

## 2. 临界区内的精确插值

现在令 $x$ 由 $n=k\mu_0(x)$ 确定。写 $\xi=x$（$p\ge3$）或 $\xi=x\log k$（$p=2$）。只需考察 $\xi$ 在正紧区间、$x$ 与 1 隔开、$\tau\asymp\log k$ 的情形。令 $w=xe^{i\phi}$，$-\pi\le\phi\le\pi$。沿参数区间取 $\log w=\log x+i\phi$。定义
$$
 P_0(w)=\frac{w^{1+p/2}}{1-w},\quad
 N(w)=\frac{w^{\epsilon+d+\rho p/2}}{(1-w)^{d+1}},\quad
 B(w)=\sqrt z\,w^{p/2},\qquad
 H_1(w)=\operatorname{arsinh}\!\left(\frac{A(w)}{2\sqrt z}\right).
$$
反双曲正弦取零点处的解析支，因其自变量沿整圆为 $O((\log k)^{C}/k)$。对 $\sigma=\pm1$，两根为 $\sigma B(w)\exp(\sigma H_1(w))$。振幅和中心相位为
$$
 D_\sigma(w)=\frac{\exp(\sigma H_1(w))+\sigma\epsilon/B(w)}{\cosh H_1(w)},
 \quad
 \Psi=\log(P_0(w)/P_0(x))-i\mu_0(x)\phi.
$$
对 $j=0,\pm1,\ r=k+\rho$ 令
$$
\begin{aligned}
 I_{j,\sigma}&=\sqrt{\frac{kV_0(x)}{2\pi}}\int_{-\pi}^{\pi}
 \exp(k\Psi)
 \left(\frac{P_0(w)}{P_0(x)}\right)^j \frac{N(w)}{N(x)}D_\sigma(w)\\
 &\hspace{28mm}\cdot
 \exp\big(\sigma(r+j)(H_1(w)-H_1(x))\big)\,d\phi .
\end{aligned} \tag{3}
$$
让 $\delta=(-1)^r$ 作为独立的符号参数，定义
$$
 J_j= I_{j,+}+\delta(-1)^j e^{-2(r+j)H_1(x)} I_{j,-}.
$$
由[精确两根公式](density-shape.md)及系数积分，约去在相邻乘积中相消的因子，整数 $n,k$ 时有
$$
 R_{n,k}=J_{-1}J_1/J_0^2 .
$$
奇数 $p$ 时各根可能在圆周两端交换标号，总和仍是原生成函数。此后 (3) 直接用于实数 $k,\xi,\tau$，固定符号参数。积分由共轭对称性为实数，下述展开保证各 $I,J$ 为正。

记 $\nabla^2\log M=\log M_{-1}+\log M_1-2\log M_0$。令
$$
 M=\nabla^2\log I_{\cdot,+},\qquad S=\nabla^2\log J-M.
$$
对某个固定 $C$，有
$$
\begin{aligned}
 \Delta_k-M&=\frac{H_0(x)-\eta}{k}\left(1+O((\log k)^C/k)\right),\\
 S&=-4\delta \exp(-\tau A(x))\left(1+O((\log k)^C/k)\right)
 \qquad(\tau\ge t_0(k)-O(1)).
\end{aligned} \tag{4}
$$
两个相对误差对 $\partial_\xi,\partial_\tau,k\partial_k$ 作至多两次微分仍有同类界，允许增大 $C$。对 $S$ 若只要求 $\tau\asymp\log k$，可把误差写成 $O((\log k)^C/k+\exp(-\tau A))$，不需要导数。

**展开细节。** 对 $|\phi|\le\pi$，
$$
 \Re\Psi=-\tfrac12\log(1+4V_0\sin^2(\phi/2))\le-c V_0\phi^2.
$$
这里 $V_0$ 有上界且 $1/V_0=O(\log k)$，其余振幅至多为 $k^C$，因为沿圆 $A(w)$ 有界。固定次数的参数导数至多另带 $k$ 的固定次幂。取 $v=\sqrt{kV_0}\phi$，$|v|>k^{1/12}$ 可忽略。内弧上 $\Psi$ 从 $-V_0\phi^2/2$ 开始，三阶以上的角导数为 $O_i(V_0)$。$k(H_1(w)-H_1(x))$ 的每个固定阶角导数为 $O_i(\log k)$，$D_\sigma=1+O((\log k)^C/k)$。这些界在参数归一化微分后仍成立，因 $k/\sqrt z=\tau$，而 $\xi$ 远离 0。对 $k\partial_k$ 固定 $\xi,\tau$，在缩放后固定 $v$，移动截点的边界项指数小。这样参数导数不会在主相位中引入未消去的线性项。

具体地，局部幂级数在统一小角内绝对收敛。去掉 $e^{-v^2/2}$ 后，按 $k^{-1/2}$ 展开至三次，四次以后的积分余项为 $O((\log k)^C/k^2)$。可在半径 $c/((1+|v|)^3(\log k)^C)$ 的辅助伸缩变量圆盘上作 Cauchy 估计，做法同[固定行展开](row-saddle.md)第 2 节。参数导数作用于系数和余项时，角导数界仍可用，所以误差保留同一阶。奇次积分为零，故 $I_{j,\sigma}=1+O((\log k)^C/k)$。至 $1/k$ 阶，$j$ 只出现在
$$
 \exp\left(j[\log(P_0(w)/P_0(x))+\sigma(H_1(w)-H_1(x))]\right).
$$
二次项给出 $-j^2\mu_0^2/(2kV_0)$，其他关于 $j$ 的常数和线性项在二阶差分中消失。于是 $M=-H_0/k+O((\log k)^C/k^2)$。再用
$2(r+j)H_1(x)=\tau A(x)+O((\log k)^C/k)$。当 $\tau\ge t_0(k)-O(1)$，$\exp(-\tau A)\le O((\log k)/k)$，在 $\log J_j-\log I_{j,+}$ 中保留第一项即得第二式。相邻的两个符号与中心相反，这就是因子 4 的来源。

由 (4)，只有 $\delta=-1$ 才可能失效。此时定义
$$
 F(k,\xi,\tau)=\log\frac{S}{\Delta_k-M}
             =L(k,x,\tau)+O((\log k)^C/k). \tag{5}
$$
失效当且仅当 $F\ge0$。若 $\tau\ge t_0(k)-o(1)$，因 $\inf A>0$，必有 $\tau=t_0(k)+o(1)$。第 1 节的最大点估计便给出 (1)。

## 3. 精确根、两个整数串长和第一列

取 $\delta=-1$。在 (1) 给出的 $\xi$ 极限点的一个固定小邻域内，且 $|\tau-t_0(k)|\le2$，有 $F_\tau<-c_1<0$。当 $p\ge3$ 时 $F_{\xi\xi}\le-c_2\log k$，当 $p=2$ 时 $F_{\xi\xi}=-1/\xi^2+o(1)$。两侧端点上的 $F_\xi$ 异号，最大点在内部。这是从 $A''(x_p)>0$ 或 $(\log\xi-\xi)''<0$ 及 (5) 的导数界得到的。

在 $\tau=t_0(k)$，$F$ 的局部最大值为 $O((\log k)^C/k)$，因为 $L$ 的最大值为 0。严格单调性和隐函数定理给出唯一的连续临界对
$$
 F(k,\xi_c,T)=0,\qquad F_\xi(k,\xi_c,T)=0,\qquad
 T=t_0(k)+O((\log k)^C/k).
$$
令 $x_c=\xi_c$ 或 $\xi_c/\log k$。这就是[主定理](activity.md)使用的连续方程。因 $kF_k=O(1)$（固定 $\xi,\tau$），有 $T'(k)=O(1/k)$。对 $p=2$，这里还要计入 $k\partial_k x=-x/\log k$，其贡献仍有界。

取 $n=\lfloor k\mu_0(x_c)\rfloor,\lceil k\mu_0(x_c)\rceil$。整数使 $\xi$ 变化 $O((\log k)/k)$，与 $\tau$ 无关。由二阶 Taylor 展开，两个整数各自的 $F=0$ 在 $|\tau-T|<1$ 内有唯一解，落在 $[T-O((\log k)^C/k^2),T]$。取较大的根为 $\tau_k$，设 $Z_k=(k/\tau_k)^2$。在该根处，局部其他整数都严格安全。为说明这一点，须计入连续最大点的移动。在 $[\tau_k,T]$ 上最大点相对 $\xi_c$ 只漂移 $O((\log k)^C/k^2)$，远小于整数格距。在 $\tau_k$ 若最大点仍在原两整数之间，严格凹性直接排除其他整数。若越过一个整数或初始恰为整数，被越过的整数距最大点仅 $O((\log k)^C/k^2)$，其余外侧整数距最大点至少常数倍格距。由上述二阶导数的上下同阶界，外侧整数值仍严格较低。这里没有假定 $k\mu_0(x_c)$ 远离整数。

由 (1) 的序列反证法，固定局部邻域以外，不可能有 $\tau\ge\tau_k$ 的失效序列。对 $k+\rho$ 为奇数的列，所有 $z<Z_k$ 因此都严格安全，$z=Z_k$ 恰有上述一至两个整数取等号。在权重略大、满足 $\tau_k-1/2<\tau<\tau_k$ 时，原取等点给出严格反例。对另一奇偶类，$\tau\ge t_0(k)-o(1)$ 不会失效。

最后，$\tau_{k+2}-\tau_k=O(1/k)$，所以 $Z_k$ 沿合格奇偶类严格递增，并趋于无穷。若 $z\le Z_{k_*}$，其他合格列也安全。对另一奇偶类的任意列 $k\ge K$，取下一合格列 $k+1$，得
$$
 k/\sqrt z\ \ge\ k\tau_{k+1}/(k+1)=t_0(k)+o(1).
$$
此处使用 $T'(k)=O(1/k)$。若 $z>Z_{k_*}$，选满足 $Z_k<z$ 的最大合格列。则 $\tau_k-k/\sqrt z\le \tau_k-k\tau_{k+2}/(k+2)=O(\log k/k)$，严格反例仍在局部区间内。这样就证明全部权重的区间结论。
