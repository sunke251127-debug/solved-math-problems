# 全权重定理的长串部分，排除别的模式、方向和列

2026-12-20 · [二阶展开](03-phase-series.md) · [长串串长的次序](03-phase-length.md) · [全轴图景](03-phase.md)

固定 [四方向](03-window-full.md) 的定义。取 $P,K\to\infty$，两者的相对速度不限。写 $j=K+\mathbf1_{2\mid K},\ m=j+1,\ L=\log(4m),\ \Lambda=z/P^2,\ h=2m\operatorname{arsinh}(1/(2\sqrt\Lambda))$。令 $D=D(P,z,K)$，$F$ 为[返回证明](03-return.md)中 $u=(n-\epsilon)/p\le4r$ 的下确界。长串指 $u>4r$，计数均须有正中心。

**命题。** 如果某个长串是全局的有限最优位置，则必有
$$
 j>P,\quad p=P,\quad k=j,\quad \text{方向 IV},\quad
 t=\frac{m}{n/P-j/2}\longrightarrow0,\qquad
 h\le(1+o(1))L.                                                    \tag{1}
$$
更强地，任何满足 $G\le\min(F,D)$ 的其他长串，都可由 (1) 中的某一整数长度严格改进。此处 $F$ 只需其简单上界 $F=o(1)$ 或更低，适用范围见下文。

## 1　所有可能违反分离的序列

沿任意可能的反例取子列。$z=0$ 用原端点，故取 $z>0$。真实参数 $p\ge P,\ k\ge K,\ \lambda=z/p^2$，记 $b=r+1$。由[长串排除式 (2) 至 (5)](03-window-tail.md)，偶数 $r$ 一定有 $G>D$。对奇数 $r$ 令
$$
 H_0=2b\operatorname{arsinh}(1/(2\sqrt\lambda)).
$$
对任何固定 $\delta>0$，若 $H_0\ge(1+\delta)\log b$，同样得到 $G>D$。事实上把 $\lambda$ 放大到 $(1+0.46/p)\lambda$ 后，双曲参数仍至少 $(1+\delta/2)\log b$。故在该文 (5) 中 $b^2\sinh(H_0'/b)/\sinh(H_0')=o(1)$，由单调性只需在新的下端计算。这满足 (5)，其右端有绝对正下界。这里取单一权重而非该文判号时选取的整段。

于是 $H_0\le(1+o(1))\log b$，$b\ge m$。又 $H_0\ge (b/m)h$，故 $h\le(1+o(1))L$。若 $h$ 有界，用[有限密度证明第 1 节](03-return-middle.md)排除一切 $u/r$ 有界的中心。若 $h\to\infty$ 且 $h\le L-1$，同一证明第 2 节给出同样的排除。其余 $L-1\le h\le(1+o(1))L$ 上有
$$
 F\le(4+o(1))/L.                                                \tag{2}
$$
只需在该证明上界中取 $p=\max(P,\lceil L^2\rceil)$、$Y=2$，仍有 $\log\Lambda=2L+o(L)$。若在这最后一段上 $4\le u/r\le C$，则[反演坐标](03-return-saddle.md)的倾斜参数有界且离开零。该文的主根项有正下界；次根的 $G$ 误差为 $o(1)$，因为有限正倾斜下单格变换最终大于 $1+\delta_C$ 且 $h\ge L-1$，与[有限密度证明](03-return-middle.md)第 2 节相同。不可能达到 (2)。

综上可以只看 $u/r\to\infty$，$t=s/(u-r/2)\to0$。采用[长串展开](03-phase-series.md)的 $\Phi,H,E,T,\beta_\epsilon,\kappa_\epsilon,B,c,\rho$。此时
$$
 H=2b\Phi\sinh(H_0/(2b))\sim H_0,\qquad
 \frac Hh=(1+o(1))\frac{bp}{mP}.
$$
由该文式 (1) 指数化，有
$$
 \begin{aligned}
 G={}&-bE+(1+E)\left[-\beta_\epsilon+\frac{\rho E}{1+E}\right]\\
  &+\frac{1+E}b
       \left(\rho\beta_\epsilon-\kappa_\epsilon-c B-\beta_\epsilon^2/2\right)
   +O\big((1+E)(1+\log b)^D/b^2\big).
 \end{aligned}\tag{3}
$$
$\beta_\epsilon=-1+o(1)$。由 $G\le\min(F,D)$ 和 (2) 可知 $bE$ 离零有界。若 $h\le L-1$，则 $D\le-c_1 m/\sinh^2(h/2)$，因为 $m/\sinh^2(h/2)\ge\exp(1)+o(1)$。结合 (3)，对所有情形均有
$$
 bE\gtrsim 1+\frac m{\sinh^2(h/2)} .
$$
于是 $b/m,p/P$ 有界。确实 $H\ge h$ 时用 $\sinh(H/2)/\sinh(h/2)\ge H/h$，否则直接用 $H/h$ 的表达式。

## 2　必须有 $j>P$

若 $j\le P$ 且 $h\le L+6/L$，[已证长串定理](03-return-long.md)排除所有 $G\le D$。剩下 $h\ge L+6/L,\ P\ge m-1$。由 $\log\Phi$ 在零点的导数 $-1/(2p)$ 及二阶导数趋于 $1/12$，有 $\Phi\ge1-O(p^{-2})$。故
$$
 bE\le (1+O(L/P^2))\,m/\sinh^2(h/2)
       \le1-6/L+o(1/L).
$$
第一步用 $H\ge(b/m)h(1-O(P^{-2}))$ 及双曲正弦的伸缩不等式。[长串展开式 (2)](03-phase-series.md) 的 $B$在 $t=o(1)$ 满足 $B\le -1$，$\beta_\epsilon\le B$。从而 (3) 给出 $G\ge(6+o(1))/L$，严格超过 (2) 的上界。故 $j>P$，尤其 $P<m$。这个限制使得后面比较 $p$ 时整数步长不会任意小于 $1/m$。

## 3　方向和列的比较

先用同一个实参数 $t$ 比较。对给定 $b,p$，保留方向 IV 就得到 $k=b-1\ge K$。方向 I 对应的较低一列若合法也要一起比较。式 (3) 的方向差为
$$
 G_\delta-G_{\rm IV}
 =\rho E+4\epsilon v\frac{\exp(\tau/2)}{\Phi}T(1+E)
     +\frac{1+E}b\big(c-\rho+o(1)\big).
$$
这里用了 $|\kappa_1-\kappa_0|=O(v)$。其余三个方向均有 $c-\rho=1$，所以每一个差都有至少常数乘 $(1+E)/b$ 的余量。

接着只比较方向 IV。取 (3) 中除余项外的表达式为 $g(b,p)$，固定 $z,t$，对实数 $b,p$ 只延拓这个显式式子。令 $U=H\coth(H/2)\ge2$。首项 $-bE$ 对 $\log b,\log p$ 的偏导数分别为
$$
 (U-1)bE,\qquad U(1-v\partial_v\log\Phi)bE .
$$
第二个括号趋于 1。其余项的导数均为 $o((1+H)bE)$。具体地，$|\partial_{\log b} E|=UE$，$\partial_{\log p} E=O(UE)$，$B$ 的两种对数导数都是 $o(1)$（由 $t\to0$、$HT_H=O(1)$），$\kappa_0/b$ 及其两种导数为 $O((1+\log b)^D/b)$。再用 $1+E=O(bE)$ 即得。所以两个方向的偏导数都至少为常数乘 $bE$。

从原点 $(b,p)$ 分步降到 $(m,P)$，$H$ 减小，$bE$ 不减，$b/m,p/P$ 保持有界。两端的 $1+E$ 比值也有界，这在 $H$ 大时用 $1+E\asymp1$，在 $H$ 小时用 $1+E\asymp H^{-2}$。沿途导数估计一致。只要有一个参数变化，两个对数步长之和至少为常数乘 $1/m$，因为 $P<m$。积分给出至少常数乘 $(1+E)/m$ 的余量。两端 (3) 的余误均小于这个量级。这里没有对未知的离散余项作微分。

最后把方向 IV 的 $(m,P)$ 换成真实整数串长。在 $n=P(m/t+j/2)$ 两侧，$t$ 的步长为 $O(t^2/(Pm))$。由[长串展开](03-phase-series.md)式 (4)，有 $|G_{tt}|\le C m(1+E)$。取一阶项不增的那一侧，增加的代价至多为 $O((1+E)t^4/(P^2m))$。这比方向、模式或列变化中的任何一个严格差距都小。以上便证得 (1) 及严格改进的结论。
