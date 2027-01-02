# 高列比较延伸到 $p\ge2623$

[基础反演与格距](03-discrete-high.md) · [积分分解](03-envelope-high.md) · [主程序](medium_high.cpp) · [小弧级数](medium_series.hpp)

**命题。** 设 $v=1/p,\ p\ge2623,\ k\ge240,\ 0\le\lambda=z/p^2\le\Lambda(v)=70.136221+5477v+301000v^2$。当 $u=(n-\epsilon)/p\le 5r/2+4$ 时，四方向上每个支持中心都有 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2<Q_k$。

这里写明与[上一次有限格距证明](03-discrete-high.md)相比改变的部分。短串与长串的放宽见[长度估计](03-medium-grid.md)。本页用 $x$ 表示生成函数变量，用 $s$ 表示局部复变量，分数行的第二个下标只出现在 $m=1+s_{\rm row}-r$ 内。

## 1　实参数及积分核

排除 $n/k\le p/94$ 后，仍取 $2/5\le t\le200$ 满足
$$
 t(n-\epsilon+1)/p=rM+m-7/4 .
$$
左端 $M>1.15$，右端 $M<2.08$，足以给出存在性。左端用 $G_0\ge1$、$\alpha(0.4)<0.85$，右端用 $1-e\le2\lambda\eta/g_0^2$ 与 $G_0\le1+H/2+H^2/12$。其中 $H=tv\le0.077$。以下 $G_0,g_0,\omega,\alpha,\eta,e,a,b,W,f,M,V,T,\mathcal A,\mathcal R$ 均与[格距公式](03-discrete-high.md)相同。

加强双曲函数界为
$$
 1-H^2/12\le\omega\le1,\qquad
 1/2\le\frac{dG_0}{dH}\le1/2+H/6,\qquad -H/6\le\frac{d\omega}{dH}\le0 .
$$
事实上 $q=H/2$ 时 $G_0=H/2+q\coth q,\ \omega=(q/\sinh q)^2$。有
$\omega'=\omega(1-q\coth q)/q$，用 $1\le q\coth q\le1+q^2/3$ 再积分即得两条 $\omega$ 的界。最后 $G_0'=1/2+(q\coth q-\omega)/(4q)$ 给出所需范围。

把 $\lambda$ 写成 $\sigma\Lambda(v)/\Lambda(0)$，$0\le\sigma\le\Lambda(0)$。记 $F=M^2-V$，以下 $F_e$ 固定 $t,v$，而 $F_v$ 固定 $t,\sigma$。有
$$
\begin{aligned}
 F_e&=-2Mb-W-b^2(1-3e^2),\\
 e_v&=-\tfrac12 f\{(5477+602000v)/\Lambda(v)-2t(G_0'-1)/g_0\},\\
 F_v&=(2M(1+e)+2bf)tG_0'-(1+e)t\omega'+F_e e_v .
\end{aligned}
$$
若 $F_e$ 同号，以相应的 $\sigma$ 端点取下界，在 $t$ 的中点用 $F_v$ 作区间中值估计。若不能判号，仍用完整 $\sigma$ 区间，并可在 $e$ 的两值间用 $F_e$。关于 $t$ 的导数和[格距证明第 2 节](03-discrete-high.md)相同。以上只为减少相关性损失，所有实际参数均保留在区间内。

主根积分依然用[对称平均与减去高斯项的公式 (2)、(3)](03-envelope-high.md)，将原文积分变量 $v=\sqrt r\,y$ 在本页记作 $v_*$。保留 $m=0,1,2$ 三个选择。小弧使用 $0\le y\le0.3$。

## 2　小弧解析估计

直接的区间除差始终执行。以下附加估计在 $10\le t\le14,\ e\ge0.6,\ 0\le H\le0.1,\ 0\le y\le0.133$ 时与它取交。其作用是减少同一个实参数在多个因子中重复出现带来的误差。

在 $t'=t(1-s)$ 处取 $|s|\le1/5$，定义
$$
 G(s)=\frac{H}{1-\exp[-H(1-s)]},\quad
 \alpha(s)=\frac{t}{\exp[t(1-s)]-1},\quad
 a(s)=G(s)-\alpha(s),\quad b(s)=t/2-a(s).
$$
$H=0$ 取极限。$G,\alpha$ 分别给出 $\log L$ 的导数和 $\log U$ 需要减去的项。若 $Q_U=U(t')/U(t)$，则 $(\log Q_U)'=a$。令
$$
 E(s)=\{1+(e^{-2}-1)\exp(ts)/Q_U(s)^2\}^{-1/2},\qquad
 M(s)=G(s)+t/2-b(s) E(s).
$$
此处 $e^{-2}$ 表示正实参数 $e$ 的负二次幂。$E(0)=e$。设 $\delta=\epsilon/(\xi_+(t)+\epsilon)$，有
$$
 \begin{aligned}
 \mathcal L(s)&=\int_0^s M,\qquad \mathcal R=\exp(\mathcal L),\qquad T=\exp\left(\int_0^s G\right),\\
 A_m&=\left[(1-\delta)\frac{1+E(s)}{1+e}
             +\delta\frac{E(s)}{e Q_U(s)}\right]\, (T\exp(-s))^m,\\
 \mathcal B_m&=A_m\frac{\cosh\mathcal L-1}{s^2}.
 \end{aligned} \tag{1}
$$
这些恒等式从 $\xi_+=U(1+1/E)/2$ 及判别式平方根 $U/E$ 得到，$s=0$ 处可去奇点用幂级数定义。在 $s=\mathrm i y$ 时最后一行就是积分分解中 $A_m Q$。

**解析性与范数。** 在圆盘上，$|G|\le H/(1-\exp(-0.8H))<1.4$ 且 $|\alpha|\le t/(\exp(0.8t)-1)<0.004$。由 $G'=G(G-H)$ 得 $|G(s)-G(0)|\le2.1|s|$。故
$$
 \left|\Im\left(ts-2\int_0^s a\right)\right|
 \le(14-2)/5+2.1/25+0.008/5<2.5 .
$$
$e^{-2}-1\ge0$，因此 $E^{-2}$ 不碰负实半轴，模至少 $\sin(2.5)>0.59$。所以 $|E|<1.35,\ |M|<20,\ |\mathcal L|\le4$。又 $0\le\delta<0.08$，$|1/Q_U|\le\exp(1.404/5)$，$|T\exp(-s)|\le\exp(2.4/5)$，从而 $|A_m|<6$。在边界上 $|\cosh\mathcal L|\le \exp(4)<55$，得 $|\mathcal B_m|\le6(55+1)25<8500$。由最大模原理，此界在整个圆盘上有效。

**计算。** 用下列微分式逐阶求 Taylor 系数
$$
 G'=G(G-H),\qquad \alpha'=\alpha(t+\alpha),\qquad
 E'=-b(E-E^3).
$$
零点 $G'(0)=\omega,\ \alpha'(0)=\eta,\ \mathcal L'(0)=M,\ \mathcal L''(0)=V$。指数由 $(\exp\int h)'=h\exp\int h$ 递推。$\mathcal L$、$A_m$ 和 $\mathcal B_m$ 保留至 36 阶，算 $\mathcal B_m$ 时中间量保留到 38 阶。若 $C$ 是上述三个范数界之一，除去 $s^k$ 后按同奇偶阶保留到 $l=36$ 或 $35$，Cauchy 估计给出剩余部分的模至多
$$
 C\,5^k\,(25y^2)^{(l+2-k)/2}/(1-25y^2).
$$
在 $s=\mathrm i y$，$\mathcal L$ 的二、三、四阶开始的对应交替和分别给 $P,-J,L$。这里 $P,J,L$ 见[高斯分解第 2 节](03-envelope-high.md)。取相位时 $\Re(\mathcal R\exp(-\mathrm i My))>0.15$ 由直接除差在整段上验证，所以解析延拓的相位与原主值一致。$A_m,\mathcal B_m$ 的零、一、二阶交替和给实部、虚部除以 $y$、实部减去常数再除以 $-y^2$。程序将两种方法给出的闭区间取交，若交为空会报错。

## 3　圆弧损失与覆盖

在 $y\le2$ 上取 $c=0.997$，由 $\omega\ge1-H^2/12$ 与 $\sin x\ge x-x^3/6$ 得 $|T|^{-2}\ge1+c y^2$。整段 $y\le\pi/H$ 上仍至少为 $1+0.4y^2$。在 $t\ge10$，
$$
 \eta<0.005,\qquad 4\lambda\eta/g_0^2<1.33,\qquad e>0.65,\qquad V>1.64 .
$$
第二式中 $\eta/(1-t/(2\cdot2623))^2$ 从 10 到 200 递减，由对数导数立见。类似地 $t\eta$ 也递减。对 $t<10$，$M\le G_0+\max(G_0,t/2)<6.1$，对 $t\ge10$ 用 $2G_0+\lambda t\eta/g_0^2<6.1$。由 $|Q_U|^2\le(1+\eta y^2)|T|^2$，$t\ge10$ 时可用 $|Q_U|\le1-0.45\min(y^2,0.09)$，超过 2 后用 $0.4$ 的全弧界。故额外衰减率至少 $0.45\cdot0.65>0.290$，$P$ 在两段分别大于 $0.47,0.76$。

$\epsilon/\xi_+(t)\le(t+1)v/g_0<0.08$。程序在小弧检查 $|\xi_-/\xi_+|\le0.915$、$|\mathcal R|^2>0.12$、$|\mathcal A|\le3$ 和 $|Q|\le15$。第二根前因子模至多 $(0.915+0.08/0.34)/(1-0.08/0.34)<1.6$，相对损失至多 $1.6\cdot0.915^{r-1}<0.918^r$。外弧按 $[0.3,2]$ 和 $[2,\pi/H]$ 两段放大，第二段积分给 $2.6^{-(r-3)/2}/0.8$ 的因子。其余同[有限格距尾界](03-discrete-high.md)。[有理数检查](medium_tails.py)以百万分之一为单位给出四项严格上界。

| $t$ | 第二根 | 小弧末段 | 外弧 | 高斯尾 | 扣款 |
|---|---:|---:|---:|---:|---:|
| $t<10$ | 5 | 11140 | 8500 | 2500 | 25000 |
| $t\ge10$ | 5 | 15 | 18 | 3 | 60 |

程序覆盖 $\sqrt{240/r}\in[0,1]$，每个区间可自适应对分，未通过小分段时整盒退回重分。积分用 $[0,23/5]$ 全段等分或在 $2,5/2$ 处分成三段后各自等分，每格乘自己的步长，使用与[连续计算](03-envelope-high.md)相同的 binary64 外扩。每个终端盒都从头计算，未用试算值判号。[分组器](check_medium_high.py)检查 $0.4\le t\le48$ 各初始区间无遗漏，并重验 $48\le t\le200$ 的公共大盒。共通过 51,161 个终端盒和公共盒。

[尾界记录](verification/medium_tails.txt) · [完整分组记录](verification/check_medium_high.txt)
