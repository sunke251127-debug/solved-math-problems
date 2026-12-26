# 倾斜参数超过 128 时的高列估计

2026-12-20 · [参数定义与反演](03-window-high.md) · [短串比较](03-discrete-short.md) · [常数复核](recovery_bounds.py)

沿用 $p\ge381288,\ k\ge240,\ 400\le\lambda\le10^4k$，右邻非零。取
$$
 N=n-\epsilon,\quad H=t/p,\quad x=\exp(-H),\quad
 m=s+1-r,\quad c_0=7/4+\min(5/4,3H),\quad
 H(N+1)=rM+m-c_0 .
$$
$G_0,g,\alpha,\eta,b,e,M$ 的定义见[条件概率估计](03-recovery-kernel.md)，$V=gG_0+e(gG_0-\eta)+b^2 e(1-e^2)$。本页证明 $t\ge128$ 时 $G>0$。此时 $D_{115}(\lambda)<0$，所以足够。

## 1　$\lambda\le\exp(0.4t)$，格距不大

先取 $H\le1$。复用[合并远端](03-window-arcs.md)，把新的权重放回估计。此时 $g>0.58,\ \eta\le1.001t^2\exp(-t)$，从而
$$
 1-e^2\le 13t^2\exp(-0.6t).
$$
因此 $\alpha,\eta<10^{-19},\ 1-e<10^{-13}$，$|M-2G_0|<10^{-12},\ |V-2gG_0|<10^{-10}$，并且 $t^4(1-e^2)<10^{-6}$。上述界在 $t=128$ 已成立，右侧多项式乘指数的各个上界随后递减。即使将第一式右侧的 $0.6$ 换成 $0.5$，仍足以控制节点的四阶除差。对[椭圆估计](03-window-high.md)中的复参数 $s_*$，$|\Re s_*|\le1/\sqrt{240}$，把 $t$ 换成 $t(1-\Re s_*)$ 并保持 $\lambda$ 不变时，仍有 $1-e^2<16t^2\exp(-0.5t)$。实部变化后的 $M<4,\ V<3$。该文小圆盘中所需的 $(1-e^2)t\exp(0.005t)$ 也小于 $32\cdot0.000014$。

故原程序的远端包围仍适用。按[单截断证明第 2 节](03-single-high.md)取 $A=1$，以 $H\in[0,1]$ 为唯一实参数。程序中取 $t=128,v=H/128$ 只为了送入真实的 $H$，所有其余含 $t$ 项使用上面的统一包围。具体说，单格截断和 $1-e^2$ 乘振荡项的除差由统一误差代替，主矩和方差用 $2G_0$ 及 $2gG_0$ 的包围，次根用原上界。节点衰减只需 $p_0$，因 $f$ 的区间含零，不使用 $t$ 给出的相位改进。[远端程序](recovery_far.cpp)由[复核器](check_recovery_far.py)运行。[结果](verification/check_recovery_far.txt)含 11 个终端区间，扣除误差后全部严格为正，给出 $G>1$。

## 2　$\lambda\le\exp(0.4t)$，格距大

这里 $H>1,\ x<1/\exp(1)$。改用[短串比较](03-discrete-short.md)。首先
$$
 M/H\le\frac2{1-x}+\lambda t\eta/(H g^2)
 <\frac2{1-x}+10^{-100}x .
$$
因为 $g\ge Hx$，第二项不超过 $2p^3\exp(-0.6pH+2H)$。有 $N+1\ge2r+1$（由右邻非零），$m-c_0\le-1$。于是 $1<3.2rx$，从而 $kx>0.30$。又 $n\le N+1\le rM/H$，故
$$
 1-\frac{2(k-1)}n\le x+\frac2k+10^{-100}x < 0.85\sqrt x .
$$
最后一步用 $\sqrt x+2/\sqrt{0.30k}<0.85$，保留有余量。此界也控制 $1-(r+s+2j)/n,\ j=-1,0,1$。

对任意 $0<X\le0.9\sqrt x$、$Y=1-X$、复数 $|\tau|\le1/10$，置 $w=X\exp(\mathrm iY\tau)$，有 $|w|\le0.9\exp(0.1)\sqrt{x}<\sqrt x$。于是
$$
 |w|^p<10^{-100}X^2,\qquad
 z |w|^{p-2}<10^{-100}X^2 .
$$
后一式提取两次 $|w|$，再用 $2p^2\exp(0.4pH-(p-4)H/2)<10^{-100}$。这比短串比较第 1 节所需的两处微扰界更强。故其式 (1) 仍成立，在 $X=0.9\sqrt x$ 处有
$$
 X(\log{\cal R})'(X)\ge(2-10^{-40}X)/(1-X)>n/k .
$$
据连续性可在上述范围选到该文所需的实点。若 $kX\ge10^{20}$，第 3 节全部估计适用。若 $kX\le10^{20}$，第 2 节所用二项式比例中的 $X'=1-(r+s+2j)/n\le0.85\sqrt x$，故 $z(X')^{p-2}<10^{-75}(X')^3$，且 $(X')^p\le10^{-75}(X')^3$，同样提取三次幂即可。零处直接取零。于是短串比较给 $R<Q_k$。

## 3　$\lambda>\exp(0.4t)$，由权重迫使列号足够大

此时无需数值求积，有
$$
 r\ge\exp(0.4t)/10^4,\quad r x>10^{14}t^2,\quad
 V\ge gG_0\ge x,\quad 1\le M\le0.51t,\quad
 V\le t^2,\quad V/M\le2t,\quad re\ge\sqrt r/201.
$$
第二式在 $128$ 由[有理数计算](recovery_bounds.py)成立，随后比值递增。由 $G_0\le1+H,\ \eta\le gG_0$ 得 $0.49t\le b\le t/2$，且 $M=2G_0-\alpha+b(1-e)$。因此 $b^2e(1-e^2)\le2bM$。最后用 $\eta/g^2\le1$（$t\ge128,\ g\ge\exp(-H)$）及 $\lambda\le10^4r$。

以下使用[整行反演式 (2)](03-window-high.md)。令 $s_*=\mathrm i\tau,\ h=\sqrt{rV}\,\tau$，这一次的 $h$ 比该文多乘 $\sqrt V$，三行积分比值不变。在小圆盘上记 $\Psi(s_*)=\log\mathcal R_+(s_*)$，实点归一化使 $\Psi(0)=0$。有
$$
 \Psi'(0)=M,\quad\Psi''(0)=V,\qquad
 \sup_{|s_*|\le1/(8t)}|\Psi''(s_*)|\le4V .                         \tag{1}
$$

具体核对如下。在该盘内用复参数 $u=s_*$，写
$$
 G(u)=H/(1-x\exp(Hu)),\quad \alpha(u)=t/(\exp(t(1-u))-1),\quad
 e(u)=[1+(e^{-2}-1)\exp(tu)/Q(u)^2]^{-1/2}.
$$
这里 $e^{-2}$ 指参数 $e$ 的负二次幂，$Q$ 是单格母函数的比。由 $|Hu|\le1/(8p)$ 有 $|G(u)|\le1.002G_0$ 和 $|G(u)-H|\le1.003g$。又 $|\alpha(u)|\le1.2\alpha$ 且 $\eta\le10^{-40}x$。由 $Q'/Q=G(u)-\alpha(u)$，$|Q-1|\le1.01 G_0|u|\le0.002$，同样 $|T-1|\le1.01G_0|u|$。所以 $|\exp(tu)/Q^2-1|<0.15$，$|e(u)|\le1.09 e,\ |1-e(u)^2|\le1.36(1-e^2)$，$|t/2-G(u)+\alpha(u)|\le1.05 b$。解析分支存在，求导得到
$$
 \Psi''(u)=G(u)(G(u)-H)
 +e(u)[G(u)(G(u)-H)-\alpha(u)(t+\alpha(u))]
 +(t/2-G(u)+\alpha(u))^2e(u)(1-e(u)^2).
$$
代入上述界即得 (1)。

对 $|u|\le1/(100t)$，对二阶导数用 Cauchy 系数界再积分两次，有
$$
 |\Psi(u)-Mu-Vu^2/2|\le8Vt|u|^3,\qquad
 |\Psi(u)/(Mu)-1|\le2t|u|.
$$
同一范围内 $|D-1|\le1.1t|u|$，由两根的显式式子、$|Q-1|,|T-1|$ 的界，有
$$
 |A-1|\le10t|u|,\quad |S_-/S_+|\le\exp(-e/3),\quad
 \left|\frac{1-\cosh\Psi(u)}{-M^2u^2/2}-1\right|\le0.05,             \tag{2}
$$
其中 $A=T^m\mathcal A_+\exp(-(m-c_0)u)$。确实 $|\sqrt D-1|\le0.56t|u|$，振幅中 $0\le\delta\le1$，第二式用 $1-|S_-/S_+|^2=4e\Re(\sqrt D\overline Q)/|\sqrt D+eQ|^2$。第三式用 $|\Psi|\le0.006$ 及双曲余弦的幂级数。

比较 $I_0-(I_{-1}+I_1)/2$。在 $0\le h\le16$ 内，$t/\sqrt{rV}<10^{-7}$，故
$$
 |r(\Psi(\mathrm i\tau)-\mathrm i M\tau)+h^2/2|
 \le8\cdot16^3\cdot10^{-7}<0.004 .
$$
由 (2) 主根差的实部至少为 $\exp(-h^2/2)M^2 h^2/(4rV)$。只积 $1/2\le h\le1$ 已大于 $M^2/(64rV)$。在 $h\ge16,\ |\tau|\le1/(100t)$ 的部分，$\Re\Psi\le-0.42 V\tau^2$，故主根损失至多
$$
 \frac{2M^2}{rV}\int_{16}^\infty h^2\exp(-0.42 h^2)\,dh
 <\frac{M^2}{10^6rV}.
$$
整个小弧内三行的次根损失合计至多 $10\sqrt r\exp(-\sqrt r/610)<1/(10^6rt^2)$，用 $t\le\sqrt r,\ r>10^{18}$ 即得。

最后 $|\tau|\ge a=1/(100t)$ 时用生成函数正系数和几何因子，
$$
 |T|^{-2}\ge1+0.4 x\tau^2,\qquad
 \text{外弧损失}\le
 \frac{4.1\sqrt{rV}}{0.4x(r-3)a}
 (1+0.4 x a^2)^{-(r-3)/2}
 <\frac1{10^6rt^2}.
$$
积分时乘 $\tau/a$。末式可用括号幂至多 $\exp(-10^{-5}r x/t^2)$。为明确指数的一致性，$B=r x/t^2\ge10^{14}$ 且 $\log r\le\log B+t/381288+2\log t$，由 $r\ge\exp(0.4t)/10^4$ 得 $\log B\ge0.24t$。故 $\log r<2\log B$，前因子乘 $10^6rt^2$ 小于 $10^{11}r^5<\exp(10^{-5}B)$。综上比较严格为正，算术几何平均给 $R<1$。
