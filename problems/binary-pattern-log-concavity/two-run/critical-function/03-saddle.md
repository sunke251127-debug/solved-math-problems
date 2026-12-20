# 在二次权重尺度上统一排除高分数列

[一般临界函数](03-function.md)的解析附录 · 2026-12-19

## 1　引理

用 $U=x+\cdots+x^p$，$\lambda,\nu=(U\pm\sqrt{U^2+4zx^p})/2$，$D_x=x\,d/dx$，定义
$$
 R(x)=\frac{x\lambda(x)}{1-x},\quad
 \mu=D_x\log R,\quad V=D_x\mu,\quad H=\mu^2/V .
$$
本篇 $R$ 表示生成函数比。令 $y=1-x,\ h=p y$。

**引理。** 固定有理常数 $C_0>0$，令 $p\ge3,\ 0\le z\le C_0p^2$。存在可计算的有理 $h_0>0$ 及整数 $J_0$，使得 $k>J_0$ 且 $n/k=\mu(x),\ 0<h\le h_0$ 时，必有 $G_{n,k}>g_k$。如果某组参数在 $h\ge h_0$ 时还有可计算的一致间隔 $H\ge1+\delta$，则可计算 $J$ 使该组参数的所有支持中心在 $k>J$ 时满足同一严格比较。

本项目[有界权重的大列估计](../envelope-tail.md)给出了使用对称平均的积分方法，[密度到整数的证明](../density-onset.md)第 1、2 节说明了为什么必须在低分端减去精确的 $g_k$。这里有两个改变。允许 $z$ 随 $p^2$ 一起增大，并在无穷串长端构造一次可微的插值，直接比较导数。

## 2　使 $z\le10p^2$ 可用的密度间隔

先证明 $p\ge6,\ z\le10p^2$ 满足引理中的间隔条件。使用[密度公式](../density-shape.md) (1)。令

$$
 T=1/y,\quad r=\frac{x^p}{1-x^p},\quad
 m=T-1-pr,\qquad w=T(T-1)-p^2r(1+r),
$$
$$
 b=(p-2)/2-m,\quad e=(1+4zx^p/U^2)^{-1/2},\quad u=1-e,\quad f=e(1-e^2).
$$

$m,w$ 是截断几何分布的均值与方差，$w\le m(1+m),\ b\ge-1/2$。写 $a=(1+m)/T=1-hr,\ B=b/T=h/2-a$。则 $1\ge a\ge1-h/(\exp(h)-1)$。由 $\mu=T+1+m+bu,\ V=T(T-1)+ew+b^2 f$，

$$
 \frac{\mu^2-V}{T^2}
 \ \ge\ 2a+\frac{1+ea}{T}+u a^2+2(1+a)Bu-B^2(2u-4u^2+u^3). \tag{1}
$$

* 若 $B<0$，$B\ge-1/(2T)$，更直接地用 $\mu\ge T+1/2+m$ 及 $V\le T(T-1)+m(1+m)+1/4$，得到 $(\mu^2-V)/T^2\ge2a$。
* 若 $B\ge0,\ h\le5$，有 $B\le1+a$。在 $[0,2]$ 直接成立，在 $[2,4]$ 用 $a\ge1-2/(\exp(2)-1)>0.68$，在 $[4,5]$ 用 $a>0.92$。于是 (1) 至少为 $2a$。
* 若 $5\le h\le10$，$a\ge0.95$。由 $4u^2-u^3\ge3u^2$，(1) 至少为
  $$
    2a-\frac{(B-1-a)_+^2}{3}\ \ge\ 1.9-\frac{2.1^2}{3}>0.4.
  $$
* 若 $h\ge10$，利用 $x^{p-2}\le\exp(-h)$。确实在 $v=h/p<1$ 下，$(p-2)\log(1-v)+h=\sum_{j\ge1}(2/j-h/(j+1))v^j\le0$。于是
  $$
    u\le2zx^p/U^2\le20h^2\exp(-h)/(1-\exp(-h))^2.
  $$
  (1) 至少为 $1.9$ 减去
  $$
   40(h/2-0.95)(h/2-2.9)h^2\exp(-h)/(1-\exp(-h))^2 .
  $$
  此式在 10 小于 1.55，之后递减。对数导数小于 $1/(h-1.9)+1/(h-5.8)+2/h-1<0$。

所以在 $h\ge h_0>0$ 时分子除以 $T^2$ 有有效正下界。第 3 节给出 $V/T^2$ 的有效上界，得到所需 $\delta$。若权重有固定上界 $U_0$ 且已知所有内点 $H>1$，则对 $p\ge6,\ 10p^2\ge U_0$ 已经足够。对余下有限个 $p$，$H$ 在 $x\downarrow0$ 一致趋于无穷，$h\ge h_0$ 又将 $x$ 与 1 隔开。可以枚举 $\delta=1/j$ 并用实闭域量词消去检验，必能终止。

## 3　整个权重盒子的解析控制

以下常数只依赖 $C_0$。为说明它们可计算，给出控制复邻域的办法。取 $x\in(0,1),\ w=x\exp(\mathrm i y t)$，先允许复 $|t|\le1/8$。令 $S(x)=1+\cdots+x^{p-1}$，$A_0(x)=z x^{p-2}/S(x)^2$。截断几何分布给出

$$
 |S(w)/S(x)-1|\le 8 x |t|,\qquad
 |(1-w)/y-1|\le2x|t|.
$$

第一式将 $j y\exp(j y/8)$ 的期望放大至无截断的几何分布，利用 $1-x\exp(y/8)\ge y/2$。缩到 $|t|\le1/32$ 后，$S(x)\ge p/(1+h)$，因 $x^p\le\exp(-h)\le1/(1+h)$。$p\ge6$ 时

$$
 |A_0(w)|\le 2C_0 x(1+h)^2\exp(-h/2+h/32).
$$

$p=3,4,5$ 时用 $p^2\le25,\ p-2\ge1$ 直接得 $O(C_0 x)$。由半径减半的 Cauchy 估计，$|A_0(w)-A_0(x)|\le C x|t|$。把半径缩至此差不超过 $1/16$，则 $D=\sqrt{1+4A_0(w)}$ 的实部至少为 $1/2$，模有统一上界。由 $\lambda(w)=wS(w)(1+D)/2$ 得

$$
 |\nu(w)/\lambda(w)|\le q<1,\qquad
 \left|\log\frac{R(w)}{R(x)}-2\mathrm i y t\right|\le C x|t|.
$$

第一式用 $|1+D|^2-|1-D|^2=4\Re D$。由精确计数生成函数

$$
 \sum_n b_{n,k} x^n=\mathcal A(x)R(x)^k(1-\beta_k(x)),\qquad
 \mathcal A(x)=\frac{x^\epsilon}{1-x}\left(\frac x{1-x}\right)^d
 \lambda^\rho\frac{\lambda+\epsilon}{\lambda-\nu},\quad
 \beta_k=\frac{\nu+\epsilon}{\lambda+\epsilon}\left(\frac\nu\lambda\right)^{k+\rho}
$$

还得 $\mathcal A(w)/\mathcal A(x)=1+O(|t|)$，$|\beta_k(w)|\le Cq^k$。例如将 $(\lambda+\epsilon)/(\lambda-\nu)$ 写为 $(1+\epsilon/\lambda)/(1-\nu/\lambda)$，各分母在减小后的圆盘上相对于实轴值均远离零。

写 $\mathcal L(t)=\log(R(w)/R(x)),\ M=y\mu,\ v=y^2 V$。再用 Cauchy 估计得

$$
 1\le M\le C,\quad x\le v\le C x,\quad
 \mathcal L=\mathrm i M t-vt^2/2+O(x|t|^3).
$$

下界来自 $D_x\log\lambda\ge1$ 和 $V\ge T(T-1)$，前者由 $D_x\log\lambda=1+em+(1-e)(p-2)/2$ 得出。取有效 $r_0>0$ 足够小，使实 $|t|\le r_0$ 时 $\Re\mathcal L\le-vt^2/4$。这里及下文，常数可按上界依次取整。例如 $(1+h)^j\exp(-b h)$ 可由 $e^{b h}\ge (b h)^i/i!$ 对各幂逐项上界，解析函数在半径 $R_0$ 上模至多 $A$ 时，在半径 $R_0/2$ 内的 $j$ 阶导数至多 $j!A(2/R_0)^j$。不需要通过抽样确定统一常数。

## 4　远离无穷串长端

$n>2k$ 时 $\mu$ 在 $(0,1)$ 严格递增，从 2 到无穷，取唯一 $x$ 使 $n=k\mu$。令 $I_j$ 是 $b_{n,k+j}$ 除以 $\mathcal A(x) R(x)^{k+j} x^{-n}$，其中 $j=-1,0,1$。其积分用角变量 $\theta=yt$，$|t|\le\pi/y$。在 $|t|\le r_0$ 上，积分核为

$$
 \exp(k(\mathcal L-\mathrm i M t))
 \frac{\mathcal A(w)}{\mathcal A(x)}
 \exp(j\mathcal L)(1-\beta_{k+j}(w)).
$$

其余圆弧用完整非负系数多项式，即 $|W_i(w)|\le W_i(x)$。积分核的模至多
$$
 2\big(1+4x\sin^2(yt/2)/y^2\big)^{-(k+j+d+1)/2}.
$$

保留一半指数给出 $\exp(-c kx)$，其余部分的 $t$ 积分一致有界，因 $x\ge1/2$ 时 $\sin(|yt|/2)\ge y|t|/\pi$，$x<1/2$ 时积分区间长至多 $4\pi$。所以当 $kv$ 足够大，第 3 节恰好给出了[对称平均估计](../envelope-tail.md)第 3 节所需的全部假设。其证明对 $z$ 的依赖只通过这些常数进入。具体地，令 $J=(I_1+I_{-1})/2$，在小弧中对称平均引入 $\cosh\mathcal L$，代 $a=\sqrt{kv}\,t$ 得

$$
 \frac{\sqrt{2\pi kv}}{y}I_0=1+O((kv)^{-1/2}),\qquad
 \frac{2kv}{M^2}\frac{I_0-J}{I_0}=1+O((kv)^{-1/2}).
$$

误差由积分 $C(1+|a|^6)\exp(-a^2/4)/\sqrt{kv}$ 控制，外弧及第二根损失指数小。因 $I_1I_{-1}\le J^2$，对任意有理 $\delta'>0$ 可算出阈值，使 $G\ge(1-\delta')H$。取 $\delta'$ 使 $(1-\delta')(1+\delta)>1$。另一方面 $\lambda(1),\nu(1)$ 的模比在 $z/p^2\le C_0$ 时一致小于 1。由两根公式
$$
 g_k=\frac{k+1}{k+1+d}(1+O(k q^k)),\qquad q<1 ,
$$
所以当 $h\ge h_0$ 且 $kv$ 够大即得 $G>g_k$。所有高斯矩都可递推积分，指数项由 $a^j e^{-a}\le j!$ 控制。

若 $kv$ 有效有界，则 $kx$ 有界。大 $k$ 时 $x\le1/2$，积分 $D_x\mu=V\le Cx/(1-x)^2$ 给出 $n-2k$ 有效有界。$n=2k$ 也列入。令 $b=n-2k-\rho-d$，支持要求 $b\ge0$，只有有限个 $b$。在 $x=0$ 展开 $R=x^2(1+\alpha x+\cdots)$，$\mathcal A=x^{\rho+d}(1+\cdots)$，$\alpha\ge1$。第二根振幅至多损失一个 $x$，根模比含 $x^{p-2}$，故大 $k$ 时对所用的前 $b+2$ 项无贡献。中心系数是关于 $k$ 的 $b$ 次多项式，首项 $\alpha^b k^b/b!$。邻列相应次数为 $b+2,b-2$。相邻比趋于 $b!^2/((b-2)!(b+2)!)<1$，$b<2$ 时比为零。只需保留有限阶展开，$p>b+4$ 后系数与 $p,z$ 均无关，其余有限个 $p$ 上权重有界，故有有效的统一起点。这一段 $G$ 随 $k$ 至少线性增长。

## 5　低分端的插值和导数

这是处理 $n/k$ 任意大的关键。用 $h\in(0,h_0]$ 作连续参数，$y=h/p,\ x=1-y$，不要求 $n=k\mu(x)$ 为整数。把第 4 节**全圆积分**继续作为定义，令 $J_j=\sqrt{k}\,I_j/y$。其中的相位使用 $\exp(-\mathrm i k M t)$。定义

$$
 \mathcal G_k(h)=(k+1)(1-J_{-1}J_1/J_0^2).
$$

在 $k\mu(x)$ 为整数处精确恢复原来的 $G$。下面证明

$$
 \mathcal G_k(0)=g_k,\qquad
 \mathcal G_k(h)=H_p(1-h/p,z)+O(k^{-1/2})\quad\text{在 }C^1[0,h_0]\text{ 中}. \tag{2}
$$

**内弧。** 先取 $|h|$ 和 $|t|$ 都充分小。下列量在统一双圆盘上解析有界，并且在 $(0,0)$ 等于 1，

$$
 \frac{1-w}{y},\qquad w^{p-2},\qquad S(w)/p .
$$

第一式用可去奇点展开，后两式由 $|w-1|\le C|h|/p$ 和有限几何和得到。$A_0(w)=(z/p^2)w^{p-2}/(S(w)/p)^2$ 因而一致接近 $z/p^2$。取更小的有效半径，保证根差不为零、主根及振幅的归一化分母不为零、第二根模比小于统一 $q<1$。此时 $M,v$ 是 $\mathcal L$ 的前两阶系数给出的解析函数，$M(0)=v(0)=1$。可要求 $\Re v>3/4$。再缩小 $r_0$，对复 $h$ 及实 $|t|\le r_0$ 有
$$
 \Re(\mathcal L-\mathrm i M t)\le-t^2/4.
$$

因此对内弧积分，令 $a=\sqrt k\,t$，写 $\overline J=(J_1+J_{-1})/2,\ \widetilde J=(J_1-J_{-1})/2$。暂时只取内弧，得
$$
 J_0=(2\pi v)^{-1/2}+O(k^{-1/2}),\qquad
 k(J_0-\overline J)=\frac{M^2}{2v\sqrt{2\pi v}}+O(k^{-1/2}),\qquad
 \widetilde J=O(k^{-1}).
$$

前两式用 $1-\cosh\mathcal L=M^2t^2/2+O(|t|^3)$，末式用 $\sinh\mathcal L=\mathrm i M t+O(t^2)$ 的一次项对称积分为零。以线段积分比较两个指数，误差至多 $C|a|^3\exp(-a^2/4)/\sqrt k$，再乘上述 Taylor 展开即可。复高斯矩从正实轴的公式解析延拓得到。三式的误差对复 $h$ 一致，在半径减半后由 Cauchy 估计得到对 $h$ 的一阶导数也有同阶误差。

**外弧。** 此处只取实 $h$。用 $m=k+j+\rho$，积分核准确写成
$$
 \exp(-\mathrm i k M t)\,
 \exp(\mathrm i(\epsilon+k+j+d)yt)
 \left(\frac{y}{1-w}\right)^{k+j+d+1}
 \frac{W_m(w)}{W_m(x)}\,(1-\beta_{k+j}(x)).
$$
第 3 节中已可使 $x\ge1/2$。$\deg W_m\le pm$，$|w|=x$，$|\partial_h w|\le (1+|t|)/p$。由非负系数和商法则，$W_m(w)/W_m(x)$ 的导数模至多 $Ck(1+|t|)$。又
$$
 (1-w)/y=\exp(\mathrm i y t)-\mathrm i t\int_0^1\exp(\mathrm i y t s)\,ds
$$
的导数模至多 $(|t|+t^2)/p$，其自身模至少为 1。$M$ 和第二根归一化修正的导数由内弧解析性有界。因此外弧积分核及其导数均被
$$
 C k(1+t^2)(1+2t^2/\pi^2)^{-k/2}
$$
控制。取 $|t|\ge r_0$，分离一半幂得到一致的指数小误差。移动端点产生的边界项另有 $\pi/(p y^2)$ 因子，但在端点 $|y/(1-w)|=y/(1+x)$，仍为指数小，且 $h\downarrow0$ 时趋零。故全圆积分及其导数均可延拓到 0，三条内弧估计保持有效。$J_0$ 一致远离零。代入
$$
 1-J_{-1}J_1/J_0^2=1-(\overline J/J_0)^2+(\widetilde J/J_0)^2
$$
得到 (2) 的 $C^1$ 估计。

**端点的准确值。** 对固定 $p,z,k$，令 $h\downarrow0$。上述全圆表达式趋于
$$
 J_j(0)=\sqrt k(1-\beta_{k+j}(1))\,e^{-k}
 \frac{k^{k+j+d}}{(k+j+d)!}.
$$
确实积分变成 $(1-\mathrm i t)^{-(k+j+d+1)}$ 在 $k$ 处的 Fourier 反演，即单位参数 Gamma 密度，可直接由指数函数的卷积得到。大 $k$ 时统一可积界保证极限交换。由
$$
 1-\beta_{k+j}(1)=
 \frac{A_{k+j+\rho}(\lambda(1)-\nu(1))}
      {(\lambda(1)+\epsilon)\lambda(1)^{k+j+\rho}}
$$
可知代回的相邻比恰为 $sA_{r-1}A_{r+1}/((s+1)A_r^2)$。所以 $\mathcal G_k(0)=g_k$，没有丢失指数小的 Cassini 项。

最后，$M=1+y D_x\log\lambda,\ v=x+y^2D_x^2\log\lambda$，因此
$$
 \left.\frac{d}{dh} H_p(1-h/p,z)\right|_{h=0}
 =\frac{1+2(D_x\log\lambda)(1)}p\ge1 .
$$
这里 $(D_x\log\lambda)(1)=(p+e(1))/2$。由解析一致界可有效选 $h_0$，使上式导数在实区间 $[0,h_0]$ 至少为 $1/2$。取足够大且可计算的 $k$ 使 (2) 的导数误差低于 $1/4$，得到 $\mathcal G_k(h)-g_k\ge h/4$。这完成了低分端和整个引理的证明。

本附录的可计算性指可从显式粗估计逐步取得有理半径、误差常数和整数截断。并未把这一截断当作实际可承受的数值规模。[前两个端点计算](02-boundary.md)使用较短的专用整数证书，不依赖本附录。
