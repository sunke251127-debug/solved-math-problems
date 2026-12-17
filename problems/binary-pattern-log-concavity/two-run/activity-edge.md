# 高分边界的补充估计

这里只处理[临界权重证明](activity-saddle.md)中 $z\to\infty$，$\tau=k/\sqrt z\ge t_0(k)-o(1)$，完整鞍点 $x\to0$ 的情况。特别有 $z=O(k^2/\log^2 k)$。记 $\ell=p-2,\ S=1+\dots+x^{p-1},\ v=zx^\ell$。用 $v$ 记局部的双格权。令
$$
 h_\pm(S,v)=\frac{S\pm\sqrt{S^2+4v}}2,\quad
 T_j=\sum_{i=0}^{\lfloor j/2\rfloor}\binom{j-i}{i}v^i S^{j-2i}
   =\sum_{i=0}^j h_+^{j-i}h_-^i .
$$
后一个表示在根重合时仍有效。由[两根公式](density-shape.md)，第 $k$ 列的长度生成函数为
$$
 \mathcal B_k=
 x^{2k+\rho+d}(1-x)^{-k-d-1}
 \begin{cases}
 T_{k+\rho},&\epsilon=0,\\
 T_{k+\rho-1}+xT_{k+\rho},&\epsilon=1 .
 \end{cases} \tag{1}
$$
支撑从 $n=2k+\rho+d$ 开始，记余量 $j=n-2k-\rho-d$。只需处理 $j\ge2$。令 $P=x^2 h_+/(1-x)$，$\mu=D\log P=n/k$，$V=D\mu$，$M=kV$。

## 1. 四位模式

$p=2$ 时 $v=z,\ S=1+x$。有 $V=x(1+O(1/\sqrt z+x))$，$\mu=2+x(1+O(1/\sqrt z+x))$。若 $kx$ 有界，$j$ 有界。这里将 $h_\pm(1+x,z)$ 简写为 $h_\pm(x)$。取 $g=h_+(0)=(1+\sqrt{1+4z})/2$，在 (1) 中约去 $x^{2k+\rho+d}$ 后以 $s/k$ 代入 $x$。再除以 $g^{k+\rho-\epsilon}g/\sqrt{1+4z}$，所得函数在每个固定小复圆盘中一致趋于 $\exp(s)$。事实上 $k\log(h_+(s/k)/g)=O(1/\sqrt z)$，第二根相对贡献 $O(\exp(-c\tau))$，而 $g/k=o(1)$ 使额外的 $xT_{k+\rho}$ 项可忽略。Cauchy 系数公式给出固定余量的首项为 $g^{k+\rho-\epsilon+1}k^j/(j!\sqrt{1+4z})$。两邻列的余量为 $j\pm2$，相邻乘积比趋于 $j(j-1)/((j+1)(j+2))<1$，所以 $G\to\infty$。

若 $kx\to\infty$，由主根的局部展开有 $\log R_+=-(4+o(1))/(kx)$。具体地，在小角上 $D^i\log P=O_i(x)$（$i\ge2$），除去 $P^k$ 后，振幅的归一化导数一致有界，几何因子在小角以外给出 $O(e^{-c kx})$。按[中心弧展开](activity-saddle.md)取尺度 $\sqrt{kV}$，一次项相消，二次差分为 $-\mu^2/(kV)+O((kx)^{-2})$。即使 $x h_+$ 有界或趋于零，振幅里的 $1+x h_+$ 也满足这些界，它在正实点是两个正项之和。

在小角 $w=xe^{i\phi}$ 上，根模比为
$$
 \exp\left(-2\Re\operatorname{arsinh}\frac{1+w}{2\sqrt z}\right).
$$
实部至少为 $\operatorname{arsinh}(1/(2\sqrt z))+c x/\sqrt z$，由在 $w=0$ 处的一次展开即得。次根振幅相对主根正实振幅有界。若 $\tau/\log k\to\infty$，次根不足以改变主项符号。若 $\tau=O(\log k)$，则对系数的相对贡献为 $O(\exp(-\tau-c'\tau x))$，可直接将此模界乘上主弧高斯界积分。失效要求
$$
 1/(kx)\ll \exp(-\tau-c'\tau x)
 \ll(\log k)/k\cdot\exp(-c'' x\log k).
$$
所以 $x\log k$ 必在正紧区间内。这就是主证明要保留的区域。

## 2. 更长模式，方差尺度有界

以下 $p\ge3$。由[密度页](density-shape.md)式 (1)，当 $x\to0$ 时
$$
 \mu=2+O(1),\qquad
 V\asymp x+\min(v,v^{-1/2}),\qquad
 \mu-2=O(x+v)\quad(v\le1). \tag{2}
$$
因为 $b=(p-2)/2-m$ 在小 $x$ 处与零隔开。若 $v\to\infty$，则
$k/\sqrt v=\tau/x^{\ell/2}\gg\log k$，故 $M$ 不会有界。若 $M$ 有界，只剩 $x+v=O(1/k)$，$j$ 有界。反过来 $j$ 有界时也有 $x+v=O(1/k)$，由 $\mu-2\ge t+c(1-e)$ 得到。

对任意固定余量 $j$，(1) 给出相对误差一致的公式
$$
 b_{n,k}=(1+O_j(1/k))[u^j]\exp(2ku+kzu^\ell). \tag{3}
$$
对于恰有 $i$ 个双格的项，$i\le j/\ell$。其二项式因子为 $k^i/i!(1+O_j(1/k))$，其余由 $(1-u)^{-k-O(1)} S(u)^{k+O_j(1)}$ 提取，首项为 $(2k)^{j-\ell i}/(j-\ell i)!$。额外的 $xT_{k+\rho}$ 对每个允许的 $i$ 都少一次 $k$。正项相加保留相对误差，与 $z$ 的大小无关。

* $\ell=1$ 时 (3) 的系数为 $(k(2+z))^j/j!$。$\ell\ge3$ 时，$z/k^{\ell-1}\to0$，只需 $(2k)^j/j!$。两者都给出第 1 节的严格极限。
* $\ell=2$ 时，系数为 $(kz)^{j/2} E_j(2\sqrt{k/z})$，其中 $E_j$ 见[三位模式证明](hermite.md)。分别取奇偶子列，$E_{2m+i}(a)$ 是 $1/m!$ 与 $a^{2m+i}/(2m+i)!$ 的卷积，$i=0,1$。对 $a>0$ 两列都严格对数凹。例如将两个下三角 Toeplitz 矩阵相乘，二阶子式的 Cauchy–Binet 展开各项非负，其中取一侧对角线对应的项严格为正。$a\to0$ 时先除去 $a^i$，得到 $1/m!$。$a\to\infty$ 时除去 $a^j$，得到 $1/j!$。故步长 2 的相邻乘积比对全部 $a>0$ 与 1 有正间隔，固定的 $j$ 使两邻列把 $k$ 换为 $k\pm1$ 只带来 $O_j(1/k)$ 的相对误差。

所有这些情形都有 $G\to\infty$。

## 3. 更长模式，方差尺度趋于无穷

沿子列只需考察 $M\to\infty$。主根在固定小角上给出
$$
 \log R_+=-\mu^2/M+O(M^{-2}). \tag{4}
$$
这里对固定 $i\ge2$ 有 $D^i\log P=O_i(V)$，归一化振幅的固定阶导数有界。验证时，$v$ 有界可用 $h_+(S,v)$ 在 $S=1$ 附近的解析性，$v\to0$ 时去掉 $2\log x$ 后余项为 $O(x+v)$。$v\to\infty$ 时写成
$$
 h_+=\sqrt v\exp\!\left(\operatorname{arsinh}(S/(2\sqrt v))\right),
$$
去掉线性对数项后余项为 $O(x+v^{-1/2})$。这些界在 $\log x$ 的固定小复圆盘上成立，代入 (2) 即得导数界。由相位二阶下降和小角内的 Taylor 展开，三列的共同中心圆直接给出 (4)，计算和[三位模式](hermite.md)式 (6) 相同。次根在小弧上相对上界为 $O(\exp(-c k\min(1,v^{-1/2})))$。对 $v$ 有界这是固定谱隙，对 $v\to\infty$ 用上式和 $k/\sqrt v\gg\log k$。

以下说明远弧和可能的第二个峰。各处上界均相对于主根在正实点的值，主弧积分还有 $M^{-1/2}$ 的因子。

1. 当 $kx/\log M\to\infty$，小弧以外由原非负系数表示中 $(1-x)^{-k-d-1}$ 的模界 $O(\exp(-c kx))$ 即可，故 (4) 对完整比值成立。若 $kx=O(\log M)$，则 $v\gg x$ 且 $v/x\to\infty$，因为 $M\gg\log M$。对 $\ell\ge3$，反而有
$$
 v/x=z x^{\ell-1}\ll k^2 x^2/\log^2 k=O(1)
$$
（$M=O(k)$），因此只需处理 $\ell=1,2$。若 $\ell=2$ 且 $v\to\infty$，又有 $kx=\tau\sqrt v\gg\log k$，已由第一种情形覆盖。以上划分均可通过取子列使用。

2. 设 $v$ 有界。考察与 $e^{i\ell\phi}=1$ 隔开的角度。若 $v\to0$，则 $v/x\to\infty$，沿整圆的主根为 $1+v e^{i\ell\phi}+o(v)$，相对正实时有 $\exp(-c kv)$ 的损失，另一根为 $O(v)$。若 $v$ 有正下界，则两根的模都与正实主根有固定相对间隔。因为在 $x=0$ 的极限中，根 $h$ 满足 $h^2=h+v e^{i\ell\phi}$，三角不等式取等且模达到 $h_+(1,v)$ 时只能是正实根和 $e^{i\ell\phi}=1$。由紧性及 (1) 中 $T_j$ 的有限和，根即使重合也至多损失一个多项式因子。这里 $kv\asymp M$。对 $\ell=1$，这已覆盖全部远弧。对 $\ell=2$，还要合并负实轴的弧，见第 4 节。

3. 若 $\ell=1,\ v\to\infty$，取角度 $-\pi\le\phi\le\pi$。两根除去 $\pm\sqrt{v}e^{i\phi/2}$ 后，对数实部为
$$
 \pm\frac{\cos(\phi/2)}{2\sqrt v}
       +O((x+1/v)/\sqrt v).
$$
固定小角以外，比正实主根少至少 $c/\sqrt v$，相对贡献小于任意 $k$ 的负幂。归一化振幅有界，因为两根在此尺度上始终隔开。故 (4) 仍成立。

## 4. 六位模式的两个峰为何不会相互抵消

这里 $\ell=2$，$v$ 有界，$v/x\to\infty$，$kx=O(\log M)$。在正负实轴附近用 $w=xe^{i\phi}$ 和 $-w$ 配对。令 $\omega=v e^{2i\phi}$，暂把 $s$ 和 $\omega$ 当作独立复变量。记
$$
 B(s,\omega)=\frac{h_+(S(s),\omega)}{1-s},\qquad
 C(s,\omega)=\frac{h_+^{\rho-\epsilon}}{(1-s)^{d+1}}
  \frac{h_+}{h_+-h_-}(1+\epsilon s h_+).
$$
因此主项为 $w^{2k+\rho+d}C(w,\omega)B(w,\omega)^k$。令
$$
 L=\log(B(w,\omega)/B(-w,\omega)),\qquad
 R=C(-w,\omega)/C(w,\omega),\quad \delta=(-1)^{n-\rho-d}.
$$
对同一行的 $k+i$ 列，$i=0,\pm1$，配对主弧后只需把振幅再乘上
$$
 Q_i(\phi)=1+\delta R\exp(-(k+i)L).
$$
关键是 $\delta$ 与列无关，因为最低次数以 **2** 为步长移动。在小弧上
$$
 L=2w(1+(1+4\omega)^{-1/2})+O(x^2),\qquad R=1+O(x),
$$
所以 $\Re L\ge c x$，所有固定阶角导数也有 $O_j(x)$ 的界（对 $R$ 取 $R-1$）。$Q_0(0)$ 在正号时与 1 同阶，负号时与 $\min(1,kx)$ 同阶，后一结论由 $R=1+O(x)$ 和 $k\to\infty$ 得出。

把 $Q_i$ 除以 $Q_0(0)$。所得函数的固定阶角导数一致有界，且可以写成
$$
 Q_i(\phi)/Q_0(0)=Q_0(\phi)/Q_0(0)+i R_1(\phi)+O(k^{-2}),\qquad
 R_1^{(j)}=O_j(k^{-1}).
$$
确实，$i$ 的一、二阶展开分别带一个、两个 $O(x)$ 因子。再乘 $e^{-ckx}$ 和固定次的 $1+kx$，除以 $\min(1,kx)$，即得所需界。主弧三列的共同振幅在零角归一化为 1。一阶关于 $i$ 的扰动在二阶差分中消失，与相位的一阶项相乘的积分为 $O(1/(kM))$，因为高斯的一次矩为零。故配对后 (4) 仍然成立。

若 $kx\to0$，远弧也要先配对再相对估计，以免 $Q_0(0)$ 很小。在 (1) 除去最低幂，保持 $\omega$ 不变，将其余函数在 $s=w,-w$ 作差。第 3 节第 2 项的严格模损失对 $|s|\le x$ 仍成立，因为 $x=o(v)$。在 $v\to0$ 时两根分离，直接微分一次，额外代价为 $O(k)$。在 $v$ 有正下界时可用 Cauchy 估计，取 $|s|\le 2x$ 的弧界或利用严格谱隙把圆盘扩大到固定小半径。差值因此带 $O(kx)$ 因子，乘上原指数小界（$v$ 有正下界时允许额外固定次 $k$ 因子）。中心弧次根的差亦然，$v\to0$ 时其导数由 $h_-= -\omega/h_+$ 直接控制。于是所有误差均允许约去 $Q_0(0)$。这证明了 (4) 对完整比值成立。

## 5. 恰好在目标等于极限时

由 (4)，$G_{n,k}=H(1+O(1/M))$。当 $V\to0$ 时 $G\to\infty$。否则取子列使 $V$ 有正下界，则 $v$ 留在正紧区间，$e$ 也与 0 和 1 隔开。按[密度函数证明](density-shape.md)第 2 节，
$$
 \mu^2-\eta V\ge F(0,e)+c_0 x
$$
且 $c_0>0$。若 $p\le13$ 或 $\eta<h_p$，第一项有严格正下界，故最终严格安全。剩下 $p\ge14,\ \eta=h_p$。此时 $\ell\ge12$，$x=(v/z)^{1/\ell}\gg1/k$ 且 $kx\to\infty$。因此第二项严格压过 $O(1/M)=O(1/k)$ 的误差。至此，更长模式的整个高分端都已排除。
