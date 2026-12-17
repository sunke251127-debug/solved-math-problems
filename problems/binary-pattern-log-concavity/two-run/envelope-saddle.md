# 模式长度、列号和权重同时增长的系数估计

本页为[统一极值定理](envelope.md)补上一个一致性步骤。$p$ 和 $k$ 可以以任意相对速度趋于无穷。不能先把 $p$ 固定再对单独的极限取最小值。

## 1. 全支撑上的结论

用[密度页](density-shape.md)的 $P(x),\lambda,\nu,\mu,V,H,D$，以及[正根振幅](density-onset.md)
$$
 A(x)=\frac{x^\epsilon}{1-x}\left(\frac{x}{1-x}\right)^d
       \lambda^\rho\frac{\lambda+\epsilon}{\lambda-\nu}.
$$
这里 $P(x)$ 是生成函数比，最短允许模式的参数 $P$ 不参与本页的估计。设 $p,k\to\infty$，$1\le z\le C k^2/\log^2 k$，$C$ 为任意固定常数。对每个 $b_{n,k}>0$，由 $\mu(x)=n/k$ 定义 $0\le x<1$，在 $x=0$ 时约定 $1/H=0$。则在全部四种方向及全部这些参数上一致有
$$
 \boxed{\quad G_{n,k}>0,\qquad \frac8{G_{n,k}}=\frac8{H(x,z)}+o(1).\quad} \tag{1}
$$
第一式指充分大时。$x$ 的存在唯一性来自 $V>0,\ \mu(0^+)=2$ 及[支撑公式](activity-edge.md) (1)。以下的 $O(L^C)$ 允许指数逐行改变，$L=\log k$。只需对每个趋于无穷的序列证明 (1)，必要时再取子列。

## 2. 两根分离与公共积分圆

写
$$
 T=(1-x)^{-1},\quad W=1+x+\cdots+x^{p-1},\quad
 a=\frac{z x^{p-2}}{W^2},\quad e=(1+4a)^{-1/2},\qquad
 \lambda=xW\,\frac{1+\sqrt{1+4a}}2 .
$$
因为 $\sum_{i=1}^p x^{i-p/2}\ge\lfloor p/2\rfloor$，有
$$
 a\le z/\lfloor p/2\rfloor^2,\qquad \frac{ke}{L}\longrightarrow\infty. \tag{2}
$$
对 $i=-1,0,1$ 提取 $b_{n,k+i}$ 时使用同一个圆 $w=xe^{\mathrm i\phi}$，$x>0$。除以 $A(x)P(x)^{k+i}x^{-n}$，主根在小弧内给出
$$
 \frac1{2\pi}\int
 \exp\left(k[\log(P(w)/P(x))-\mathrm i\mu\phi]\right)
 \frac{A(w)}{A(x)}\left(\frac{P(w)}{P(x)}\right)^i\,d\phi . \tag{3}
$$
外弧始终对两根合成的原生成函数估计。去掉其中 $(1-w)^{-k-i-d-1}$ 后系数非负，正实点总值至多是主根值的两倍，故相对模上界为
$$
 2\left(1+4xT^2\sin^2(\phi/2)\right)^{-(k+i+d+1)/2}. \tag{4}
$$

分两段说明局部复界。$\log x$ 的复增量写成 $s/T$（$x\ge1/2$）或 $s$（$x\le1/2$）。先取 $|s|\le c/L$，$c>0$ 足够小。

**$x\ge1/2$。** 设 $\sigma=p/T$。截断等比和满足 $W(x\exp(s/T))/W(x)=1+O(|s|)$。例如把求和下标 $j$ 按 $x^j$ 归一化，截断只会减小递增函数 $j\exp(cj/T)/T$ 的均值，而未截断的均值一致有界。几何分母的相对变化也有同样的界。若 $\sigma\le C_0 L$，缩小 $c$ 保证 $a(w)/a(x)$ 充分接近 1。若 $\sigma>C_0 L$，则 $|a(w)|\ll k^2\exp(-\sigma/2)$。可以先把 $C_0$ 取为足够大的绝对常数。这两种情况下平方根解析，$1+4a(w)$ 的模与 $1+4a(x)$ 同阶，且 $e(w)/e(x)$ 充分接近 1。由
$$
 \frac{\nu(w)}{\lambda(w)}=-\frac{1-e(w)}{1+e(w)}
$$
有模比 $\le\exp(-c_1 e(x))$。$P(w)/P(x), A(w)/A(x)$ 及其倒数一致有界，负根振幅除以 $A(x)$ 一致有界。于是固定阶的归一化对数导数均为 $O(L^C)$，且由[导数式](density-shape.md) (1)
$$
 1\ll \mu/T\ll L,\qquad x\le V/T^2\ll L^2.
$$

**$k^{-1/3}\le x\le1/2$。** 若 $p\le C_0 L$，$a$ 的相对变化仍可任意限制。若 $p>C_0 L$，则 $|a(w)|\ll k^2 x^{p-2}\exp(cp/L)$，并可令 $p^j |a(w)|=O_j(x k^{-10})$ 对各固定 $j$ 成立。$W$ 及其倒数有界。两根分离与振幅界同上。对充分大的 $p$，有
$$
 2\le\mu\ll L,\qquad
 V\asymp x+p^2\min(a,a^{-1/2}),\qquad |V(w)|\ll V(x).
$$
事实上[密度页](density-shape.md) (1) 的 $m,w$（均值与方差）在这里均为 $O(x)$，$b\asymp p$，$f=4a/(1+4a)^{3/2}$。同一显式式子给出复上界，$a$ 极小时只需把含它的项吸收进 $O(x)$。因此 $\log P$ 的 $j\ge2$ 阶导数为 $O_j(VL^{C_j})$。

## 3. 从小弧得到比值

在上面两段分别取 $b=T,1$ 作为角度的缩放因子，记 $V_b=V/b^2$。$V_b\ll L^2$，$kV_b\gg k^{2/3}$。在 $|b\phi|\le L^{-C_2}$ 内，由三阶导数界，(3) 的指数实部不超过 $-kV\phi^2/4$，只需取 $C_2$ 足够大。负根在这个弧内的积分相对主积分为 $O(\exp(-c_2 k e))$，由 (2) 小于任意固定负幂。外部用 (4)，其积分在第一段为 $O(T^{-1}\exp(-c_3 k/L^{2C_2}))$，在第二段为 $O(\exp(-c_3 kx/L^{2C_2}))$。第一段把角度乘 $T$ 后保留两个可积的分母幂即可。这一宽度因子保证 $n/k$ 即使增长特别快也无影响。

令 $s=\sqrt{kV}\phi$。在 $|s|\le(kV_b)^{1/12}$ 中，去掉 $\exp(-s^2/2)$，按 $h=(kV_b)^{-1/2}$ 展开。具体地，把 $b\phi$ 换为 $s h$，主相位中 $k$ 换为 $1/(V_b h^2)$，线性与二次项去掉后关于 $h$ 解析。上述复界允许在半径 $c_4(1+|s|)^{-3}L^{-C_3}$ 上作 Cauchy 估计。故取到 $h^{2j-1}$ 后，积分的相对余项为 $O_j(L^{C_j}h^{2j})$，因为高斯各矩有限，区间以外的尾项指数小，奇次项积分为零。到 $h^2$ 阶，唯一关于列偏移 $i$ 的二次项为 $-i^2\mu^2 s^2/(2kV)$。归一化因子在比值中消掉，作对数二阶差分得
$$
 \log\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}
 =-\frac{\mu^2}{kV}+O\left(\frac{L^C}{(kV_b)^2}\right). \tag{5}
$$
故 $G=H(1+O(L^C/(kV_b)))$ 且 $1/H\ll L^2$，得 (1)。

**剩余的小半径。** 若 $0<x<k^{-1/3}$，因 $p\to\infty$，在 $|\log(w/x)|\le c$ 内 $p^j|a(w)|=O_{j,N}(x k^{-N})$ 对每个固定 $j,N$ 都成立。因而 $\mu-2\sim2x,\ V\sim2x$，相位的二阶以上各固定阶导数均为 $O_j(x)$。若 $kx\to\infty$，同一论证可用固定小角，(4) 的外部积分为 $O(\exp(-c_5 kx))$，(5) 余项为 $O((kx)^{-2})$，所以 $G\to\infty$。若 $kx$ 有界（含 $x=0$），则 $j=n-2k-\rho-d$ 有界。固定 $j\ge0$ 后，当 $p>j+4$ 时，[支撑公式](activity-edge.md) (1) 中提取该项及相邻两列用不到任何 $z$ 项。故 $b_{n,k}\sim (2k)^j/j!$。相邻乘积比趋于 $j(j-1)/((j+1)(j+2))<1$，$j<2$ 时右邻列为零，仍有 $G\to\infty$。这完成全部支撑上的证明。

## 4. 触点附近的精细展开

以下用 $M\ge8$ 表示水平参数，用 $\ell=\log z,\ y=n/k$，写 $\mathcal H(y,\ell)=H(x,z)$，其中 $\mu(x,z)=y$。令 $M\to\infty$，$\log k\ge c M$，且按[小间隙证明](envelope-series.md)的变量，$Y,g,v$ 都趋于 1。这里允许用 $M=8/H$ 标记当前点。本节只用这些局部条件，无需第 1 节对 $z$ 的上界。下式在该点及其 $(y,\ell)$ 的充分小的 $M^{-C_0}$ 邻域上一致成立，
$$
 G_{n,k}=\mathcal H(y,\ell)+\frac{\mathcal C(y,\ell)}k+
                 \frac{\mathcal E(y,\ell)}{k^2}+O(M^C/k^3). \tag{6}
$$
系数及所需的任意固定阶导数有 $O(M^C)$ 界。对固定的 $n,k$，余项关于 $\ell$ 的一阶导数也有同类界。紧集内的固定模式、内部触点可直接取常数界。

给出参数一致性的细节。这里 $p\asymp M^2,\ T\asymp M,\ a\asymp M^{-1},\ \mu\asymp M,\ V\asymp M^3$。不再用 $\log k$ 估计导数，因为 $k$ 可能任意大。在 $|\Delta\log x|,|\Delta\ell|\le c M^{-2}$ 上，$W$、$1-x$、$a$ 的相对变化可任意限制。正根的对数、归一化振幅和固定阶导数都至多多项式增长，根模比为 $O(1/M)$。由于 $\partial_{\log x}\mu=V$，鞍点关于 $(y,\ell)$ 在半径 $M^{-C_0}$ 的复圆盘内有解析延拓，导数亦有多项式界。确切地，先选 $M^{-b}$ 小圆使 $\partial_{\log x}\mu$ 的变化小于中心值的一半，再缩小参数圆盘，使中心误差小于 $V M^{-b}/4$，用线性近似与 Rouché 定理即可。指数 $b,C_0$ 可按需要增大。

在移动的复鞍点上取同一参数角 $\phi$，内弧宽 $M^{-b'}$，$b'$ 充分大，由二阶实部下降重复第 3 节的展开。高斯矩对复二次系数连续解析延拓，实部有同阶下界。外弧将系数多项式按模估计，角度变化小于内弧宽的一半，(4) 仍给出 $\exp(-c k M^{-b''})$ 的损失。正实归一化值与复归一化值之比至多为 $\exp(O(k M^C(|\Delta\ell|+|\Delta\log x|)))$，再增大 $C_0$ 即可吸收。这里积分求原系数时 $n,k$ 为整数，取 $\ell$ 的复扰动且固定 $y$ 即可。系数函数本身的 $y$ 导数只对鞍点展开中的显式表达式求。任意固定次 $M$ 的幂都可被 $\exp(c M)$ 吸收，故上述展开到任意固定阶都有所需余项。用 Cauchy 估计对 $\ell$ 求导，至多多损失 $M$ 的固定次幂。

展开中的一阶系数与[有限长度页](density-onset.md) (3) 相同，
$$
 \mathcal C=H-H^2/2-(\mathcal D^2-\mathcal D)
 \left(\log A-\tfrac12\log(V/\mu)\right),\qquad
 \mathcal D=-(\mu/V)D .
$$
也可在每列自己的鞍点上取对数。首项 $k\log P-n\log x$ 对 $k$ 的二阶导数为 $-H/k$，零阶振幅去掉与 $k$ 无关项后为括号内的量。固定 $n$ 的 $k\partial_k$ 等于 $\mathcal D$。把单列的光滑展开取到 $k^{-3}$，再作二阶差分并还原 $G$ 即得 (6)，无须对离散余项求差分以外的导数。

特别地，取 $p=p_c(M)+O(1)$ 的触点及方向 I，由[有限长度公式](density-onset.md) (4)、(5) 得
$$
 \mathcal C_*=-\tfrac12+O(M^{-1}),\quad
 \mathcal H_{yy}\sim16/M^3,\quad
 \mathcal H_\ell\sim-8/M^2 . \tag{7}
$$
确实 $\mu=M+O(1)$，$V=M^3/8+O(M^2)$，$b=M^2/8+O(M)$（密度页的 $b$），$1-e=4/M+O(M^{-2})$。于是 $D^2V=M^7/128+O(M^6)$，$H D^2 V/(2 V^2)=2+O(1/M)$，$D^2\log A=O(V)$。最后沿 $l(p,M)$ 微分 $H=8/M$，用 $l_M=1+O(1/M)$。同样的等价式在 $Y\to1$ 仍成立，此时首式的余项可取 $o(1)$。这些导数的倒数上界保证局部最小点和等高曲线的隐函数也可以在 $M^{-C}$ 量级的邻域内使用。
