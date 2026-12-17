# 为什么短模式一侧由方向 IV 决定

固定最小参数 $P\ge1$，使用[四方向](density.md)与[单长度权重定理](activity.md)的记号。令 $k_o$ 为首个不小于 $K$ 的奇数。对于 $\eta\to0$，本页比较任意**固定有限组** $p\ge P$（含 $P$）的全部方向。无界 $p$ 在[一致性证明](envelope-finite.md)另行处理。

## 1. 结论与长度的比较

设 $S_K(\eta)$ 是 $p=P$、方向 IV 的临界权重。由[单长度定理](activity.md)式 (2) 至 (4) 或[三位定理](hermite.md)计算。当 $K\to\infty,\ 0\le\eta=o(1)$ 时，有限组中最低的临界权重总是 $S_K(\eta)$，只有 $p=P$、方向 IV、第 $k_o$ 列能在此取等，只有一至两个相邻串长。每个 $z>S_K(\eta)$ 都有严格反例。

先说明为何可以让目标移动。对固定 $p$，取 $0\le\eta\le h_p/2$。在[高分端](activity-edge.md)第 5 节，$F(0,e)$ 有一致的正下界，接近 1 的低分端也有固定余量。[临界区](activity-saddle.md)中的 $H_0-\eta\ge H_0/2$，定位、导数界、取整误差及同奇偶类的严格次序在该区间一致。$p=1$ 的增长余量由 $H>1$ 一致排除，有界余量的根在 $1/k=0$ 时与 $\eta$ 无关且为单根，故[三位定理](hermite.md)的隐函数论证也一致。因此单长度定理在这里可用。有限组取这些区间的交集即可。

若 $P=1$，三位模式的端点为线性量级，所有更长的固定模式为 $K^2/\log^2 K$ 量级。若 $P\ge2$，用 $A_p(x)=\sum_{i=1}^p x^{i-p/2}$。因 $A_{p+1}=x^{-1/2}A_p+x^{(p+1)/2}>A_p$，且 $A_{p+1}$ 的最小值在内部取到，$a_p=\inf A_p$ 严格递增，包括 $a_2=1$。所以最早取等的参数必为 $P$。下面写 $p=P$。

## 2. 三位模式

[三位公式](hermite.md)的 $\theta_0<\theta_1$（见[隔离检查](verify_hermite.py)），只需比较 III 与 IV。二者都取 $k=k_o$、余量 $m=7$。在该页 (3) 中令 $q=1/k$，把 $d$ 从 0 换成 1，在 $q=0$ 处 $\partial_q F_h$ 的增量为
$$
 \sum_{j+2v=m_h}\frac{v a^j}{j!\,v!}
 =\frac{m_h E_{m_h}-a E'_{m_h}}2.
$$
所以 $\partial_q J_m$ 的增量为 $mJ_m-a\partial_a J_m/2$，目标项 $-\eta q F_0^2/(1+q)$ 的一阶变化两边相同。由该页 (4)，IV 的截距减去 III 的截距恰为 $-1/(4a_0^2)=-\theta_0<0$。因此 IV 先取等，串长为 $(3k_o+9)/2$。

## 3. 四位及更长模式的方向差

使用[两根插值](activity-saddle.md)第 2 节的 $H_0,\mu_0,V_0,A=A_p,\tau=k/\sqrt z,\xi,t_0(k),H_1,B,N$ 和二阶对数差分 $M,S$。为免混淆，$M,S$ 只在本节表示该插值中的量。只比较有资格失效的奇偶类，符号参数固定为 $-1$。对方向 $c=(\epsilon,\rho,d)$，把实数串长坐标改为
$$
 n=k\mu_0(x)+m_c(x),\qquad m_c(x)=\epsilon+\rho p/2+d/(1-x).
$$
这等价于在该页积分 (3) 中再乘 $\exp(-\mathrm i m_c\phi)$。它是精确的实参数插值，整数位置仍给出原系数比。变动 $n$ 只改系数积分的相位，所有零角公共因子都在三列中消去。在 $\xi$ 的固定临界邻域内，$|\tau-t_0(k)|\le2$，置
$$
 F_c=\log\frac{S_c}{\Delta_k-M_c},\qquad \Delta_k=\log(1-\eta/(k+1)).
$$
同一 $k,x,z$ 下比较（奇偶符号独立固定），有
$$
 F_c-F_{\rm III}
 =\frac1k\left(\frac{d H_0}{H_0-\eta}
               -\rho\tau A-\frac{2\epsilon\tau}{x^{p/2}}\right)
    +O((\log k)^C/k^2). \tag{1}
$$
以下证明也给出对 $\xi$ 作一次微分后的同类误差界。

**振幅的比较。** 令 $w=x e^{\mathrm i\phi}$，$y=\sqrt{kV_0}\phi$。相对于 III，把 $e^{-2\rho H_1(x)}$ 也分配给负根，再给两根同乘一个与列偏移 $j$ 无关的正因子。于是 $\sigma=\pm1$ 的被积函数只需多乘
$$
 \begin{aligned}
 U_c&=\frac{(N_c/N_{\rm III})(w)}{(N_c/N_{\rm III})(x)}
               e^{-\mathrm i m_c\phi},\\
 W_{c,\sigma}&=e^{\sigma\rho H_1(w)}
          \big(1+\sigma\epsilon e^{-\sigma H_1(w)}/B(w)\big).
 \end{aligned}
$$
这里 $\log U_c=-d V_0\phi^2/2+O((\log k)^C|\phi|^3)$，线性项由 $m_c$ 抵消。$W_{c,\sigma}-1$ 以及固定阶角导数都是 $O((\log k)^C/k)$。临界区的高斯展开可以再多取任意固定阶，余项及其 $\xi$ 导数均仅有对数幂损失，理由与[两根插值](activity-saddle.md)中 (4) 后相同。特别地，把 $W_{c,\sigma}(x)$ 提出后，三列各根的积分相对 III 的比值都是
$$
 1-\frac d{2k}+O((\log k)^C/k^2).
$$
因为 $\log U_c$ 的第一项为 $-d y^2/(2k)$，其余至三次的非零项乘高斯后为奇函数。故每列的负根与正根之比受到同一相对修正，对数增量为
$$
 \log\frac{W_{c,-}(x)}{W_{c,+}(x)}+O((\log k)^C/k^2)
 =-\frac{\rho\tau A+2\epsilon\tau/x^{p/2}}{k}
      +O((\log k)^C/k^2).
$$
这些比值均为 $O((\log k)^C/k)$。$S$ 是左右两列的 $\log(1+r_j)$ 之和减去中心两倍的 $\log(1-r_0)$，$r_j$ 是各列负根贡献的相对大小。线性部分为正项之和，共同对数扰动在 $\log S$ 上的一阶系数为 $1+O((\log k)^C/k)$。因此 $\log S_c-\log S_{\rm III}$ 也是上式。

**主根二阶差。** 还需
$$
 M_c-M_{\rm III}=d H_0/k^2+O((\log k)^C/k^3). \tag{2}
$$
为核对系数，把提出 $W_{c,+}(x)$ 后的新增振幅按 $k^{-1/2}$ 展开，二次项为 $-d y^2/2$，从三次起的项与 $j$ 无关。原被积函数的 $j$ 依赖全在
$$
 \exp\big(j[\log(P_0(w)/P_0(x))+H_1(w)-H_1(x)]\big).
$$
其一次项中关于 $j$ 的部分为 $\mathrm i j\mu_0 y/\sqrt{V_0}$，二次项中关于 $j^2$ 的部分为 $-j^2 H_0 y^2/2$。在两个积分的对数之差中，至四次唯一能留下 $j^2$ 的是这两个二次项的高斯协方差
$$
 \frac{d j^2 H_0}{4}\left(\mathbb E[y^4]-(\mathbb E[y^2])^2\right)
 =d j^2 H_0/2 .
$$
这里期望取标准正态。一次项积分为零，三次及以上的新增项在四次内只能产生关于 $j$ 的一次或常数项。五次积分仍为零，二阶差分即得 (2)。因 $\Delta_k-M_{\rm III}=(H_0-\eta)(1+O((\log k)^C/k))/k$，(1) 得证。

## 4. 离散比较与端点的变化速度

$\xi$ 的局部最大点落在共同邻域的内部。整数 $n$ 在 $\xi$ 坐标的格距为 $O((\log k)/k)$，由二阶导数界，取整使每个最大值损失至多 $O((\log k)^C/k^2)$。这也适用于上面重新对齐的坐标，因为 $m_c$ 及其导数至多是对数幂。这里用实数最大值比较大小，精确的两个候选整数仍按[原单长度定理](activity.md)选取。

在 $k_o$，(1) 给出 IV 对 II、III 的严格优势，至少为 $(1-o(1))/k_o$。方向 I 要另比相邻的偶数。记 $k=K$，固定 $x,z$，由[两根插值](activity-saddle.md) (5) 的导数界及 $\tau=k/\sqrt z$，
$$
 F_{\rm III}(k+1,x,z)-F_{\rm III}(k,x,z)
 =\frac{1-\tau A(x)}k+O((\log k)^C/k^2).
$$
这里把 $F$ 写成 $x,z$ 的函数，当 $p=2$ 时 $\xi=x\log k$ 的变化也已计入。若 $K$ 偶，则 IV 在 $k+1$ 的值减 I 在 $k$ 的值等于
$$
 \frac{1+H_0/(H_0-\eta)+2\tau/x^{p/2}}k+O((\log k)^C/k^2)>0.
$$
若 $K$ 奇，IV 在 $k$ 的值减 I 在 $k+1$ 的值时，分子中的 1 换成 $2\tau A-1$，仍严格为正。这些逐点比较在 IV 临界权重下成立，因相邻两列的 $\tau-t_0$ 都趋于零。对手的最大点仍在共同临界区，取整误差小于上述差距，所以对手尚未达到其局部根。各方向的首个合格列以后的次序由单长度定理保证。这就证明第 1 节。

**关于目标的导数。** 以下每个导数界在候选根切换时均指两侧界。串长坐标固定时，$\partial_\eta F_c=1/((k+1-\eta)(\Delta_k-M_c))$，$\partial_\tau F_c=-A+o(1)$。由 $S_K=(k_o/\tau)^2$ 得
$$
 -\frac{d}{d\eta}\log S_K(\eta)=
 \begin{cases}
 (D_0/\theta_0+o(1))/K,&P=1,\\
 (1+o(1))/(2\log^2 K),&P=2,\\
 (2+o(1))/(H_0(x_P)\log K),&P\ge3,
 \end{cases} \tag{3}
$$
其中 $D_0=E_7(a_0)^2/(2a_0^3\partial_a J_7(a_0,0))>0$，第一行直接来自[三位定理](hermite.md)第 6 节。第二行用 $x\log k\to1$，故 $H_0\sim4\log k$。这些式子对 $\eta=o(1)$ 一致。每个点附近端点是有限条光滑根的最小值，因而连续且局部 Lipschitz，可逐段或用几乎处处导数积分。
