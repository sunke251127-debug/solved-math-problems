# 逐列比较的低列、中间列与长串

[四方向记号](01-zeta2.md) · [逐列端点](03-column.md) · [其余高列](03-column-high.md)

设 $p\ge24,\ v=1/p,\ \lambda=z/p^2,\ u=(n-\epsilon)/p,\ r=k+\rho,\ s=k+d$。本页的目标是
$$
 R=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}<
 \frac{s}{s+1}\frac{A_{r-1}A_{r+1}}{A_r^2},                 \tag{1}
$$
即 $G>g_k$。$A_i=P_i+\epsilon v P_{i-1}$，$P_0=P_1=1,\ P_{-1}=0,\ P_{i+2}=P_{i+1}+\lambda P_i$。这里 $A_i$ 已除去 $p^i$。相邻行有零时 (1) 立即成立。

## 1　低列 $1\le k\le10$

本节取 $0\le\lambda\le1.14+10.25v$。[整数程序](column_small.py)同时使用长度、权重、格距三个变量
$$
 u=c+x,\quad v=w/24,\quad
 \lambda=y(2736+1025w)/2400,\qquad 0\le y,w\le1 .
$$
对 $u\le1$，三行都是基本模式的二项式行。$m=r+s$ 时比值不超过
$$
 \frac{m(m-1)}{(m+1)(m+2)}
 \frac{(p+\epsilon-m)(p+\epsilon-m-1)}{(p+\epsilon-m+1)(p+\epsilon-m+2)}
$$
因为其关于 $n$ 非减，且 $m\le21$。保留第二个因子有助于处理第 2 列。

对 $1\le c\le r$ 用 $0\le x\le1$。直接用[下降幂容斥](03-contacts.md)计算三行，$g+a\le c$，其中 $g$ 为双格数，$a$ 为容斥项。每项中的 $[x+c-a-g]_{j,v}$ 由逐个乘 $24(x+c-a-g)-iw$ 求出，余下只是公共正分母。在右端点新出现的项含有零因子。最后一片 $c=r+1,\ x\ge0$ 上所有铺砖均已出现，可沿用无截断多项式。清去正分母后 (1) 的残差关于 $x$ 最高次不超过 $2s-1$，在尾片对其各个非零系数分别查正，且常数项严格正。有限盒在每个坐标代 $t/(1+t)$ 再清分母，检验系数非负、各顶点严格正，必要时对分。判定程序见 [column_contact.py](column_contact.py)。

[完整记录](verification/column_small.txt)只留下方向 I 的 $k=3,\ c=1$。该片由[主证明](03-column.md)处理。

## 2　质量误差

以下放宽为 $\lambda\le1.57$，$r\ge11$。记 $\delta=\epsilon v$，$\Delta=A_r^2-A_{r-1}A_{r+1}=(-\lambda)^{r-1}(\delta(1+\delta)-\lambda)$。令
$$
 B_r=\lambda^{r-1}(\lambda+\delta(1+\delta))/A_r^2 .
$$
有
$$
 \frac{|\Delta|}{A_r^2}\le B_r\le2.2(0.46)^r<0.0005.            \tag{2}
$$
事实上先以 $P_r$ 替换分母中的 $A_r$。$\lambda^r/P_r^2$ 与 $\lambda^{r-1}/P_r^2$ 在本区间非减。后一项对奇数 $r$ 由次数可见。对 $r=2h$，在 $(r-1)P_r-2\lambda P_r'$ 中最高次项为 $-\lambda^h$，次高项为 $\binom{h+1}2\lambda^{h-1}$，已足以吸收。取右端 $\lambda=1.57$，用 $q=(\sqrt{1+4\lambda}-1)/(\sqrt{1+4\lambda}+1)<0.46$，则 $\lambda^r/P_r^2=(1+q)^2q^r/(1-(-q)^{r+1})^2$，给出 (2)。当 $r\ge48$ 可加强为 $B_r<1/(1000r)$。

## 3　长串的均值与 Cassini

当 $u\ge5r/2+4$，用[离散长串证明](03-discrete-long.md)的测度 $H_i,W_i$ 和下降幂 $f=f_s$，令 $D_i=W_i f$，$\widetilde R=D_{r-1}D_{r+1}/D_r^2$。此处 $D_i$ 指加权行值，与全局端点中的参考函数无关。沿用同文第 2、3 节，把 $1.399$ 换成 $1.358$。因为 $1.4-v>1.358$，指数倾斜方差上界 $i/9$、最终方差 $i/8$ 和均值导数界 $2/25$ 都保持。单格分支使用[积分改进](03-medium-grid.md)，$c=3/4$ 时
$$
 \frac{23}{25(1+3v)}\left(\frac12-\frac c3+\frac{c^2}8-\frac{c^3}{30}\right)-\frac1{10}>0.15.
$$
所以
$$
 R<\frac{s}{s+1}(1-0.15/u)\widetilde R .                     \tag{3}
$$

需把两步 Cassini 余项直接与质量残差比较。设 $M=D_r/A_r$。从[离散长串第 4 节](03-discrete-long.md)的迭代和两个初值，$\widetilde R$ 的上界为 1 加下面一项，记 $a=u-\lfloor r/2\rfloor$，
$$
 \begin{cases}
 \lambda^{r-1} f(a)\{\lambda f(a-1)-\delta D_1(a)\}/D_r^2,
     &r\text{ 奇},\\
 \lambda^{r-1} f(a)\{\delta D_1(a+1)-\lambda f(a)\}/D_r^2,
     &r\text{ 偶}.
 \end{cases}
$$
其中 $D_1(y)=(Uf)(y)+\delta f(y)$。展开后，每项除以对应质量时产生的系数都是
$$
 T=\frac{f(u-x)f(u-y)}{M^2},\qquad x,y\ge0,\quad r-1\le x+y\le r .
$$
若全把 $T$ 换成 1，所得上界表达式即 $1-\Delta/A_r^2$。

由 $M\le f(u)$ 和逐因子并集界，$u(1-T)\le rs/(1-sv/u)\le1.02rs$。另一方面，$W_r/A_r$ 的平均代价不超过 $r(1+v)/2$，故 $M\ge f(u-r(1+v)/2)$。利用 $f$ 对数凹及 $u-r(1+v)/2-sv>u/1.4$ 得
$$
 u(T-1)\le1.4s(rv+1)\exp(0.56(rv+1)).
$$
将 $u|T-1|$ 以两个正上界之和放大，再乘 (2) 的 $2.2(0.46)^r$，结果小于 $0.09$。在 $r=11$ 逐项核验，之后比较相邻比，$s\le r+1$。综上 $\widetilde R\le 1-\Delta/A_r^2+0.09/u$，由 (2)、(3) 得 (1)。[有理数核算](column_bounds.py)包含这些常数。

## 4　$11\le k\le47$ 的有限参数区间

以下只须证明 $R<0.9995\,s/(s+1)$。对于 $24\le p\le319$，直接按串长递推。在 $m=1+s-r$ 下，令
$$
 F_i=L^{m+i} W_i,\qquad F_0=L^m,\quad
 F_1=L(U+\epsilon)F_0,\quad F_i=LU F_{i-1}+z L^2 x^p F_{i-2}.
$$
此式用[原始的未归一化生成函数](01-zeta2.md)，$U=x+\cdots+x^p,\ L=x/(1-x)$。取 $[x^{n-\epsilon+1}]$，权重写成 $z=1.57p^2\theta$。记三行关于 $\theta$ 的非负系数数组为 $l_j,c_j,h_j$。[程序](column_direct.cpp)对每个 $0\le q\le r$ 检验
$$
 1999s\sum_{i+j\le q} c_i c_j>
 2000(s+1)\sum_{i+j\le q}l_i h_j .
$$
各个前缀和为正即给出 $\theta\in[0,1]$ 上严格为正，分解权重为 $1-\theta,\theta(1-\theta),\ldots,\theta^r$。$F_i$ 的权重次数至多 $\lfloor i/2\rfloor$。卷积 $U$ 用每 $p$ 项的区块前缀和与后缀和相加，$L$ 用严格前缀和，仅有非负运算。检查从右邻列可能非零的首项到 $n-\epsilon=\lfloor p(5r+8)/2\rfloor$，总计 576,855,456 个中心。分组程序另算并核对每个 $p$ 的中心数。

采用二进制有效位至少 64、最大指数至少 16384 的扩展精度，最邻近舍入，关闭融合和重排。所有非零项至少为 1，最大次数下标小于 42000，$i\le49$。逐层把总增幅用 $10^{16}$ 放大，平方后仍在正常指数内。每个非负求和按路径的最大误差再加本层舍入，每层至多 $3\cdot42000$ 次，平方和比较合计小于 $1.3\cdot10^7$ 次，故两侧相对误差分别小于 $10^{-11}$。程序要求右侧再乘 $1+10^{-8}$。

## 5　$11\le k\le47$ 的无界参数区间

对于 $p\ge320$，沿用[修正正核和联合插值](03-medium-grid.md)。变动如下。

1. 公共参考是 $0.9995\,s/(s+1)$，权重全矩形 $[0,1.57]$，无局部例外。长度 $X$ 从 $\max(1,2^{-23}\lfloor 2^{23}k/13\rfloor)$ 至 $5r/2+5$。下端 $X<1$ 的计数仍为纯二项式，因 $r+s-5>(r+s-7)/2$。$X<k/13$ 时 $n/k\le p/12$，按[短端的二项式比较](03-discrete-short.md)，取 $H\ge24(k-1)/k$，$\eta\le1.57H^2\exp[-(1-2/320)H]$。用 $\max(16(k+2)\sqrt{2k+3}\,\eta,(k+2)\exp(-H))$ 放大三行相对误差，[逐个 $k$ 通过](verification/column_bounds.txt)。
2. 联合插值改用 $V=1/320$，行截断至 9 阶，10 阶余项，梯度截断至 6 阶，7 阶余项。$l\ge10$，核的一阶与二阶性质仍由 $l^2-11l+22>0$ 保证。末阶非负非减导数按右连续版本取界即可。三行 $d\le97$。
3. 对每个归一化行要求绝对贡献和小于 6，非常数系数和余项总质量小于 $0.85$，两个梯度分子的归一化绝对系数和小于 1200，梯度商小于 1600，比值商的非常数部分小于 2。仍用单项路径不超过 10000 次舍入的估计。两乘积和系数除法的残差总误差低于 $10^{-11}$，梯度商的残差总误差低于 $10^{-9}$，用分母分别至少为 $0.15^2$ 与 $0.15$ 放大。比值的余项分子和最后比较采用 $2\cdot10^{-9}$ 余量，梯度余项分子与角差采用 $10^{-7}$。指数范围因次数更低而更宽裕。

[网格源文件](column_grid.cpp) · [两区间分组器](check_column_grid.py) · [1,838,245 个连续矩形和所有有限中心](verification/check_column_grid.txt)
