# 三模式的锐界可以在有限长度取得

固定列极限给出的值在此无法作为有限串下界。[按字面出现次数重算至长度 120](review.zh-CN.md#r8)可核对四个代表的取值。唯一性、其余中心的排除及例外列规则需以下证明。Lean 计算文中四个取值，全长排除及所有拆分的转移分别见解析证明与联合计数。[贡献与文献](../../../CONTRIBUTIONS.zh-CN.md#triple)

## 1. 定理

在长度为 $n\ge1$、末位为 1 的二进制串中统计下表三个模式的**总出现次数**。允许重叠。一次 $0111$ 中的 $011$ 和 $0111$ 都得分。令 $b_{n,k}$ 为总分恰为 $k$ 的串数。定义

$$
G=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),\qquad
\widehat G=\frac{k+1+e}{k+1}G.
$$

在每个模型中，$b_{n,k}>0$ 恰当 $0\le k\le\lfloor(3n-u)/4\rfloor$。对所有 $n\ge1$、正支撑中的 $k\ge1$，有以下**最小值**。两种缩放的取等位置相同，且各自唯一。

| 编号 | 模式 | $u$ | $e$ | $\min G$ | $\min\widehat G$ | 唯一 $(n,k)$ |
|---|---|---:|---:|---:|---:|---|
| I | $10,011,0111$ | 3 | 0 | $500025/528529$ | $500025/528529$ | $(29,2)$ |
| II | $01,100,1000$ | 2 | 0 | $5299/5808$ | $5299/5808$ | $(14,2)$ |
| III | $01,011,0111$ | 0 | 0 | $222/275$ | $222/275$ | $(12,2)$ |
| IV | $10,100,1000$ | 3 | 1 | $69/143$ | $92/143$ | $(14,2)$ |

特别地，每个有限行在正支撑内部严格对数凹。四种模型的 $\widehat G$ 在任何固定正列的极限都至少为 1，这里只有 II 的第一列极限为 $3/2$，其余都为 1。因而仅靠固定列极限选不出这些常数。作为对照，[只加一个两段模式](pattern-families.md)时，每一列的固定列极限都是该列的严格下界。

还有一个直接推广。把每个额外模式的两个指数同时交换，即将 $011,0111$ 换成 $001,0001$，或将 $100,1000$ 换成 $110,1110$，计数保持不变，因为块内交换两个游程长度保持块长和两个命中标记。更一般地，若短阈值为 $(a,b)$、长阈值为 $(a',b')$，$a+b=3$、$a'+b'=4$、$a'\ge a,\ b'\ge b$，则长命中必包含短命中。每个块长上两者各自的命中切分数只和总长有关，故联合分布也相同。这还包括额外上升模式 $001,0011$ 或 $011,0011$ 及其互补。共涵盖 16 组三模式。

## 2. 从字面计数到二阶递推

用 $X,t$ 记录长度和分数，置 $x=X,\ y=Xt,\ L=x/(1-x)$。此时 $x$ 记录长度减分数。按[四方向的块分解](pattern-families.md)，每块先得基础分 1。按第二段长为 1、2、至少 3 分类，块生成函数为

$$
Ly+Ly^2+L(1+L)y^3.
$$

记 $R$ 为任意块列的级数。于是
$$
R=(1-x)^2 T,\quad
T=\frac1{1-(2+y+y^2+y^3)x+(1+y+y^2)x^2},\quad
T_m=[x^m]T,\quad P_m=T_m-T_{m-1},
$$
负下标取零。首尾边界给出如下计数，均有 $b_{n,k}=[y^k]S_m$。第三行略去空串。

| 编号 | 原始生成函数 | $m$ | $S_m$ | $j$ |
|---|---|---:|---|---:|
| I | $LR+(R-1)/t$ | $n-k-1$ | $P_m+(1+y)P_{m-1}+y^2T_{m-1}$ | 0 |
| II | $L(1+tL)R$ | $n-k-1$ | $P_m+yT_m$ | 1 |
| III | $(1+L)R-1$ | $n-k$ | $P_m$ | 0 |
| IV | $(1+L)LR$ | $n-k-1$ | $T_m$ | 0 |

矩阵
$$
M(y)=\begin{pmatrix}1+y+y^2+y^3&y\\y^2&1\end{pmatrix}
$$
的迹与行列式正是 $T$ 分母的两个系数（忽略一次项的负号）。所以 $P_m=(M^m)_{11}$，$T_m=\sum_{i=0}^mP_i$。对 $m\ge0$，$P_m$ 的次数恰为 $3m$ 且从常数项到最高项全正，只取左上角连乘就够了。表中 $S_m$ 从常数到 $3m+j$ 也全正。结合 $m$ 的定义得到所述支撑，令
$$
\delta=3m+j-k=3n-u-4k .
$$
在长度固定时，左右邻列的 $(m,k)$ 分别变为 $(m+1,k-1),(m-1,k+1)$，$\delta$ 分别加 4、减 4。

也可将 $T$ 展开为
$$
T_m(y)=\sum_{i=0}^m\binom{m+1}{i+1} y^i H_i(y),\quad
H_0=1,\quad H_1=1+y+y^2,\quad H_{i+1}=(1+y+y^2)H_i+yH_{i-1}. \tag{1}
$$
将 $T$ 的分母写成 $(1-x)^2-y(1+y+y^2)x(1-x)-y^3x^2$ 即得。固定 $k$ 时，$[y^k]T_m$ 是关于 $m$ 至多 $k+1$ 次的多项式，首项为 $m^{k+1}/(k+1)!$。故 $[y^k]P_m$ 首项为 $m^k/k!$。代入表格得到前述固定列极限。

## 3. 两端的整系数证明

令 $c$ 为表中对应的 $\min\widehat G$，写 $b_k=b_{n,k}$。要证
$$
(k+1+e-c)b_k^2-(k+1+e)b_{k-1}b_{k+1}\ge0. \tag{2}
$$

[edges.py](triple/edges.py) 将 (2) 乘以 $c$ 的正分母，全程用整数重建两个区域的 Newton 系数。对 $D$ 次以下的多项式 $f$，只须计算从 $v_0$ 起 $D+1$ 项，即可由
$$
f(v_0+a)=\sum_{i=0}^D\Delta^i f(v_0)\binom ai
$$
判断整个整数半轴的正性。程序要求常数项严格正，其余非负。前面有限个例外点直接逐个核对。

**低列 $1\le k<256$。** 由 (1)，四行在 $m\ge1$ 时次数分别至多 $k,k,k,k+1$。对 $m\ge2$，连同两邻列，式 (2) 次数至多 $2(k+e)$。从 $\max(2,\lceil(k-j)/3\rceil)$ 开始，$k=1,2,3$ 时起点另提高到 48。所有更小的支撑点逐项检查，只在首表所列四处取等。

**高列 $k\ge256,\ 3m-k<256$。** $\delta<4$ 时右邻列为零。其余固定 $4\le\delta<256+j$，令 $k=3m+j-\delta$。对逆序多项式 $\widetilde T_m(w)=w^{3m}T_m(1/w)$，有
$$
\sum_{m\ge0}\widetilde T_m(w)x^m=
\frac{1}{1-(1+w+w^2+2w^3)x+(w^4+w^5+w^6)x^2}.
$$
右边按 $w$ 展开，第 $d$ 次系数的分母可取 $(1-x)^{d+1}$，分子次数至多 $d$。事实上，除 $1-x$ 以外每个单项式的 $x$ 次数都不超过 $w$ 次数，展开几何级数后通分即可。故 $[w^d]\widetilde T_m$ 是关于 $m\ge0$ 至多 $d$ 次的多项式，包括 $m<d$ 的位置，因为此时 $\binom{m+d-i}d$ 对 $m<i\le d$ 为零。按表代入各移位，$b_k$ 在 $m\ge2$ 时次数至多 $\delta$，两邻列相应为 $\delta\pm4$。式 (2) 在 $m\ge3$ 时次数至多 $2\delta+1$。程序从 $\lceil(256+\delta-j)/3\rceil$ 开始检查，在高列中直接把式 (2) 里的 $c$ 换成 1，得到更强的 $\widehat G>1$。这些更强的证书也用于[任意截断定理](triple-cutoffs.md)。

两端合计 526,252 个系数。还要排除无穷多个中间位置。

## 4. 中间区域

**引理。** 若 $k\ge256,\ 3m-k\ge256$，前三种模型有 $G>0.96$，第四种有 $G>0.93$。

以下证明给出所有误差项和系数运算。区间核验见 [bulk.py](triple/bulk.py)。它只用 [整数端点的区间](triple/rigorous.py)和[两个多项式表示的根式](triple/radical.py)。

### 4.1 选正半径，比较对称的两个邻项

对实数 $y>0$ 定义
$$
Q=1+y+y^2,\quad W=\sqrt{Q^2+4y},\quad
\lambda=1+\frac y2(Q+W),\quad \mu=1+\frac y2(Q-W),\qquad D=y\partial_y.
$$
$\lambda,\mu$ 是 $M$ 的特征值，$T_m=(\lambda^{m+1}-\mu^{m+1})/(yW)$。$S_m$ 的主项为 $A(y)\lambda^m$，另一项将 $W$ 换成 $-W$。依次有
$$
A=\frac1{yW}\begin{cases}
\lambda+y+y^2-(1+y)/\lambda,&\mathrm{I},\\
(1+y)\lambda-1,&\mathrm{II},\\
\lambda-1,&\mathrm{III},\\
\lambda,&\mathrm{IV}.
\end{cases}
$$

记 $h=D\log\lambda,\ v=Dh$。$h$ 从 0 严格增至 3，$v>0$ 见第 5 节的多项式或直接求导。取唯一正数 $y$ 使 $h=k/m$。置
$$
\tau=mv,\qquad s=1+h,\qquad \Gamma=\frac{h s^2}{v}.
$$
定义
$$
I_d=\sqrt{2\pi\tau}\frac{y^{k+d}b_{k+d}}{A(y)\lambda^{m-d}},
\quad I=I_0,\qquad
J=I-(I_{-1}+I_1)/2 .
$$
若能证明 $J/I\ge s^2 b/(2\tau)>0$，其中 $b\le1$，则由算术几何平均不等式和 $0\le J/I\le1$，
$$
G\ge (k+1)\big[2J/I-(J/I)^2\big]\ge
\Gamma b\left(1-\frac{s^2}{4\tau}\right). \tag{3}
$$

在圆周 $Y=ye^{i\theta}$ 上使用系数积分，公共归一化因子为 $\sqrt{\tau/(2\pi)}$。在中心弧 $|\theta|\le1/2$ 上取从正点延伸的分支。记
$$
C_0=\frac{A(Y)}{A(y)},\quad X=\log(\lambda(Y)/\lambda(y))+i\theta,\qquad
\psi=X-is\theta .
$$
于是 $I$ 的主项被积函数为 $C_0 e^{m\psi}$，$J$ 的主项再乘 $1-\cosh X$。第 4.3 节证明，对于每个 $I_d$，中心弧上的次项和外弧上的完整被积函数均有上界 $10e^{-2\tau/25}$，此处已包含幅度比，未乘公共归一化因子。

### 4.2 中心弧上的主项

在该弧上取下列上界，其中 $C<2$，$B\ge0$。
$$
|D^4\log\lambda(Y)|\le12Cv,\quad |D^3\log\lambda(Y)|\le6Bv,\quad
m_1=\frac{DA(y)}{A(y)},\quad
\left|\frac{D^2A(Y)}{2A(y)}\right|\le m_2.
$$
这里在 $Y$ 处的 $D$ 表示相应的 Euler 导数。由 Taylor 公式
$$
|m\Re\psi+\tau\theta^2/2|\le C\tau\theta^4/2,\qquad
|m\Im\psi|\le B\tau|\theta|^3,\qquad
|C_0-1-i m_1\theta|\le m_2\theta^2.
$$
令
$$
\begin{aligned}
a&=1-C/4,\qquad E=m_1^2/2+m_2,\qquad M_1=|m_1|,\\
t_0&=v/(2s),\qquad p_2=Bv/s,\qquad K=1+t_0^2/8+p_2/4,\\
r_2&=t_0^2+2p_2+t_0p_2+p_2^2/4,\qquad
R_2=\frac{s^2K^4}{12(1-s^2K^2/120)},\\
F&=r_2+2t_0M_1+M_1r_2/2+m_2K^2+(1+E/4)R_2,\qquad
H=|m_1+v/s|+F/2 .
\end{aligned}
$$
程序同时验证 $s^2K^2<120$。置 $Z=X/(is\theta)$，则 $|Z-1-it_0\theta|\le p_2\theta^2$，$|Z|\le K$，$|Z^2-1-2it_0\theta|\le r_2\theta^2$。利用 $\cosh$ 的幂级数，四次项起相邻项的模之比至多 $s^2K^2/120$。故
$$
\left|\frac{2(1-\cosh X)}{s^2\theta^2}-Z^2\right|\le R_2\theta^2.
$$
这给出 $|C_0|\le1+E\theta^2$，并且对 $U=C_0\,2(1-\cosh X)/(s^2\theta^2)$ 有
$$
|U-1-i(m_1+v/s)\theta|\le F\theta^2,\quad |\Im U|\le H|\theta|.
$$
特别地
$$
\Re(U e^{i m\Im\psi})\ge
1-F\theta^2-B^2\tau^2\theta^6/2-HB\tau\theta^4 .
$$

用 $e^{-a\tau\theta^2/2}$ 控制所有误差项。主高斯项和 $e^{m\Re\psi}$ 之差上界为 $C\tau\theta^4 e^{-a\tau\theta^2/2}/2$，而用于下界时只损失 $C\tau\theta^4 e^{-\tau\theta^2/2}/2$。对全实轴上的高斯偶次矩积分得到
$$
\begin{aligned}
I&\le 1+b_0/\tau+30\sqrt\tau e^{-2\tau/25},
&b_0&=\frac{3C}{2a^{5/2}}+\frac E{a^{3/2}},\\
\frac{2\tau J}{s^2}&\ge 1-a_0/\tau-3e^{-\tau/16}-120\tau^{3/2}e^{-2\tau/25},
&a_0&=\frac{15C}2+\frac{3F}{a^{5/2}}+\frac{105B^2}{2a^{9/2}}+\frac{15HB}{a^{7/2}} .
\end{aligned} \tag{4}
$$
其中 $3e^{-\tau/16}$ 来自 $|\theta|>1/2$ 时主高斯二阶矩的尾部，将指数平分即可。其余两项使用第 4.3 节的界、圆周长度 $2\pi$ 和 $\sqrt{2\pi}<3$。

### 4.3 中心弧上的次项和外弧

用 $p=y/(1+y), q=1-p$ 将全部正半径压到 $(0,1)$。以下的 $p$ 仅用于这个代换。令
$$
U_0=q^2 Q=1-pq,\quad W_0=q^2 W,\quad
\Lambda=q^3\lambda=q^3+p(U_0+W_0)/2,\quad
G_0=1-2pq,\quad v_0=v/(pq).
$$
$\Lambda$ 是实对称矩阵
$$
\begin{pmatrix}G_0&(pq)^{3/2}\\ (pq)^{3/2}&q^3\end{pmatrix}
$$
的最大特征值，矩阵由 $q^3 M$ 对角相似得到。

在外弧，$1+Y+Y^2+Y^3=(1+Y)(1+Y^2)$。因此该项模至多为正点值乘以 $1-pq\,\omega$，其中
$$
\omega=\frac3{25}+\frac{21pq}{50G_0^2}.
$$
事实上当 $1/2\le|\theta|\le\pi/2$，分别用 $1-\cos(1/2)>0.12,\ 1-\cos(1)>0.45$ 和 $\sqrt{1-2t}\le1-t$。两项相乘时 $0.45(1-0.12/4)>0.42$。当 $|\theta|\ge\pi/2$，第一个因子就足够，因为 $\omega\le0.54$。上述余弦界可取四次 Taylor 上界。

将正矩阵左上角削减 $pq\omega G_0$，新最大特征值为 $q^3\lambda_d$。显式求导，最大特征值对左上角的导数随之递增，在削减后为
$$
\rho=\frac12\left(1+\frac{b}{\sqrt{b^2+4pq^3}}\right),\qquad b=U_0-qG_0\omega .
$$
所以 $1-\lambda_d/\lambda\ge v\rho G_0\omega/(\Lambda v_0)\ge 2v/25$。最后一步由区间证书验证。

由于 $P_i=(M^i)_{11}$，按路径取绝对值后 $|P_i(Y)|\le\lambda_d^i$，$|T_i(Y)|\le\lambda_d^i\lambda_d/(\lambda_d-1)$。把它们与主项振幅 $A_P=(\lambda-1)/(yW)$ 和 $A_T=\lambda/(yW)$ 比较。$A_P\ge1/2$，而
$$
\frac{\lambda_d}{(\lambda_d-1) A_T}\le\frac{W_0}{U_0-qG_0\omega}<3 .
$$
这里 $W_0<6/5$ 由 $pq^3\le27/256$ 得到，$qG_0\omega\le0.12+0.42/2=0.33$。又 $\Lambda\le G_0+(pq)^{3/2}\le1.25G_0$，$q^3\lambda_d\ge(1-0.54/4)G_0$，所以 $\lambda/\lambda_d<3/2$。将各正项按表相加，因 $m-d$ 及表内至多再减 1，至多多出 $(3/2)^2$。外弧所求常数可以取 $3(3/2)^2<10$。

在中心弧写 $\zeta=e^{i\theta}$，$U_c=q^2Q(Y), W_c=q^2 W(Y)$。$\Re U_c\ge\cos(1)U_0>2/5$，两个虚部在上半弧非负，下半弧共轭。由于 $W_c^2=U_c^2+4pq^3\zeta$，实部和虚部绝对值分别比 $U_c^2$ 的实部和虚部绝对值不小，故 $\Re W_c\ge\Re U_c$。有
$$
q^3|\mu(Y)|=\left|q^3-\frac{2p^2q^3\zeta^2}{W_c+U_c}\right|
\le q^3(1+5p^2/2).
$$
因而 $1-|\mu(Y)|/\lambda\ge v((U_0+W_0)/2-5pq^3/2)/(\Lambda v_0)\ge2v/25$，此处还可多出一个因子 $1/q\ge1$。次项中 $P_i$ 的振幅模至多 $1/2+1/(2\cdot0.4)=1.75$，$T_i$ 的振幅模除以 $A_T$ 至多 $W_0/0.4\le3$。以正项分解再次相加，常数至多 $4e^{4v/25}<10$，这里用了 $v\le5/4$。

## 5. 区间证书怎样覆盖整个中间区域

### 5.1 不需要数值微分

写 $P=W^2,\ \ell=2\lambda$。所有分子都以 $f(y)+Wg(y)$ 储存，乘法时用 $W^2=P$ 消去平方。[radical.py](triple/radical.py) 逐次应用
$$
D\frac{f}{W^a\ell^b y^c}
=\frac{\ell(2P Df-(a\,DP+2cP)f)-2bP(D\ell)f}
{2W^{a+2}\ell^{b+1}y^c}.
$$
这里 $f$ 可含根式，$2P D W=W\,DP$。从 $D\log\lambda$ 出发得到
$$
D^i\log\lambda=\frac{N_i}{2^i W^{2i-1}\ell^i},\quad i=1,2,3,4.
$$
$N_2$ 中所有非零系数均正。代入 $y=p/q$ 后，分母的齐次次数为 $7i-2$。$N_1$ 消去 $p$，$6W\ell-N_1$ 消去 $q$，$N_i$（$i\ge2$）消去 $pq$，即可在包括 0、1 两端的小区间上算出 $h/p,(3-h)/q,v_0$。$A$ 的三阶以下导数同理，模型 II 的振幅在无穷远多一次增长，IV 的振幅在零点多一个极点，计算 $D^i A/A$ 时分别消去。

中心弧上分子以系数的绝对值在正点代入，因 $|W(Y)|\le W(y)$。分母用以下下界：
$$
|W(Y)|\ge W(y)\sqrt{1-\frac{D^2\log P(y)}8},\qquad
|\lambda(Y)|\ge\lambda(y)(1-3v/16). \tag{5}
$$
第一式把 $P$ 各项除以 $P(y)$ 作为指数分布，减去指数均值后用 $\cos t\ge1-t^2/2$。其方差是 $D^2\log P$。第二式用连续性证明。若从正点出发到某点一直满足该式，就能用 (5) 算出第 4.2 节需要的 $C<2$。Taylor 公式给出这整段上
$$
|\lambda(Y)|/\lambda(y)\ge\exp[-v(\theta^2+C\theta^4)/2]>1-3v/16.
$$
所以不存在首次达到等号的点。中心弧上根式的分支和对数均可连续延伸，这也解释了为何用 (5) 计算 $C$ 并未循环论证。

### 5.2 与目标常数比较

[bulk.py](triple/bulk.py) 将 $p\in[0,1]$ 等分为 4096 段，以 $2^{68}$ 为公共分母向外取整，加减乘除和平方根都用整数。取
$$
T_*=\begin{cases}
\lfloor256\inf_{\rm box}(v/h)\rfloor,&p\le1/2,\\
\lfloor256\inf_{\rm box}(v/(3-h))\rfloor,&p\ge1/2 .
\end{cases}
$$
这里的 $\inf_{\rm box}$ 可以替换为区间计算给出的任何更小下界。由 $k\ge256,\ 3m-k\ge256$ 有 $\tau\ge T_*$。程序验证了 $T_*\ge184$。

当 $\tau\ge184$ 时，$I$ 的指数误差至多 $1/\tau$。对 $2\tau J/s^2$，两项指数误差之和在 $\tau\ge184$ 时小于 $1/6$，在 $\tau\ge240$ 时小于 $1/\tau$。只需在两端点用指数级数的前 81 项作下界，因为相关函数 $\tau^a e^{-b\tau}$ 在 $\tau>a/b$ 时递减。令 $\epsilon_*=1/6$ 若 $T_*<240$，否则 $\epsilon_*=1/T_*$。在 (3) 中用
$$
b=\frac{1-a_0/T_*-\epsilon_*}{1+(b_0+1)/T_*}.
$$
程序对每段、每个模型都验证了分子严格为正，并且
$$
\Gamma b\,(1-s^2/(4T_*))>
\begin{cases}0.96,&\mathrm{I,II,III},\\0.93,&\mathrm{IV}.\end{cases}
$$
这就证明了引理。将它与两端的 (2) 合并，得到全部 $\widehat G$ 的最小值与唯一性。模型 IV 的 $G$ 在 $k\ge2$ 时满足 $G\ge(3/4)\widehat G$，而 $k=1$ 在支撑中时 $n\ge3$ 且 $2b_1^2-3b_0 b_2=(n-1)(n-2)>0$。故 $G>2/3$ 在第一列成立，最小值为 $(3/4)(92/143)=69/143$，取等位置与 $\widehat G$ 一致。$\square$

## 6. 复核

在本目录运行，使用 Python 3.10 或更新版本，无需第三方库。

~~~sh
python3 triple/edges.py
python3 triple/bulk.py
python3 triple/check_counts.py
~~~

前两个程序构成证明的有限部分。第三个程序独立核对原始重叠计数、列多项式、锐界的取等点和根式微分。中间区域使用复积分和显式余项，整条三模式锐界定理尚未在 Lean 中形式化。
