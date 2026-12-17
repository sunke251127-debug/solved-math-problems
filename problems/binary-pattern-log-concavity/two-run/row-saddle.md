# 固定行的系数估计与两个边界

这是[有限行选列定理](row-profile.md)的解析部分。证明要同时控制 $k$ 固定列附近的缓慢变化、$k/n$ 在内部的三阶差分，以及右端仅相差几项的列。以下固定 $z>0$，所有估计在 $z$ 属于 $(0,1]$ 的紧子区间时一致。本文的“充分大”没有给出可直接使用的数值起点。

## 1. 共同的系数表示

记 $r=k+a,\ s=k+b$，$c$ 为首个双格的权重。四个方向的 $(a,b,c)$ 依次为
$(2,0,1),(1,0,1),(0,0,z),(0,1,z)$。在 $n\ge r$ 时，[路径计数](weighted-three.md)给出
$$
B_{n,k}=[v^{k+b}]\,(1+v)^{n-r}P_r(1+v),
\quad P_0=P_1=1,\quad P_2(y)=1+cy,\quad
P_{r+2}=P_{r+1}+zyP_r\quad(r\ge1).
$$
这是按双格数 $i$ 将 $\binom{n-r+i}{k+b}$ 写为系数。正支撑内 $k$ 充分大时 $n\ge r$，因为 $2n\ge3k+a+2b$。令
$$
u=\frac{\sqrt{1+4z(1+v)}-1}2,\quad f=u^2+u-z,\quad d=3u^2+2u-z,\quad v=f/z.
$$
两个根为 $1+u,-u$。对 $r\ge1$，由初值得
$$
P_r(1+v)=\frac{1+cu/z}{1+2u}(1+u)^r+
\frac{c(1+u)/z-1}{1+2u}(-u)^r.
$$
注意 $1+v=u(1+u)/z$。在提取系数的圆周积分里，第一项在正实轴上的值为 $A e^{n(F-\beta T)}$，其中
$$
\beta=k/n,\quad F=\log(1+v),\quad T=\log(vu/z),\quad
A=\frac{1+cu/z}{1+2u}(u/z)^{-a}v^{-b}.
$$
定义 $\mathcal L=v\,d/dv=f(1+2u)^{-1}d/du$。鞍点由 $\mathcal LF=\beta\mathcal LT$ 确定。具体为
$$
\begin{aligned}
\beta&=\frac{(2u+1)f}{(u+1)d},&
W&=u^2(u+1)^2+z(8u^3+10u^2+4u+1)+z^2,\\
\beta_u&=\frac{W}{(u+1)^2d^2},&
T_1&=\mathcal LT=\frac d{u(1+2u)},\\
\sigma^2&=\frac{d\beta}{dT}=\frac{ufW}{(u+1)^2d^3},&
V&=\mathcal L^2 F-\beta\mathcal L^2 T=\sigma^2 T_1^2.
\end{aligned} \tag{1}
$$
故 $u$ 从 $u_0=(\sqrt{1+4z}-1)/2$ 增至无穷时，$\beta$ 从 0 严格增至 $2/3$。正实轴上只有一个鞍点。令
$$
S(\beta)=F-\beta T,\qquad \ell=\log A-\tfrac12\log V.
$$
撇号表示对 $\beta$ 求导，$S'=-T$，$S''=-1/\sigma^2$。

## 2. 一致展开

令 $m=nV$。在 $m\to\infty$ 时，对任意固定正整数 $J$ 有
$$
\log B_{n,k}
=n S(\beta)-\tfrac12\log(2\pi n)+\ell+
\sum_{j=1}^{J-1} \frac{p_j(\beta,z)}{m^j}+O(m^{-J}). \tag{2}
$$
$p_j$ 光滑延拓到两端。写 $\Phi_i=\mathcal L^i F-\beta\mathcal L^iT$，先求导再代入鞍点。首个修正 $p_1/V$ 为
$$
U=-\frac{\mathcal L^2 A}{2AV}+\frac{(\mathcal LA)\Phi_3}{2AV^2}
  +\frac{\Phi_4}{8V^2}-\frac{5\Phi_3^2}{24V^3}. \tag{3}
$$

**圆周其余部分。** 令 $v$ 取鞍点，沿 $v e^{i\theta}$ 积分。$v$ 有界时，由 $P_r$ 的非负系数，整条被积函数相对其在零角的模至多
$$
\left|\frac{1+ve^{i\theta}}{1+v}\right|^{n-r}
\le \exp\!\left(-\frac{(n-r)v(1-\cos\theta)}{(1+v)^2}\right).
$$
这里 $n-r\gg n$，$v/(1+v)^2$ 与 $V$ 同阶。在固定小角范围，第二根相对第一根以 $k$ 指数衰减，$m=O(k)$。

$v\to\infty$ 时，令 $y=v^{-1/2}$。在 $-\pi\le\theta\le\pi$ 以 $e^{i\theta/2}$ 选连续平方根。即使两端交换标号，根的和式仍给原多项式。两根除以 $\pm\sqrt{zv}\,e^{i\theta/2}$ 后，其对数为
$$
\pm\frac{y e^{-i\theta/2}}{2\sqrt z}+O(y^2).
$$
这是关于 $y$ 的收敛展开，余项关于 $\theta$ 的前两阶导数也为 $O(y^2)$。对于正号，比较零角后实部的主项为 $-y(1-\cos(\theta/2))/(2\sqrt z)$，余项差为 $O(y^2\theta^2)$（实部为偶函数）。负号与正号的零角值比较，差至多 $-c_0 y$，其中 $c_0>0$。两项振幅相对主项的正实值均有界。又 $k\asymp n,\ V\asymp y$。因此主项有 $O(\exp(-c_1 m\theta^2))$ 的模界，次项有 $O(\exp(-c_1 m))$ 的模界。以上界指除以零角主项以后的值，$c_1>0$。

**小角积分。** $\Phi_i/V$（$i\ge2$）和 $(\mathcal L^iA)/A$ 在两个端点的局部坐标 $v$ 或 $y$ 下均解析。左端 $V\sim\beta\sim v$，右端 $V\sim(2-3\beta)/4\sim1/(12u)$。右端的线性对数项从二阶导数起消失。局部坐标与 $\beta$ 或 $2/3-\beta$ 之间的变换都有非零一阶项。取 $x=\sqrt m\,\theta$，被积函数相对主值化为
$$
e^{-x^2/2}
\frac{A(ve^{i\theta})}{A(v)}
\exp\left(\sum_{i\ge3}\frac{\Phi_i}{V}\frac{(\mathrm i x)^i}{i!\,m^{(i-2)/2}}\right).
$$
此处幂中的虚数单位用 $\mathrm i$ 理解。对 $|x|\le m^{1/12}$ 把高斯以外的部分看成 $t=m^{-1/2}$ 的解析函数。在 $|t|\le c_2/(1+|x|)^3$ 上它一致有界，因为指数首项大小为 $O(|t|\,|x|^3)$，其后是几何控制的幂级数。$c_2$ 取充分小的固定常数。截到 $2J-1$ 次的余项至多为 $O_J(m^{-J}(1+|x|)^{6J})$，乘高斯后可积。奇项积分为零，外部尾项由前述界控制。逐项积分后取对数即得 (2)。二、四、六阶高斯矩分别为 $1,3,15$，给出 (3)。

在内部闭区间，对 $z$ 求固定次数导数仍可使用 (2)。具体地，鞍点对 $z$ 局部复解析，取小复邻域。小角积分的实部二次下降保持一致，远角可以直接用非负系数的绝对值估计，将 $z$ 换成 $|z|$、$v$ 换成 $|v|$。远角的严格指数损失吸收了主值变动 $e^{O(n|\Delta z|)}$。代入复鞍点时高斯变量也可保持 $\theta$ 为实数，用正实部的复高斯矩或解析延拓。于是归一化的余项有一致复界，Cauchy 估计给出导数界。

## 3. 内部的相邻列差

设 $w=1/\sigma^2$，按原缩放取 $G_{n,k}=(k+1)(1-B_{n,k-1}B_{n,k+1}/B_{n,k}^2)$。在内部闭区间上，(2) 可展开到任意阶。前三项为
$$
G_{n,k}=H(\beta)+\frac{H_1(\beta)}n+\frac{H_2(\beta)}{n^2}+O(n^{-3}),
$$
$$
\begin{aligned}
H&=\beta w,\\
H_1&=w-\beta(\ell''+w^2/2),\\
H_2&=-\ell''-w^2/2-\beta(U''-w''/12-w\ell''-w^3/6).
\end{aligned} \tag{4}
$$
确实，$\log B$ 的二阶中心差分是
$-w/n+\ell''/n^2+(U''-w''/12)/n^3+O(n^{-4})$。指数展开即得 (4)。对相邻差使用中点 $\xi=(k+1/2)/n$，
$$
J_n(k,z):=n(G_{n,k+1}-G_{n,k})=
 H'(\xi)+\frac{H_1'(\xi)}n+
 \frac{H_2'(\xi)+H'''(\xi)/24}{n^2}+O(n^{-3}). \tag{5}
$$
这里先在 (2) 中多取足够阶数，例如 $J=7$，再对每个光滑系数作 Taylor 展开。不会用到未经证明的离散余项求导。相同方法给出 $J_n$ 的一、二阶前向差分，首项分别是 $H''/n$ 和 $H'''/n^2$，误差分别为 $O(n^{-2})$ 和 $O(n^{-3})$。这些界在内部允许对 $z$ 求导。

## 4. 左端的指数小差值

这里固定 $k$ 看作参数，允许 $x=1/n$ 取实数，并将各固定列的二项式按多项式延拓。记 $\mathcal G_k(x)=G_{1/x,k}$，$\mathcal G_k(0)=g_k$ 为精确的固定列极限。存在 $\epsilon>0$，在 $0\le kx\le\epsilon$ 且 $k$ 充分大时，对 $h=1,2$ 有
$$
\begin{aligned}
\mathcal G_{k+h}(x)-\mathcal G_k(x)
 &=g_{k+h}-g_k+hx\big(H'(kx)+O(1/k)\big),\\
\frac{d}{dx}(\mathcal G_{k+h}-\mathcal G_k)(x)
 &=h\big(H'(kx)+kxH''(kx)+O(1/k)\big).
\end{aligned} \tag{6}
$$
还可对第二行关于 $kx$ 再求任意固定次数导数而保留同阶余项。要点在于 $x$ 可小至 $k$ 的指数级，单独使用固定阶的绝对余项并不足够。

**证明。** 令 $\beta=kx$，先在以零为中心的固定小圆盘内证明
$$
\mathcal G_k(\beta/k)=H(\beta)+\frac{J_1(\beta)}k+O(k^{-2}), \tag{7}
$$
其中 $H,J_1$ 与余项解析，一致界在稍小圆盘内可逐次求导。为此，取 $\beta$ 对应的鞍点 $v=v(\beta)=\beta+O(\beta^2)$，在同一条圆上同时提取三列 $k+h$（$h=0,\pm1$）。$|v|<1$ 允许 $(1+v)^{k/\beta}$ 的二项式展开。对每列除去主值 $e^{nS-hT}A$，这些因子在相邻比中抵消。以 $k$ 为大参数，主项指数除以 $k$ 为
$$
\Psi(\theta,\beta)=
 \frac{F(ve^{\mathrm i\theta})-F(v)}{\beta}
 -\big(T(ve^{\mathrm i\theta})-T(v)\big).
$$
对数差的支取 $\mathrm i\theta+\log(u(ve^{\mathrm i\theta})/u(v))$。在 $\beta=0$ 有可去奇点，值为 $e^{\mathrm i\theta}-1-\mathrm i\theta$。零角处的一阶导数恒为零，二阶导数为 $-V/\beta$，在零点趋于 $-1$。其余角度有严格指数损失。因此全角上 $\Re\Psi\le-c_3\theta^2$，在充分小的复圆盘内一致。振幅比解析有界，第二根贡献指数小。沿第 2 节的小角证明，三个归一化积分乘 $\sqrt k$ 后均有共同的非零首项和任意阶的一致解析展开。于是相邻比的常数项为 1，乘上 $k+1$ 后即得 (7)。其首项由任意固定小正 $\beta$ 上的 (4) 确定，$J_1(\beta)=\beta H_1(\beta)$ 也有解析延拓。

把 (7) 分别用于 $k+h,k$，自变量分别为 $(1+h/k)\beta,\beta$。两式之差等于
$h\beta H'(\beta)/k+O(k^{-2})$，且余项在复圆盘内一致。减去它在零点的值，余项差即为 $O(\beta/k^2)$。再用 Cauchy 估计得到 (6)。

设 $\mu=(1+1/\sqrt{1+4z})/2$。由 $F=v-v^2/2+O(v^3)$ 和 $T=\log v+\text{常数}+\mu v+O(v^2)$ 得
$$
H(0)=1,\qquad H'(0)=1+2\mu=2+\frac{1}{\sqrt{1+4z}}. \tag{8}
$$
因此 (6) 的导数在较小左端区间严格为正。

## 5. 右端和最末几个位置

记 $D=2n-3k$。若 $\beta\to2/3$ 且 $D\to\infty$，则 $m\sim D/4$。令 $C_k=\log (B_{n,k-1}B_{n,k+1}/B_{n,k}^2)$。由 (2) 得
$$
C_k\sim-9/D,\qquad C_{k+1}-C_k\sim-27/D^2.
$$
具体地，$S''=-9/(2-3\beta)+O(1)$，这里减去极点后的部分在右端解析。对 $nS$ 分别取二、三阶差分即得主项。$\ell$ 是光滑函数加常数倍的 $\log(2-3\beta)$，第 $i$ 阶差分为 $O(D^{-i})$（$i\ge1$）。$p_j/m^j$ 的同阶差分为 $O(D^{-j-i})$。取 $J=4$ 可直接控制余项。于是
$$
G_{n,k+1}-G_{n,k}=1-e^{C_k}+(k+2)e^{C_k}(1-e^{C_{k+1}-C_k})\sim 27k/D^2>0.
$$

若 $D$ 有界，改用 $\delta=D-a-2b$。对固定 $\delta\ge0$，由直接展开
$$
B_{n,k}=\sum_{i=0}^{\lfloor r/2\rfloor}
 z^i\binom{r-i}i\left(1+(c/z-1)\frac{i}{r-i}\right)
 \binom{n-r+i}{s}
\sim\frac c z\,z^{(r-\delta)/2}\frac{(r/2)^\delta}{\delta!}.
$$
此处 $r\to\infty$。令 $j=r-2i$，则 $0\le j\le\delta$ 且 $j\equiv\delta\bmod 2$。关于 $r$ 的幂次为 $j+(\delta-j)/2$，只有 $j=\delta$ 的项最高。故
$$
\frac{G_{n,k}}{k+1}\to 1-
 \frac{\delta(\delta-1)(\delta-2)}{(\delta+1)(\delta+2)(\delta+3)}.
$$
右邻列存在时 $\delta\ge3$，将 $\delta$ 换成 $\delta-3$ 使该极限严格变大。若 $\delta<3$，已是最后一列。这覆盖了所有逼近右端的序列，因为任意反例序列都可抽取 $D$ 趋于无穷或固定的子列。
