# 对任意模式长度一致的行内展开

本页为[固定长度选列定理](length-profile.md)与[模式长度增长定理](length-growing.md)提供系数估计。下文 $p\ge2$，$0\le z\le1$，允许两者随 $n$ 变化。参考 [Flajolet 与 Sedgewick 第八章的大幂法](https://algo.inria.fr/flajolet/Publications/book.pdf#page=601)。这里需要同时处理不断变化的底函数、相邻列的高阶差分和两端的非紧区域，给出具体推导。

## 1. 提取正实主根

沿用[四方向计数表](pattern-families.md)，令 $(a,b,c,\epsilon)$ 依次为
$$
(1,0,1,1),\quad (0,0,1,1),\quad (0,0,0,0),\quad (0,1,0,0).
$$
这里 $a,b$ 为列号偏移量。正列计数的精确表达式是
$$
B_{n,k}=[x^n]\mathcal B_k(x),\qquad
\mathcal B_k(x)=\frac{x^c}{1-x}\left(\frac{x}{1-x}\right)^{k+b}
\left(H_{k+a}(x)+\epsilon H_{k+a-1}(x)\right),
$$
其中 $H_0=1,\ H_1=U=x+\cdots+x^p,\ H_{r+1}=U H_r+z x^p H_{r-1}$。若 $k\ge1$，最低次数为 $2k+\delta$，$\delta=a+b+c-\epsilon$，在此之后每个次数都有正系数。令
$$
\lambda,\nu=\frac{U\pm\sqrt{U^2+4zx^p}}2,\qquad
P=\frac{x}{1-x}\lambda,\qquad A=\frac{x^c}{1-x}
  \left(\frac{x}{1-x}\right)^b\lambda^a\frac{\lambda+\epsilon}{\lambda-\nu}.
$$
从二阶递推，
$$
\mathcal B_k=A P^k\left(1-\frac{\nu+\epsilon}{\lambda+\epsilon}
   \left(\frac{\nu}{\lambda}\right)^{k+a}\right). \tag{1}
$$
正实 $x\in(0,1)$ 处 $|\nu/\lambda|\le(\sqrt5-1)/(\sqrt5+1)$，因 $x^p/U^2\le1$。

记 $\partial=x\,d/dx,\ \mu=\partial\log P,\ V=\partial^2\log P$。本页的 $V$ 没有乘 $(1-x)^2$。取 $\beta=k/n\in(0,1/2)$，令 $x$ 为 $\mu=1/\beta$ 的唯一解。下面的界同时说明其存在性。
$$
V\asymp\frac{x}{(1-x)^2},\qquad
\mu-2\asymp\frac{x}{1-x},\qquad
\mu\asymp\frac1{1-x}. \tag{2}
$$
$V$ 的下界来自 $\partial^2\log\lambda\ge0$。事实上 $\log H_r$ 关于 $\log x$ 凸（指数的方差非负），除以 $r$ 后取逐点极限即可。由 $\mu(0+)=2$，有 $V$ 上界后对数积分即得其余两式。

### 解析半径与一致性

令 $y=1-x$，考察 $x'=xe^{y v}$，$|v|$ 足够小。以下常数与 $p,z,x$ 无关。置 $S=1+x+\cdots+x^{p-1}$，则
$$
S(x')/S(x)=1+O(x|v|),\qquad (1-x')/y=1+O(x|v|).
$$
第一式用 $|e^{jyv}-1|\le jy|v|e^{jy|v|}$，把截断几何分布下的递增函数期望放大到未截断几何分布即可。类似地，对于 $l\ge1$，
$x^l ly e^{ly|v|}=O(x)$，可用 $x\le e^{-y}$ 给出统一常数。因此 $h=4zx^{p-2}/S^2$ 在此变化 $O(x|v|)$（$p=2$ 时幂次为零），正实轴上 $0\le h\le4$。

将 $\lambda=xS(1+\sqrt{1+h})/2$ 代回，取较小固定圆盘，分支无歧义，$|\nu/\lambda|\le q_0<1$，(1) 的第二项相对误差为 $O(q_0^k)$。还有
$$
\log\frac{P(x')}{P(x)}-2yv=O(x|v|),\qquad
\log\frac{A(x')}{A(x)}=O(|v|).
$$
例如，$\epsilon=1$ 时对 $\lambda+1$ 用 $\lambda/(\lambda+1)\le1$ 控制相对变化。用 Cauchy 估计，$j\ge2$ 时
$$
 y^j|\partial^j\log P|\le j! C^j x,\qquad
 y^{j-1}|\partial^{j-1}\log A|\le (j-1)! C^{j-1}. \tag{3}
$$
这给出 (2) 所需的上界。任取固定阶数，对上述有界的归一化导数再作 $y\partial$ 微分，仍一致有界。

## 2. 在 $kx\to\infty$ 时取系数

设 $m=kx$。对任意固定正整数 $J$，有一致展开
$$
\log B_{n,k}=k\log P-n\log x+\log A-\frac12\log(2\pi kV)
   +\sum_{j=1}^{J-1}\frac{c_j}{m^j}+O_J(m^{-J}). \tag{4}
$$
系数 $c_j$ 是正实鞍点和 $p,z$ 的函数，每个固定阶的 $(y\partial)^l c_j$ 都一致有界。

**尾积分。** 在半径 $x$ 的圆周上，先用原非负系数表达式。相对零角的模不超过
$$
\left(1+\frac{4x\sin^2(\theta/2)}{y^2}\right)^{-(k+b+1)/2}.
$$
取 $v=\theta\sqrt{kV}$，上界至多 $(1+c v^2/k)^{-k/2}$，其中 $c>0$ 固定。对任意固定 $D_0$ 和 $k\ge D_0$，又至多 $(1+c v^2/D_0)^{-D_0/2}$。故 $|v|\ge m^{1/12}$ 的积分小于任意指定的 $m$ 的负幂，只需先选足够大的 $D_0$。这里的缩放已经提取了主项的 $1/\sqrt{kV}$，在 $x$ 任意接近 1 时仍有效。

**中心积分。** 由 (2)，$|\theta|/y=O(|v|/\sqrt m)$。在 $|v|\le m^{1/12}$ 使用 (1)，第二根的贡献指数小。抵消线性项并提取 $e^{-v^2/2}$ 后，剩余因子是 $t=m^{-1/2}$ 的解析函数。在 $|t|\le c_0/(1+|v|)^3$ 上一致有界，因为 (3) 将对数中的三次项控制在 $O(|t|\,|v|^3)$，其后以几何级数控制。截到 $2J-1$ 次时余项为 $O_J(m^{-J}(1+|v|)^{6J})$，可逐项乘高斯积分。奇次项关于 $v$ 为奇函数，故消失。常数项给出标准高斯积分，其余系数由 (2)、(3) 的归一化导数作有限次运算得到。最后取对数即得 (4)。这里把 $t$ 视为形式上的伸缩变量，求系数时固定 $x,p,z$。

## 3. 从系数读出相邻比值

写
$$
H=\frac{\mu^2}{V},\qquad
\mathcal D=\beta\frac d{d\beta}=-\frac{\mu}{V}\partial,\qquad
\ell=\log A-\frac12\log(\beta V),\qquad
C=H-\tfrac12 H^2-(\mathcal D^2-\mathcal D)\ell .
$$
沿同一行变动列号时保持 $p,z,n$ 固定。对任意固定 $x_0>0$，在 $x\ge x_0$ 且 $k\to\infty$ 有
$$
\begin{aligned}
G_{n,k}&=H+\frac Ck+\frac{C_2}{k^2}+O(k^{-3}),\\
G_{n,k+1}-G_{n,k}
&=\frac{\mathcal D H}k
+\frac{(\mathcal D^2-\mathcal D)H/2+(\mathcal D-1)C}{k^2}+O(k^{-3}).
\end{aligned} \tag{5}
$$
这里 $C_2$ 及上述各系数的任何固定阶 $\mathcal D$ 导数一致有界。

事实上，$k$ 乘以对 $k$ 的导数即 $\mathcal D$（作用在 $\beta$ 的函数上）。主指数的一阶导数为 $\log P$，二阶导数为 $-H/k$。二阶中心差分再计入 $\ell$ 就是 $-H/k+(\mathcal D^2-\mathcal D)\ell/k^2+O(k^{-3})$，指数展开得到第一式的前两项。取 (4) 至少到 $J=5$ 并对显式系数逐项 Taylor 展开即可继续任意固定阶。$x\ge x_0$ 时 $\mathcal D$ 是有界系数乘 $y\partial$，系数各阶导数也有界。用足够多显式项后直接相减得第二式，未对离散余项求导。

特别地，若 $\beta$ 取内部紧区间，令 $C_*=C/\beta$，记 $\Delta$ 为列号的前向差分，则
$$
G=H+C_*/n+O(n^{-2}),\quad
n\Delta G=H'+(H''/2+C_*')/n+O(n^{-2}),\quad
n^2\Delta^2G=H''+O(n^{-1}). \tag{6}
$$
撇号是 $\beta$ 导数。末式在两次相减前将第一式再多展开两阶。

## 4. 靠近最后一列

当 $k\to\infty,\ \beta\to1/2$ 时，$G_{n,k}\to\infty$。若 $k+1$ 也有支撑，则最终 $G_{n,k+1}>G_{n,k}$。两点都允许 $p,z$ 随行变化。

先设 $e=n-2k\to\infty$。由 (2) 得 $x\to0,\ kx\asymp e$。在零点附近，$P/x^2,A/x^\delta$ 解析且一致非零，连同各固定阶导数有统一上界。可直接在小圆盘上对 $S=\sum_{j=0}^{p-1}x^j$ 和 $h=4z x^{p-2}/S^2$ 应用几何级数估计。$p=2$ 时 $h(0)=4z$，其余情形 $h(0)=0$。写 $P=c_0 x^2(1+\alpha x+O(x^2))$，有 $1\le\alpha=O(1)$，下界来自 $V\ge x/(1-x)^2$。故
$$
e/k=\alpha x+O(x^2),\quad H=4/(\alpha x)+O(1),\quad
\frac{dH}{dk}\sim 8k/e^2.
$$
末式在固定 $n$ 下对 $H$ 求导。更具体地，$H$ 是 $e/k$ 的首项为 $4k/e$ 的 Laurent 展开，解析余项的一阶导数为 $O(1/k)$（对 $k$ 求导）。

为控制误差的差分，记 $S_0=k\log P-n\log x$。$S_0''=-H/k$，这里的撇号为固定 $n$ 下的 $k$ 导数。每微分一次，$x$ 的相对变化为 $O(1/e)$，作用在上述解析函数上也满足同一尺度的各阶估计。于是 $S_0^{(j)}=O_j(e^{1-j})$（$j\ge2$），$\ell^{(j)}=O_j(e^{-j})$（$j\ge1$）。由 (4) 至少取 $J=4$，
$$
\log\frac{B_{n,k-1}B_{n,k+1}}{B_{n,k}^2}
=-H/k+\ell''+O(e^{-3}).
$$
故一减相邻比值等于 $H/k+R$，其中 $R=O(e^{-2})$ 且 $\Delta R=O(e^{-3})$。后一个估计只需对显式二阶项 $-\ell''-H^2/(2k^2)$ 求差。于是 $G_{n,k}\sim4k/e,\ \Delta G\sim8k/e^2$。

再设 $d=e-\delta$ 有界。取固定低次系数得
$$
B_{n,k}=[x^\delta]A\ \cdot c_0^k\frac{(\alpha k)^d}{d!}(1+O_d(1/k)).
$$
此处 $[x^\delta]A$ 表示 $A$ 的首项系数。式 (1) 中小根的贡献可在半径 $1/k$ 的圆上用 $O(q_0^k)$ 估计。于是相邻比值为
$$
\frac{d(d-1)}{(d+1)(d+2)}+O_d(1/k).
$$
当 $d=0,1$ 时比值恰为 0。若右邻存在，$d\ge2$，换成 $d-2$ 时主项严格下降。这就完成了右端比较。

## 5. 固定长度模式的低分端

本节固定 $p,z$。令
$$
g_k=\lim_{n\to\infty}G_{n,k},\quad
c_1=(\partial\log\lambda)(1),\qquad c_*=1+2c_1>0 .
$$
记 $h=1,2$，当 $k\to\infty,\ \beta\to0$ 时有
$$
G_{n,k+h}-G_{n,k}=g_{k+h}-g_k+\frac{h c_*+o(1)}n. \tag{7}
$$
当 $n\ge k^6$ 时，把相邻列按二项式多项式延拓到实 $n$，上式左边对于 $1/n$ 的导数还满足 $h c_*+o(1)$。

**多项式长度。** 先设 $n\le k^6$。在 $\beta=0$ 附近，$1-x$ 是 $\beta$ 的解析函数，$H=1+c_*\beta+O(\beta^2)$。由 (4) 求 (5) 的更高阶项时，各 $C_j(\beta)$ 在零点解析。理由是 $\mu$ 和 $V$ 在 $x=1$ 分别有一阶和二阶极点，$\mathcal D=\beta\,d/d\beta$ 作用一次就能消去 $\ell$ 的对数奇性。其余量来自 (3) 中已约去极点的组合。故可写
$$
G_{n,k}=H+\sum_{i=1}^{7} C_i(\beta)/k^i+O(k^{-8}).
$$
该式的误差在 $\beta\downarrow0$ 一致，故对任一充分大的固定 $k$ 令 $n\to\infty$ 即得 $g_k=1+\sum_i C_i(0)/k^i+O(k^{-8})$。先减去这一式，再比较 $k$ 与 $k+h$。$i\ge1$ 的显式差为 $O(1/(kn))$，因 $C_i(\beta)-C_i(0)=O(\beta)$ 且导数有界。余项 $O(k^{-8})=o(1/n)$，即得 (7)。

**更长的行。** 写 $r=k+a,\ d=k+b,\ C_r=H_r(1)+\epsilon H_{r-1}(1)$，按 $H_r+\epsilon H_{r-1}$ 的归一化系数取随机下标 $X_r$。由 (1) 的二根公式求一次导数，
$$
\mathbb E X_r=c_1 r+c_2+O(k q_0^k)
$$
其中 $c_2$ 与 $k$ 无关。$X_r\le pr$。对 $n\ge k^6$，
$$
B_{n,k}=\frac{C_r n^d}{d!}P_k(1/n),\qquad
P_k(v)=\mathbb E\prod_{i=0}^{d-1}(1-(X_r+c+i)v).
$$
在 $|v|\le c_3/k^2$ 的复圆盘，取充分小的固定 $c_3>0$，有 $|P_k-1|\le1/4$，相邻列亦然。因此 $G_{n,k}$ 的解析延拓是 $O(k)$，在 $0\le v\le k^{-6}$，Cauchy 估计给出从二次项开始的导数余和 $O(k^5v)=o(1)$。

记 $Y_k=d(\mathbb EX_r+c)+d(d-1)/2$。$G_{n,k}$ 的一次项为
$$
(k+1)\frac{d}{d+1}\frac{C_{r-1}C_{r+1}}{C_r^2}
 (Y_{k-1}-2Y_k+Y_{k+1})=k c_*+O(1/k).
$$
这里使用 $C_{r-1}C_{r+1}/C_r^2=1+O(q_0^k)$。相减即得导数结论，从 0 积分得 (7)。
