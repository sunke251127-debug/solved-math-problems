# 首次失效串长的精确取整公式与唯一等号

沿用[单次变号定理](sign-transition.md)。这里 $p=a+b-2\ge1$，$k$ 为正奇数，$N=n-1$，$T_{p,k}$ 为使 $G_{n,k}\le1$ 的最小 $N$，即首次非严格串长减一。只讨论正支撑。记

$$
s=\sqrt{p^2+4},\quad D=s^2,\quad \rho=(p+s)/2,\quad
h=p+1+p/s,\quad M=C_k^2.
$$

**定理。** 所有 $p,k$ 中，$G_{n,k}=1$ 只在 $p=k=1,\ n=25$ 成立。在该处 $T_{1,1}=24$。除此例外，令 $X$ 由第 1 节的式 (1) 或第 3 节的式 (8) 给出，则

$$
\boxed{T_{p,k}=\lceil X\rceil,\qquad G_{T_{p,k}+1,k}<1.}
$$

这也给出了所有 $p\ge0$ 与正列 $k$ 的等号分类，因为 $p=0$ 或正偶数 $k$ 时原严格界已给出 $G_{n,k}>1$。

**三位模式的简式。** 若 $p=1$ 且 $k\ge3$ 为奇数，令 $F_0=0,\ F_1=1,\ L_0=2,\ L_1=1$，两列均满足 Fibonacci 递推。则

$$
\boxed{
T_{1,k}=\left\lceil
 \frac{2L_{2k+6}+F_{2k+6}}5
 +\frac{980k+125-(95k^2+250k-73)\sqrt5}{475}
\right\rceil .}
$$

例如 $T_{1,3}=157$，故从串长 158 开始 $3!b_{n,3}$ 的对数凹不等式严格反向。$T_{1,21}=5\,261\,488\,066$，相应串长需再加一。程序 [exact_transition.py](exact_transition.py) 以整数平方根做精确取整，无需列出这些行。运行 `python3 exact_transition.py --p 1 --k 21` 可直接计算。

## 1. 通式

记 $\lambda(z),\mu(z)$ 为 $t^2-(z+\cdots+z^p)t-z^p=0$ 的两根，取 $\lambda(1)=\rho,\ \mu(1)=-1/\rho$。写

$$
A(z)=\frac{\lambda(1+\lambda)}{\lambda-\mu},\qquad
B(z)=-\frac{\mu(1+\mu)}{\lambda-\mu}.
$$

以下用 $\partial=z\,d/dz$，所有对数导数均在 $z=1$ 处取值。置 $A=A(1),B=B(1)$ 及

$$
\begin{aligned}
v&=\partial\log\lambda=(h-1)/2,&
\eta&=\partial^2\log\lambda=\frac{p(p^2+2)}{12s}-\frac{p^3}{4s^3},\\
a_0&=\partial\log A=v\left(1+\frac{\rho}{1+\rho}\right)-\frac p2-\frac{p^2}{2D},\\
b_0&=\partial^2\log A
=\eta\left(1+\frac{\rho}{1+\rho}\right)+v^2\frac{\rho}{(1+\rho)^2}
-\frac{p^2(p^2+5)}{12D}+\frac{p^4}{2D^2}.
\end{aligned}
$$

这些式子可将 $z=e^t$ 代入二次方程求导得到。具体地，置 $u(t)=e^{-pt/2}\sum_{i=1}^p e^{it}$（求和中的 $i$ 为正整数），则 $u(0)=p,\ u'(0)=p/2,\ u''(0)=p(p^2+2)/12$，且 $\partial\log\lambda=p/2+u'/\sqrt{u^2+4}$。

令 $q=(p+1)(p+2)/2$ 并定义

$$
\begin{aligned}
R&=\frac{pk^2+qk}{s}-\frac{p(2pk+q)}{D}+\frac{p(p^2+2)}{s^3},\\
K_0&=3k(\eta-v^2-v-1/3)+b_0-\eta-h a_0+v+1/2,\\
\mathcal L&=\frac{h A^2\rho^{2k}+(p+1-p/s)B^2\rho^{-2k}}p.
\end{aligned}
$$

临界点公式中要取整的数为

$$
\boxed{X=\mathcal L-\frac{2h}D-R+\frac h2-\frac{K_0}{h}.} \tag{1}
$$

其中 $\mathcal L$ 是有理数。保留倒数根的微小贡献，使得后面的代数取整可以精确进行。

## 2. 为什么误差小到足以取整

定义 $Y_j$、$F$、$W$、$S$、$X_j$ 和 $H$ 如[单次变号定理第 3 节](sign-transition.md)。这里对所有参数均有 $S\le4p(k+1)^2$。为避免混淆，$X_j$ 是指数随机变量，$X$ 是式 (1) 的确定数。设 $t=k+1$。

**误差引理。** 若 $M\ge8pt^2$，则区间 $[M,3M]$ 中每个满足 $F(1/y)=0$ 的实数 $y$ 都满足

$$
|y-X|\le 50000 p^2t^8/M. \tag{2}
$$

这个区间至少有一个这样的根，因为单次变号证明给出了端点异号。以下证明引理。

### 2.1 对数的二阶项

令 $m_j=\mathbb E X_j,\ V_j=\operatorname{Var} X_j$，记 $a_j^*=j m_j+\binom j2$。由 $\log Y_j$ 在零点的导数，

$$
\log Y_j(u)=-a_j^* u+d_j u^2+O(u^3),\qquad
2d_j=j(j-1)V_j-jm_j^2-j(j-1)m_j-\frac{j(j-1)(2j-1)}6 .
$$

事实上，$Y_j$ 是 $\prod_{i=0}^{j-1}(1-u(X_j+i))$ 的期望。对数的二阶导数等于 $\sum_i(X_j+i)$ 的方差减去 $\mathbb E\sum_i(X_j+i)^2$。令 $K=d_{k-1}+d_{k+1}-2d_k$，$H=a^*_{k-1}+a^*_{k+1}-2a^*_k$。

对 $j=k-1,k,k+1$，在 $0\le u\le1/M$ 上，$Y_j\ge1-S/M\ge1/2$，且 $|Y_j^{(i)}|\le S^i$ 对 $i=1,2,3$ 成立。故 $|(\log Y_j)'''|\le(2+12+16)S^3=30S^3$。另在零点有 $|d_j|\le S^2$，故 $|K|\le4S^2$。记 $\delta=p/M$，$\ell=\log(1+\delta)$。对根 $y$ 取对数并乘 $y$，用 Taylor 余项得到

$$
\left|y\ell-H+K/y\right|\le20 S^3/y^2. \tag{3}
$$

### 2.2 一阶项的指数级修正

由 $Q_j(z)=A(z)\lambda(z)^j+B(z)\mu(z)^j$，令

$$
e_j=\frac BA(-1)^j\rho^{-2j},\quad
g_j=\frac{e_j}{1+e_j}=\frac{B(-1/\rho)^j}{C_j},\quad
l_j=\frac{pj+q}s.
$$

则 $m_j=vj+a_0-g_j l_j$。由于 $B/A=(\rho-1)/(\rho^3(\rho+1))<1/4$，$AB=p/D$，$C_k/C_j\le p+1$，有

$$
|g_j|\le\min(1/3,8p/M),\quad |e_j|\le\min(1/4,10p/M),
\quad 0<l_j\le3pt.
$$

其中 $|g_j|M\le(p+1)^2 B\rho^{-j} C_j\le (p+1)^2\,2p/D\le8p$。取 $c_{-1}=c_1=1,\ c_0=2$。因为 $k$ 为奇数，三个修正项在 $h-H$ 中同号，故

$$
\frac Mp(h-H)=
\sum_{i=-1}^1 c_i\frac{\rho^{-2i}}D(k+i)l_{k+i}
\frac{(1+e_k)^2}{1+e_{k+i}}.
$$

去掉最后一个比值恰好得到 $R$，这是因为 $\rho^2+2+\rho^{-2}=D$，$\rho^{-2}-\rho^2=-ps$。且 $0\le R\le3pt^2$。最后一个比值与 1 的距离不超过 $5\max_j|e_j|$，所以

$$
\left|\frac Mp(h-H)-R\right|\le150 p^2t^2/M. \tag{4}
$$

同时 $|H-h|\le96p^2t^2/M$，由 $|g_j|,l_j$ 的界立即可得。

### 2.3 二阶项和合并

将 $m_j,V_j$ 替换为 $m_j^0=vj+a_0,\ V_j^0=\eta j+b_0$，相应的 $d_j$ 二阶差分即为 $K_0$。这里要控制被忽略的随 $j$ 交替变号的部分。记 $V_j^-=\partial^2\log |B(z)\mu(z)^j|$ 在 1 处的值。直接对 $Q_j$ 两次对数求导得

$$
V_j=V_j^0+g_j(V_j^--V_j^0)+g_j(1-g_j)l_j^2 .
$$

由于 $\lambda\mu=-z^p$，计算 $V_j^-$ 时将 $v,\eta,\rho$ 分别换成 $p-v,-\eta,-1/\rho$ 即可。利用 $|\eta|\le p^2$，$0<v<p$，$1/(\rho-1)<2$，$\rho/(\rho-1)^2<5$，即有 $|V_j^--V_j^0|\le(2j+12)p^2\le10p^2t$。因此

$$
|V_j-V_j^0|\le176p^3t^2/M,\quad
|m_j-m_j^0|\le24p^2t/M.
$$

又 $|m_j|\le2pt$，$|m_j^0|\le3pt$。代回 $2d_j$ 的三个有关项，误差分别至多 $176,120,24$ 倍的 $p^3t^4/M$，故

$$
|K-K_0|\le640p^3t^4/M. \tag{5}
$$

现在 $\delta/2\le\ell\le\delta$，且

$$
\left|1/\ell-1/\delta-1/2\right|\le2\delta.
$$

后一式从 $\delta-\delta^2/2\le\ell\le \delta-\delta^2/2+\delta^3/3$ 得出。结合 $|H|\le S$、(3)、(4)、(5) 和 $M\ge2S$ 可得

$$
\begin{aligned}
|H/\ell-(hM/p+h/2-R)|&\le206p^2t^2/M,\\
|y\ell-h|&\le320p^2t^4/M,\\
|K/(y\ell)-K_0/h|&\le41600p^2t^8/M,\\
|y-H/\ell+K/(y\ell)|&\le2560p^2t^6/M.
\end{aligned} \tag{6}
$$

第三行用了 $|K|\le4S^2$、$y\ell\ge p/2$、$h\ge p$ 及第二行。由于 $k$ 为奇数，$M=A^2\rho^{2k}+B^2\rho^{-2k}-2p/D$，故

$$
\left|hM/p-\mathcal L+2h/D\right|=2B^2\rho^{-2k}/s\le8/M.
$$

把这些误差相加便得到 (2)。

## 3. 从实根到整数临界点

先将 (1) 化到二次域的标准形式。记 $U_0=0,U_1=1,V_0=2,V_1=p$，均满足 $w_{j+2}=p w_{j+1}+w_j$。本节的 $V_i$ 表示 Lucas 型数列。定义

$$
[w]=w_{2k+2}+2w_{2k+3}+w_{2k+4},\quad J=(p+1)[V]+p[U],\quad E=(p+1)^2D-p^2.
$$

于是 $\mathcal L=J/(pD)$，因为 $V_i=\rho^i+(-1/\rho)^i$，$sU_i=\rho^i-(-1/\rho)^i$。以下四个多项式用从最高次到常数项的系数向量表示。

$$
\begin{aligned}
A_1&=(18,108,282,648,1080,1224,960,384),\\
A_0&=(31,80,207,338,368,208,-360,-272),\\
B_1&=(18,48,198,432,840,1296,1440,1344,384),\\
B_0&=(5,12,61,122,252,348,392,400,160).
\end{aligned}
$$

令

$$
P=24DEJ+pD(kA_1+A_0),\quad
B_*=p(24k^2pDE+kB_1-B_0),\quad Q=24pD^2E. \tag{7}
$$

把 $v,\eta,a_0,b_0$ 代入 (1)，用 $\rho=(p+s)/2$，$1/h=((p+1)D-ps)/E$ 和 $s^2=D$ 分离常数项与 $s$ 项，得到

$$
\boxed{X=\frac{P-B_*s}{Q}.} \tag{8}
$$

当 $p=1$ 时 $[V]=L_{2k+6}$，$[U]=F_{2k+6}$，化简即得文首公式。

这里 $B_*>0$，因为 $B_1$ 每个系数都大于对应的 $B_0$ 系数。$s$ 是无理数，因为 $s^2-p^2=4$ 在正整数 $p,s$ 上无解。所以 $X$ 不是整数。若 $u$ 是最接近 $X$ 的整数，则

$$
1\le |(P-uQ)^2-B_*^2D|
\le Q|X-u|\,(Q/2+2 B_*s).
$$

对 $p\ge1$ 有 $D\le5p^2,\ E\le19p^4$，由系数和知 $Q\le11400 p^9$，$B_*\le8300t^2 p^9$。因此

$$
\operatorname{dist}(X,\mathbb Z)>\frac1{10^9p^{19}t^2}.
$$

这就证明了当

$$
M>5\cdot10^{13}p^{21}t^{10} \tag{9}
$$

时，(2) 的误差小于 $X$ 到任一整数的距离。因 $[M,3M]$ 两端异号，区间内有根，且全部实根均位于 $(\lceil X\rceil-1,\lceil X\rceil)$。所以准确的临界整数就是 $\lceil X\rceil$，且无等号。此处的实根只涉及 (3) 式正规化之后的长串多项式，区间以外的整数符号已由[单次变号定理](sign-transition.md)保证。

## 4. 覆盖其余参数

**$p\ge128,\ k\ge17$。** 此时 $M\ge p^{2k+2}$。从 $128^{15}>5\cdot10^{13}\,18^{10}$ 出发，按列号递增即得 (9)。

**$p\ge128,\ k=1,3,\ldots,15$。** 对这些 $k$，将 $J$ 除以 $pD$，余式为 $4p^2+(4k+8)p+4$。程序以 $p^3\equiv-4p$ 逐项递推核对此式，因此

$$
J_0=\frac{J-4p^2-(4k+8)p-4}{pD}
$$

是整系数多项式。对 $p$ 的每种奇偶性，整数

$$
T'=J_0-k^2+\left\lceil(5k+3p)/2\right\rceil+1
$$

也是该奇偶类上的多项式。为证明 $T'-9/10<X<T'-1/10$，令 $a=10(P-QT')+Q,\ b=a+8Q$。只需核对

$$
a>0,\qquad 100 B_*^2D-a^2>0,\qquad b^2-100 B_*^2D>0.
$$

由于 $QJ_0$ 抵消 $P$ 中含 $J$ 的高次项，$a,b$ 的次数至多 10，三个比较的次数至多 20。对 $p=128+\varepsilon+2x$，$\varepsilon=0,1$，程序检查前 21 个值在 $\binom xi$ 基底的系数非负且常数项为正，证明三个比较对所有非负整数 $x$ 成立。

若 $k\ge3$，(2) 中的误差至多 $50000(k+1)^8/p^{2k}<1/10$，从 $p=128,k=3$ 开始就成立。故 $T_{p,k}=T'=\lceil X\rceil$ 且无等号。若 $k=1$，直接用同样方式证明 $T'>3p$，$D_{p,1}(T'-1)>0>D_{p,1}(T')$。此处 $T'$ 次数为 4，代入尾部分段式后总次数不超过 $6\cdot4=24$。

**$p\le127$。** 对每个 $1\le p\le127$ 检查 $k=77$ 时的 (9)。由 $C_{k+2}\ge2C_k$ 及 $(80/78)^{10}<4$，更大的奇数也成立。余下 $k\le75$ 的参数中，跳过满足 (9) 的位置，对其余每个参数用 (8) 整数取整并直接比较相邻两处 $D$。当 $p=k=1$ 时，单独验证 $D(23)>0=D(24)>D(25)$。由此完成全部情形。$\square$

[复算程序](exact_transition.py) 不带参数时重建 54 张表、1,158 个牛顿基底系数，另作 1,173 次严格转折及唯一等号的整数核验。计算 $\lceil X\rceil$ 时，只需计算 $\lfloor\sqrt{DB_*^2}\rfloor$，把 $B_*s$ 替换为此整数再作外层向上取整得到同一结果。
