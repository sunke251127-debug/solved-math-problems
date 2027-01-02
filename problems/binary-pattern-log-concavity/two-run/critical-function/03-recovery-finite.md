# 恢复以后，低列和长串的全权重比较

2026-12-20 · [定义及前一段证明](03-single.md) · [平滑恒等式](03-discrete-grid.md) · [长串估计](03-window-tail.md)

记 $v=1/p,\ u=(n-\epsilon)/p,\ \lambda=z/p^2$，方向参数 $(r,s,\epsilon)$ 沿用[四方向表](03-window-full.md)。写 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$，$G=(k+1)(1-R)$，$D_k$ 如[单截断定理](03-single.md)，$K_0=\min(k,115)$。本页证明

$$
 p\ge381288,\quad \lambda\ge200,\quad
 (k\le239\ \text{或}\ u\ge3r+4\ \text{或}\ u<1)
 \quad\Longrightarrow\quad G>D_{K_0}(\lambda).                     \tag{1}
$$

所有比较都要求中心非零。对临界的第 115 列，权重超过 400 后可使用
$$
 c(\lambda)=-D_{115}(\lambda)/\lambda
 =\frac{116}{117}\left(\frac{116}{(C_{115}(\lambda)/\lambda^{57})^2}
                         -\frac1\lambda\right),
 \qquad c(400)>0.001026 .
$$
$C_j=\sum_g\binom{j-g}g\lambda^g$，故 $c$ 严格递增。

## 1　长串与最短的串

设 $u\ge3r+4$。在 $\lambda\le400$ 直接用[长串定理](03-window-tail.md)。其余情形照用该文第 1、2 节，至式 (4) 都没有权重上限。偶行 $r$ 给 $R<s/(s+1)$。奇行满足
$$
 R<\frac{s}{s+1}(1+E_r(\lambda e^{v\tau}))e^{-\delta/u},
 \qquad E_r(w)=w^r/C_r(w)^2,\quad
 \delta\ge0.268,\quad \tau<1.3s/u<0.44.
$$
若 $r\le p/10$，用该文 (4) 的对数导数至多 1，因 $1.3s/p<0.268$，所以 $G>D_k$。其余 $r>p/10$ 时只保留 $C_r$ 最高项，得 $E_r(\lambda e^{v\tau})\le4.001\lambda/(r+1)^2$，故 $G>-4.01\lambda/k>D_{115}(\lambda)$。

$u<1$ 时双格和非零容斥平移都没有贡献，行由 Pascal 恒等式合并为 $\binom n{r+s}$。两邻列的下标为 $r+s\pm2$。在右邻非零时 $R<(r+s)(r+s-1)/((r+s+1)(r+s+2))<Q_k$，其余情形显然。

## 2　整数分片与有界权重

只剩 $1\le u\le3r+4$。置 $j=\min(115,k+\mathbf1_{2\mid k})$，$D_{K_0}$ 不超过 $Q_j(1-(j+1)\lambda^j/C_j^2)$。于是充分条件为
$$
 \big((d_0-j-1)C_j^2+(j+1)^2\lambda^j\big)b_{n,k}^2
      -d_0 C_j^2 b_{n,k-1} b_{n,k+1}>0,\qquad d_0=(k+1)(j+2).       \tag{2}
$$

**前六列。** 写 $n-\epsilon=mp+T$，$1\le m\le3r+3,\ 0\le T\le p$。对 $a=-1,0,1$，取 $i=r+a,\ l=s+a$。第 $k+a$ 列中首边标记 $b$ 和双格数 $g$ 固定时的贡献恰为
$$
 (\lambda p^2)^g\binom{i-b-g}g\sum_{t=0}^{\min(q,m-g)}
 (-1)^t\binom qt\binom{(m-g-t)p+T}{q+l},\qquad
 q=i-b-2g,\quad 0\le b\le\epsilon,\quad q,g\ge0.
$$
负上标取零。当 $T=p$ 时，新增的零上标在次数正时仍给零，次数零的项只从原点开始。故上式在整片格点上可用下降幂。代 $\lambda=200+Y$，(2) 在 $p,T$ 的总次数至多 $2(r+s)$。对 $T=0,\ldots,19$，以 $p-381288$ 为变量。对 $T\ge20$，改用 $T-20,p-T$。取每个 $Y$ 系数的全部一元或二元前向差分，原点值非负，常数项严格正。由 Newton 展开得证。[整数程序](recovery_low.py)和[7182 片记录](verification/recovery_low.txt)。

**其余有限列，$200\le\lambda\le400$。** $7\le k\le239,\ \max(1,k/100)\le u\le3r+4$ 用[平滑网格第 2 至 4、6 节](03-discrete-grid.md)，权重比较值改为 $1-D_{K_0}(\lambda)/(k+1)$，仍非减。$k\ge116$ 时取 $j=115$ 的奇数项。该权重带无需斜边限制，取格距下限零。数值范围用 $401^{241}725^{241}$ 代替原上界，外扩误差的运算路径不变。其中 $j$ 至多 115，比值中 $\lambda^j/C_j^2\le400$，相对余量仍足够。[程序](recovery_grid.cpp)由[检查器](check_recovery_grid.py)运行，[核验 64,321,633 个矩形](verification/check_recovery_grid.txt)。若 $u<k/100$ 且 $u\ge1$，用[短串定理](03-discrete-short.md)，与[之前的扩展](03-single-high.md)相同，把活动参数上界提高至 400，两处指数估计仍成立。

## 3　无界权重的正项包围

以下 $7\le k\le239,\ \lambda\ge400$。以 $p^{i+l}$ 除各行，乘积中的幂相同。用[平滑恒等式](03-discrete-grid.md)中的 $B_{q,l},f_{q,l}$，置 $W(i,g)=\binom{i-g}g$，越界时为零。第 $k+a$ 行的 $\lambda^g$ 系数为
$$
 W(i,g)B_{q,l}(u-g)+\epsilon v W(i-1,g) B_{q-1,l}(u-g),\qquad q=i-2g.
$$
$q=0$ 时第二项省略。令
$$
 M=\min(\lfloor u\rfloor,\lfloor(r+1)/2\rfloor),\qquad
 \xi=u-\tfrac12(r+s-2M-1)v,\qquad T=\xi-g.
$$
只需 $g\le M$。$\xi$ 的范围放大至 $[M-1/512,M+1]$，在最后一片将右端换成 $3r+4$。取 $V=0.00000263$。令 $\delta=1/64$ 当 $k\le20$，否则 $\delta=1/8$。以 $M+\delta$ 将每片分成两段。

**首段 $g=M$。** 中心系数下界取零。两侧系数上界取常数
$$
 W(i,g)\left(\frac{(\delta+2V)^d}{d!}+
 \epsilon\mathbf1_{q>0} V\frac{(\delta+2V)^{d-1}}{(d-1)!}\right),
 \qquad d=q+l.
$$
这是因为平滑后的两个自变量为 $T-(M-g+a)v$ 以及再加 $v/2$，而 $f_{q,l}(x)\le x_+^d/d!$。

**其余项。** 有 $T\ge X$，其中 $g<M$ 取 $X=M-g-1/512$，$g=M$ 取 $X=\delta$。以 $F=W(i,g) f_{q,l}(T)$ 为单位写上下界。先列三个初等比较
$$
 f(T+h)\le(1+h/T)^d f(T)\quad(h\ge0),\qquad
 f''(T)\le d(d-1)f(T)/T^2,\qquad
 f_{q-1,l}(T)\le(1+d/T)f_{q,l}(T)\quad(q\ge1).
$$
第一式在积分中按比例放大每个均匀坐标，积分域只会缩小。对 $f$ 和 $f'=f_{q,l-1}$ 分别取右导数界即得第二式。把第一式反向用于 $f_{q-1,l}(T-h)$，对 $0\le h\le1$ 积分，得到相对下界 $T[1-(1-1/T)_+^d]/d\ge T/(T+d)$，这给出第三式。

写 $J=M-g+a$。两侧行的上界为
$$
 F\left(\frac1{1-d(-J)_+V/X}
 +\epsilon\mathbf1_{q>0} V\frac{1+d/X}{1-d(1/2-J)_+V/X}\right).
$$
使用了 $(1+h)^d\le1/(1-dh)$。中心行舍去标记项，利用平滑误差式 (2)，得到下界
$$
 F\left(1-\frac{d(M-g)V}X-
 \frac{(d+1)d(d-1)V^2}{24X^2}(1-w/16)^{-16}\right),
 \quad w=\frac{(d-2)(r+s-2M-1)V}{2X}.
$$
这里对 $f_{q,l-2}$ 使用尺度比较，再用 $e^w\le(1-w/16)^{-16}$。程序逐项检查 $w<5$ 和正性。

## 4　最高两次与 Hermite 插值

先把 (2) 中的 $\lambda$ 换成 $400(1+y)$。左侧正乘积记 $L$，减去的正乘积记 $B$。用上节下界替代 $L$ 的中心行，用上界替代 $B$ 的两行，对每个 $y$ 系数都成立。程序比较至
$$
 2\min(M,\lfloor r/2\rfloor)+j-2\mathbf1_{M\le\lfloor r/2\rfloor}.
$$

当 $M\le\lfloor r/2\rfloor$，另有最高两次。最高次只来自 $L$，非负。次高次的 $B$ 只可能来自双格数都是 $M$ 的两侧行。若 $r=2M$ 则左邻行无此项。其余情况下 $0\le u-M\le1$，三行的这个系数都是下式按 $b=0,\ldots,\epsilon$ 求和
$$
 p^{2M-i-l} W(i-b,M)\binom{p(u-M)}{i+l-2M-b}.
$$
其两邻乘积不超过中心平方。确实，对任意一对标记，$W(\cdot,M)$ 与二项式行均对数凹，把两邻下标改到相同标记的中心，两个下标之和不变、距离不增。若某项越界，左邻右邻乘积为零时无需比较。$C_j^2$ 的最高系数是 $((j+1)/2)^2$。次高次用中心最高项比较，扣掉 $B$ 后，多出的系数因子至少为
$$
 (j+1)^2\big(400(2M+j)-(j+1)/4\big)>0
$$
（略去共同的 $400^{2M+j-1}$）。这两次允许为零，常数次由下方检验严格为正。当 $M>\lfloor r/2\rfloor$ 时程序比较了全部次数。

在每个子区间 $[a,b]$ 内，两个包围的每个 $y$ 系数都是非负常数和样条乘积的非负组合。$l\ge6$ 保证有连续五阶导数，第六阶导数几乎处处非负。对下界作五次 Hermite 插值，左右节点分别取重数 4 和 2。对上界分别取 3 和 3。误差号由 $(x-a)^4(x-b)^2$ 及 $(x-a)^3(x-b)^3$ 给出。跨样条节点时也成立，例如与非负光滑核卷积后取极限。若下界左端已超过上界右端则直接接受，否则检查两插值之差的六个 Bernstein 系数都为正。程序按端点处的归一化导数直接写出这些系数，未通过则对分。

**算术复核。** [程序](recovery_finite.cpp)使用和[平滑网格](03-discrete-grid.md)相同的扩展精度、就近舍入和禁止融合设置。分点为 $2^{-20}$ 的倍数。样条递推的非零贡献至少为 $2^{-20\cdot481}/481!$，形成积前正的样条值至少为 $64^{-481}/481!$，来自积分中小于 $1/64$ 的单纯形部分。首段常数项可用同一下界。行的正项上界可取 $10^6\cdot2^{242}800^{121}725^{241}$，再乘参考多项式及三阶导数尺度，均在正规指数范围。$d\le481,\ X\ge1/64$，当 $X<1/8$ 时 $d\le44$。由此上节分母均大于 $0.9$，中心因子大于 $0.8$（在 $d>44$ 时用 $w<2.44$）。用正项运算的最大路径计误差，单个样条路径少于 6000 个舍入因子，乘比例、按二项式平移、两次乘积求和及低阶导数组合，每项总数小于 30000。末步作差按绝对贡献和外扩 $10^{-11}$，大于两侧误差之和。若比例上界比较或任一 Bernstein 检查失败，不把浮点接近零判成通过。

[整段复核器](check_recovery_finite.py)核对每列的初始片数、对分数和端点数。[结果](verification/check_recovery_finite.txt)为 2,165,969 个端点评估，2,050,633 个最终区间。由此完成 (1)。
