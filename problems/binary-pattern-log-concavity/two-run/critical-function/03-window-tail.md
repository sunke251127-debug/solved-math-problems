# 全部剩余参数的长串排除

[四方向与精确行](01-zeta2.md) · [原均值证明](03-discrete-long.md) · [候选上界](03-window.md) · [检验](check_window_tail.py) · [有限部分](window_tail.cpp)

## 定理

设 $p\ge8$，$v=1/p,\ u=(n-\epsilon)/p,\ \lambda=z/p^2$。用[奇列最小根](04-critical.md) $A(p)$ 定义
$$
 L_p=\begin{cases}
 A(p)/p^2,&8\le p\le34,\\
 1169529/p^2,&35\le p\le43,\\
 605,&p\ge44 .
 \end{cases}
$$
若 $0\le\lambda\le L_p$ 且 $u\ge3r+4$，则四方向、任意分数 $k\ge1$ 上
$$
 \boxed{\ G_{n,k}>D(p,z,k).\ }                                     \tag{1}
$$
此处 $r$ 是铺砖行号，方向 I 有 $r=k+1,\ s=k$，方向 II、III 为 $r=s=k$，方向 IV 为 $r=k,\ s=k+1$。权重范围特意放大，覆盖[候选上界](03-window.md)中的每个实际 $p$。$p=44$ 处 $1169529/44^2<605$。对 $p>2624$ 若采用[后续大参数公式](03-next.md)，归一化上界也远小于 605。

**证明要点。** 把离散单格的半个格距偏移吸收到一次活动参数变化里。Cassini 余项的对数增量受一个双曲函数比控制。这样只须对 $8\le p\le42$ 的 1029 对奇行参数另做有限检验。

## 1　斜线比较的增量

记 $H_i,W_i,U,V,f_\ell,C_i^\ell,B_i^\ell,m_{i,\ell},\widetilde m_{i,\ell}$ 如[离散长串证明](03-discrete-long.md)，$A_i$ 专指 $H_i$ 的质量。$U$ 在 $v,2v,\ldots,1$ 上均匀，$V$ 固定平移 1，$W_i=H_i+\epsilon v H_{i-1}$，$f_\ell(a)=\prod_{j<\ell}(a-jv)$。简写 $f=f_s$，$B_i=B_i^s(u)$，
$$
 R_*=\frac{B_{r-1}B_{r+1}}{B_r^2},\qquad
 R=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}.
$$
原证明第 2 至 4 节适用，现用 $a-i\ge 2(r+1)$，因为 $u-r-2\ge 2(r+1)$。于是 $a-i-sv\ge(15/8)(r+1)$，取 $c=0.54$。指数倾斜的二格矩界 $\cosh(c)/6+v^2 e^c<2/9$，单格矩界 $\cosh(c)/12<1/9$，最终方差上界 $i/8$，均值导数上界 $0.036$，均按原证明得到。由此仍有原来的格点平移次序与两步 Cassini 比较。

对 $H_{r+1}$ 的单格分支，平移 $x$ 至少产生 $0.964x$ 均值增量，按下降幂加权的归一前相对因子在 $[e^{-cx},1]$ 内。$xe^{-cx}$ 递增，右端点和给
$$
 0.964\int_0^1 xe^{-cx}dx\ge0.964(1/2-c/3+c^2/8-c^3/30)>0.335 .
$$
双格分支相对于 $m_{r-1,s}$ 的增量至少 $0.964$。又
$m_{r-1,s-1}-m_{r-1,s}<0.067$，由方差公式即得。

先设 $r$ 为奇数，置 $\alpha=(1+\sqrt{1+4\lambda})/2$。有
$$
 a=\frac{C_r^s(u)}{C_{r-1}^s(u)}\le\alpha .
$$
$r=1$ 时显然。较大的奇行用无标记偶行 Cassini 得 $C_{r-1}^s/C_{r-2}^s\ge a$。平移使行值不增，故 $a\le1+\lambda/a$。因此在 $H_{r+1}$ 中双格分支份额至少为
$$
 \pi=\frac{0.58(\alpha-1)}{1+0.58(\alpha-1)}
$$
因为 $e^{-c}>0.58$ 且 $\lambda/\alpha=\alpha-1$。同理 $C_{r+1}^s/C_r^s\ge0.58\alpha$。记 $b=0.335+0.629\pi$，则 $b\le0.58\alpha$。对标记混合 $W_{r+1}$，原分支至少占 $1/(1+v/(0.58\alpha))$，另一个分支的均值不低于 $m_{r-1,s}$。于是
$$
 v+\widetilde m_{r+1,s}-\widetilde m_{r-1,s-1}>
 v+\frac b{1+v/(0.58\alpha)}-0.067
 \ge0.268+0.629\pi=:\delta(\lambda).
$$
由斜线比较式
$$
 R=\frac{s}{s+1}R_*
 \frac{u-sv-\widetilde m_{r+1,s}}{u-(s-1)v-\widetilde m_{r-1,s-1}}
 < \frac{s}{s+1}R_* \exp(-\delta(\lambda)/u).                \tag{2}
$$
对偶行只用单格下界与 $C_{r+1}^s/C_r^s\ge0.58$，上式中可取 $\delta=0.268$。

## 2　用权重变化吸收格距

设 $r$ 奇，$E_r(w)=w^r/A_r(w)^2$。由两步 Cassini 及 $f$ 对数凹，
$$
 R_*\le1+\frac{\lambda^r f(u-r/2)^2}{B_r^2}.
$$
令
$$
 \tau=\frac{s}{u-r(1+v)/2-sv}<1.3s/u<0.44.
$$
给定 $g$ 个双格，$r-2g$ 个单格的总代价加上双格代价，均值为 $r/2+v(r-2g)/2$。$f$ 在有关范围凸。按双格数分别应用 Jensen，再对 $\log f$ 用导数上界 $\tau$，有
$$
 B_r\ge f(u-r/2)\sum_g\binom{r-g}g\lambda^g
         e^{-v\tau(r-2g)/2}
 =f(u-r/2)e^{-rv\tau/2} A_r(\lambda e^{v\tau}).
$$
得到
$$
 \boxed{\ R_*\le1+E_r(\lambda e^{v\tau}).\ }                    \tag{3}
$$

令 $m=r+1,\ w=(2\sinh\sigma)^{-2},\ x=\tanh\sigma$。解二阶递推得
$E_r(w)=1/[(1-x^2)\sinh^2(m\sigma)]$。于是
$$
 0\le T_r(w):= \frac{d\log(1+E_r(w))}{d\log w}
   =\frac{x(m\coth(m\sigma)-x)}
           {1+(1-x^2)\sinh^2(m\sigma)}
 \le m\frac{\sinh(2\sigma)}{\sinh(2m\sigma)} .                    \tag{4}
$$
右端随 $w$ 非减，例如将分母分子之比写为等比和，对相反指数配对即可。由 $e^{0.44/p}\le1+0.46/p$，在 $a\le\lambda\le c_0$ 上只须检验
$$
 \frac{1.3}{p}m^2\frac{\sinh(2\sigma_0)}{\sinh(2m\sigma_0)}
 <\delta(a),\qquad
 (2\sinh\sigma_0)^{-2}=c_0(1+0.46/p).                          \tag{5}
$$
确实对 (4) 在 $\log\lambda$ 至 $\log\lambda+v\tau$ 积分，(5) 保证增量小于 $\delta(\lambda)/u$。权重零处由 (3) 直接处理。结合 (2) 得
$$
 R<\frac{s}{s+1}(1+E_r(\lambda))\le 1-\frac{D(p,z,k)}{k+1}.
$$
最后一式是[长串比较末段](03-discrete-long.md)的奇列参考比较。

**偶行。** 若 $\epsilon=0$ 或 $\lambda\ge1/4$，由 $v(1+v)e^c<1/4$ 以及两步 Cassini 的 $D_2$ 初值得 $R_*\le1$。剩余的 $s=k,\ \epsilon=1,\ \lambda<1/4$ 用同一初值，得到
$$
 R_*-1\le \frac{\lambda^{r-1}v(1+v) f(u-r/2) f(u-r/2+1)}{B_r^2}
 \le (1/4)^{r-1}v(1+v)e^{c+0.44rv}<\frac1{r(r+2)}.
$$
这里用上面分组 Jensen 的 $g=0$ 项。最后一步从 $r=2$ 起相邻比小于 0.27。结合 (2) 得 $R<Q_k$。

## 3　余下 1029 对参数

[有理数程序](check_window_tail.py)在 $p=8,\ldots,44$ 检查 (5)，把上端向上取到整数。$p\ge44$ 用 $p=44$ 的放大盒 $0\le\lambda\le605$。用
$$
 H_m=\frac{\sinh(2m\sigma_0)}{\sinh(2\sigma_0)},\quad
 H_0=0,\ H_1=1,\ H_{m+1}=(2+1/w_0) H_m-H_{m-1}
$$
作整数递推，$w_0=c_0(1+0.46/p)$。取偶数 $2\le m\le128$。因 $w_0<1100$，有 $\sigma_0>1/70$。当 $m\ge128$ 时 $m^2/\sinh(2m\sigma_0)$ 严格递减，对数求导即可。这样覆盖无穷多行，仅留下 $8\le p\le42,\ 5\le r\le113$ 内的 1029 对参数。

对这些参数用[正系数多项式检验](window_tail.cpp)。取 $N_0=p(r+1)+r+2,\ n-\epsilon=N_0(1+y)$。只须 $y\ge0$，本页的长串范围包含在内。归一化后，三行 $i=r+j,\ \ell=s+j,\ j=-1,0,1$ 分别乘 $\ell!/(p^i N_0^\ell)$，所得值记 $Y_j$。按 $b=0,\ldots,\epsilon$ 和双格数 $g$，
$$
 Y_j=\sum_{b,g}v^b\binom{i-b-g}g\lambda^g
 \mathbb E\prod_{a=0}^{\ell-1}\left(1+y-\frac{pg+\sum U_\nu+a}{N_0}\right),
$$
此处 $U_\nu$ 在 $1,\ldots,p$ 均匀，共 $i-b-2g$ 个。令
$$
 J=A_{r-1}A_{r+1}Y_0^2-A_r^2Y_{-1}Y_1 .
$$
$J>0$ 就得到 $R<s(1+E_r)/(s+1)$。最高次 $y^{2s}$ 的系数非负，这是质量 Cassini。具体地，令 $d=\epsilon v,\ M_i=A_i+d A_{i-1}$，该系数为
$\lambda^{r-1}[\lambda(M_r^2-A_r^2)+d(1+d) A_r^2]$。

当 $\epsilon=0$ 时，再单独处理 $y^{2s-1}$。令 $\mu_i=i-2\lambda A_i'/A_i$ 是未偏置的单格期望。最高次后一项的系数除去正因子为
$$
 p+1+\frac{(s-1)\mu_{r-1}+(s+1)\mu_{r+1}-2s\mu_r}{2}.
$$
这是因为第 $i$ 行的均值代价为 $ip/2+\mu_i/2$。当 $s=r+1$ 时即[奇列一阶量](04-critical.md) $d_r$，当 $s=r$ 时比它多 $T_r(\lambda)\ge0$，由质量 Cassini 取对数导数。它在 $z\le A(p)$ 非负，$p\ge35$ 时由 $A(35)>1169529$ 及 $A$ 递增也成立。

其余各次 $y^a$ 的系数要严格为正。取 $Z$ 为程序中向上取整的归一权重界，代 $\lambda=Zt$。为只用正数运算，把 $X=\sum(p-U_\nu)$ 写进 Vandermonde 展开。对应期望等于
$$
 \sum_{q=0}^\ell \binom{\ell}q
 \frac{q!\,\mathbb E\binom Xq}{N_0^q}
 \prod_{a<\ell-q}\left(1+y-\frac{p(i-b-g)+a}{N_0}\right).
$$
期望由独立和的二项式卷积递推，单次的 $q$ 阶值为
$q!\binom{p}{q+1}/(pN_0^q)$。各乘积因子常数项严格正。分别算 $J$ 两项的系数，再分别取 $t$ 的前缀和。若前缀和逐项严格比较，则在 $[0,1]$ 原多项式严格比较，由部分求和即得。程序只取一轮前缀和，计算到 $2r-1$ 次。这也避免减去接近的两个大数。

**浮点保证。** 禁止快速数学优化和融合乘加，要求扩展精度尾数至少 64 位，舍入到最近。所有输入整数及正数常数的分子分母均可精确录入。运算路径中 Pascal 递推少于 130 次，单次矩递推不足 520 次，矩卷积每级累计至多 43 项，共少于 130 级。卷积前每条积路径含两项的累积误差，平方卷积每一输出再累加至多 $60\cdot116$ 项，最后的质量卷积、部分和与比较不到 2000 次。对和取较大相对误差、积取误差因子乘积，沿展开后任一非零乘积计入的舍入总数低于 $10^6$，包括二项式系数的反复使用。非零输入因子下界 $1/N_0$，矩单格 $q$ 阶正项至少 $N_0^{-q}$，故非零中间量均大于 $10^{-2000}$。由 $N_0<10^4$，所有期望多项式的非负系数和至多 $2^\ell$，各质量小于 $2^{115}1100^{58}$，加上中间卷积和前缀的项数，全部小于 $10^{2000}$。检验阈值 $1+2\cdot10^{-12}$ 远大于 $10^6$ 次单位误差 $2^{-64}$ 的双侧损失。所得最小相对差仍超过 $2\cdot10^{-5}$。

[核验记录](verification/check_window_tail.txt)覆盖 4116 组行及 51,247,844 次前缀比较。解析界中的数值常数由有理 Taylor 界复核。复算可执行

~~~sh
python -B -S check_window_tail.py 6
~~~
