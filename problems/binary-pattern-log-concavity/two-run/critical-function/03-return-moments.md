# 低密度的两根展开，保留两阶长度导数

2026-12-20 · [返回点](03-return.md) · [长串的严格判号](03-return-long.md) · [精确的格点计数](03-discrete-grid.md)

本页在铺砖的单格数通常不超过对数级时使用。$r,s=k+O(1)$，$r,s$ 按方向取值，$p,r\to\infty$。$u=(n-\epsilon)/p,\ v=1/p,\ \lambda=z/p^2$。定义
$$
 A=u-r/2,\qquad t=s/A,\qquad
 \tau=\sum_{a=0}^{s-1}\frac1{A-av},\qquad
 \phi(\tau)=\frac{\tau/p}{\exp(\tau/p)-1}\frac{\sinh(\tau/2)}{\tau/2}.
$$
注意本页 $t$ 的定义仅限下降幂展开，与[积分半径参数](03-return-saddle.md)区分。$\phi$ 是 $U-1/2$ 的 Laplace 变换，$U$ 均匀取值 $v,2v,\ldots,1$。令
$$
 \begin{aligned}
 C_i(\tau)&=\sum_g\binom{i-g}g\phi(\tau)^{i-2g}\lambda^g,\qquad
 Z_i=C_i(\tau)+\epsilon v\exp(\tau/2)C_{i-1}(\tau),\\
 \sigma&=\operatorname{arsinh}(\phi(\tau)/(2\sqrt\lambda)),\quad
 \xi=\sqrt\lambda\exp(\sigma),\quad \rho=\exp(-2\sigma),\quad m_r=r+1 .
 \end{aligned}
$$
约定 $C_{-1}=0$。解二阶递推可得
$$
 Z_i=\frac{\xi^i}{1+\rho}
 \left[1+d+(-1)^i\rho^{i+1}(1-d/\rho)\right],\qquad
 d=\epsilon v\exp(\tau/2)/\xi .                                  \tag{1}
$$

## 1　有限密度，两个根都不可略去

若 $r/\sqrt\lambda$ 有界、$t$ 落在固定正紧区间，则
$$
 R=\frac{s}{s+1}\frac{C_{r-1}C_{r+1}}{C_r^2}(1+o(1)),\qquad
 \frac{C_{r-1} C_{r+1}}{C_r^2}=
 \begin{cases}
 1+\cosh^2\sigma/\sinh^2(m_r\sigma),&r\text{ 奇},\\
 1-\cosh^2\sigma/\cosh^2(m_r\sigma),&r\text{ 偶}.
 \end{cases}                                                     \tag{2}
$$
此处 $\tau=t+o(1)$，即使奇数行中心趋近相消，该误差也是相对误差。

事实上，三行 $j=-1,0,1$ 除以 $p^{r+s+2j}$。若有 $g$ 个双格、首边标记 $a\in\{0,\ldots,\epsilon\}$，则单格数 $q=r+j-2g-a$。对应的长度项是
$$
 \frac1{(s+j)!}\mathbb E\prod_{i=0}^{s+j-1}(A-iv-Y_j),
 \qquad Y_j=j/2+\sum_{\nu=1}^q(U_\nu-1/2)-a/2,                     \tag{3}
$$
乘以 $v^a\binom{r+j-a-g}g\lambda^g$。在格点上若不能容纳就取零。将 (3) 除以 $F_{s+j}=\prod_{i<s+j}(A-iv)/(s+j)!$，再提出倾斜因子 $\exp(-\tau Y_j)$。对每个固定 $q$，余下因子一致趋于 1。它在所有 $q$ 上也有常数上界，因为 $\log(1-y)\le-y$，且变动一个分母只多出 $O(|Y_j|/r)=O(1)$。倾斜后的总质量恰为 $\exp(-j\tau/2) Z_{r+j}$。在这个分布下 $\mathbb E\,2^q=O(1)$，由 (1) 将 $\phi$ 换成 $2\phi$ 即得。奇数行的 $1-\rho^{i+1}$ 可小至零附近，但它与 $\min(1,r\sigma)$ 同阶，$d=O(v\sigma)$，换参后两者的比仍有界。由截尾得整行相对误差 $o(1)$。同理 $Z_i/C_i=1+o(1)$。最后 $F_{s-1}F_{s+1}/F_s^2=s(A-sv)/((s+1)(A-(s-1)v))$ 得 (2)。第二式也可直接由 Cassini 得出。

## 2　长串的导数展开

现在假设
$$
 y_0=(r+1)\operatorname{arsinh}(1/(2\sqrt\lambda))\le C\log r,\qquad 0\le t\le1/4.
$$
$t=0$ 对应无穷长度，由极限取值。此范围 (3) 无需截断，全部因子为正。设 $y=m_r\sigma$，定义
$$
 B(t)=\log\frac{s}{s+1}+\log\frac{A-sv}{A-(s-1)v}
       -\frac1{A-sv}-\frac14\sum_{i<s}\frac1{(A-iv)^2},\qquad
 J(t)=\log(C_{r-1} C_{r+1}/C_r^2).
$$
则存在仅依赖 $C$ 的常数 $D$ 使对 $a=0,1,2$
$$
 \left|\frac{d^a}{dt^a}\{\log R-B(t)-J(t)\}\right|
 \le \frac{(\log r)^D}{r}\left(\frac1r+\exp(-2y)\right).          \tag{4}
$$
各项均按 $A=s/t$ 延拓。直接展开分母，在 $t\to0$ 时
$$
 B'(t)=-(1+o(1))/r,\qquad B''(t)=-(1/2+o(1))/r,\qquad
 B(t)\le\log(s/(s+1)).
$$

**证明。** 以下 $O_2$ 表示函数及前两阶导数均按所写量估计。记 $L_r=(\log r)^{O(1)}$，允许固定次幂变化。已知 $\sigma=O(\log r/r)$ 且关于 $\tau$ 的固定阶导数为 $O(\sigma)$。$(A-iv)^{-1}$ 及其导数为 $O(1/r)$，$\tau$ 及其导数有界。设 $d_1=1/(A-sv),\ w_2=\sum_{i<s}1/(A-iv)^2$。固定铺砖及长度，对 (3) 提取 $F_{s+j}\exp(-\tau Y_j)$ 后得到
$$
 1-jd_1Y_j-\frac{w_2}2 Y_j^2
       +O_2\big((1+q)^6/r^2\big)                                  \tag{5}
$$
（先在 $q\le(\log r)^2$ 使用）。确实，对数展开中一次项剩下 $-jd_1Y_j+O_2(|Y_j|/r^2)$，二次项改变求和上限的代价为 $O_2(Y_j^2/r^2)$，其余为 $O_2((1+q)^3/r^2)$。指数展开即得。倾斜后 $\mathbb E 2^q\le r^{O(1)}$，同第 1 节，因 $\xi(2\phi)/\xi(\phi)=\exp(O(\sigma))$。在尾部余下因子的模仍有常数界，微分两次至多损失 $r^{O(1)}$，由每个 $1-Y_j/(A-iv)$ 离零有界可知。倾斜期望的求导每次只增加一个 $Y_j$ 因子、其期望或有界导数因子，所以 (5) 求平均并取对数后的误差为 $O_2(L_r/r^2)$。

写 $b_j=-\partial_\tau\log Z_{r+j},\ c_j=\partial_\tau^2\log Z_{r+j}$，即 $Y_j-j/2$ 的均值和方差。于是 (3) 的行对数等于
$$
 \log F_{s+j}-j\tau/2+\log Z_{r+j}
 -jd_1(j/2+b_j)-\tfrac12 w_2((j/2+b_j)^2+c_j)+O_2(L_r/r^2).        \tag{6}
$$
现在列出 (1) 的三个推论，$j=\pm1$ 时
$$
 \begin{aligned}
 b_j,c_j&=O_2(L_r),\qquad b_+-b_-=O_2(L_r/r),\\
 b_j-b_0,\ c_j-c_0&=O_2(L_r(r^{-1}+\exp(-2y))),\\
 \log(Z_{r-1}Z_{r+1}/Z_r^2)-J&=O_2(L_r\exp(-2y)/r).
 \end{aligned}                                                    \tag{7}
$$
为说明一致性，将 (1) 的括号提出 $1+d$。令
$$
 \omega=\frac{\log(1+d)-\log(1-d/\rho)}2,\qquad
 y_j=(r+j+1)\sigma+\omega .
$$
$\omega\ge0$，它和任意固定阶的导数都是 $O(\sigma)$。剩余对数是 $\log(1\pm\exp(-2y_j))$。当 $y\ge1$，它和至四阶导数均为 $O(L_r\exp(-2y))$，保持奇偶改变 $j$ 或去掉 $\omega$ 再多一个因子 $O(L_r/r)$，用中值公式即可。当 $y<1$，负号情形先提出 $\log y_j$。剩余项在零附近实解析，且 $y_j/y=1+O(1/r)$ 连同至四阶导数成立，因为 $\omega/\sigma$ 光滑有界，$\log y$ 的正阶导数均有界。故同奇偶之差和去掉 $\omega$ 的差仍是 $O(L_r/r)$。最后，$\log\xi$ 的正阶导数为 $O(\sigma)$，其余不依赖 $j$ 的项在差中消去，得到 (7)。以上论证对 $j=0$ 的单项界也适用。

对 (6) 取两邻和减中心两倍。$jd_1(j/2+b_j)$ 给 $d_1$ 加 $O_2(L_r/r^2)$。平方项和方差给 $w_2/4$，其余项由 (7) 估计。包括前缀的对数差用 (7) 最后一式。代入 $F$ 比即为 (4)。证毕。
