# 最大切换截断的两次取整

2026-12-20 · [最大截断与粗分界](03-return-count.md) · [返回位置的两阶有限修正](03-return-location.md) · [连续及整数模式的密度最优值](03-density-optimal.md)

设 $K_{\rm sw}(P)$ 是给定 $P$ 时最优函数有无穷次切换的最大截断。它对充分大的 $P$ 存在且为奇数。以下把[切换规律](03-return-count.md)中还可能含指数多个整数的分界带缩到至多两个相邻奇数，并计算模式长度必须取整数带来的偏移。模型的实际参数始终为整数，中间用实变量确定候选。

## 1　模式长度的取整效应

用连续变量 $m=\exp(L)/4$，在 $|L-2P-6|\le1$ 内按[一阶临界式](03-return-long.md)第 1 节取实延拓的根，记为 $h_*(P,L)$。具体地 $\sigma=h_*/(2m),\ x=\tanh\sigma$，
$$
 \begin{split}
 T_m&=\frac{x(m\coth(m\sigma)-x)}{1+(1-x^2)\sinh^2(m\sigma)},\\
 J_m&=\frac x2\big((m+1)\tanh((m+1)\sigma)-(m-1)\tanh((m-1)\sigma)\big),\\
 0&=P+1-mT_m+J_m.
 \end{split}
$$
取 $h_*=L+O(1/L)$ 的解。令
$$
 W(L)=\frac{P^2}{4\sinh^2\sigma},\qquad
 d(L)=\frac{m}{m+1}\left(1-\frac{m\cosh^2\sigma}{\sinh^2(m\sigma)}\right).
$$
若 $m$ 为偶整数，这就是第 $m-1$ 奇列的一阶临界权重及其参考值。记 $Z_{\mathbb R},Z_{\mathbb Z},q$ 为[密度最优值](03-density-optimal.md)的两个函数和实数最优参数。令 $\widehat L$ 是方程
$$
 \log Z_{\mathbb R}(d(L))=\log W(L)
$$
在上述带内的唯一解。记 $\widehat p=q(d(\widehat L))$，$L_{\rm sw}=\log(4(K_{\rm sw}+1))$。

**定理 1。** 当 $P\to\infty$，
$$
 \boxed{\quad L_{\rm sw}=\widehat L+
       \frac{2}{\widehat L^5}\operatorname{dist}(\widehat p,\mathbb Z)^2
                     +o(P^{-5}).\quad}                            \tag{1}
$$
因此模式长度的取整会把可能发生无穷切换的范围向更大的截断移动。位移在对数尺度的五阶出现，仍远大于截断自身每次跳 2 的尺度。

**定理 2。** 当正整数 $P$ 按自然密度计数，
$$
 \lim_{X\to\infty}\frac1X\#\{P\le X:
       \widehat L^5(L_{\rm sw}-\widehat L)\le v\}
   =\sqrt{2v},\qquad 0\le v\le1/2 .                             \tag{2}
$$
可忽略任意有限多个尚未进入渐近范围的 $P$。沿任意固定正公差的等差数列也成立。

### 证明取整公式

写 $s=L-2P-6$。由[分界求导](03-return-count.md)式 (6) 及其双曲式证明，在 $|s|\le1$ 上一致有
$$
 d(L)=(4+s+o(1))/L,\quad d'(L)=(1+o(1))/L,\quad
 (\log W)'=2+o(1),\quad \log W\sim2L.
$$
这些估计在固定宽带上仍成立，因为 $h_*=L+O(1/L)$。由[密度最优值第 1 节](03-density-optimal.md)，
$$
 \Phi(L)=\log Z_{\mathbb R}(d(L))-\log W(L)
$$
两端符号相反，导数为 $-(8/(4+s)^2+o(1))L$，故有唯一根 $\widehat L=2P+6+o(1)$。其附近 $\Phi'=-(1+o(1))L/2$。

当 $L-\widehat L=O(P^{-5})$ 时，$T=8/d(L)\sim2L$，$q(d(L))-\widehat p=O(L^2|L-\widehat L|)$。[密度最优值式 (2)](03-density-optimal.md)给出
$$
 \log Z_{\mathbb Z}(d(L))-\log W(L)
 =\Phi(L)+\widehat L^{-4}\operatorname{dist}(\widehat p,\mathbb Z)^2+o(P^{-4}).
$$
该式的整数候选均远大于 $P$。在此范围，固定 $p$ 的密度最小值对 $\log z$ 的导数为 $-(8+o(1))/t^2$，$t\sim2L$，见[返回位置式 (3)](03-return-location.md)。因此若右侧正且大于固定正数乘 $P^{-4}$，则在 $W$ 处相关的全部整数模式的密度最小值都超过 $d(L)$ 至少固定正数乘 $P^{-6}$。若右侧负且离零同样远，至少有一个相反的严格比较。这里可直接对 $p\sim L^2$ 的候选应用中值定理，其余模式由[第二阶定位](03-return-count.md)排除。实际的有限列修正及整数串长误差为 $O(L^C/m)$，不能改变符号。

取任意 $\delta>0$，在 $\widehat L+(2\operatorname{dist}(\widehat p,\mathbb Z)^2\pm\delta)/\widehat L^5$ 处把 $m$ 取到最近偶数。$L$ 的变动只有 $O(1/m)$，故左右两处恰好给出相反的切换判定。由[奇截断的严格顺序](03-return-count.md)夹住最后一个奇数，得 (1)。

### 证明分布

在连续根处写 $D=4(P+1),\ T=8/d(\widehat L)$。一阶临界式和 $d$ 的表达式给
$$
 h_*=\frac D{2(1-8/T)}+O(\exp(-P)),\qquad
 \widehat L=h_*+\log(1-8/T)+O(\exp(-P)).
$$
指数误差吸收 $P$ 的固定幂。因 $\log W=2\log(Pm/h_*)+O(\exp(-P))$，由 (1) 所引的密度展开得
$$
 T+\log T+9-\log8+O(1/T)
 =\frac{D}{1-8/T}+2\log(1-4/D)+4\log(1-8/T)-2\log8+O(\exp(-P)).
$$
故 $T=D-\log(8D)-1+O(\log D/D)$，代入 $q=T^2/4+13T/3+O(1)$ 得
$$
 \widehat p=4P^2-2P\log P+(70/3-2\log32)P+O(\log^2 P).            \tag{3}
$$
余项可微分到任意指定阶，第 $i$ 阶为 $O_i(\log^2 P/P^i)$。理由是先在双曲式中用 $\exp(-h_*)$ 展开，所有所用偏导的指数余项仍是指数小量。以 $h_*-L,\ T/D$ 为待定量，第一式用 $m=\exp(L)/4$，可将 $1-d=\exp(L-h_*)$ 加指数误差先解出 $L-h_*$。代入临界式再解出 $h_*$。所得最后一个方程除以 $D$，在 $1/D$、$(\log D)/D$ 为小参数时，关于 $T/D$ 的导数趋于 1。[密度实分支](03-density-optimal.md)的光滑隐函数展开允许逐阶微分。因此 (3) 的余项界也具有上述导数控制。

在整数上去掉 $4P^2$，所得实函数的二阶导数为 $-2/P+O(\log^2 P/P^2)$。给一个直接的均匀分布论证。固定非零整数倍数，考虑指数和的相位 $f$。在 $[N,2N]$ 上 $f'$ 单调、变幅有界、$|f''|\asymp1/N$。删去 $f'$ 距整数小于 $N^{-1/2}$ 的部分，一共只删去 $O(\sqrt N)$ 个整数点和有限个分段端点。余下每段上 $\Delta f(n)=f(n+1)-f(n)$ 单调且离整数至少 $N^{-1/2}$。写
$$
 e^{2\pi\mathrm i f(n)}=
 \frac{e^{2\pi\mathrm i f(n+1)}-e^{2\pi\mathrm i f(n)}}{e^{2\pi\mathrm i\Delta f(n)}-1}.
$$
分部求和，分母倒数的总变差为 $O(\sqrt N)$，因为其实部为常数、虚部为余切的常倍数。因此每个非零倍频的指数和是 $O(\sqrt N)$。二进分段求和后用 Weyl 判据，$\widehat p$ 的小数部分均匀分布，等差子列同理。将均匀变量 $U$ 映成 $2\operatorname{dist}(U,\mathbb Z)^2$，即得 (2)。

## 2　最后一个奇数只需比较相邻候选

下面在绝对尺度上处理整数截断。保留精确的 $W(L),d(L)$，用[返回位置式 (5)](03-return-location.md)中的 $J,\mathcal C_{\rm I},E_{\rm I}$，这些量全在各 $p,z$ 的实密度极小点计算，与列本身无关。取整数 $3P^2\le p\le5P^2$。对于 $a=1,2$ 定义
$$
 B_a(L)=\min_p\left(J(p,W(L))+
 \frac{\mathcal C_{\rm I}(p,W(L))}{m-a}+
 \frac{E_{\rm I}(p,W(L))}{(m-a)^2}\right)-d(L).
$$
令 $B_a(L_a)=0$，$M_a=\exp(L_a)/4$。$a=1$ 对应奇截断，$a=2$ 对应同对的偶截断。

**定理 3。** 在 $|L-2P-6|\le1$ 每个 $B_a$ 恰有一个零点。有
$$
 M_1-M_2\sim \frac{L_1}{2M_1},\qquad
 K_{\rm sw}(P)=2\left\lfloor\frac{M_1+O(1/(M_1 L_1^2))}2\right\rfloor-1 .
                                                                    \tag{4}
$$
把 $1$ 换成 $2$，末尾改为减 2，就得到最后一个偶截断。若只要求 $o(1)$ 的绝对精度，可去掉 $E_{\rm I}$ 项，此时取整符号内的误差改为 $O(L_1^C/M_1)$。以上是候选定位，不能在 $M_a$ 离偶数极近时直接忽略取整误差。

**证明。** 这些 $p$ 都有 $p\asymp L^2$，所有实际竞争者最终在区间内部。固定 $p$ 的每个分支导数是 $-(1+o(1))/L$，由[返回位置式 (3)](03-return-location.md)与 $d'(L)$ 得到，有限修正和导数是指数小量。取最小值仍保留同样的上下差分界。两端符号相反，由 $J=(4+o(1))/L,\ d=(4+s+o(1))/L$ 即得。相同 $L$ 下两式之差
$$
 B_1-B_2=(1/2+o(1))/m^2
$$
因为对每个相同 $p$ 都有 $\mathcal C_{\rm I}=-1/2+o(1)$，最小值允许换分支。因此 $L_1-L_2\sim L_1/(2M_1^2)$，得首式。对偶数 $m$，实际比较值 $F_{P,m-a}(W)-d$ 和 $B_a$ 相差至多 $O(1/(L^3m^2)+L^C/m^3)$，第一项来自长度取整，第二项来自 (5) 的余项。除以斜率再换回 $m$ 就得到 (4)。

计算 $B_a$ 在根附近的最小值时，也可以只比较实密度最优模式两侧的两个整数。由[位置定理第 4 节](03-return-location.md)，舍去其他整数模式的代价至少为常数乘 $L^{-6}$，不会被修正项改变。该缩小不改变 (4) 的精度。上述判定自某个统一起点后成立，本页没有给出该起点的数值。
