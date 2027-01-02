# 返回时决定下确界的有限密度

2026-12-20 · [两段定理](03-return.md) · [反演估计](03-return-saddle.md) · [长串比较](03-return-long.md)

用 $j,m,L,h,\Lambda,F,D$ 如[两段定理](03-return.md)。以下 $P,K\to\infty$，不限制相对速度。实际参数 $p\ge P,\ k\ge K$，写 $\lambda=\Lambda(P/p)^2,\ u=(n-\epsilon)/p$。在需要时把 $u\le4r$ 改为 $u\le Cr$，其中 $C\ge4$ 为任意固定常数。

**命题。** 在 $h=L+O(1)$ 内一致地有
$$
 F_{P,K}(z(h))=(4+o(1))/L.                                      \tag{1}
$$
当 $0<h\le L+3$，$F-D$ 的唯一零点在 $L<h_V<L+6/L$，在它左边严格正，右边严格负。即使扩至 $h>L+3$，只要 $z\ge200P^2$，仍有 $F<D$。在 $h\le L+6/L$，若 $4\le u/r\le C$，则每个中心 $G>D$，无须附加一阶符号条件。

## 1　过大参数不能产生额外例外

记 $A=m\cosh^2(h/(2m))/\sinh^2(h/2)$。$h\le L+3$ 时 $A$ 离零有界，故 $D=m(1-A)/(m+1)$ 低于尺度项 $Q_K$。以下可沿任意序列取子列。先处理 $h$ 有界，此时 $A\asymp\Lambda/m\gtrsim m$。如 $G\le D+o(A)$，由[全参数量级界](03-all-scale.md) $G\ge-C_1\lambda/k$ 可知 $k/m,p/P$ 均有上界，$C_1$ 取绝对常数。因此 $\lambda\gtrsim k^2$。只考虑右邻非零。

若 $\lambda/k^2\to\infty$，用[高列逐系数证明](03-recovery-pair.md)并保留一处严格余量。除 $q=1,q'=-1$ 的配对外，其余贡献给
$$
 R\le128+o(\lambda/k^2)
$$
中的两项，因为丢弃双格的估计保留了 $(0.26(k-1))^{15}/15!$，故相对线性系数趋零。特殊配对中 $X\le n\le C'pk$，$X\ge p$。原证明的 $B/A$（此处是两个二项式的比）给出
$$
 \frac{B-A}{\sqrt{AB}}\ge2\sinh\!\left(\frac p2\log(1+w)\right),
 \qquad w=(s+1)/X.
$$
它至少为 $(1+\delta)pw$，其中 $\delta>0$ 只依赖 $C'$，当 $p,k$ 充分大即成立。事实上，若 $w\to0$，$pw$ 下极限严格正，使用 $\log(1+w)/w\to1$；若 $w$ 离开零，则 $(1+w)^{p/2}/(pw)\to\infty$ 一致成立。由此 $R\le128+(4-\delta')\lambda/k^2$。但 $D\sim-4\Lambda/m$，矛盾。

余下 $\lambda\asymp k^2$。取[反演参数](03-return-saddle.md)。若 $t\to\infty$，则 $a(t)\to\infty$，因为 $g\ge\exp(-t/p)$，从而 $re\to\infty$。由反演估计 $G\ge-o(k)$，不可能竞争。若 $t$ 有界，取子列使 $t\to t_0>0$。此时 $e=O(1/k)$，
$$
 u/r\longrightarrow1/2+1/t_0,\qquad
 a(t)\to\frac{\sinh(t_0/2)}{t_0/2}>1 .
$$
由[单格数展开](03-return-moments.md)第 1 节，偶数 $r$ 时 $R\le1+o(1)$。奇数 $r$ 时
$$
 R=1+\frac{1+o(1)}{\sinh^2((r+1)\operatorname{arsinh}(a(t)/(2\sqrt\lambda)))}+o(1).
$$
由于 $r\ge j$，$\sinh(cx)\ge c\sinh x$（$c\ge1$），上式的正增量乘 $k+1$ 至多为 $(1-\delta)A$，其中 $\delta$ 依赖 $t_0$。事实上两个双曲正弦自变量之比为 $(1+o(1))a(t)(r+1)p/(mP)$。仍是矛盾。由此 $h$ 有界时，有限密度部分连同其下确界都严格高于 $D$。

## 2　$h\to\infty$ 时的最低值

此时 $A=(1+o(1))\,4m\exp(-h)$，$\Lambda\sim m^2/h^2$，$\lambda=o(k^2)$。若 $t/\log r\to\infty$，有 $G>1/2$。其余取 $t=O(\log r)$。因 $a(t)$ 在 $t$ 有正下界时最终大于 $1+\delta$（有界 $t$ 用极限，无界 $t$ 用 $a(t)\to\infty$），所以 $re\to\infty$。若 $e$ 离开零，[反演估计](03-return-saddle.md)的次根误差指数小。若 $e\to0$，
$$
 2re=(1+o(1))a(t)\,\frac{rp}{mP}\,h .
$$
故次根对 $G$ 的贡献为 $o(A)$。当 $h=L+O(1)$ 时更是 $O(m^{-\delta_1})$，只须用 $r/m\ge1-O(1/m)$ 及 $w\exp(-cw)$ 在大 $w$ 上递减。若 $t\to\infty$ 且 $h=L+O(1)$，则 $re/\log r\to\infty$，因为 $(r/m)(\log m/\log r)$ 有正下界。

因此 $h\le L-1$ 时 $D$ 负且 $-D\gtrsim A$，而主根的 $M^2/V$ 非负，$F>D$。对 $h=L+O(1)$，若 $G\le6/L$，则 $M^2/V\le(6+o(1))/L$。$t$ 必趋于无穷，有界时 $M\ge1,V=O(1)$。写
$$
 Y=b(1-e),\quad B_0=2G_0-\alpha,\qquad
 M=B_0+Y,\qquad V\le2+tY .
$$
$V\to\infty$ 给 $tY\to\infty$，由 $1-e\le2\lambda\eta/g^2$ 知
$$
 1\ll tY\le C m^2t^4\exp(-t+2t/p).
$$
从而 $t\le(2+o(1))L$，先由取对数得 $t=O(L)$，再代回。由
$$
 \frac{M^2}V\ge\frac{(B_0+Y)^2}{2+tY}\ge\frac{4B_0}{t}-\frac8{t^2}
$$
得到 $G\ge(4-o(1))/L$。最后一式对 $Y\ge0$ 直接求极小值。若 $4\le u/r\le C$，则 $t$ 必有界，因为 $M/t\le G_0/t+1/2$ 对趋于无穷的 $t$ 给出上极限 $1/2$，与倾斜方程不合。因此该范围 $h\le L+6/L$ 不能竞争。

**上界。** 取 $p=\max(P,\lceil L^2\rceil)$。当 $h=L+O(1)$ 时 $\log\lambda=2L+o(L)$。选 $t$ 使 $Y=2$，有 $t=(2+o(1))L$，因为对任意固定的 $0<\delta<1$，在 $(2-\delta)L$ 处 $e\to0$，在 $(2+\delta)L$ 处 $Y\to0$。可先在 $[L,3L]$ 内选根，区间内每个根均服从所述渐近。$H\to0$，因而 $M\sim4,\ V\sim2t$。在每个固定 $P,K,z,p$ 下让列号趋于无穷，取 $n/p=kM/t+O(1)$ 的整数长度，得到内部密度极限 $M^2/V$，见[密度判据](03-density.md)。此时 $u/r<4$。这给出 (1) 所需的上界。若某列位置本身达到 $(4+o(1))/L$，则上述下界还迫使 $t\sim2L,\ H\to0,\ Y\to2$。

## 3　两者只交一次

在 $L\le h\le L+6/L$，取 $G\le6/L$ 的任一中心。第 2 节估计还给
$$
 t\asymp L,\quad G_0=O(1),\quad 0<c_1\le Y\le c_2,\quad V\asymp L.
$$
用 $(B_0+Y)^2\le(6+o(1))(2+tY)/L$ 即得。这仅能推出 $H=O(1)$。若要用[反演估计](03-return-saddle.md)的导数句，可把本节和第 2 节的阈值 $6/L$ 在这里改为 $(4+o(1))/L$，具体做法如下。

在 $[L,L+6/L]$ 上取 $\delta_{P,K}=2/L+\sup |LF-4|$，由 (1) 知 $\delta_{P,K}\to0$。对每个 $G$ 用常数 $(4+\delta_{P,K})/L$ 从上方截住。现在只需在 $G$ 不超过这个常数的地方求导，可保证 $H\to0$。在这些点，$e=1-O(1/L)$，$V\sim2t$，按[隐微分公式 (3)](03-return-saddle.md)有 $dt/d\log z=O(1)$。$b=O(L)$，$e_t=b e(1-e^2)/t$，$e_{\log z}=-e(1-e^2)/2$（偏导），故沿固定格点的总导数 $M'=O(1), V'=O(L)$。这里 $\eta'$ 等指数衰减项无影响，且 $d\log z/dh=-\coth(h/(2m))/m=O(1/L)$。从反演导数估计得到
$$
 |dG/dh|=O(L^{-2}).
$$
每个截住的函数均有这一共同 Lipschitz 上界，取下确界保持同一界，且截取不改变 $F$。由 $D'(h)=1+o(1)$，$F-D$ 严格递减，两个端点符号相反，故恰有一根，并给出 $h_V=L+4/L+o(1/L)$。$h\in[L-1,L]$ 时 $D\le0$，$h\in[L+6/L,L+3]$ 时 $D\ge(6+o(1))/L$，均与 (1) 分离。

最后 $h\ge L+3,\ z\ge200P^2$ 时由单调性 $D\ge1-\exp(-3)+o(1)$。取 $p=\lceil P\sqrt{\Lambda/200}\rceil$，则 $\lambda\to200$。在固定 $t=13$ 处的密度极限小于 $0.91$，代入 $G_0=g=1$ 及 $\exp(13)\in(442413,442414)$ 即得。该长度仍有 $u/r<4$，故 $F<D$。证毕。
