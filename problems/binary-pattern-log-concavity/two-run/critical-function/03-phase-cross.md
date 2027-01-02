# 两类有限最优串的交接与切换次数

2026-12-20 · [全权重定理](03-phase.md) · [方向 I 的定位](03-phase-density.md) · [方向 IV 的取整](03-phase-length.md) · [返回端点](03-return.md)

沿用 $P,K\to\infty$、$m=j+1,\ L=\log(4m)$、随 $z$ 递减的 $h$、内部下确界 $F$ 和固定列参考值 $D$ 的记号。$U$ 是首端点，$V$ 为 $F=D$ 的第二个交点，$W$ 是长串的一阶根，$j\le P$ 时取无穷。用 $h_V,h_W$ 等表示对应的 $h$ 值。

## 1　只有一次从方向 I 交给方向 IV 的机会

**命题。** 若 $V\le W$，则 $U\le z\le V$ 期间能达到全局极值的所有有限中心都在 $F$ 中。若 $V>W$，存在唯一 $U<S<V$，在 $U\le z<S$ 时只由 $F$ 决定，$S$ 处 $F$ 和最短模式的长串同时取到且均严格低于 $D$，$z>S$ 时只由长串决定。两种情形的长串有限赢家必为方向 IV、$p=P,k=j$。

**证明。** 由[长串分离命题](03-phase-long.md)，只需考虑指定的方向 IV 长串。对 $h\ge h_V$，在第一段和第二个接触之间有 $F\le D$。在 $z\le200P^2$ 时这也由[长串排除定理](03-window-tail.md)和[首段定理](03-single.md)得到，$z\ge200P^2$ 用[有限密度证明](03-return-middle.md)。任何长串能达到或低于 $F$ 的位置都必须有 $h\le(1+o(1))L$，对指定的方向 IV 也是如此，因为 $G\le\min(F,D)$ 已足以应用该证明的第 1 节。

固定 $n>4Pj$。若 $G_n^{\rm IV}=F$ 且 $h_V\le h\le 1.1L$，则 $h\sim L$，$t=m/(n/P-j/2)\to0$，并且
$$
 F=(4+o(1))/L,\qquad mE=1+o(1),\qquad H=L+o(1),                 \tag{1}
$$
其中 $H=2m\sinh(h/(2m))\Phi(t)$。第一式由[内部定理](03-phase-density.md)给出；其余用[长串展开](03-phase-long.md)式 (3)。在任何有这些极限的点（不必精确取等），都有
$$
 \partial_h G_n^{\rm IV}=1+o(1),\qquad |\partial_h F|=o(1).       \tag{2}
$$
确实在固定 $n$ 时 $t$ 不变，$H_h\to1$，而 $-m E_H=mE\coth(H/2)\to1$。其余系数对 $H$ 的偏导或为指数小量，或已带 $1/m$，见[展开式 (1)、(2)](03-phase-series.md)。$F$ 的导数按各个有效长度分支取，或用相同的一侧差分界。故每个 $G_n^{\rm IV}-F$ 的零点都从负向正穿过，**这里按 $h$ 增大的方向**。函数连续，任意一条长串至多有一个交点。上述论证用序列排除反向或不横截的交点，故对整组充分大的参数统一有效。区间上端已无长串竞争。

若 $V\le W$，在 $h=h_V$ 长串全部严格高于 $F=D$，因此在 $h>h_V$ 到首端点之间仍严格更高。另一个方向 $h<h_V$ 时 $F>D$，故 $z>W$ 的有限赢家只可能在长串中。

若 $V>W$，在 $h=h_V$ 处 $d_j<0$，充分长串严格低于 $D=F$。由交点方向和连续性，长串严格胜出的 $h\ge h_V$ 组成单个向右延伸的区间。其右端 $h_s>h_V$，此处 $D>F$，所以在它的小邻域内，$n\to\infty$ 时 $G_n^{\rm IV}\to O_j\ge D$ 一致，从而只需有限个长度。于是有一个或两个整数长度在 $h_s$ 精确交接，$h_s$ 处 $F$ 也取到，令 $S=z(h_s)$。$h<h_V$ 时 $F>D$ 且 $z>W$，长串仍严格优于另外两项。原项目[全权重定理](../global-activity.md)保证严格低于 $D$ 时一定有有限赢家。证明完成。

## 2　即使两个端点极近，截断长度的跳变仍可估计

以下只考虑 $V>W$，令
$$
 \Delta=-d_j(P,V/P^2)>0,\qquad
 t_s=t_*(S),\qquad N_s=P(m/t_s+j/2),
$$
$t_*$ 是[长串最优实根](03-phase-length.md)。记 $N_\infty$ 为同一分支在无穷权重处的实长度。则
$$
 \boxed{\quad
 h_s-h_V\sim\frac{6\Delta^2}{P^2L},\qquad
 1-S/V\sim\frac{12\Delta^2}{P^2L^2},\qquad
 t_s\sim\frac{12\Delta}{P L}.
 \quad}                                                           \tag{3}
$$
从 $S$ 处开始，最优长串依次经过的整数个数及相邻切换次数都满足
$$
 \boxed{\quad N_s\sim\frac{P^2mL}{12\Delta},\qquad
 \#\text{切换}\ \sim N_s-N_\infty\sim\frac{P^3m}{6\Delta}.\quad}   \tag{4}
$$
第一项给出起始长度。式 (4) 的计数限于方向 IV 的长串之间，不计方向 I 的交接。各等价式允许 $\Delta$ 趋于零，亦允许 $P/L\to0$。

**证明。** 有 $P\le L/2+O(1)$，由[切换分界](03-return.md)直接得到。由 (1) 和 $t_s=O(1/P)$，把交接处的整数 $t$ 换为实最优点 $t_s$ 后，
$$
 m E(H_s)=1+o(1),\quad H_s=L+o(1),\quad m T(H_s)\sim L/2,\quad
 t^\circ-t_s\sim12/L.                                             \tag{5}
$$
这里 $H_s=2m\sinh(h_s/(2m))\Phi(t_s)$。取整导致 $t$ 改变 $O(t_s^2/(Pm))$，前三式的相对误差趋零；末式用[串长式 (2)](03-phase-length.md)。

先取子列 $P/L\to\theta<1/2$。由 $t^\circ\sim6/P$ 和 $\Delta=L/2-P-3+o(1)$，得 $t_s\sim 6(1-2P/L)/P\sim12\Delta/(PL)$。将 $G=F$ 写成
$$
 mE(H_s)=1+t_s-4/L+O(P^{-2})+o(1/L).
$$
确实[长串展开式 (2)](03-phase-series.md)的 $-B=(1+t/2)^2/(1-t/P)+O(t^2 T)=1+t+O(P^{-2})$，其余误差至多为 $(1+L)^D/m$，包含取整。再用 $mE=\exp(L-H_s)(1+O(\exp(-H_s)))$，得到
$$
 H_s=L+4/L-t_s+O(P^{-2})+o(1/L).
$$
而 $a(t_s)=-t_s/(2P)+t_s^2/24+o(P^{-2})$。因此
$$
 h_s-h_V=-t_s+\frac{L t_s}{2P}-\frac{L t_s^2}{24}+o(L/P^2)
         \sim\frac{6\Delta^2}{P^2 L}.
$$
最后一步将 $t_s\sim6(1-2P/L)/P$ 代入，因 $1-2P/L$ 离零有界，所需精度足够。

再取子列 $P/L\to1/2$，此时 $\Delta=o(L)$。由 $h_V=L+o(1)$、$H_s=L+o(1)$ 及 $L/P^2=o(1)$，有 $h_s-h_V=o(1)$。在这段上，$0\le t\le t^\circ$ 时 $mT\sim L/2$、$H(a')^2=o(1)$。令 $\ell=\log R$，则
$$
 \ell_t(0,h_V)=\frac{\Delta}{mP},\qquad
 \ell_{tt}=-(1+o(1))\,L/(12m).
$$
第一式是**精确**的一阶式，第二式用[二阶展开式 (4)](03-phase-series.md)。在 $h_V$，最优实根为 $t_V\sim12\Delta/(PL)$，且 $G(0)=D=F$。故实根比 $D$ 低
$$
 (1+o(1))\,6\Delta^2/(P^2L),
$$
这是对 $\ell$ 积分后用 $mR\sim m$ 得到的。取整的损失为 $O(L t_V^4/(P^2m^2))$，与上式相比趋于零，即使 $\Delta$ 任意小也如此。在 $h_V$ 和 $h_s$ 各取一个胜出的长串，分别在整段上保持其整数长度不动。对这两条曲线 (1)、(2) 都在整段成立，因为 $h_s-h_V=o(1)$。用 $h_V$ 处的最优长度给 $h_s-h_V$ 下界，用 $h_s$ 处的最优长度给上界，得同一个等价式。$d_j$ 关于 $h$ 的导数在此段为 $O(L)$，故 $d_j(h_s)-d_j(h_V)=O(\Delta^2/P^2)=o(\Delta)$。再用精确一阶式和曲率得到 $t_s\sim t_V$。两种子列穷尽全部可能。

由于 $\partial_h\log z=-\coth(h/(2m))/m\sim-2/L$，且 $(h_s-h_V)/L\to0$，即得 (3) 余式。最后 $t^\circ-t_\infty\sim6/m$ 由[串长定理](03-phase-length.md)给出，故 $t_\infty-t_s\sim12/L,\ t_\infty\sim6/P$。用
$$
 N_s-N_\infty=P m\frac{t_\infty-t_s}{t_s t_\infty}
$$
得 (4)。相邻长度的严格次序已证，端点取整只改变有界项，而右端趋于无穷。这一步保留了两条实根对 $t^\circ$ 的偏差，避免在 $P/L\to0$ 时用两个同阶主项直接相减。
