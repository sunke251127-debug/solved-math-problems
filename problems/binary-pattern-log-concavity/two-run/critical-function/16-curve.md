# 连续长度极小值与整数取整

2026-12-21 · [间隙模型](16-model.md) · [多项式计算](16-series.md) · [导数程序](two_curve.cpp) · [斜率带的分界](16-axis.md)

## 1　坐标

这里 $88\le K\le277,\ p\ge55$。用[四方向模型](16-model.md)中的多项式 $P_g$，写
$$
 v=1/p,\quad l=\log\lambda,\quad Q=1/r,\quad
 w=(n-\epsilon+1)/(pr)=M/t,\qquad
 P_d(t,e,v,Q)=(P_g)_d(vt,t,Q,e)
$$
（最后一式第三实参表示 $q^2=Q$）。下文对多项式允许 $v=0$。适用域为
$$
 0\le v\le1/55,\quad 70\le\lambda\le810,\qquad
 0\le Q\le1/88,\quad 70\lambda Q^2\le1,\qquad .8\le e\le.95 .       \tag{1}
$$
方向 I 的 $Q_0=1/(K+1)$ 用于比较时总有 $\lambda\le K^2/70$。

沿用[复域公式](16-domain.md)的 $G_0,g,b,\alpha,M$，以及[积分](16-arc.md)的 $\omega,\eta,W,V,f$。有
$$
 l=\log\frac{(1-e^2)g^2}{4e^2\eta},\quad c=\omega+eW,\quad
 V=c+b^2 f,\quad J=\frac{G_0-1}{H} .
$$
在 $t\ge 11$，$l$ 对 $t$ 在固定 $v,e$ 下严格增加，因 $l_t=2b/t$ 且 $G_0\le1+tv$。给定 (1) 中的 $l,v,e$，对应 $t$ 在 $(11,16.25)$ 中唯一。用 $g$ 随 $H$ 递减，在 $t=11,\ e=.8,\ v=0$ 有 $\lambda<69.7$，在 $t=16.25,\ e=.95,\ v=1/55$ 有 $\lambda>860$。在 $.86\le e\le.91$ 中改用 $11.5<t<15.5$，两端取极值时分别有 $\lambda<66,\lambda>870$。所有端点数值只需代入指数（例如在 $[0,17]$ 用 100 次 Taylor 和加误差 $10^{-20}$）。

记沿 $l,v,Q$ 固定时的导数为
$$
             \mathcal B=\partial_t+\tau\partial_e,\qquad \tau=bf/t .
$$
则 $\mathcal B w=-V/t^2<0$，且 $\mathcal B e=\tau>0$。可以用 $w$ 代替 $t$，在此坐标中 $P_w,P_l$ 等均按 $w,l,v,Q$ 四个自变量取偏导。以下用普通下标 $t,e$ 的式子总是采用 $t,e,v,Q$ 四个自变量。分别有
$$
 \begin{array}{lll}
 l_t=2b/t,& l_e=-2/f,& l_v=-2tJ,\\
 w_t=-c/t^2,& w_e=-b/t,&
 P_w=-(t^2/V)\mathcal B P,\\
 P_l=-f(P_e+bP_w/t)/2 &&{}=(P_t+cP_w/t^2)/l_t .
 \end{array}                                                       \tag{2}
$$
这些恒等式由 $t\,\partial_tG_0=G_0-\omega,\ t\,\partial_t b=b+W$ 直接推出。最后一行的偏导即固定实际串长时的模型对数权重导数。

## 2　四方向和曲率检验

[区间核](two_curve.cpp)在 (1) 证明下列不等式。其多项式限制、舍入及截断见[计算说明](16-series.md)。

1. 对全部四方向，$e\le.865$ 时 $\mathcal B P_d<-.005$，$e\ge.905$ 时 $\mathcal B P_d>.005$。
2. 在 $.86\le e\le.91$，$-5<(P_{\rm I})_Q<-.6$，且 $d\ne{\rm I}$ 时 $(P_d-P_{\rm I})_Q>.2$。在 $Q=0$ 由[整数系数核验](two_saddle.py)有 $|P_d-P_{\rm I}|<10^{-12}$，即把第三轴次数为 $j$ 的系数乘 $(-1)^j$ 后沿第三轴求和，再对其他指标的系数绝对值求和。
3. 取 $P=P_{\rm I}$，在 $.865\le e\le.905,\ |P_w|\le.03$，有
   $$
                     45<P_{ww}<190,\qquad |P_{wl}|<2 .            \tag{3}
   $$
4. 固定 $Q$，用 $A(v,l)$ 表示 $P$ 在长度变量上的最小值。其唯一性见下节。在取到最小值处有
   $$
    \begin{gathered}
       7<A_v<12,\quad -.15<A_l<-.066,\quad
       20<A_{vv}<170,\quad -.9<A_{vl}<.1,\quad .003<A_{ll}<.04,\\
       .145<4A_{ll}-2A_l+4vA_{vl}+v^2A_{vv}<.39,\qquad
       |2A_{ll}+v A_{vl}|<.06 .                                  \tag{4}
    \end{gathered}
   $$
   核验对象是所有 $P_w=0$ 的点。

**二阶导数的计算。** 下述 Hessian 都是在给定点将乘子固定后求导。先令
$$
 T=P_{tt}-P_l\,2W/t^2-P_w(2c-tc_t)/t^3,\qquad
 B=P_{te}+P_w W/t^2,\qquad E=P_{ee}-P_l\,2(1-3e^2)/f^2.
$$
这是 $P-P_l l-P_w w$ 的 $t,e$ 二阶偏导，其中
$$
             tc_t=(1+e)\omega(2+H-2G_0)-e\eta(2-t-2\alpha).
$$
放 $J_2=T+2\tau B+\tau^2 E,\ J_1=B+\tau E$，由链式法则，
$$
      P_{ww}=(t^2/V)^2 J_2,\qquad
      P_{wl}=\frac{t^2 f}{2V}\left(J_1-\frac{tb}{V}J_2\right).
$$
当 $P_w=0$，再令
$$
 \begin{aligned}
 R&=P_{tv}+2P_lG_0',& S&=P_{ev},& U&=P_{vv}+2P_lt^2J',\\
 L_2&=(TE-B^2)/J_2,& L_1&=\big(S(T+\tau B)-R J_1\big)/J_2,\\
 u&=-f/2,& y&=-ftJ .
 \end{aligned}
$$
此处第二行之前的 $P_{tv},P_{ev},P_{vv}$ 均按 $t,e,v,Q$ 求偏导，撇号为 $H$ 导数。把一阶变化写成 $de=\tau\,dt+u\,dl+y\,dv$，在二次型中消去 $dt$，即得
$$
 \begin{aligned}
 A_l&=P_l,\qquad A_v=P_v+2tJP_l,\\
 A_{ll}&=u^2L_2,\qquad A_{vl}=u(L_1+y L_2),\\
 A_{vv}&=U-(R+\tau S)^2/J_2+2y L_1+y^2 L_2 .
 \end{aligned}
$$
具体地，二次型为 $T\,dt^2+2B\,dt\,de+E\,de^2+2(R\,dt+S\,de)\,dv+U\,dv^2$，$dt^2$ 系数在代入后为 $J_2>0$。极小点关于参数可微，其切向变化使该二次型对 $dt$ 取极小，这是微分一阶驻点方程所得。程序先约束 $|P_w|\le.03$ 用 (2) 两式取交，再在可能含零的子盒上代 $P_w=0$ 重新求交。两式若交集为空，所考虑的驻点条件在该盒不可能成立。

## 3　唯一极小值与取整

由第 2 节第 1 条，$P=P_{\rm I}$ 在 $e=.865,.905$ 时的 $P_w$ 分别大于 $.03$ 和小于 $-.03$，因 $t^2/V>6$。每个 $P_w=0$ 由 (3) 都是严格上穿，所以只有一个，在 $w_*$ 处。它给整个长度弧上的最小值 $A$，由隐函数定理有第 2 节所需的光滑性。含 $w_*$ 的 $|P_w|\le.03$ 区间一直到两侧的 $|P_w|=.03$ 为止，任何另一段进入或退出都与 (3) 矛盾。两个端点到 $w_*$ 的距离均至少为 $.03/190$，函数增量均至少为 $.03^2/(2\cdot190)$。后者也可在每一侧以 $|P_w|$ 作变量积分得到。

以下固定 $Q=Q_0$，简写 $r_0=K+1,\ \delta=3.4\cdot10^{-8}$，
$$
        R_p=\frac{190}{8p^2 r_0^2},\qquad
        E_p=2\delta+R_p<1.1\cdot10^{-6}.
$$
取最近的 $n/(pr_0)$，误差至多 $1/(2pr_0)<.03/190$。这就是 $k=K$、方向 I 的合法长度。确实 $M>1+e+(1-e)t/2-.001>2$，所以 $n/r_0>6$，中心在正支撑上。由 Taylor 和[间隙界](16-model.md)，该项满足
$$
                        G\le A+\delta+R_p .                        \tag{5}
$$

## 4　安全点的必要条件

令 $x=z/P_{\min}^2$，$D=D_K(x)$，$P_{\min}$ 是原问题的模式截断。在安全点考虑某个 $p\ge P_{\min},\ k\ge K$ 的有限取等中心，设其参数满足 (1)，且 $\lambda\le K^2/70$。用 (5) 得 $A\ge D-\delta-R_p$，并且该中心的多项式值至多为 $A+E_p$。

若 $e\notin[.86,.91]$，沿固定 $\lambda,v,Q$ 的弧移到较近的 $.865$ 或 $.905$。由 $\tau\le.1441$ 及第 2 节第 1 条，多项式值至少降低 $.005^2/.1441>10^{-4}$。因此只须比较 $.86\le e\le.91$ 的多项式值与 $A$。在这里先在相同 $e,t,v$ 上与方向 I、$Q_0$ 比较。改变 $Q$ 时 $70\lambda Q^2\le1$ 仍成立。由第 2 节第 2 条，

* 若方向 I 且 $k>K$，增量至少为 $.6/((K+1)(K+2))$。
* 若其他方向，$Q\le Q_0$ 时至少为 $.2 Q+.6(Q_0-Q)-10^{-12}$。若 $Q>Q_0$，只能有 $Q=1/K$，此时至少为 $.2/K-5/(K(K+1))-10^{-12}$。

这些量均超过 $7\cdot10^{-6}$。方向 I、$k=K$ 的值本就至少为 $A$。所以取等只能在方向 I、$k=K$、$.86\le e\le.91$。此时 $P-A\le E_p<.03^2/(2\cdot190)$，由第 3 节必在 $|P_w|\le.03$ 内，并有 $|w-w_*|\le\sqrt{2E_p/45}$。得到本页所需的两条估计
$$
 \boxed{\qquad
 -\delta-R_p\le A-D\le\delta,\qquad
 |zG'(z)-A_l|\le 2.5\cdot10^{-5}+2\sqrt{2E_p/45}<.00047 .
 \qquad}                                                         \tag{6}
$$
最后用 (3) 的混合导数和[模型导数界](16-model.md)。第一式左侧对每个满足 $70\le\lambda\le\min(810,K^2/70)$ 的允许 $p$ 都成立，不需要它有取等中心。
