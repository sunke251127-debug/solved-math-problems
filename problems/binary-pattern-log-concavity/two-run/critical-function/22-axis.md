# 实际模式参数从 25 起的全部约束

2026-12-21 · [四方向与间隙](03-window-full.md) · [较长模式](16-offset.md) · [整数分界](verification/two_saddle.txt) · [中心带](21-compare.md) · [有界倾斜](22-integral.md) · [无界段](22-tail.md)

## 1　定理

取任意 $2\le P\le54,\ K\ge1$。用 $j=K+\mathbf1_{2\mid K},\ x=z/P^2,\ D=D_K(x)$，长串端点 $W=W_j(P)$，即 $j>P$ 时方向 IV、$p=P,k=j$ 的一次项零点，$j\le P$ 时为无穷。采用[子族定理](16-offset.md)的 $E_+(P,K)$，即所有实际 $p\ge55,\ k\ge K$ 的有限正中心都满足 $G\ge D$ 的集合。

**有限中心比较。** 若 $z\in[0,W]\cap E_+(P,K)$，则四方向上
$$
                 G_{n,k}(p,z)>D
      \qquad\big(\max(25,P)\le p\le54,\quad k\ge K,\quad b_{n,k}>0\big).
                                                                    \tag{1}
$$
这里并未要求所有实际 $p<25$ 通过比较。因此，哪怕 $P<25$，在 $[0,W]$ 上同时要求所有 $p\ge25$ 的弱比较，也与只要求 $p\ge55$ 完全等价。

**全局推论。** 对所有 $25\le P\le54$ 和任意 $K$，
$$
                 E(P,K)=[0,W]\cap E_+(P,K).                         \tag{2}
$$
结合[此前的全部较大起点](16-axis.md)，得到 **$P\ge25$ 时双区间猜想成立**。在 $25\le P\le54$，按[日志最后 53 行数据](verification/two_saddle.txt)中 $P$ 对应的偶、奇截断分界取 $K_0=K_0(P,K\bmod2)$。例如 $P=25$ 取 $558,559$，$P=38$ 取 $350,353$，$P=54$ 取 $236,237$。

| 条件 | 成立集 | 成立集内有限取等 |
|---|---|---|
| $K<K_0$ | $[0,W]$ | 没有 |
| $K\ge K_0,\ V_+\le W$ | $[0,U_+]\cup[V_+,W]$ | 恰在 $U_+,V_+$ |
| $K\ge K_0,\ V_+>W$ | $[0,U_+]$ | 恰在 $U_+$ |

这里 $U_+,V_+$ 是较长模式子族失效区间的两端，$0<U_+<V_+$ 且 $U_+<W$。$W=\infty$ 时首行表示整条非负轴。成立集内有限取等者均有 $p\ge55$。**若 $K<10^{18}$，达到分界后总有 $V_+<W$，两段都有正长度。**

在失效点有 $\Gamma_{P,K}<D$，并有有限最优中心。无穷多次最优串长切换当且仅当 $W$ 有限且属于成立集。此时在 $W$ 右侧向它靠近，最终按次序经过方向 IV、实际 $p=P,k=j$ 的每个充分大的整数长度。

## 2　证明有限中心比较

实际 $k\le191$ 时用[全低行定理](17-rows.md)。若 $P<25$，也可统一用起点 $25$，此起点未列入[711 对表](07-small.md)。增大起点时 $W_j$ 不减，由[一次项公式](03-return-long.md)中归一权重固定时的单调性即知。参照 $D$ 也不减。

取 $k\ge192$，置 $\lambda=z/p^2,\ u=(n-\epsilon)/p$。当 $\lambda\le50$ 时，$z<\zeta_{\rm all}(p)$，由[最佳比例](03-shape.md)与[共同安全段](03-window-full.md)的有限中心比较得到 $G>D_k(\lambda)\ge D$。同理，实际 $34\le p\le54$ 时 $z\le1\,150\,000$ 已经严格。以下两邻列都正，否则 $G=k+1$。

**$u\ge r/2$。** 当 $K\ge34$，用[格点中段](09-mid-small.md)、[两根中长串](09-long-roots.md)、[下降幂](09-long-moment.md)和[远端](09-tail.md)。所需 $d_j(P,x)\ge0$ 来自 $z\le W$。若 $x\ge10^{26}$，按远端第 1 节取 $p'=\lceil P\sqrt{x/10^{16}}\rceil\ge55$，密度严格小于 $.192$。因此 $z\in E_+$ 已经保证远端所需的 $D<.2$。

当 $K<34$，可提高比较目标到 $D_{34}(x)$，分清哪些步骤需要一次项条件。中段用实际 $k$ 直接比较。对其余三页设 $m=36$，$j=35$，只使用各页调用一次项条件**以前**的估计。

* 在[两根中长串](09-long-roots.md)第 1 节，用该页的 $\sigma,\sigma_*,N,\eta$，有 $N\ge193$，
  $\sigma\ge F\sigma_*$ 当 $F<1$，$F>.997$。故 $\eta=\sqrt{37/(N+1)}\,\sigma_*<\sigma$，不进入最后需要一次项条件的情形。$F\ge1$ 时已可直接比较实际起点。
* 在[下降幂](09-long-moment.md)的奇行情形，$N+1\ge194>37\exp(3.04/25^2)$。在[远端](09-tail.md)第 2 节，$M+1\ge194>37(1+5/25^2)$。两处都已由[奇列号比较](08-tail.md)得到所需严格性。偶行无此要求。

这样即使 $d_{35}$ 为负，也不影响这里的结论。

**$u<r/2$。** 由[配对](09-pair.md)排除 $\lambda\ge100k^2$。其余取[未平移方程](10-integral.md)的解 $H(n-\epsilon+1)=rM$。右邻非零给 $n-\epsilon+1>2r$，故均值严格单调保证存在唯一性。又 $be>G_0-H/r\ge1$。当 $t\le50$ 或 $50\le t\le64,\ r\ge1600$，由[有界倾斜证明](22-integral.md)，包括其中调用的[同列有限比较](21-compare.md)，得 $G>D$。当 $t\ge50,\ r\le1600$ 或 $t\ge64$，用[尾部证明](22-tail.md)。这些区间覆盖所有可能的解，(1) 得证。

## 3　区间和切换

当 $P\ge25$，式 (1) 已排除全部其余实际参数。$z>W$ 时[一阶项](04-critical.md)给严格失效。在 $[0,W]$ 上，所有有限中心都不低于参照即给全局等号，因为固定列极限给反向不等式。这就证明 (2)，从[子族定理](16-offset.md)得到表格及有限取等的分类。失效时的有限最优中心存在性见[全权重定理](../global-activity.md)。

再令 $K<10^{18}$。若 $K\ge K_0$，则 $j>P$，$m=j+1\le10^{18}$。在奇列参照变为零的点，置 $\sigma=\operatorname{arsinh}(1/(2\sqrt x))$，有 $\sinh^2(m\sigma)=m\cosh^2\sigma$。由 $\sinh(m\sigma)\ge m\sinh\sigma$ 得 $\cosh^2\sigma\le m/(m-1)$，故 $m\sigma<21.6$。由[一次项](08-tail.md)的记号，
$$
 mT_j=\frac{m\mu_j}{m+1}\le m\sigma\coth(m\sigma)<22<P+1 .
$$
于是 $W$ 严格高于这个零点。由[子族定理第 2 节](16-offset.md)，$K\ge232$ 时 $D<0$ 必有子族严格比较。因为 $U_+<W$ 且子族在 $V_+$ 有有限取等，故 $V_+<W$。

若 $K<10^{18}$ 且 $W$ 有限，按上面结论，$W$ 安全且没有有限取等。临界列的二阶修正不可能为负，而[不消失定理](04-rigidity.md)排除为零。因此由[全轴有限表](03-all-axis.md)及[取整定理](05-universal.md)得所述无穷切换。若 $W=\infty$，全轴有限表无需取整。更大的 $K$ 直接由[统一截断定理](13-axis.md)给出切换判据，包括 $V_+=W$ 的情形。

## 4　复算

~~~text
python -B -E -S -X utf8 verify.py --processes 4 two-curve two-rows two-inner two-outer
~~~

新增两组计算分别核对[中心带](verification/two_inner.txt)和[外围](verification/two_outer.txt)。后者还含[有理数预算](verification/two_outer_limits.txt)。证明采用解析估计和计算机辅助的有限覆盖，未由 Lean 形式化。
