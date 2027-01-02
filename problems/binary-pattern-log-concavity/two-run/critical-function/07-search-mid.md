# 单格长度的凸性与中等截断的长串根

2026-12-21 · [四方向模型](03-window-full.md) · [无标记行判据](07-search-more.md) · [对数凹证书](07-search-seven.md) · [整数程序](two_search_mid.py) · [记录](verification/two_search_mid.txt)

## 1　全轴定理

对 $8\le P\le13$ 和 $24\le K\le33$ 的 60 对参数，令 $j=K+\mathbf1_{2\mid K}$。则
$$
                  \boxed{E(P,K)=[0,W_j(P)].}
$$
$W_j(P)$ 是[一阶方程](04-critical.md) $d_j(P,z/P^2)=0$ 的唯一正根。端点以前及端点上均无有限中心取等，右侧方向 IV、实际 $p=P,k=j$ 的充分长串严格失效。这里保留全部实际 $p\ge P,k\ge K$、四个方向及所有串长。与[从较低截断开始的结果](07-search-seven.md)相接后，六个起点分别可从 $K=8,10,10,12,14,18$ 一直取到 33。

下面先给出适用于任意模式参数 $p\ge5$ 的两个解析估计。它们假定[无标记行的对数凹条件](07-search-more.md)式 (1) 成立。该条件仍须证明，不能由以下估计反推。

## 2　保留接近全部单格对的估计

记 $U=x+\cdots+x^p,\ L=x/(1-x),\ A=LU,\ D_*=L^2x^p$，$r=k+\rho,\ s=k+d'$。取 $r=2m-1$ 或 $2m$，$m\ge3$。在 $0<z\le Z$ 写
$$
 w=\frac Z{(p-1)^2},\qquad
 M_m(w)=\frac{C_{2m-1}(1,w)}{m w^{m-1}},\qquad
 L_m(w)=\frac{\sum_{i=0}^{m-1}\binom{2m-i}i w^i}
                   {\binom{m+1}2 w^{m-1}}.
$$
按 $w^{-h}$ 的系数比较，$M_m\ge L_m$，二者都随 $m$ 非减，见[配对单格证明](07-search.md)。分母 $(p-1)^2$ 来自下述离散凸性。

**配对。** 对同一铺砖中两个固定单格，除去别的长度和所有单项式平移后，自由因子为 $(1-x)^{-s-1}$，其系数向左补零后是凸序列，因为乘 $(1-x)^2$ 后各项非负。现在两个长度都取 $1,\ldots,p-1$，共 $(p-1)^2$ 种，长度和平均为 $p$。配对 $(i,j)$ 与 $(p-i,p-j)$，在同一提取次数上，平均贡献不低于代价恰为 $p$ 的一份贡献。任意多个单格对可依次这样处理。这比只选两长度之和不超过 $p$ 的 $p(p-1)/2$ 种取法更强。

置 $B=D_*^{m-1}L^{1+d'-\rho}$，方括号表示取 $[x^{n+1-\epsilon}]$。按[相邻行递推](07-search-more.md)和[初值式 (4)](07-search.md)，若 $a,b,c$ 是左中右三行，则奇行有
$$
 ac-b^2\le z^{2m-1}[B][D_*B],\qquad b\ge m z^{m-1} M_m(w)[AB].
$$
偶数无标记行有 $ac-b^2\le0$，带标记行有
$$
 \begin{aligned}
 ac-b^2&\le z^{2m-1}[(A+L)B][D_*LB],\\
 b&\ge z^{m-1}\left(\binom{m+1}2 L_m(w)[A^2B]+m M_m(w)[LAB]\right).
 \end{aligned}
$$
第二列的下界来自留出一个或两个单格后应用上述配对，$z$ 放大到 $Z$ 只会减小归一化的下界。

### 2.1　奇行

令 $\delta_p=1-3/(2(p-1)(p-2))$。则
$$
              -G/z\le \frac4{p^2(2m+1)\delta_p^2 M_m(w)^2}.       \tag{1}
$$
只须考虑 $[B][D_*B]>0$。由[最高次系数的二项式比](03-last.md)第 4 节，取 $t=s+1$，有某个 $X\ge p+1$ 使
$$
 \frac{(k+1)[B][D_*B]}{m^2[AB]^2}
 =\frac{(k+1)s}{4m^2}\frac{t}{X(X+1)\sinh^2 H},\qquad
 H=\frac12\sum_{i=1}^p\log\left(1+\frac t{X-i}\right).
$$
写 $y=\tfrac12\log(1+t/X)$，则 $H\ge py$，且
$$
 \begin{aligned}
 \frac{\sinh(py)}{e^y\sinh y}
 &=\sum_{i=0}^{p-1}e^{(p-2-2i)y}\\
 &\ge p-py+\frac{p(p-1)(p-2)}6 y^2\ge p\delta_p .
 \end{aligned}
$$
第一步将前 $p-1$ 项的相反指数配成双曲余弦，并用 $e^{-py}\ge1-py$。再由 $e^y\sinh y=t/(2X)$ 和 $(k+1)s/(4m^2t)\le1/(2m+1)$，代入中心下界即得 (1)。

### 2.2　带标记偶行

令 $a_0=\lfloor p/2\rfloor,\ d=\binom{a_0}2$。有
$$
        -G/z\le\frac{4(2m+1)(p+1)}{m^2(m+1)^2d^2 L_m(w)^2}.       \tag{2}
$$
这一步无须针对每个 $p$ 检查初值的混合差分。去掉 $B$ 的单项式后，余下 $(1-x)^{-h}$，其中 $h=2m-1-\rho$。记此时的提取次数为 $u$，$X=u+h-1$。只须考虑 $[D_*LB]>0$。于是
$$
 [LB]=\binom Xh,\qquad [D_*LB]=\binom{X-p}{h+2},\qquad
 [(A+L)B]\le(p+1)[LB].
$$
对 $[A^2B]$，取两个单格长度之和至多 $a_0$ 的 $d$ 种情况，每一项均不低于 $\binom{X-a_0}{h+1}$。而三个数
$$
                           \binom{X-ia_0}{h+i},\qquad i=0,1,2
$$
对数凹。事实上第 $i+1$ 项与第 $i$ 项之比为
$$
  \frac{X-h-(a_0+1)i-a_0}{h+i+1}
  \prod_{\ell=0}^{a_0-1}\left(1-\frac{h+i}{X-ia_0-\ell}\right).
$$
各因子非负且随 $i$ 非增。因 $2a_0\le p$，得到
$$
                     [A^2B]^2\ge d^2[LB][D_*LB].
$$
只用偶行中心下界的首项，立得 (2)。

特别地，$m\ge25,\ p\ge5$ 时 (2) 不超过 $4/(p^2(2m+1)L_m(w)^2)$。确实 $m(m+1)/(2m+1)$ 递增，$d/(p\sqrt{p+1})\ge(p-1)(p-3)/(8p\sqrt{p+1})$ 的右端随 $p\ge5$ 递增，而 $650/51>5\sqrt6$。这也为此前[五号至七号起点](07-search-more.md)和[迟发短串](07-search-seven.md)的带标记偶行提供另一条证明。

## 3　从高列估计到全轴

本节只用 $p=8,\ldots,13$。先看实际 $p=P$。由[全局端点](03-window-full.md)，权重到 $z_0=\lfloor\zeta_{\rm all}(P)\rfloor$ 均已有严格比较。对每个 $j=25,27,29,31,33$，用整数递推隔离 $W_j(P)\in(l,u)$，取 $Z=1+\lfloor u\rfloor\le31657$。对 $k\ge75$，$m\ge38$，由[同一上界的对数凹证书](07-search-seven.md)第 3 节满足所需的无标记行假设。本页 (1)、(2) 右侧均随 $m$ 递减。分别取 $m=38$，程序逐项检验
$$
                  \max\{\text{(1) 右侧},\text{(2) 右侧}\}<-O_j(P,z_0)/z_0 .
$$
$-O_j(P,z)/z$ 递增，故 $z_0\le z\le W_j(P)$ 的所有高分数均严格安全。记录中两列比值以上界除以右侧后乘 $10^6$ 向上取整，最大值分别为 240753 和 26854。

对 $24\le k<75$，采用[小起点第 5 节](07-search.md)的支撑起点、逐点和尾部 Newton 检验，分界 $N=P(r+1)$。各 $P$ 的五个根按 $j$ 严格递增，由隔离区间直接核实，故实际 $k$ 只需比较 $K'=\min(k,33)$ 的目标。权重检查至根的整数上界，方向 IV 的 $k=j$ 尾部最高阶为零，次高阶由真根上的一阶符号单独处理。四个方向中相应的额外目标数均为零。

实际 $p\ge14$ 时，由 $31657<\zeta_{\rm all}(14)$ 排除。对 $P=13$ 开始向下归纳，每个 $P\le12$ 的 $W_j(P)<W_j(P+1)$，故所有 $p>P$ 都已被更高起点的严格比较覆盖。再用列极限的可逼近性，以及[根以后全段失效](07-search-flat.md)，即得定理。

## 4　复核

在本目录使用 Python 3.14 与 python-flint 0.9.0。

~~~sh
python -B -E -S -X utf8 two_search_mid.py --flint-dir PATH --jobs 2
~~~

[记录](verification/two_search_mid.txt)含 523,413 个逐点位置、121,788 个长度差分位置和 30 个单独处理的一阶位置。高列所需的对数凹性复用[前一批普通块核验](verification/two_search_seven.txt)。
