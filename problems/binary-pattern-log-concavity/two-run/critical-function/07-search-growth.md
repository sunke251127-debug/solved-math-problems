# 长度比的变化与第二个全轴成立起点

2026-12-21 · [模型](03-window-full.md) · [正向超对数凹性](07-search-ulc.md) · [反向结论](07-search-score.md) · [配对证明](07-search-transport.md) · [程序](two_search_growth.py) · [记录](verification/two_search_growth.txt)

## 1　结论

对最低模式参数 $P=2$、最低得分 $K=1$，有
$$
 \boxed{\quad E(2,1)=[0,\infty),\qquad
         \Gamma_{2,1}(z)=D(2,z,1)=\frac{2-z}{3}.\quad}
$$
所有实际 $p\ge2,\ k\ge1$、四方向的正支撑有限中心均严格高于基准。

所需新估计如下。记 $G=(k+1)(1-ac/b^2)$，其中 $a,b,c$ 是相邻三行的计数。每行均适用于所有串长和非负权重。
$$
                         -G\le Az+B .
$$

| 实际 $p$ | 实际 $k$ | $A$ | $B$ |
|---|---|---|---|
| 5、6 | 至少 75 | $1/5$ | 200 |
| 7 至 14 | 至少 75 | $1/10$ | 6000 |
| 至少 15 | 至少 16 | $1/10$ | 6000 |

先说明如何推出全轴结论。[无长串根的低分数定理](07-search-low.md)已排除其余所有实际参数。对首行，权重至 1630 由该文定理二排除。另两行至 31657 同样用定理二，取起点 7、最低分数 1，利用 $D(7,z,1)\ge D(2,z,1)$。上表的 $Az+B$ 在这两个分界分别严格小于 $(z-2)/3$，右边斜率又更大。故所有有限位置严格安全，而固定列极限逼近给 $\Gamma_{2,1}=D(2,z,1)$。以下证明上表。

## 2　相邻项抵消

记 $N=k+1$，$r=k+\rho,\ s=k+d_0,\ R=\lfloor r/2\rfloor$，沿用[配对证明](07-search-transport.md)的方向标记 $\epsilon,\rho,d_0$、首边 $e,f$ 和各行按双格数 $i$ 的系数 $a_i,b_i,c_i$。必要时用第二个下标指定首边。对 $i>j\ge0$ 记 $d=i-j,\ D=d/N,\ h=1/N$。此处 $D$ 只在不带自变量时表示间距。由[反向结论](07-search-score.md)第 3 节，
$$
 \begin{aligned}
 \sum_{i>j} d^2 M b_{i-1}b_j z^{i+j}&\le z b^2,\quad
       M=\max(1/i,1/(R-j+1)),\\
 \sum_{i>j} d^2 b_i b_j z^{i+j}&\le Nb^2/4,\\
 \sum_{i>j} d(b_i b_j-b_{i+1}b_{j-1})z^{i+j}&\le b^2 .
 \end{aligned}                                                     \tag{1}
$$
只取 $i\le R+1,\ j\le R$。中行两项都正时定义
$$
 \Theta=\frac{1-b_{i+1}b_{j-1}/(b_i b_j)}{D}.
$$
由正反向超对数凹性，
$$
 \Theta\ge\frac{d+1}d\max\left(\frac{N}{i+1},\frac{N}{R-j+1}\right)
 \ge \frac4{1+2D+4h},\qquad \Theta\ge\frac95 .                     \tag{2}
$$
第二个下界用 $N\ge17$ 及 $N/(\lfloor N/2\rfloor+1)\ge9/5$。当 $p=5,6$ 取 $\theta=\Theta$，其余取 $\theta=4$。若 $b_i b_j=0$，令含 $\theta b_i b_j$ 的项为零。

以下比较固定两个首边的乘积，略写 $a_i=a_{i,e},b_j=b_{j,f}$ 等，凡 $i$ 或 $i-1$ 下标用首边 $e$，$j$ 下标用首边 $f$。式 (1)、(2) 和 $\Theta$ 总是在完整行上计算。记
$$
 T=a_i c_j+a_j c_i-2 b_i b_j .
$$
目标是证明
$$
 NT\le A d^2 M b_{i-1}b_j+\frac{B\theta d^2}{N}b_i b_j .             \tag{3}
$$
这就足够，因为先加总首边，再用 (1)，两项分别至多给出 $Az$ 和 $B$。相同下标的部分 $a_i c_i\le b_i^2$ 已由[配对证明](07-search-transport.md)第 3 节排除。

取 $\ell=p-2,\ U=(1-x)^{-1},\ S=1+\cdots+x^{p-1}$。提取系数时以 $x$ 为形式变量。写 $F_{s,q}=U^{s+1}S^q$，$F_t$ 表示固定幂级数 $F$ 的第 $t$ 个系数。对标记后的两项，置
$$
 \begin{aligned}
 q&=r-e-2i,\qquad m=q+i,\qquad X=n-2k-\rho-d_0-\epsilon+e-\ell i,\\
 q'&=q+2d+e-f,\qquad m'=q'+j,\qquad Y=X+\ell d+f-e .
 \end{aligned}
$$
支撑边缘 $q=-1$ 或 $X=-2,-1$ 由[反向结论](07-search-score.md)式 (7) 即得 (3)，因为 $64/(Np^2)\le A$。剩余只有 $q,X\ge0$ 需要考虑。记
$$
 H(q,X)=\frac{[x^{X+\ell}]F_{s,q+2}}{[x^X]F_{s,q}},\qquad
 v=q+1,\quad u=q'+1 .
$$
由[配对证明](07-search-transport.md)式 (5) 和其后下界，
$$
         \frac{b_{i-1}}{i b_i}=\frac{(m+1)H(q,X)}{v(v+1)},
             \qquad H(q,X)\ge13p^2/15.                               \tag{4}
$$

## 3　反向乘积

当 $a_j c_i\ge b_i b_j$，令 $x=u/N,\ y=v/N$。此处和下文的区间计算使用实数 $x$。由[配对证明](07-search-transport.md)第 3.2 节，保留 $(q'-q)/d$ 到最后一步，有
$$
 \frac{T}{d^2 b_i b_j}
 \le\frac{C^2}{uv}(1+2x)^2,\qquad
 C=\begin{cases}
  3& x-y\le7h,\\
  9/4& x-y>7h .
 \end{cases}
$$
后一情形 $d\ge4$。由 $m+1\ge N/2,\ i\ge(N-v-1)/2,\ R-j+1\le(u+2)/2$，用 (4) 后，(3) 的一个充分条件为
$$
 \frac{13Ap^2}{30(y+h)}
 \max\left(x,\frac{x(1-y-h)}{x+2h}\right)
       +\frac95 Bxy\ \ge\ C^2(1+2x)^2.                              \tag{5}
$$
在 $0<h\le h_0,\ h\le y\le x\le1+h$ 验证，前两行 $h_0=1/76$，末行 $h_0=1/17$。末行 $p$ 只须取 15。将 $x,y$ 的区间二分，取 $h$ 的上界为 $h_0$ 和 $y$ 的区间上端之中较小者。乘积下界还可用 $x/(x+2h)\ge1/3$。程序函数 **reverse** 对每个闭矩形用有理数比较两侧界。

## 4　长度比对 $\Theta$ 的下界

本节处理 $p=5,6$，目的是利用长度变化提高 (2)。令 $x=(X+1)/N$，选取 (3) 中有正贡献的一项。对于完整行中的任意两个首边，若 $b_{i+1}$ 与 $b_{j-1}$ 相应系数非零，考察这两个首边下的相邻比
$$
        \frac{b_{i+1,e'}}{b_{i,e'}}\bigg/
        \frac{b_{j,f'}}{b_{j-1,f'}}.
$$
由 (4)，令 $Q$ 为 $i+1,e'$ 下的单格数，$T_0$ 为其长度余量，$a=2(d+1)+e'-f',\ w=(d+1)\ell+f'-e'$，则该比值不超过
$$
                         \frac{H(Q+a,T_0+w)}{H(Q,T_0)}.              \tag{6}
$$
事实上 (4) 中此外的因子为 $j/(i+1)$ 乘
$$
 \frac{(Q+1)(Q+2)}{(Q+a+1)(Q+a+2)}
 \frac{Q+a+j+1}{Q+i+2}\le1.
$$
各首边同时给出同一上界，求和即覆盖完整行的比值。若 $j=0$ 或完整行分子为零，则 $\Theta=1/D$，以下估计也成立。

### 4.1　长度平移的逐步比较

对 $F=F_{s,Q}$，定义 $\gamma_F(b)=F_b/F_{b-1}$，$b\ge1$。由[配对证明](07-search-transport.md)式 (8)，$b(\gamma_F(b)-1)$ 随 $b$ 非增且至少为 $s$。这里用到取满概率非减，因去掉一个有界部件后的序列对数凹，将概率的分母各项除以分子即可。置 $F'=S^aF$。由 $S^aF\preceq U^a F$ 与[比值引理](07-search-ulc.md)式 (5)，
$$
 \gamma_{F'}(b+w)-1\le(1+a/s)(\gamma_F(b+w)-1)
       \le\frac{(s+a)b}{s(b+w)}(\gamma_F(b)-1).
$$
第一步用 $\gamma_{UF}-1\le(1+1/s)(\gamma_F-1)$ 逐个增加自由因子。因此当 $sw\ge ab$ 时，
$$
        \frac{\gamma_{F'}(b+w)}{\gamma_F(b)}
              \le1-\frac{sw-ab}{(b+w)(s+b)}.                         \tag{7}
$$

再比较附加两个有界部件后的增长。记 $J_F(t)=(S^2F)_t/F_t$。因 $F\preceq F'$，有 $J_{F'}(t)\le J_F(t)$。又因 $S^2F\preceq U^2F$，有
$$
 \frac{J_F(t+w)}{J_F(t)}
 \le\frac{(U^2F)_{t+w}/F_{t+w}}{(U^2F)_t/F_t}\le(1+w/s)^2.
$$
末步可直接由同一比值引理推出。写 $u_t=(UF)_{t-1}/(UF)_t$，则 $u_{t+1}\le(1+s u_t)/(s+2-u_t)$，故 $1/(1-u_t)=(UF)_t/F_t$ 每步增加至多 $1/(s+1)$。初值至少为 1，增加第二个 $U$ 时同理。

### 4.2　用于分片的下界

置 $t=D+h$。于是
$$
  (\ell-1/2)t\le w/N\le(\ell+1/2)t,\qquad
  a/N\le5t/2 .
$$
在 (7) 取 $b=T_0+1,\ldots,T_0+\ell$，有 $b\le X+1$，$b+w\le X+1+\ell(d+1)$，包括两个首边不同的情况。若
$$
 l=\frac{(1-h)(\ell-1/2)-5x/2}{(x+\ell t)(1+x)}>0,\qquad
 v_*=\frac{\ell+1/2}{1-h},
$$
则 (7) 的右侧至多为 $1-lt$。将 $H$ 分解成 $\ell$ 次长度增长和 $J$，由 (6) 得
$$
        \frac{b_{i+1}b_{j-1}}{b_i b_j}
              \le(1+v_*t)^2(1-lt)^\ell.
$$
因此除 (2) 外，还有
$$
 \Theta\ge
      l\sum_{a=0}^{\ell-1}(1-lt)^a-(2v_*+tv_*^2)(1-lt)^\ell.          \tag{8}
$$
当右侧非正时由 (2) 即得，否则用 $D\le t$。在矩形上先将 $l$ 下估、$v_*$ 上估，再在正项中用 $t$ 的上界，负项的末因子用 $D$ 的下界。若 $l$ 的下界非正，则略去 (8)。

## 5　正向乘积

若 $a_i c_j\ge b_i b_j$，则 $q\ge1$。写
$$
  f(V,t)=V_{t+2}/(USV)_t,\qquad V=U^s S^{q-1},\qquad
  E(t)=(\sqrt t-1/\sqrt t)^2 .
$$
因相同下标的相邻乘积不超过中项平方，记 $\tau=a_i c_j/(b_i b_j)$，便有 $T/(b_i b_j)\le E(\tau)$。注意保留右行自带的两格平移。由 $V\preceq U S^{q'-q+1}V$，以及二项式因子之比 $q(m'+1)/(m(q'+1))\le1$，
$$
 \tau\le \frac{f(V,X)}{f(US^{q'-q+1}V,Y-2)}
 \le \frac{f(V,X)}{f(V,Y-2)}
 \le \frac{f(V,X)}{f(V,X+\ell d)} .
$$
最后一步用 $0\le Y-2-X\le\ell d$ 及 $f(V,t)$ 非增。故由[一般长度比](07-search-transport.md)第 3.1 节，
$$
                E(\tau)\le C^2\frac{\ell^2 d^2}{(X+1)^2},
                \qquad C=4 .                                        \tag{9}
$$
该节大间距的推导在此仍适用，因为 $X+1\le\ell d$ 时 $X/p\le d\le i$。

### 5.1　实际 $p=5,6$ 时的较小常数

令 $x=(X+1)/N,\ y=x+\ell D,\ \delta=\ell D/x$，定义
$$
 u(a)=\frac{a}{1-h+a},\qquad
 P(a)=\frac{u(a)^{p-1}}{1+u(a)+\cdots+u(a)^{p-1}} .
$$
用[配对证明](07-search-transport.md)第 4.2 节式 (11)，在 (9) 还可选取
$$
 \begin{aligned}
 C_1&=2+2p(p-1)u(y)^{p-2}y/(1-h)  &&(\delta\le1),\\
 C_2&=G_*+(G_*-1/G_*)/\delta+1/(G_*(1+\delta)) &&(\delta>0),\\
 G_*&=\frac1{(1-u(x)^p)(1-p c P(y))},\qquad
 c=\min\left(\frac12,\frac{1-2D}{2-2D-h}\right).
 \end{aligned}
$$
给出细节。该文式 (9) 对相隔 $\ell d$ 步的两项求和，给
$$
 \sqrt{\tau}\le (1+\delta)
 \left(1+\frac{p(p-1)u(y)^{p-2}\ell d}{s}\right)
 \le (1+\delta)^{C_1/2}.
$$
末步用 $\log(1+\delta)\ge\delta/(1+\delta)$。当 $C_1\le4,\ \delta\le1$，利用 $\sinh(aL)/a$ 对 $a>0$ 非减及 $\sinh(2\log(1+\delta))\le2\delta$，即可用 $C_1$。对于 $C_2$，注意 $(q-1)/(s+q-1)\le c$，因为 $q\le N-2d$。同一式 (11) 给 $\sqrt{\tau}\le(1+\delta)G_*$。将右边减去其倒数再除以 $\delta$ 即得 $C_2$。这个表达式随 $G_*$ 非减，随 $\delta$ 非增。

### 5.2　实际 $5\le p\le14$ 的两变量证书

仍写 $x=(X+1)/N$。由 (4)、(9)，(3) 的一个充分条件是
$$
 x^2(AH_*+B\theta)\ \ge\ \ell^2 C^2,\qquad
             H_*=H(q,X)\frac{N(m+1)}{(q+1)(q+2)} .                  \tag{10}
$$
[部件增长率的证明](07-search-transport.md)式 (10) 给出
$$
 H_*\ge
 \frac{8(1-3h)^2g^2(1+2x/(2+x))(1+x-3h)^{\ell-3}}
      {\prod_{a=0}^{\ell-1}(x+ah)},\qquad
 g=1-pP(x+(\ell-2)h).
$$
这里该推导仅用 $\ell\ge3$ 和 $g>0$，故也适用于 $p=7,\ldots,14$。具体地，在 $S^2$ 中保留总长度 0、1。对另外 $\ell$ 个增长因子，分子除以 $N$ 后至少为 $1+x-3h+(q+2)g/N$。将前三个与 $H_*$ 中的二项式因子按该文的算术几何平均估计，其余只取 $1+x-3h$。

函数 **direct** 检验以下有理分片。

* 当 $0<x\le x_0=1/1000$，分母至多 $\ell! x^\ell$，在 $x^2H_*$ 的下界中将 $x^{2-\ell}$ 取在 $x_0$，其余用 $0<h\le x\le x_0$。单用 $A$ 项及 $C=4$ 即足够。
* 当 $p=5,6$ 时，取 $x_1=\ell/4$。当 $7\le p\le14$ 时，取 $x_1=\ell/36$。对 $x\ge x_1$，用 $\theta\ge9/5$ 或 $\theta=4$，单用 $B$ 项即可。
* 其余 $x$ 在 $[x_0,x_1]$ 二分。若 $p=5,6$，加入 $0\le D\le1/2$ 作为第二坐标。对 $h$ 使用 $1/76,x,D$ 三个上界中的最小者，在 (2)、(8) 中取 $\theta$ 的下界。用 $C=4$，并在整个矩形满足相应前提时加入 $C_1,C_2$。若 $p=7,\ldots,14$，则不需要第二坐标，取 $\theta=C=4$。在 $H_*$ 的下界中，以矩形上端估计 $P$ 和分母，以相应端点分别下估其余因子。

### 5.3　实际 $p\ge15$

置 $w=x/(p-1)$，$\eta=1/238$。由[配对证明](07-search-transport.md)式 (7) 的同一 Vandermonde 展开，保留前七项，有
$$
 H_*\ge H(q,X)\ge14^2
 \sum_{a=0}^6 c_a
 \prod_{b=0}^{a-1}
 \frac{1-(b+1)/17}{w+b\min(w,\eta)},
 \quad
 c_0=\frac12,\quad c_a=\frac{\binom{15}{a+2}}{14^{a+2}}\ (a\ge1).
$$
这里 $N\ge17$，$1/(N(p-1))\le\min(w,\eta)$，且 $a\ge1$ 时 $\binom p{a+2}/(p-1)^{a+2}$ 随 $p$ 非减。取 $\theta=C=4$，由 $\ell\le p-1$，仅须检查 $w^2(AH_*+4B)\ge16$。在 $w\le\eta$ 只取 $a=2,\ldots,6$，乘回 $w^2$ 后按非正幂在 $\eta$ 估计。在 $w\ge1/32$ 只用 $4B$。中间闭区间由程序函数 **large** 二分验证。

若两个乘积均不超过 $b_i b_j$，则 $T\le0$。这就完成了 (3) 的全部分支及第 1 节的结论。

## 6　复核

在本目录运行，仅需 Python 标准库。

~~~sh
python -B -E -S -X utf8 two_search_growth.py
~~~

[记录](verification/two_search_growth.txt)列出反向、正向各自使用的分片数与已证最小比值下界，单位为百万分之一。首边标记、分数、模式长度和串长均由上述估计处理。表中最后一行一次覆盖实际 $p\ge15$。
