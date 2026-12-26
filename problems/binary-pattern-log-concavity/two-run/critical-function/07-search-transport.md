# 有限阶超对数凹性与跨得分配对

2026-12-21 · [四方向模型](03-window-full.md) · [超对数凹性](07-search-ulc.md) · [整数与有理数复核](two_search_transport.py) · [记录](verification/two_search_transport.txt)

## 1　定理

记 $a,b,c$ 为相邻三列，$G=(k+1)(1-ac/b^2)$。以下每行保留四方向、所有正支撑有限串长和任意 $z\ge0$，均有
$$
                     G\ge -Az-B/4.
$$

| 实际 $p$ | 实际 $k$ | $A$ | $B$ |
|---|---|---|---|
| 5,6 | 至少 75 | 1 | 2000 |
| 7 至 14 | 至少 75 | 1 | 40000 |
| 至少 15 | 至少 16 | $200/(p-1)^2$ | 0 |

由此得到两个全轴推论。

* $\boxed{E(1,1)=[0,\infty)}$，所有有限中心严格超过 $D(1,z,1)$。
* 固定任意 $P,K$，记 $j=K+\mathbf1_{2\mid K}$。取 $p_0$ 为首个 $p\ge\max(P,15)$ 满足
$$
                   -O_j(P,70p^2)>14000\left(\frac{p}{p-1}\right)^2 .
$$
那么**整条权重轴**上，实际 $p\ge p_0$ 的所有有限中心严格高于 $D(P,z,K)$。只须在 $P\le p<p_0$ 搜索竞争者。这个上限可由整数递推和二分法求得，$j\to\infty$ 时一致于 $P\ge1$ 有
$$
                    p_0\sim \frac{P(j+1)}{\sqrt{70}\log j}.
$$
这一步缩短了[全轴归约](03-all-axis.md)中需要考虑的模式长度。实际分数和串长仍各有无界范围。

以下第 2 至 5 节证明表中三行，第 6 节推出两项结论。

## 2　配对不等式

第 2 至 5 节暂记 $K=k+1$，与第 1、6 节的最低分数截断区分。令 $U=(1-x)^{-1},\ S=1+\cdots+x^{p-1},\ \ell=p-2$。展开式按[双格数和首边](03-all-pair.md)分类，写 $a_i,b_i,c_i$ 为相应 $z^i$ 系数。对 $i>j$，置 $d=i-j$。目标是
$$
 a_i c_j + a_j c_i -2b_i b_j
 \le d^2 b_j\left( \frac{A b_{i-1}}{Ki}+\frac{B b_i}{K^2}\right).
 \tag{1}
$$
另有 $a_i c_i\le b_i^2$。令 $b_{-1}=0$。由[有限阶超对数凹性](07-search-ulc.md)，$i b_i b_{j-1}\le j b_{i-1}b_j$，于是
$$
     \frac{d^2}{i}b_{i-1}b_j\le d(b_{i-1}b_j-b_i b_{j-1}).
$$
固定 $i+j=m$，右式对 $i>j\ge0$ 求和恰为 $[z^{m-1}]b^2$，由相邻项抵消即得。第二项则由同一定理的方差界给出
$$
 \sum_{i>j}d^2 b_i b_j z^{i+j}/b^2=\operatorname{Var}(I)\le r/4\le K/4.
$$
两项合并给 $ac-b^2\le(Az+B/4)b^2/K$。乘回 $K$ 即得目标。零权重可直接取极限或用[已知端点](03-window-full.md)。

## 3　分首边的正支撑比较

在 (1) 中固定两首边 $e,f\in\{0,\ldots,\epsilon\}$，每个带 $i$ 或 $i-1$ 下标的项取 $e$，每个带 $j$ 下标的项取 $f$。求和即恢复原式。令 $r=k+\rho,\ s=k+d_0$，固定
$$
 q=r-e-2i,\quad m=q+i,\quad X=n-2k-\rho-d_0-\epsilon+e-\ell i,
 \quad h=2d+e-f,\quad w=d\ell+f-e.
$$
第二组的相应参数为 $q'=q+h,\ m'=m+h-d,\ Y=X+w$。下文 $D_{s,q}(X)=[x^X]U^{s+1}S^q$。越界计数为零。中行与相邻两行分别为
$$
 b_i=\binom miD_{s,q}(X),\quad
 a_i=\binom{m-1}iD_{s-1,q-1}(X+2),\quad
 c_i=\binom{m+1}iD_{s+1,q+1}(X-2).
$$
无支撑的因子使相应乘积为零。若 (1) 左端可能为正，则 $q\ge-1,\ X\ge-2$。

同一 $i$ 同一标记时 $a_i c_i\le b_i^2$。二项式因子各自对数凹，三个计数因子从同一对数凹序列依次卷积 $x^2US$ 并在同一下标取值，所以也对数凹。这里使用如下直接比较。设 $P\preceq Q$ 且 $V$ 只有非负位移，则 $(VQ)_t P_t\le (VP)_t Q_t$。这里 $P\preceq Q$ 表示 $P_iQ_j\ge P_jQ_i$ 对 $i<j$ 成立，它在卷积对数凹、区间支撑的序列后保持。特别地，一个对数凹的序列不晚于它和任一非负位移核的卷积。同一 $i$ 不同标记时也有 $a_{i,e}c_{i,f}\le b_{i,e}b_{i,f}$。当 $e=0,f=1$，二项式乘积相同，用 $P=U^s S^{q-1}$，$Q=x^2 US P$，$V=xU$，在 $X+2$ 取值。当 $e=1,f=0$，用同一 $P$ 和 $Q=x^3 US^2 P$，$V=x^2 US$，二项式比不超过 1。只在左侧正时使用这些比较。

以下先假设 $q\ge0,\ X\ge0$。这时两个中行均正。若 $a_i c_j$ 和 $a_j c_i$ 都不超过 $b_i b_j$ 则无需比较。若 $a_i c_j\ge b_i b_j$，必有 $q\ge1$。定义
$$
 f_q(t)=\frac{[x^{t+2}]V}{[x^t]USV},\qquad V=U^sS^{q-1}.
$$
则 $a_i/b_i=(q/m)f_q(X)$。令 $\tau=(a_i/b_i)/(a_j/b_j)\ge1$。由各自的相邻乘积比较，左侧超过量除以 $b_i b_j$ 至多为
$$
                   E(\tau)=(\sqrt\tau-1/\sqrt\tau)^2 .
$$
由于 $m\ge q,\ h\ge d$，二项式比至多 1。又 $V\preceq S^h V$，故
$$
                    \tau\le f_q(X)/f_q(Y).                          \tag{2}
$$
若相反 $a_j c_i\ge b_i b_j$，此时 $q\ge0,\ X\ge2$，可取 $\tau=(c_i/b_i)/(c_j/b_j)\ge1$，同样得到 $E(\tau)$。确切地，右邻因子满足 $c_i/b_i=(m+1)/((q+1)g_W(X-2))$，其中 $g_W$ 定义见第 3.2 节。

### 3.1　一般长度比

记 $u_F(t)=F_{t-1}/F_t$，沿用[比值引理](07-search-ulc.md)式 (5)。若 $W=U^a P$，$P$ 非负、对数凹且支撑为区间，$a\ge3$，先在 $U^2 W$ 上去掉两个 $U$，再对 $W$ 前进两步，得到
$$
             u_W(t+2)\le u_{U^2 W}(t)+\frac{2(1-u_{U^2 W}(t))}{a+1}.
 \tag{3}
$$
这里向前一步用 $u_W(t+1)\le(1+(a-2)u_W(t))/(a-u_W(t))$。因 $USV\preceq U^2V$，用 (3) 取 $W=V$，再用[部件增长率](03-all-pair.md)，
$$
 \frac{f_q(t)}{f_q(t+1)}
 =\frac{u_V(t+3)}{u_{USV}(t+1)}
 \le 1+\frac{2(s+q)}{(s+1)(t+1)}\le 1+\frac4{t+1}.
$$
对 $\delta=w/(X+1)\le1$ 逐步相乘即得 $\tau\le(1+\delta)^4$，从而 $\sqrt\tau-1/\sqrt\tau\le4\delta$。

当 $\delta\ge1$，令 $L=s+q$，由[同指标的部件比](03-recovery-pair.md)有 $f_q(X)\le (L-1)(L+X/p)/((X+1)(X+2))$。将 $USV$ 中的 $S$ 放宽为 $U$，固定 $S^{q-1}$ 的提取位置后逐项比较，得 $f_q(Y)\ge s(s+1)/((Y+1)(Y+2))$。放宽分母系数后有
$$
 \tau\le\frac{(L-1)(L+X/p)}{s(s-1)}
                 \frac{(Y+1)(Y+2)}{(X+1)(X+2)}.
$$
因 $X/p\le d\le i$，$q\le s+1-2i$，首因子至多 4，进而 $E(\tau)\le16\delta^2$。故两种长度统一可取
$$
                 E(\tau)\le16(p-1)^2 d^2/(X+1)^2.                   \tag{4}
$$

### 3.2　反向比

此处比较的是 $c_i/b_i$ 与 $c_j/b_j$，使用 $W=U^{s+1}S^q$。因 $S^h W\preceq U^h W$，在较大长度 $Y$ 的倒数比值可用 $U^h W$ 在 $X$ 的相应比值上估。具体地写 $g_W(t)=W_{t+2}/(USW)_t$，则
$$
 \frac{g_{UW}(t)}{g_W(t)}
 =\frac{1-u_{U^2 SW}(t)}{1-u_{UW}(t+2)}
 \le\frac{1-u_{U^3 W}(t)}{1-u_{UW}(t+2)}
 \le\frac{a+2}{a}
$$
其中 $W=U^aP$，最后一步用 (3) 于 $UW$。将 $h$ 步相乘，$v=q+1,\ u=v+h$，得到
$$
 \tau\le \frac uv\frac{(s+1+h)(s+2+h)}{(s+1)(s+2)}
 \le\frac uv(1+h/K)^2,\qquad
 \frac{E(\tau)}{d^2}\le\frac9{uv}(1+2u/K)^2 .
$$
第一式具体用 $g_{S^h W}(Y-2)\le g_{U^h W}(Y-2)\le g_{U^h W}(X-2)$，其中每个 $g$ 都因底层序列对数凹而随下标非增。第二式用 $h\le3d$，及 $x=\sqrt{u/v},\ t=1+h/K$ 下的 $xt-1/(xt)\le x-1/x+2x(t-1)$。$u\le K+1$，所以
$$
                    v(v+1) E(\tau)/d^2\le 9+75(v+1)/K .
$$
令 $H=D_{s,q+2}(X+\ell)/D_{s,q}(X)$，有
$$
 \frac{b_{i-1}}{i b_i}=\frac{m+1}{(q+1)(q+2)}H .
 \tag{5}
$$
由[核引理证明](07-search-ulc.md)的 $M=p^2 x+T(1-x)^2$，对 $F=U^{s+1}S^q$，$(1-x)^2 F$ 系数为凸序列，故 $H\ge p^2(u_F(X)+(p^2-1)(s-1)(1-u_F(X))^2/(12s))\ge13p^2/15$。因 $m+1\ge K/2$，当 $p\ge15$ 有 $AH/2\ge260/3>84$。当 $5\le p\le14$，有 $AH/2\ge65/6$。又 $B v(v+1)/K^2\ge1000((v+1)/K)^2$，与前式合并即得 (1)。

## 4　正向比和参数分片

余下先看 $q\ge1,\ X\ge0$ 的 (2)。令 $y=(X+1)/K$，$\delta=w/(X+1)$。若有 $E(\tau)\le C^2\delta^2$，则由 (5) 只须
$$
 C^2(p-1)^2\ \le\
 y^2\left(B+A H\frac{K(m+1)}{(q+1)(q+2)}\right).                    \tag{6}
$$
由 $q\le k-1,\ m\ge q+1$，$H$ 后的分式至少为 1。一般可取 $C=4$。

### 4.1　实际 $p\ge7$

在 $D_{s,q+2}(X+\ell)$ 中展开最后两个 $S$，保留总长 $0$ 至 $\ell$ 的部分。每份 $D_{s,q}(X+a)/D_{s,q}(X)$ 由增长率下界至少为 $\binom{s+X+a}s/\binom{s+X}s$。对上面的二项式用 Vandermonde 公式后交换两重求和，有
$$
 H\ge \sum_{a=0}^4\binom p{a+2}
              \prod_{b=0}^{a-1}\frac{1-(b+1)/K}{y+b/K}.
 \tag{7}
$$
确实若未在 4 截断，第 $a$ 项的权重为 $\sum_{h=a}^\ell(\ell-h+1)\binom ha=\binom p{a+2}$，分子中 $s$ 已下估为 $K-1$。

当 $7\le p\le14$ 时，$y\ge(p-1)/50$ 单用 $B=40000$ 即足够。否则在 (7) 分子用 $1/K\le1/76$，分母用 $1/K\le\min(y,1/76)$，直接核对 $y^2(40000+H)\ge16(p-1)^2$。

当 $p\ge15$ 时，只须 $y^2H/(p-1)^4\ge2/25$。置 $x_0=y/(p-1)$，则 (7) 给左侧的下界
$$
 \sum_{a=0}^4 c_a x_0^2
 \prod_{b=0}^{a-1}\frac{1-(b+1)/17}{x_0+b\min(x_0,1/238)},\qquad
 c_0=\frac12,\quad c_a=\binom{15}{a+2}/14^{a+2}\quad (a\ge1).
$$
这里 $1/(K(p-1))\le1/238$。当 $a\ge1$，$\binom p{a+2}/(p-1)^{a+2}$ 随 $p$ 递增，由首末相邻的乘积 $p(p-2)/(p-1)^2$ 和余因子直接可见。$x_0\ge2/5$ 只用零阶项即可。

以上两处的有理函数核对由[脚本](two_search_transport.py)完成。从 0 到分母中最小值的分界点只留 $a=2,3,4$ 三项，利用 $y^{2-a}$ 或 $x_0^{2-a}$ 非增。在剩下的有界区间反复二分，分子取下端、分母取上端即给整段严格的有理下界。

### 4.2　实际 $p=5,6$ 时的增长率

此时 $B=2000$。$y\ge1/2$ 时 (6) 直接由 $B$ 成立。以下 $0<y\le1/2$，置 $h_0=1/76$，令
$$
 v(a)=\frac a{1-h_0+a},\qquad
 P(a)=\frac{v(a)^{p-1}}{1+v(a)+\cdots+v(a)^{p-1}}.
$$
这个 $P(a)$ 只在本节表示一个有界部件取满的概率上界。

记 $F=U^{s'+1}S^b$，$s'\ge s$。给定部件总长 $t$，令 $\pi_F(t)$ 为一个指定有界部件取满 $p-1$ 的概率，$b=0$ 时取 0。按各坐标大小为重数反向计数，得到
$$
              \frac{F_{t+1}}{F_t}
              =1+\frac{s'+b-pb\,\pi_F(t)}{t+1}.
 \tag{8}
$$
若 $t\le aK$，则 $\pi_F(t)\le P(a)$。事实上设 $J=F/S$，此概率即 $J_{t-p+1}/\sum_{i=0}^{p-1}J_{t-i}$。用 $u_J(t)\le t/(s'+t)\le v(a)$ 从最早的非零项向后逐步比较即可。若 $t+1\le aK$，则
$$
             \pi_F(t+1)-\pi_F(t)\le(p-1)v(a)^{p-2}/s.
 \tag{9}
$$
将上面分子分母都除以 $J_t$。分母非减且至少为 1，分子为 $p-1$ 个相邻比的积，每个比在一步中增加至多 $1/s$，由[比值引理](07-search-ulc.md)式 (5) 得到。低于支撑的比值补零，首次有贡献的一步仍满足此界。

**下估 $H$。** 置 $g=1-pP(y+(\ell-2)h_0)>0$，$t_0=(q+2)/K$。在 $D_{s,q+2}(X+\ell)$ 的最后两个 $S$ 中保留总长 0、1，由 $D_{s,q}$ 的增长率上界，所得因子至少为 $1+2y/(2+y)$。对 $D_{s,q}(X+\ell)/D_{s,q}(X)$ 用 (8)，第 $a=0,\ldots,\ell-1$ 步的分母至多 $y+a\min(y,h_0)$，分子至少 $1+y-3h_0+t_0g$，这里分子分母都已除以 $K$。又
$$
 \frac{K(m+1)}{(q+1)(q+2)}\ge\frac{1-2h_0+t_0}{2t_0^2}.
$$
前面三个增长因子的分子与此式相乘，分别用算术几何平均，得到
$$
 H\frac{K(m+1)}{(q+1)(q+2)}
 \ge\frac{8(1-3h_0)^2g^2(1+2y/(2+y))(1+y-3h_0)^{\ell-3}}
          {\prod_{a=0}^{\ell-1}(y+a\min(y,h_0))}.
 \tag{10}
$$

**上估 $C$。** 回到 (2)，设 $V=U^s S^{q-1},\ L=s+q$。对 $UV,\ U^2V$ 用 (8)，
$$
 \begin{aligned}
 (t+1)(t+2) f_q(t)
 &=\frac{(L-1-p(q-1)\pi_{UV}(t+1))(L-p(q-1)\pi_{U^2V}(t))}
              {1-\eta(t)},\\
 \eta(t)&=[U^2V]_{t-p}/[U^2V]_t .
 \end{aligned}
 \tag{11}
$$
这是因为 $USV=(1-x^p)U^2V$，两个分子因子来自相邻差。$\eta(t)$ 随 $t$ 非减。

* $0<\delta\le1/8$ 时令 $a=9y/8$。在 (11) 中比较 $X,Y$，每个分子因子均至少为 $s$，利用 (9) 及 $(Y+1)/K\le a$ 有
$$
 \sqrt\tau\le(1+\delta)\left(1+\frac{p(p-1)v(a)^{p-2}w}{s}\right)
       \le (1+\delta)^\gamma,\qquad
 \gamma=1+\frac{p(p-1)v(a)^{p-2}a}{1-h_0}.
$$
最后用 $\log(1+\delta)\ge\delta/(1+\delta)$。可取 $C=\min(4,2\gamma)$，因为 $\gamma\le2$ 时 $\sinh(\gamma t)/\gamma$ 随 $\gamma$ 非减，在 $\gamma=2$ 时用第 3.1 节的不等式。
* 对 $u=1/8,1/4,1/2,1,2,4$，考察 $u\le\delta\le2u$，取 $a=y+\min(2uy,(p-1)/2)$。余下 $\delta\ge8$ 取 $u=8,\ a=y+(p-1)/2$。由 $d\le K/2$，均有 $(Y+1)/K\le a$。用 (11) 中 $\eta(X)\le v(y)^p$ 和 $(q-1)/(L-1)\le1/2$，得到
$$
 \sqrt\tau\le(1+\delta)G_*,\qquad
 G_*=\frac1{(1-v(y)^p)(1-p P(a)/2)}.
$$
故可取
$$
 C=\min\left(4,\ G_*+\frac{G_*-1/G_*}{u}+\frac1{(1+u)G_*}\right).
$$
括号中第二项候选是将 $\sqrt\tau-1/\sqrt\tau$ 的上界除以 $\delta$，再用 $\delta\ge u$。

所有 $C$ 的界均随 $y$ 非减。用[有理检查](two_search_transport.py)将 (10) 与这八项界代入 (6)。首段 $0<y\le h_0$ 的分母为 $\ell!\,y^\ell$，乘 $y^2$ 后负幂取右端。其余区间取上端算 $C$、$P$ 和分母，取下端算所有递增的分子因子。两行分别分成 33 段、10 段，全数通过。

## 5　两个支撑边缘

**$q=-1$。** 只在 $X\ge2,\ q'=h-1\ge1$ 时需考虑 $a_j c_i$。令 $T=X+\ell$，则
$$
 \frac{Ki}{d^2}\frac{a_jc_i}{b_{i-1}b_j}
 =\frac{K q'}{d^2 m'} f_{q'}(Y)
                   \frac{D_{s+1,0}(X-2)}{D_{s,1}(T)} .
$$
因 $Y\ge T-1$，用第 3.2 节增加自由因子的比较，得
$$
 f_{q'}(Y)\le(1+(q'-1)/s)^2 f_1(T-1)
 \le(1+(q'-1)/s)^2(1+2/T)f_1(T).
$$
末步用 (11) 在 $q=1$ 的恒等式，此恒等式对所有 $p\ge2$ 都成立。由[二项式比](03-recovery-pair.md)第 2 节，或令 $B_0=\binom{s+T+1}{s+1},\ A_0=\binom{s+T+1-p}{s+1}$ 直接计算，
$$
 f_1(T)\frac{D_{s+1,0}(X-2)}{D_{s,1}(T)}
 =\frac{s(s+1)A_0 B_0}{(T+2)(T+3)(B_0-A_0)^2}
 \le\frac1{(p-1)^2}.
$$
确实 $B_0/A_0\ge(1+(s+1)/T)^p$，将双曲正弦的等比和前 $p-1$ 项配对，得 $(B_0-A_0)/\sqrt{A_0B_0}\ge(p-1)(s+1)/T$，同[低分数证明](07-search-low.md)第 5 节。又 $q'\le2d,\ d\le(k+2)/2,\ K/m'\le17/8$，并且
$$
             (1+(q'-1)/s)^2/d\le1+4/k+2(k+2)/k^2<7/5 .
$$
因此总上界至多 $9/(p-1)^2\le A$。

**$X=-2,-1$。** 只在 $q\ge1$ 时需考虑 $a_i c_j$。$L=s+q$，有
$$
 \begin{aligned}
 \frac{Ki}{d^2}\frac{a_i c_j}{b_{i-1}b_j}
 &=\frac K{d^2}\frac{q(q+1)(q+2)}{m(m+1)}\frac{m'+1}{q'+1}
 \frac{D_{s-1,q-1}(X+2)}{D_{s,q+2}(X+\ell)}
 \frac{D_{s+1,q'+1}(Y-2)}{D_{s,q'}(Y)}\\
 &\le \ell^2\frac{\ell-1}{\binom{L+\ell}{\ell-2}} .
 \end{aligned}
$$
这里二项因子的两个比相乘至多 $m'+1\le k+2$，最后的部件比由[增长界](03-all-pair.md)至多 $Y(Y-1)/((s+1)(s+2))$，$Y\le d\ell$。倒数第二个比中上限 $p-1$ 没有作用。$X=-2$ 时直接为 $1/\binom{L+\ell}{\ell-2}$，$X=-1$ 时在此基础上乘 $(L-1)(\ell-1)/(L+\ell+1)$。$3\le\ell\le12$ 时 $L\ge76$，逐个比较即可。$\ell\ge13$ 时 $L\ge17$，在 $\ell=13$ 代入后比较相邻比即得上界小于 $200/(\ell+1)^2$。至此证明 (1) 和主表。

## 6　全轴应用

**$P=1,\ K=1$。** [无长串根的低分数定理](07-search-low.md)已覆盖所有 $k\le15$、所有 $p\le4$，以及 $p\le14,\ k\le74$。对其余位置作以下分段。

* 实际 $p=5,6$ 时，到 1630 都已严格高于 $D(p,z,1)\ge D(1,z,1)$。再往右用 $G\ge-z-500>2/3-4z/3$。
* 实际 $7\le p\le14$ 时，到 31657 用同一定理和[全局端点](03-window-full.md)，再往右用 $G\ge-z-10000>2/3-4z/3$。
* 实际 $p\ge15$ 时，到 1630 同样安全。更高权重用 $G\ge-200z/14^2>2/3-4z/3$。

这里 $D(1,z,1)=2/3-4z/3$，所以全部有限中心严格安全。固定列极限给出 $\Gamma_{1,1}=D(1,z,1)$。

**一般的模式长度上限。** 由主表和[低分数证明](07-search-low.md)可得，对任意实际 $p\ge15,\ k\ge1$，
$$
                         G\ge -200z/(p-1)^2.
$$
确实 $k\le15$ 时有 $G>D(p,z,k)\ge D(p,z,1)=2/3-4z/(3p^2)$。现在取任意起点 $P$、截断 $K$。由[最佳二次下界](03-shape.md)，$p\ge15$ 时 $\zeta_{\rm all}(p)>70p^2$。故直到 $70p^2$ 均安全。更高权重用 $-O_j(P,z)/z$ 递增。当第 1 节的不等式成立时，$G>O_j(P,z)\ge D(P,z,K)$。随着 $p$ 增大该判据左端递增到无穷，右端递减，所以 $p_0$ 存在，之后所有 $p$ 同时满足。

为看出渐近式，令 $\sigma=\operatorname{arsinh}(P/(2\sqrt{70}p))$。由 $C_j$ 的二阶递推和 $j$ 为奇数，
$$
 -O_j(P,70p^2)=\frac{j+1}{j+2}
 \left((j+1)\frac{\cosh^2\sigma}{\sinh^2((j+1)\sigma)}-1\right).
$$
在 $p$ 分别取 $cP(j+1)/(\sqrt{70}\log j)$ 的相邻整数时，固定 $c>0$ 有 $(j+1)\sigma=(1+o(1))(\log j)/(2c)$，误差对 $P\ge1$ 一致。括号内的正项为 $j^{1-1/c+o(1)}$。任意 $c<1$ 最终不满足判据，任意 $c>1$ 最终满足，得到第 1 节的渐近式。该上限只为排除所有足够长模式，并未声称最优。

## 7　复核

在本目录运行以下命令，只需 Python 标准库。第二条计算第 1 节的 $p_0$。

~~~sh
python -B -E -S -X utf8 two_search_transport.py
python -B -E -S -X utf8 two_search_transport.py --cutoff 7 5
~~~

[记录](verification/two_search_transport.txt)的上半部分用有理数给出 (6) 各组最小裕量比的下界，单位为百万分之一。下半部分以容斥公式直接提取各首边的整数系数，检查相同下标和四个分支，仅作交叉复核。实际 $p=5,6,7,10,14$ 取 $k=75,76$，实际 $p=15,20,48$ 取 $k=16,17$，各组四方向均有覆盖。
