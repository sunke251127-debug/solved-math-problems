# 向内移动两项与三个新的全轴结论

2026-12-21 · [长度比](07-search-growth.md) · [保留二项式因子](07-search-third.md) · [整数及有理数程序](two_search_inner.py) · [复核记录](verification/two_search_inner.txt)

## 1　结论

$$
      \boxed{\quad E(3,2)=E(3,3)=E(4,1)=[0,\infty).\quad}
$$
对这三对起点，实际 $p\ge P,\ k\ge K$ 的每个正支撑有限中心在所有非负权重上都严格高于 $D(P,z,K)$。证明使用以下改进，适用于四个方向和任意串长、任意非负权重。
$$
                              -G\le Az+B .
$$

| 实际 $p$ | 实际 $k$ | $A$ | $B$ | 与已有结果相接的 $z_0$ |
|---|---|---|---|---|
| 5 | 至少 75 | $13/250$ | 50 | 1630 |
| 6 | 至少 75 | $1/40$ | 65 | 2670 |
| 7 至 14 | 至少 75 | $7/200$ | 1500 | 31657 |
| 至少 15 | 至少 16 | $7/200$ | 1500 | 31657 |

其余参数由[低分数定理一](07-search-low.md)处理。至各自的 $z_0$，用该文定理二，分别取最低模式参数 5、6、7、7，最低分数 3。这些基准均不低于所需的基准。在 $z_0$ 程序逐行检查
$$
              Az_0+B<\min(-O_3(3,z_0),-O_1(4,z_0)).
$$
由 $-O_j(P,z)/z$ 递增，更大的权重仍严格高于两个目标。固定列极限可以逼近基准，故定理成立。下面证明表中各行。

**实际 $p\ge7$。** 直接采用[上一个证书](07-search-third.md)第 2、3 节的证明与本页表中常数。对 $7\le p\le18$ 均用其 **direct** 分片，$h_0$ 按本页 $N=k+1$ 下限取倒数。该分片的推导只用 $p\ge5$，$N\ge17$，以及系数下界中的 $g>0$，程序也实际检查最后一项。$p\ge19$ 用[大模式分片](07-search-growth.md)第 5.3 节，将展开系数中的 15、14 换成 19、18，仍取 $1/238$ 作 $1/(N(p-1))$ 的上界，右端取 $1/12$。反向分支在 $p\ge19$ 时也只须代入 19。

余下全取 $p=5,6,\ k\ge75$。第 2 节的求和式和第 3 节的反向比估计本身也适用于更大的 $p$。

## 2　两种抵消

沿用[长度比证明](07-search-growth.md)第 2 节。令 $a,b,c$ 为相邻三行，$R=\lfloor r/2\rfloor,\ N=k+1,\ h=1/N$。对 $i>j$ 写 $d=i-j,\ D=d/N,\ \xi=1/d$。这里 $D$ 不带参数时仅表示归一化间距。设
$$
 \alpha=\frac{i}{d}\left(1-\frac{b_i b_{j-1}}{b_{i-1}b_j}\right),
 \qquad
 \Theta=\frac{1-\xi}{D}\left(\frac{b_{i-1}b_{j+1}}{b_i b_j}-1\right).
$$
两者均使用**完整行**。分母为零时采用下列求和式中清分母后的表达式。由[正向](07-search-ulc.md)与[反向](07-search-score.md)超对数凹性，
$$
 \begin{aligned}
 \alpha&\ge\max(1,i/(R-j+1)),\\
 \Theta&\ge(1-\xi)^2\max\left(\frac{N}{j+1},\frac{N}{R-i+1}\right)
      \ge\frac{4(1-\xi)^2}{1-2D+4h}.
 \end{aligned}                                               \tag{1}
$$
第二行只在 $b_i b_j>0$ 处使用。第一行允许 $i=R+1$。由逐条反对角线抵消，
$$
 \begin{aligned}
 \sum_{i>j}\frac{d^2}i\alpha b_{i-1}b_j z^{i+j}
    &=\sum_{i>j}d(b_{i-1}b_j-b_i b_{j-1})z^{i+j}\le z b^2,\\
 \sum_{i>j}\frac{d^2}{N}\Theta b_i b_j z^{i+j}
    &=\sum_{i>j}(d-1)(b_{i-1}b_{j+1}-b_i b_j)z^{i+j}\le b^2.
 \end{aligned}                                               \tag{2}
$$
第二式中，移位后的同下标乘积系数至多为 1，不同下标乘积相减后的系数至多为 2。$d=1$ 时此项恰好为零。各项非负，故没有贡献的边缘可略去。

下面固定首边 $e,f$ 比较，各带 $i,i-1$ 下标的计数取 $e$，各带 $j$ 下标的计数取 $f$。记
$$
 \begin{aligned}
 q&=r-e-2i,\quad m=q+i,\quad \ell=p-2,\quad
 X=n-2k-\rho-d_0-\epsilon+e-\ell i,\\
 q'&=q+2d+e-f,\quad m'=q'+j,\quad Y=X+\ell d+f-e,\quad s=k+d_0 .
 \end{aligned}
$$
要证明
$$
 NT\le A\frac{d^2}i\alpha b_{i-1}b_j
           +B\frac{d^2}{N}\Theta b_i b_j,\qquad
 T=a_i c_j+a_j c_i-2b_i b_j .                                       \tag{3}
$$
$\alpha,\Theta$ 始终不拆首边。若某个固定首边的 $b_i b_j$ 为零，(3) 的第二项取零。支撑边缘由[先前证明](07-search-score.md)式 (7) 和 $64\le ANp^2$ 覆盖，同下标比较见[配对证明](07-search-transport.md)。故只看 $q,X\ge0$，两个中行计数均正。先将 (3) 加总首边，再用 (2)，即得第 1 节的目标。

## 3　反向乘积

若 $\tau=a_j c_i/(b_i b_j)\ge1$，则 $T/(b_i b_j)\le E(\tau)=(\sqrt\tau-1/\sqrt\tau)^2$。沿用[前文第 2 节](07-search-third.md)的 $u=q',v=q+1,x=u/N,y=v/N$。令
$$
             a_*=\min\left(u-v,\left\lceil\frac{2(d-1)}{p-1}\right\rceil\right).
$$
有
$$
       \tau\le\frac{u(m+1)}{v m'}(1+a_*/N)^2,\qquad a_*\le d/2.       \tag{4}
$$

事实上写 $S=1+\cdots+t^{p-1},\ U=(1-t)^{-1},\ L=Y-X+2$。$S^{u-v-a_*}$ 系数对称且单峰，中点不超过 $L$。只须用 $u-v\le2d,\ L\ge d(p-2)+1$。故 $t^{-L}S^{u-v-a_*}\preceq U$，因为非负次数上的系数非增。卷积保序，再用 $S^{a_*}\preceq U^{a_*}$，得
$$
 t^{-L} U^s S^{q'-1}\preceq U^{a_*}U^{s+1}S^q.
$$
于是[反向乘积比较](07-search-transport.md)第 3.2 节只需增加 $a_*$ 个自由因子。这就证明 (4)。

**$d\ge2$。** 有 $m'\ge m+1$。由 $u-v\le2d$ 和 $a_*\le d/2$，同[上一次比较](07-search-third.md)得
$$
  \frac{E(\tau)}{d^2}\le\frac{(2+(x+y)/2)^2}{uv}.
$$
因此 (3) 的充分条件为
$$
 \frac{13Ap^2}{30(y+h)}
 \max\left(x,\frac{x(1-y-h)}{x+3h}\right)
  +Bxy(1-\xi)^2\max\left(4,\frac{2}{y+2h}\right)
       \ge(2+(x+y)/2)^2 .
$$
这里用 (1)、$2D\ge4h$ 和 $R-i+1\le(v+2)/2$。函数 **small_reverse** 在 $0<y\le x\le1$ 上二分，取 $h\le\min(1/76,y,(x-y)/2)$，$\xi\le\min(1/2,2h/(x-y))$。

**$d=1$。** 此时 $a_*=0$。同下标乘积还满足
$$
                \frac{a_i c_i}{b_i^2}\le\frac{q(m+1)}{m(q+1)}
                =1-\frac{i}{m(q+1)}.
$$
只要 $(\tau-1)^2\le i/(m(q+1))$，就有 $T\le0$。当 $e=f$ 或 $e=0,f=1$，由 (4) 有 $\tau-1\le1/(q+1)$，足够。$e=1,f=0$ 时，
$$
           (\tau-1)(q+1)\le1+\frac{i-1}{m+2}.
$$
若 $q\ge3$，右侧平方至多为 $1+3(i-1)/m\le i(q+1)/m$，也足够。若 $q\le2$，则 $E(\tau)\le4/((q+3)(q+1))$。用 $i\ge(N-4)/2,\ m+1\ge N/2,\ R-j+1\le3$ 及[长度比证明](07-search-growth.md)式 (4)，(3) 只须 $A(N-4)13p^2/180\ge4$，两行都成立。

## 4　同下标损失与正向乘积

假定 $\tau=a_i c_j/(b_i b_j)\ge1$，故 $q\ge1$。以下
$$
 x=(X+1)/N,\qquad y=x+(\ell-\xi)D,\qquad
 \delta=(\ell-\xi)D/x .
$$

### 4.1　同下标损失

置
$$
 a(z)=\frac{2h(1-2h)}{(z+h)(1+z)},\qquad
 L(z)=a(z)(2-a(z)).
$$
本小节 $z$ 仅为长度坐标。则
$$
   1-\frac{a_i c_i}{b_i^2}\ge L(x),\qquad
   1-\frac{a_j c_j}{b_j^2}\ge L(x+\ell D+h).
$$
证明首式。若 $X<2$，左侧为 1。否则令 $V=U^s S^{q-1}$，$f(V,t)=V_{t+2}/(USV)_t$。由似然比序 $V\preceq USV$ 和二项式乘积比较，
$$
 \frac{a_i c_i}{b_i^2}\le\frac{f(V,X)}{f(V,X-2)}
                 \le\frac{V_{X+2}V_{X-2}}{V_X^2}
                 \le(1-a(x))^2 .
$$
末步对 $b=X-1,X$ 使用[增长率比较](07-search-growth.md)式 (7) 的同序列版本。具体地，$b(V_b/V_{b-1}-1)$ 非增且至少为 $s-1$，所以
$$
 \frac{V_{b+2}/V_{b+1}}{V_b/V_{b-1}}
 \le1-\frac{2(s-1)}{(b+2)(s-1+b)}\le1-a(x).
$$
次式同理并用 $(Y+1)/N\le x+\ell D+h$。因此
$$
 \frac{T}{b_i b_j}\le E(\tau)-\frac{\mathcal L}{\tau},\qquad
 \mathcal L=1-(1-L(x))(1-L(x+\ell D+h)).                             \tag{5}
$$

### 4.2　正向比值

沿用[前文](07-search-third.md)第 3 节的 $M_0=(1-2D)/(1-D)$、$u(z)=z/(1-h+z)$、$P(z)=u(z)^{p-1}/(1+\cdots+u(z)^{p-1})$ 和 $g=1-pP(y)$。该文式 (2) 略作改进，保留
$$
 \frac{Y(Y-1)}{(X+1)(X+2)}
 \le(1+\delta)\left(1+\frac{\delta x}{x+h}\right).
$$
因此在该文式 (2)、(3) 同时把 $R_0$ 换成
$$
 R_1=\frac{M_0}{1-u(x)^p}
       \max_{\sigma=1-h,1}\left(\frac{\sigma+1-2D}{\sigma+g}\right)^2
       \left(1-\frac{\delta h}{(1+\delta)(x+h)}\right).
$$
可取
$$
 \begin{aligned}
 \tau&\le T_*=\min\{R_1(1+\delta)^2,(1+4\delta)^2\},\\
 E(\tau)&\le C^2\delta^2,\qquad
 C^2=\min\left(16M_0,\frac{[R_1+(R_1-1)/\delta+1/(1+\delta)]_+^2}{R_1}\right).
 \end{aligned}                                                        \tag{6}
$$
第二个 $\tau$ 上界用 $\sqrt\tau\le1+\sqrt{E(\tau)}$。

若 $\delta\le1$，还可取
$$
 \begin{aligned}
 C^2&=M_0\left(2+\frac{2p(p-1)y}{1-h}
          \left(\frac2{2+(x-(p-1)h)_+}\right)^2 C_*\right)^2,\\
 C_*&=\max_{u_0=1/4,1/2,3/4,1}
        \frac{u_0}{1-h+u_0 g}
        \left(\frac{y}{1-h+y+(u_0-1/4-h)_+g}\right)^{p-2}.
 \end{aligned}                                                        \tag{7}
$$
说明这一改进。[配对证明](07-search-transport.md)第 4.2 节式 (11) 中，$q=1$ 时无取满概率项。否则置 $t_0=(q-1)/N$，取满概率的系数除以相应分子后至多为 $p t_0/(1-h+t_0g)$。在式 (9) 中，去掉一个有界部件后还有 $q-2$ 个，利用式 (8) 可将相邻系数比 $v(y)$ 的上界改为
$$
           \frac{y}{1-h+y+(t_0-h)g}.
$$
对这 $p-1$ 个相邻比的单步变化，用[相邻比引理](07-search-ulc.md)式 (5) 保留因子 $(1-u)^2$。被比较的下标至少为 $X-p+2$，增长率至多为 $1+2N/b$，其中 $b$ 是正下标。因此 $u\ge(x-(p-1)h)_+/(2+(x-(p-1)h)_+)$，低于支撑时右边也为零。把 $t_0$ 分为四个等长区间，第一因子取右端，第二因子取左端。在[长度比证明](07-search-growth.md)第 5.1 节 $C_1$ 的对数估计中使用这些改进，便得 (7)。

## 5　同时利用两种抵消

沿用[长度比证明](07-search-growth.md)式 (10) 的
$$
     H_*=\frac{N(m+1)}{(q+1)(q+2)}H(q,X) .
$$
由 (5)、(6)，要证 (3) 只须
$$
  A\alpha H_*+B\Theta\ \ge\
       C^2(\ell-\xi)^2/x^2-\mathcal L/(D^2 T_*).                     \tag{8}
$$

### 5.1　下估 $H_*$

置 $g_0=1-pP(x+(\ell-2)h)$，有
$$
 H_*\ge
 \frac{8\sqrt{(1+x-3h)^3(1-2h)g_0^3}(1+2x/(2+x))
               (1+x-3h)^{\ell-3}}
      {\prod_{a=0}^{\ell-1}(x+ah)}
             \prod_{a=0}^{\ell-1}\left(1+\frac{ah}{2+x}\right).
$$
同[配对证明](07-search-transport.md)式 (10)。写 $t_0=(q+2)/N\le1$，保留第 $a$ 步分子中的 $ah$，即其至少为 $1+x-3h+t_0g_0+ah$，这给出末个乘积。前三步及二项式因子按
$$
 \frac{(1+x-3h+t_0g_0)^3(1-2h+t_0)}{2t_0^2}
        \ge8\sqrt{(1+x-3h)^3(1-2h)g_0^3}
$$
比较即可。

### 5.2　相邻命中数的系数比

以下 $d\ge2$。本节的 $b_i$ 使用完整行。给定 $j'=j$ 或 $j+1$，置 $t=(i-j')/N,\ r_*=h/t$。希望得到 $L\ge0$ 使
$$
         \frac{b_i b_{j'-1}}{b_{i-1}b_{j'}}\le\frac{j'}{i}(1-tL).
                                                                         \tag{9}
$$
由正向超对数凹性至少可取 $L=0$。当 $j'=0$，左侧为零，以下的 $L$ 仍可用。

为估计两边的比值，取任意两首边 $e',f'$，对应于 $i,j'$。采用[长度比证明](07-search-growth.md)式 (6)、(7)，保留此前略去的二项式因子 $j'/i$。作如下取值，
$$
 \begin{aligned}
 Z_a&=x+ah,\quad a=1,\ldots,\ell,\\
 u_a&=\frac{(1-h)(\ell-r_*)-(2+r_*)Z_a}
           {(Z_a+(\ell-r_*)t)(1+Z_a)},\qquad
 v_*=\frac{\ell+r_*}{1-h}.
 \end{aligned}
$$
若各 $u_a>0$，则 (9) 右侧括号内可取
$$
          Q(t)=(1+t v_*)^2\prod_{a=1}^\ell(1-t u_a).
$$
事实上第 $a$ 个增长步对应的下标 $b=X+e'-e+a\le N Z_a$，两个长度之差至少为 $(\ell-r_*)Nt$，有界部件数之差至多为 $(2+r_*)Nt$。式 (7) 中的扣减量随长度差递增，故可代入长度差的下界。附加两个有界部件的因子仍以长度差上界 $(\ell+r_*)Nt$ 比较。以上估计与 $e',f'$ 无关，故可对所有首边相加。

令 $L_c,L_i$ 分别对应 $t=D,D-h$，取 (9) 的任意可用非负下界 $L$，置 $Q_i=1-(D-h)L_i>0$。由定义，
$$
 \alpha\ge1+jh L_c,\qquad
 \Theta\ge\frac{(1-\xi)^2}{Q_i}\left(L_i+\frac N{j+1}\right).
$$
因此除 (1) 及 $\alpha\ge1$ 外，(8) 的左侧还至少为
$$
 AH_*(1-h L_c)+\frac{B(1-\xi)^2 L_i}{Q_i}
          +2(1-\xi)\sqrt{\frac{AH_* L_c B}{Q_i}} .                   \tag{10}
$$
这里对含 $(j+1)/N$ 与其倒数的两项用算术几何平均。

## 6　有理区间证书

程序函数 **small_direct** 验证 (8)。分片如下。

* 当 $0<x\le1/4000$，按[前文](07-search-third.md)第 3.3 节的首段做法，单用 $AH_*$ 即可。
* 当 $x\ge4,\ d\ge2$，由 (1) 有 $\Theta\ge1$，单用 $B$ 足够。当 $x\ge4,\ d=1$，只用 (5) 中的首项损失 $L(x)$ 即可。确实 $T_*\le(1+(\ell-1)h)^2$，且
$$
 \frac{x^2}h L(x)
 \ge(2-2h)2(1-2h)\frac4{4+h}\frac45
 >16(\ell-1)^2 h(1+(\ell-1)h)^2 .
$$
* 在 $1/4000\le x\le4,\ 0\le D\le1/2$ 上用有理矩形。分别取 $d=1,\ldots,7$ 以及 $\xi$ 的三段 $[1/16,1/8], [1/40,1/16],[0,1/40]$。由 $h=\xi D\le\min(x,1/76)$ 缩短分片。只使用程序中列出的有理上、下界，平方根下界取到小数点后八位。

补充几个区间细节，方便复算。

1. (6) 先上估 $R_1$ 再分 $\delta$ 的端点，同[上一个证书](07-search-third.md)。$R_1$ 比 $R_0$ 多出的因子用 $\delta,h$ 的下界、$x$ 的上界。$\mathcal L/h$ 的下界先求 $L(x)/h,L(x+\ell D+h)/h$ 各自的下界 $g_1,g_2$，再取 $g_1+(1-h_{\max}g_1)_+g_2$。乘回 $h/D^2$ 时用 $\xi_{\min}/D_{\max}$，因此边界 $D=0$ 不会产生除零。凡 (5)、(6) 已给 $T\le0$ 时，无需余下比较，程序把相应比值按 100 计入最小值。
2. 对 (9) 先固定各 $u_a$ 的共同下界与 $v_*$ 的上界。$u_a$ 关于 $r_*$ 非增，直接求导即可。若这些下界不全为正，就取 $L=0$。否则按 $a=\ell,\ldots,1$ 展开
$$
 \frac{1-Q(t)}t=
  \sum_{a=1}^\ell u_a\prod_{b>a}(1-tu_b)
        -(2v_*+tv_*^2)\prod_{a=1}^\ell(1-tu_a).
$$
正项中用 $t$ 上端，负项的前因子用上端、乘积用下端。所得下界与 0 取大即为可用的 $L$。在 (10) 中以 $1-t_{\min}L_i$ 上估 $Q_i$。程序还单独保留 $\alpha\ge1,\ \Theta\ge(1-\xi)^2 L_i/Q_i$。
3. $d=1$ 的正向乘积只用 $AH_*$ 比较 (8)，完全不依赖 (9) 或 (10)。当 $d\ge2$ 使用 (10) 时，若 $1-h_{\max}L_c<0$，以 $H_*$ 的下界乘此因子仍给下界，因为真实的 $1-h L_c$ 非负。

在本目录运行以下命令，仅需 Python 标准库。

~~~sh
python -B -E -S -X utf8 two_search_inner.py
~~~

[记录](verification/two_search_inner.txt)按实际 $p$ 列出两个分支的分片数和最小比值的下界，单位为百万分之一。最后一行一次覆盖所有 $p\ge19$。
