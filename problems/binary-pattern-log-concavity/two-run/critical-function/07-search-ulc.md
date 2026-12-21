# 固定串长和分数后，额外命中次数的有限阶超对数凹性

2026-12-21 · [四方向模型](03-window-full.md) · [按双格数展开](03-all-pair.md) · [整数核验](two_search_ulc.py) · [记录](verification/two_search_ulc.txt)

## 1　定理

在任一方向上固定实际 $p\ge1$、串长 $n$ 和分数 $k\ge1$。取
$$
 (\epsilon,\rho,d)=(1,1,0),(1,0,0),(0,0,0),(0,0,1)
$$
分别对应 I 至 IV，置 $r=k+\rho,\ s=k+d$。记
$$
 b_{n,k}(z)=\sum_{i\ge0} w_i z^i.
$$
$w_i$ 是末位为 1、总得分恰为 $k$、其中额外模式命中恰为 $i$ 次的二进制串数。

**定理。** 若这一行不恒为零，则 $w_i$ 的正支撑为整数区间，并且具有 $r$ 阶超对数凹性。也就是
$$
 \boxed{\qquad \left(\frac{w_i}{\binom ri}\right)_{0\le i\le r}
             \ \text{对数凹}.\qquad}                                  \tag{1}
$$
这里允许某些首尾项为零，实际 $i\le\lfloor r/2\rfloor$。等价的局部不等式为
$$
              i(r-i)w_i^2\ge(i+1)(r-i+1)w_{i-1}w_{i+1}.
$$
定理包含两个首边项相加后的完整计数。变量是额外命中次数 $i$。得分 $k$ 在本定理中固定。

取 $z>0$，令 $I$ 的分布为 $w_i z^i/b_{n,k}(z)$，记 $\mu=\mathbb E I$，$\mathcal D=z\,d/dz$。则
$$
 \mathcal D\log b_{n,k}=\mu,\qquad
 \mathcal D\mu=\operatorname{Var}(I)\le \mu(1-\mu/r),\qquad
 \frac{b_{n,k}(zx)}{b_{n,k}(z)}
    \le(1+(x-1)\mu/r)^r\quad (x\ge0).                               \tag{2}
$$
下面先证明控制长度平移的核不等式，第 5 节解释 (2) 如何用于权重穿越。

## 2　平滑后的长度平移

本节 $p\ge2,\ s\ge7$。令
$$
 U=(1-x)^{-1},\quad S_d=1+x+\cdots+x^{d-1},\quad S=S_p,\quad
 \ell=p-2,\quad M=x^{-\ell}S^2 .
$$
对任意非负、系数对数凹且正支撑为区间的非零 Laurent 多项式 $P_0$，取 $F=U^{s+1}P_0$。写 $F_t=[x^t]F$。

**核引理。** 对每个整数 $t$，
$$
 \boxed{\qquad (M^2 F)_t F_t\ \le\
                 \left(1+\frac5{3(s-2)}\right)(MF)_t^2.\qquad}          \tag{3}
$$
证明中还会得到 $MF\preceq xF$。这里 $A\preceq B$ 表示对所有 $i<j$ 有 $A_i B_j\ge A_j B_i$。与对数凹、区间支撑的非负序列卷积保序，由二阶子式展开即可。下文卷积的各序列都在下方有界。

### 2.1　一次分解

将 $S^2$ 的三角形系数围绕中点展开，有
$$
 M=p^2 x+T(1-x)^2,\qquad
 T=\sum_{d=1}^{p-1}(p-d)x^{1-d}S_d^2,\qquad
 T_a=\binom{p+1-|a|}{3}\quad (|a|\le\ell)
$$
且区间外 $T_a=0$。第一式中第 $d$ 个修正项为 $(p-d)x(x^{-d}-2+x^d)$。因 $T$ 关于 0 对称且在非负下标上非增，有 $T\preceq U^2$，也有 $T\preceq x U^2$。

令 $Y=(1-x)^2 F,\ H=(1-x)^2 Y$。二者都对数凹，支撑为区间。$TY\preceq xF$ 即给 $MF\preceq xF$。又 $TH\preceq U^2H$，结合 $T\preceq U^2$ 有
$$
                  (T^2H)_t F_t\le (TY)_t^2 .
$$
确实将两个卷积展开，对每对位移 $i<j$，差为 $(T_i[U^2]_j-T_j[U^2]_i)$ 乘 $( [U^2H]_{t-i}[TH]_{t-j}-[TH]_{t-i}[U^2H]_{t-j})$，均非负。这里 $[U^2]_i$ 表示该幂级数的第 $i$ 个系数。将 $M^2 F$ 展开，纯 $x$ 项再用 $F$ 的对数凹性，故只余交叉项
$$
 (M^2F)_t F_t-(MF)_t^2
 \le 2p^2\big((TY)_{t-1}F_t-(TY)_t F_{t-1}\big).                    \tag{4}
$$

### 2.2　相邻系数之比

记 $u_V(t)=V_{t-1}/V_t$，只在 $V_t>0$ 处使用。若 $V=U^h P_0,\ h\ge3$，令 $u=u_V(t)$，则
$$
 u_{(1-x)V}(t)\le \frac{(h-1)u}{h-2+u},\qquad
 u_V(t+1)-u_V(t)\le\frac{(1-u)^2}{h-1}.                             \tag{5}
$$
事实上按卷积项 $\binom{a+h-1}{h-1}[P_0]_{t-a}$ 的相对质量取随机非负整数 $a$，置 $X=a/(a+h-1)$。则
$$
 u=\mathbb EX,\qquad
 \frac{V_{t-2}}{V_t}=\mathbb E\frac{X(hX-1)}{h-2+X}
             \ge\frac{u(hu-1)}{h-2+u}.
$$
末步用右侧函数的凸性。代入 $(V_{t-1}-V_{t-2})/(V_t-V_{t-1})$ 即得第一式。在 $t+1$ 用同一估计，得 $u_V(t+1)\le(1+(h-2)u)/(h-u)$，推出第二式。去掉一个 $U$ 使比值不减，这也由 $V$ 对数凹直接得到。

以下取 $F_t>0$，写 $u=u_F(t),\ v=1-u$。在 $F$ 上两次用 (5)，并对 $Y$ 向前逐步用 (5)，得到
$$
 \frac{Y_t}{F_t}\ge\frac{s-1}{s}v^2,\qquad
 u_Y(t)\le\frac{su}{s-2+2u},\qquad
 u_Y(t+a)-u\le\frac{2uv+\max(a,0)v^2}{s-2}.                         \tag{6}
$$
负位移用 $u_Y$ 非减。若 $Y_{t+a}=0$ 则对应的 $Y_{t+a-1}$ 也为零，下式忽略该项。

### 2.3　交叉项的代价

令 $l=(TY)_t/(p^2 F_t)$，则 $(MF)_t=p^2 F_t(u+l)$。把 (6) 乘以 $T_aY_{t+a}$ 后求和。对 $0\le a\le\ell$，用 $Y_{t+a}\ge Y_t$ 保留一项扣减，
$$
 \sum_a T_a\max(a,0)Y_{t+a}
 \le\ell(TY)_t-Y_t\sum_{a=0}^\ell(\ell-a)T_a,\qquad
 \frac1{p^2}\sum_{a=0}^\ell(\ell-a)T_a
 =\frac4{p^2}\binom{p+2}5\ge\frac{28}{75}\ell^2 .
$$
最后一步在 $p=2$ 显然。$p\ge3$ 时清分母后只须 $(p-5)(5p^2-21p+2)\ge0$。因 $(s-1)/s\ge6/7$，乘上 (6) 中的系数后仍至少为 $5\ell^2/16$。由 (4) 得
$$
 (s-2)\left(\frac{(M^2F)_t F_t}{(MF)_t^2}-1\right)
 \le\frac{2((2uv+\ell v^2)l-5\ell^2 v^4/16)}{(u+l)^2}.
$$
置 $A=2uv,\ B=\ell v^2,\ b=A+B$。由 $u\ge A/2$ 和
$$
 \frac{10}{3}\left(\frac{A(A+B)}2+\frac5{16}B^2\right)-(A+B)^2
 =\frac{(4A-B)^2}{24}\ge0
$$
有 $ub+5B^2/16\ge3b^2/10$。故上式分子至多
$2b(u+l)-3b^2/5\le5(u+l)^2/3$，即得 (3)。

## 3　把两个首边项合在一起

先取 $p\ge2,\ s\ge7$，使用[双格展开](03-all-pair.md)。定义
$$
 D_q(t)=[x^t]U^{s+1}S^q,\quad
 X_i=n-2k-\rho-d-\epsilon-\ell i,\quad q_i=r-2i,\quad
 c_i=\frac{r-2i}{r-i}.
$$
对 $0\le i\le\lfloor r/2\rfloor$ 有
$$
 w_i=\binom{r-i}i
 \left(D_{q_i}(X_i)+\epsilon c_i D_{q_i-1}(X_i+1)\right).           \tag{7}
$$
$q_i=0$ 时略去第二项。因 $D_q(t)>0$ 恰当 $t\ge0$，各项支撑从 0 起均无空档。只须证明内点处的对数凹。记 $q=q_i,\ m=r-i=q+i$，因此
$$
 i\ge1,\qquad 2\le q\le s-1,\qquad m\ge q+1.
$$
先把二项因子除以 $\binom ri$，其在 $i-1,i+1$ 两处乘积与中间平方之比为
$$
                 A_i=\frac{q(q-1)}{(q+2)(q+1)}
                               \left(\frac{m+1}{m}\right)^2 .     \tag{8}
$$
无标记时，余下三项恰为 $M^2 F,MF,F$ 在 $t=X_{i+1}$ 的系数，取 $F=U^{s+1}S^{q-2}$。因此其比值由 (3) 控制。

### 3.1　带标记且 $q\ge3$

暂将三项的 $c$ 统一换成 $c_i$，此时同样可用 (3)，只须取
$$
             F=U^{s+1}S^{q-3}(S+c_i x^{-1}).
$$
因为 $0<c_i\le1$，括号的系数对数凹。恢复 $c_{i-1},c_{i+1}$，记
$$
 g_j=\frac{D_{q_j-1}(X_j+1)}{D_{q_j}(X_j)},\qquad
 P_j=\frac{c_i g_j}{1+c_i g_j},\qquad j=i-1,i+1.
$$
分母为零时取 $g_j=+\infty,\ P_j=1$，只需考虑相应 $w_j>0$。对三项乘积比，恢复的额外因子为
$$
 \left(1+\frac{r}{q(m+1)}P_{i-1}\right)
 \left(1-\frac{r}{q(m-1)}P_{i+1}\right)
 \le 1+\frac{r}{q(m+1)}(P_{i-1}-P_{i+1}).
$$

下面证 $P_{i-1}-P_{i+1}\le1/3$。若 $t=X_{i+1}=-1$ 则 $P_{i+1}=1$。其余情形只须证 $g_{i-1}\le4g_{i+1}$，因为 $4x/(1+4x)-x/(1+x)\le1/3$。

* 当 $0\le t\le s$，由[部件增长界](03-all-pair.md)式 (3)，有
$$
 g_{i-1}\le1+\frac{s+q+1}{t+2\ell+1},\qquad
 g_{i+1}\ge \frac{s+1}{t+1}.
$$
第一步在分母只保留一个 $S$ 的常数项。第二步用 $D_{q-2}(t)\le[U^{s+2}S^{q-3}]_t$，右侧即 $D_{q-3}$ 的前缀和。由增长率下界，与无额外有界部件的二项系数逐项比，前缀和至多为 $D_{q-3}(t+1)(t+1)/(s+1)$。故二者之比至多 3。
* 当 $t>s$，取 $V=U^{s+1}S^{q-3}$。由第 2.1 节及 $M$ 的对数凹性有 $M^2V\preceq x^2V$。于是
$$
 g_{i-1}=\frac{(M^2V)_{t+1}}{(SM^2V)_t}
 \le\frac{V_{t-1}}{(SV)_{t-2}},\qquad
 \frac{g_{i-1}}{g_{i+1}}\le
 \prod_{a=t-1,t}\frac{u_V(a+1)}{u_{SV}(a)} .
$$
因 $S\preceq U$，有 $u_{SV}(a)\ge u_{UV}(a)$。将 (5) 用于 $UV$ 和 $V$，得到
$$
 u_V(a+1)\le u_V(a)+1/s\le(1+1/s)u_{SV}(a)+1/s .
$$
又由部件增长界，$u_{SV}(a)\ge a/(a+s+q-2)\ge1/3$。所以乘积至多 $(1+4/s)^2<4$。

合并 (3)、(8) 及修正因子，归一化三项比至多
$$
 \begin{aligned}
 A_i\left(1+\frac{r}{3q(m+1)}\right)
        \left(1+\frac5{3(s-2)}\right)
 &\le\frac{(q+2)(3q+1)(3q+2)}{9(q+1)^3}<1 .
 \end{aligned}
$$
第一步只须把 $m$ 降至 $q+1$，把 $s$ 降至 $q+1$。这是因为 $r=2m-q$，含 $m$ 的两个因子之积为
$(1+1/m)(1+2/(3m)+2/(3q))$。无标记时去掉修正因子，同样成立，包括 $q=2$。

### 3.2　带标记且 $q=2$

此时 $q_{i+1}=0$，$t=X_{i+1}\ge0$。以无标记的 (3) 为基准，余下修正为 $(1+c_{i-1}g_{i-1})/(1+c_i g_i)^2$。令 $X=X_i=t+\ell$。若 $X=0$，则 $p=2$，直接读出 $g_{i-1}/g_i=(s+4)/(s+2)$。若 $X\ge1$，令 $V=U^{s+1}S$，由 $MV\preceq xV$ 及部件增长界，
$$
 \frac{g_{i-1}}{g_i}
 \le\frac{u_V(X+1)}{u_{SV}(X)}
 \le\frac{(X+1)(s+X+2)}{X(s+X+1)}\le3 .
$$
因 $c_{i-1}/c_i=2m/(m+1)\ge1$，修正至多 $3c_{i-1}/(2c_i)$，这里用到 $1+3x\le\frac32(1+x)^2$。由 (8) 得 $A_i c_{i-1}/c_i=(m+1)/(3m)\le4/9$。再乘 $3/2$ 和 (3) 的因子，三项比至多 $8/9$。这就完成第 3 节。

## 4　剩余参数

**$p=1$。** 仍按 (7)，但 $S=1,\ \ell=-1$。第一项的 $D_q(X_i)=\binom{X_i+s}{s}_+$。无标记时它随 $i$ 对数凹。带标记时括号在 $X_i\ge-1$ 上可写为
$$
 \binom{X_i+s+1}{s}\left(\frac{X_i+1}{X_i+s+1}+\frac{r-2i}{r-i}\right).
$$
前因子对数凹，括号为两个非负凹函数之和。更小的 $X_i$ 没有贡献。二项因子由 (8) 对数凹，因而得到 (1)。

**$p\ge2,\ s\le6$。** $r\le3$ 时最多有两项。其余只需 $3\le s\le6,\ 4\le r\le s+1$，两种 $\epsilon$ 和 $1\le i<\lfloor r/2\rfloor$。用[低分数三角差分](07-search-low.md)检验 (1) 的清分母形式。这里在 $p_0=2$ 起分片，写 $N=n-\epsilon=Mp+t$。$N<p$ 时无正次项。对 $1\le M<r$，分别用 $t=0,1$ 和 $p=2+v$，或 $t=2+u,\ p=3+u+v$。余下 $N\ge rp$ 取 $M=r,\ t=u,\ p=2+v$。自由变量都是非负整数。由容斥式，每片总次数至多 $2(r+s)-4i$。所有混合前向差分均非负，分别计 362 个分片和 26,858 个差分位置。

## 5　权重导数和穿越

对 $z>0$ 记 $p_i=w_i z^i/b_{n,k}(z)$。$\mu=0$ 时 (2) 显然成立，否则按以下两列质量归一化，
$$
               A_i=\frac{(i+1)p_{i+1}}\mu,\qquad
               B_i=\frac{(r-i)p_i}{r-\mu}.
$$
由 (1) 有 $A\preceq B$，包括首尾零项。因此两列均值有序，
$$
 \frac{\mathbb E[I(I-1)]}\mu
 \le\frac{r\mu-\mathbb E[I^2]}{r-\mu}.
$$
移项得到 (2) 的方差界。两个导数恒等式由直接求导得到。方差界说明 $b_{n,k}(z)^{1/r}$ 在 $z>0$ 上凹，在 $z$ 的切线代入 $zx$，再取 $r$ 次幂，即得 (2) 的末式。

对相同串长的三列均为正的情形，令 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$，下标 $-,0,+$ 表示三列。直接有
$$
 \mathcal D\log R=\mu_-+\mu_+-2\mu_0,\qquad
 -2\mu_0(1-\mu_0/r)\le\mathcal D^2\log R
 \le\sum_{\nu=-,+}\mu_\nu(1-\mu_\nu/(r+\nu)).
$$
末式要求三行的 $r+\nu>0$，分母为零的退化常数行贡献零。若 $X=1-D(P,z,K)/(k+1)$，在 $G=D$ 且基准可导的正权重，有
$$
 \mathcal D(G-D)=(k+1)R\left(\mathcal D\log X
                                  -\mu_--\mu_++2\mu_0\right).
$$
因而可以用命中数的均值作穿越判据，并用 (2) 控制离开该权重后的变化。方差上界本身尚未给出所有接触点的一阶导数方向。

## 6　复核

在本目录执行，只需 Python 标准库。

~~~sh
python -B -E -S -X utf8 two_search_ulc.py
~~~

[记录](verification/two_search_ulc.txt)中只有小 $s$ 的差分部分是证明所需。另作两种独立核验。第一种用卷积按 (3) 的原式检查 369,360 个样本。第二种用保留模式前缀的自动机逐位加入 0 或 1，在 $1\le p\le8,\ 1\le n\le32$ 的所有正拆分和四方向逐项比较 (7) 与实际计数，共 44,288 个正支撑行、29,974 个支撑内的相邻三项。
