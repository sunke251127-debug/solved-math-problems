# 高权重下只需线性多个分数与显式的参数矩形

2026-12-21 · [定义与旧归约](03-all-axis.md) · [超对数凹性](07-search-ulc.md) · [跨得分配对](07-search-transport.md) · [程序](two_search_score.py) · [记录](verification/two_search_score.txt)

## 1　有效截断

取任意正整数 $P,K$，$j=K+\mathbf1_{2\mid K}$，$\Lambda=z/P^2$。对四方向所有正支撑有限中心及基准 $D(P,z,K)$，结论如下。

**定理。** 当
$$
 \Lambda\ge
 \begin{cases}
  (10^5(j+2))^3 & P\le5,\\
  (10^5(j+2))^2 & P\ge6,
 \end{cases}
$$
求 $\Gamma_{P,K}(z)$ 及其全部有限最优位置时，除基准外只需保留
$$
           \boxed{\quad p-1<8P\sqrt{j+2},\qquad k+1<17(j+2).\quad}       \tag{1}
$$
矩形内仍要求实际 $p\ge P,\ k\ge K$，串长没有在此处截断。实际 $p\ge2$ 的矩形外位置均严格高于基准。若 $P=1$，实际 $p=1$ 只需保留至 $k=j$，此步沿用[三位模式的无穷带](03-all-axis.md)第 2 节，它允许用更好的有限位置排除较高分数。

这里单独处理无界权重段，与[旧截断](03-all-axis.md)相比提高了适用权重的门槛，但将其中的大常数从分数和模式长度的上限中移走了。较小权重上的[模式长度截断](07-search-transport.md)仍可直接使用。本页没有确定整个成立集合的分支数。

## 2　从最高命中次数向下的对数凹性

在实际 $p,k,n$ 下，记中列权重多项式为 $b(z)=\sum b_i z^i$。$r=k+\rho,\ s=k+d_0$，令 $R=\lfloor r/2\rfloor$。除[正向结论](07-search-ulc.md)外，还有
$$
          \boxed{\qquad ((R-i)!\,b_i)_{0\le i\le R}\quad
                 \text{对数凹}.\qquad}                                  \tag{2}
$$

**证明。** 沿用正向证明第 3 节的 $q=r-2i,\ m=q+i$，此处尚未拆开首边。只需检验 $i\ge1,\ q\ge2$ 的内点。先取 $s\ge7,\ p\ge2$。比较两邻项乘积与中间平方。式 (2) 的阶乘因子给
$(R-i+1)/(R-i)$。由[正向证明](07-search-ulc.md)式 (7)、(8) 还原未归一化二项式因子，再用其核引理和标记修正。当 $q\ge3$ 时，总比值至多
$$
 \frac{i}{i+1}\left(1+\frac5{3(s-2)}\right)
 \cdot\frac{R-i+1}{R-i}\frac{q(q-1)}{(q+2)(q+1)}
 \cdot\frac{m+1}{m}\left(1+\frac{r}{3q(m+1)}\right).
$$
第一部分不超过 1，因为 $i\le(s-1)/2$ 且 $s\ge7$。中间部分按奇、偶分别为 $q/(q+2)$ 或 $(q-1)/(q+1)$，至多 $q/(q+2)$。最后部分为 $1+2/(3m)+2/(3q)\le1+4/(3q)$。故 (2) 成立。$q=2$ 时由正向证明第 3.2 节，末括号改成 $3m/(m+1)$，中间部分为 $1/3$，也足够。无标记的版本不需要相应修正。

当 $p=1$，正向证明第 4 节已给出二项式以外的因子对数凹，保留上式阶乘和二项式因子即可。当 $p\ge2,\ s\le6$，有 $r\le7$。由正向定理即得 (2)，除 $r=6,7,\ i=2$ 外。这三组 $(r,s)=(6,5),(6,6),(7,6)$，各取两种标记，复用同一容斥分片，把待判号的式子换成 $b_2^2-2b_1 b_3$。全部 102 个分片、7,032 个差分位置非负。

## 3　跨得分的两个求和式

下文沿用[配对证明](07-search-transport.md)第 2 至 5 节的记号，唯独该文临时使用的 $K=k+1$ 在此写成 $N=k+1$。令 $a,b,c$ 为相邻三列。对 $i>j'$ 写 $d=i-j'$，越界系数为 0。由正向超对数凹性和 (2)，
$$
 \begin{aligned}
 \max\left\{\frac1i,\frac1{R-j'+1}\right\}d^2 b_{i-1}b_{j'}
    &\le d(b_{i-1}b_{j'}-b_i b_{j'-1}),\\
 \frac{d^2}{R-j'+1}b_i b_{j'}
    &\le d(b_i b_{j'}-b_{i+1} b_{j'-1}).
 \end{aligned}                                                         \tag{3}
$$
只须 $i\le R+1,\ j'\le R$。第一式分别用 $i b_i b_{j'-1}\le j' b_{i-1}b_{j'}$ 和 $(R-j'+1)b_i b_{j'-1}\le(R-i+1)b_{i-1}b_{j'}$。第二式在后一不等式中以 $i+1$ 替 $i$。对固定 $i+j'$ 将右端相邻项抵消，再乘 $z^{i+j'}$ 求和，两式的总上界分别是 $z b^2$ 和 $b^2$。另由正向方差界，
$$
             \sum_{i>j'} d^2 b_i b_{j'} z^{i+j'}\le N b^2/4 .           \tag{4}
$$

## 4　新的高分数界

令 $\lambda=z/p^2\ge1$。取 $5\le p\le14,\ k\ge75$，或 $p\ge15,\ k\ge16$。有
$$
 \boxed{\qquad
 -G\le 16384\lambda^\alpha+\frac{64\lambda}{N},\qquad
 \alpha=\begin{cases}2/3&p=5,\\1/2&p\ge6.\end{cases}\qquad}            \tag{5}
$$

对 $i>j'$，把两首边 $e,f$ 固定，临时将 $i$ 或 $i-1$ 下标的项取首边 $e$，$j'$ 下标取首边 $f$。需上估
$$
       T=a_i c_{j'}+a_{j'}c_i-2b_i b_{j'}.
$$
相同下标的部分已在[配对证明](07-search-transport.md)第 3 节排除。仍记
$$
 q=r-e-2i,\quad m=q+i,\quad X=n-2k-\rho-d_0-\epsilon+e-(p-2)i,
 \quad h=2d+e-f,\quad q'=q+h,\quad m'=q'+j',\quad Y=X+d(p-2)+f-e.
$$
当 $q,X\ge0$，$v=q+1,\ u=q'+1$，该文式 (5) 及第 3.2 节给出
$$
 \frac{i b_i}{b_{i-1}}=\frac{v(v+1)}{(m+1)H},\qquad H\ge13p^2/15 .  \tag{6}
$$
以下每个支出上界是先对固定首边比较 $NT$，再将同类上界放宽至全部首边，最后使用 (3)、(4)，除以 $b^2$。因此下述求和始终在完整计数上应用超对数凹性。

### 4.1　反向比

若 $a_{j'}c_i\ge b_i b_{j'}$，由[反向比](07-search-transport.md)及 $u\le N+1,\ N\ge17$，
$$
                        T\le90 d^2 b_i b_{j'}/(uv).
$$
又 $R-j'+1\le u$，因为 $q'\ge1$。当 $v>N/(4\sqrt\lambda)$，用 (3) 第二式，总贡献至多 $360\sqrt\lambda$。反之 $i\ge N/3$，由 (6) 和 $m+1\ge N/2$，
$$
 \frac{NT}{d^2 b_{i-1}b_{j'}/(R-j'+1)}
 \le\frac{90}{p^2}\frac Ni\frac{R-j'+1}u
           \frac{v+1}{m+1}\frac{15}{13}
 \le\frac{312}{p^2\sqrt\lambda}.
$$
用 (3) 第一式，总贡献至多 $312\sqrt\lambda$。

### 4.2　正向比

若 $a_i c_{j'}\ge b_i b_{j'}$，令 $x=(X+1)/((p-1)N)$。由[一般长度比](07-search-transport.md)式 (4)，
$$
                    T\le\frac{16 d^2 b_i b_{j'}}{N^2 x^2}.
$$
设 $p=5$ 时 $(a,L)=(3,28)$，$p\ge6$ 时 $(a,L)=(4,40)$。这里 $a$ 仅为展开阶数。取 $x_0=1/(L\lambda^{1/a})$。在 $x\ge x_0$ 用 (4)，总贡献至多 $4L^2\lambda^{2/a}$。

在 $x<x_0$，单用[展开式](07-search-transport.md) (7) 的第 $a$ 项。因 $X+1+j''\le (X+1)(1+j'')$，有
$$
 H\ge\binom p{a+2}\frac{(1-a/N)^a}{a!(p-1)^a x^a}.
$$
将 (6) 代入，用 $v(v+1)\le N(m+1)$，有
$$
 \frac{NT}{d^2 b_{i-1}b_{j'}/i}
 \le \frac{16}{x^2 H}
 \le \frac{C x^{a-2}}{p^2},\qquad
 C=\frac{16a!(p-1)^a p^2}{\binom p{a+2}(1-a/N)^a}.
$$
由 (3) 第一式，总贡献至多 $(C/L^{a-2})\lambda^{2/a}$。$a=4$ 时常数随 $p$ 递减，因为 $p/(p-2)$ 以及 $(p-1)/(p-b)$，$b=3,4,5$，都递减。代入各范围的最小 $p,N$，程序核对
$$
                    672+4L^2+C/L^{a-2}<16384 .
$$

### 4.3　支撑边缘

仅需 $q=-1$ 或 $X=-2,-1$。两类分别证明
$$
 NT\le\frac{64}{Np^2}d^2 b_{i-1}b_{j'}
        \begin{cases}
          1/(R-j'+1)&q=-1,\\
          1/i&X=-2,-1 .
        \end{cases}                                                  \tag{7}
$$
两类按共同的最大因子合并后，再对所有首边求和。由 (3) 第一式，合计至多 $64\lambda/N$。

**$q=-1$。** 此时 $i\ge k/2,\ R-j'+1\le d+1$。沿用[右邻边缘比较](07-search-transport.md)第 5 节，在代入最终常数前保留因子，有
$$
 \frac{N^2p^2(R-j'+1)T}{d^2 b_{i-1}b_{j'}}
 \le \frac{N^2}{m'i}\frac{q'(d+1)}{d^2}
        \left(1+\frac{q'-1}{s}\right)^2
        \left(1+\frac2p\right)\left(\frac{p}{p-1}\right)^2 .
$$
因 $m'\ge(k+q'-1)/2,\ q'\le2d,\ d\le(k+2)/2$，上界不超过
$$
 8(1+1/k)^2(2+5/k)(1+2/p)(p/(p-1))^2<64.
$$
中间用到 $(1+1/d)(1+(2d-1)/k)\le2+5/k$。左侧关于 $d$ 凸，只须查 1 和 $(k+2)/2$。

**$X=-2,-1$ 且 $p\ge6$。** 写 $\ell=p-2$。由[同一证明](07-search-transport.md)的左邻边缘比较，
$$
 \frac{N^2 p^2 iT}{d^2 b_{i-1}b_{j'}}
 \le\frac{Np^2\ell^2(\ell-1)}{\binom{N+\ell}{\ell-2}}<64 .
$$
右式对 $N,\ell$ 分别递减，逐个取相邻比即可。只须查 $(N,\ell)=(76,4),(17,13)$。

**$X=-2,-1$ 且 $p=5$。** 这里 $q\ge1,\ q'\ge q+1,\ Y\le3d\le3(N-q)/2$。令 $t=(q+2)/N\le1$，设 $h_0=1/76$，按[取满概率上界](07-search-transport.md)第 4.2 节定义
$$
 v(x)=\frac{x}{1-h_0+x},\quad P(x)=\frac{v(x)^4}{1+v(x)+\cdots+v(x)^4},\quad
 c=1-5P\big(3(1-t+2h_0)/2\big).
$$
在该文 (11) 中把 $s,q$ 换成 $s+1,q'+1$，并在 $Y-2$ 取值。若右邻有贡献则 $Y\ge2$，故
$$
 \frac{D_{s+1,q'+1}(Y-2)}{D_{s,q'}(Y)}
 \le\frac{Y(Y-1)}{(s+1+cq')(s+2+cq')}.
$$
在该文最后一个左邻边缘比较中保留此较强的因子。再用 $q(m'+1)\le(m+1)(q'+1)$ 和 $m(s+q+3)\ge(N+q-1)^2/2$，得到
$$
 \frac{N^2p^2 iT}{d^2 b_{i-1}b_{j'}}
 \le 900\left(\frac{t}{(1+t-3h_0)(1+c(t-h_0))}\right)^2 <64 .
$$
最后一步按分点 $0,1/2,7/10,4/5,9/10,1$ 核对。$c$ 随 $t$ 非减，在 $t\ge h_0$ 上每段以左端 $c_0$ 代替 $c$ 得到上界。置 $A=1-3h_0,\ B=1-c_0 h_0$，将括号内分式写成
$$
            \frac1{AB/t+B+A c_0+c_0t}.
$$
若 $c_0 t^2\le AB$ 在整段成立，则取右端即给上界。否则将 $AB/t+c_0t$ 下估为 $2\sqrt{ABc_0}$，平方根向下舍入至小数点后九位。$t<h_0$ 时直接用 $1+c(t-h_0)\ge1-h_0$，显然也成立。这样证明了 (7) 及 (5)。

## 5　无界权重段

回到最低截断 $K$。由[基准斜率估计](03-all-axis.md)第 2 节的展开，在第 1 节权重范围有
$$
             -D(P,z,K)/\Lambda\ge-O_j(P,z)/\Lambda>
                    \frac{3.99}{j+2}.
$$
事实上取 $\theta=(j+1)^2/(4\Lambda)$，展开中的正项和至多 $1/(1-\theta)$，而 $4(1-\theta)^2-(j+1)/\Lambda>3.99$。若 $p-1\ge8P\sqrt{j+2}$，则 $p\ge15$。由[全权重模式长度界](07-search-transport.md)，$-G/\Lambda\le200/(64(j+2))$，严格排除。

若 $k+1\ge17(j+2)$，先看实际 $p\ge2$。当 $\lambda<1$，由[首段定理](03-window-full.md)与[二次下界](03-shape.md)有 $G\ge D(p,z,k)\ge-4\lambda/(k+2)$。当 $2\le p\le4$ 且 $k\ge75$，由[低分数证明](07-search-low.md)第 5 节的同一锐斜率估计，将 77 换为 $j(k)+2$，得 $-G\le16\lambda/(k+1)$。若 $k<75,\ p\le14$，此时 $j=1$，由该文定理一直接处理。余下 $\lambda\ge1$ 时可用 (5)，因 $\lambda\le\Lambda$，
$$
                  -G/\Lambda\le
                  \frac{16384/10^5+64/17}{j+2}<\frac{3.99}{j+2}.
$$
实际 $p=1$ 只有 $P=1$ 时出现，由[旧轴上截断](03-all-axis.md)排除 $k>j$ 即可。这证明第 1 节。

## 6　复核

在本目录运行以下命令，仅需 Python 标准库。

~~~sh
python -B -E -S -X utf8 two_search_score.py
~~~

[记录](verification/two_search_score.txt)包含反向初始分片、三组常数、支撑边缘五个有理区间和最后的比较。正向超对数凹性使用[前文的全参数证明](07-search-ulc.md)。
