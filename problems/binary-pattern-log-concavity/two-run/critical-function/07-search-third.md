# 保留二项式比后的第三个全轴成立起点

2026-12-21 · [记号与长度比](07-search-growth.md) · [部件配对](07-search-transport.md) · [程序](two_search_third.py) · [记录](verification/two_search_third.txt)

## 1　全轴结论

$$
 \boxed{\quad E(3,1)=[0,\infty),\qquad
      \Gamma_{3,1}(z)=D(3,z,1)=\frac23-\frac{4z}{27}.\quad}
$$
所有实际 $p\ge3,\ k\ge1$、四方向、全部正支撑有限串长均严格高于基准。与[第一个起点](07-search-transport.md)和[第二个起点](07-search-growth.md)相接，$P=1,2,3,\ K=1$ 均得到全轴结论。

下表对所有非负权重给出 $-G\le Az+B$。其中 $z_0$ 一列只用于与[低分数定理二](07-search-low.md)衔接。

| 实际 $p$ | 实际 $k$ | $A$ | $B$ | $z_0$ |
|---|---|---|---|---|
| 5 | 至少 75 | $9/100$ | 92 | 1630 |
| 6 | 至少 75 | $2/25$ | 160 | 2670 |
| 7 至 14 | 至少 75 | $3/50$ | 2500 | 31657 |
| 至少 15 | 至少 16 | $3/50$ | 2500 | 31657 |

其余实际参数由[低分数定理一](07-search-low.md)处理。权重至各行的 $z_0$，用定理二，最低模式参数分别取 5、6、7、7，最低得分取 1。更高权重用 $Az_0+B<4z_0/27-2/3$ 和 $A<4/27$。最后使用固定列极限逼近，即得结论。以下证明上表。

## 2　反向乘积

沿用[长度比证明](07-search-growth.md)第 2 节的全部记号，目标仍是其中的 (3)。这次对 $5\le p\le14$ 全部取 $\theta=\Theta$，对 $p\ge15$ 则取 $\theta=4$。由[两个支撑边缘](07-search-score.md)式 (7) 与 $64\le ANp^2$，只须考虑 $q,X\ge0$。

假设 $a_j c_i\ge b_i b_j$。仅本节重新定义
$$
     u=q',\quad v=q+1,\quad x=u/N,\quad y=v/N,\qquad
     0\le u-v=2d+e-f-1\le2d .
$$
置 $\tau=a_j c_i/(b_i b_j)$。由[配对证明](07-search-transport.md)第 3.2 节的自由因子比较，
$$
 \tau\le\frac{u(m+1)}{v m'}\left(1+\frac{u-v}{N}\right)^2 .
$$
确实比较右行对应的 $V=U^{s+1}S^q$ 与左行的 $U^s S^{q'-1}$，后者不晚于 $U^{u-v}V$。长度位置满足 $Y\ge X-2$，故最多只需要增加 $u-v$ 个自由因子。

若 $m'\ge m+1$，取 $r_*=\sqrt{u/v}$、$a=(u-v)/N$，则
$$
 \sqrt\tau-1/\sqrt\tau\le r_*-1/r_*+a(r_*+1/r_*)
 =\frac{(u-v)(1+x+y)}{\sqrt{uv}} .
$$
否则 $m'=m$ 只能发生于 $d=1,e=0,f=1$，此时 $u=v,\ \tau\le1+1/m$，而 $m\ge v$。所以总有
$$
 \frac{T}{b_i b_j}\le E(\tau)\le\frac{4d^2}{uv}(1+x+y)^2 .
$$
沿用[长度比证明](07-search-growth.md)式 (5) 的推导，改用 $R-j+1\le(u+3)/2$，只须
$$
 \frac{13Ap^2}{30(y+h)}
 \max\left(x,\frac{x(1-y-h)}{x+3h}\right)
       +\frac95 Bxy\ \ge\ 4(1+x+y)^2 .                             \tag{1}
$$
程序函数 **reverse** 在 $0<h\le h_0,\ h\le y\le x\le1$ 上检验，其中 $h_0$ 是表内 $N=k+1$ 下限的倒数。这里 $x/(x+3h)\ge1/4$。

## 3　正向乘积

当 $p\ge15$ 时，用[长度比证明](07-search-growth.md)第 5.3 节的全套估计，唯独把区间的右端 $1/32$ 换为 $1/16$。程序函数 **large** 检验该行常数。

以下 $5\le p\le14,\ a_i c_j\ge b_i b_j$。重新回到 $x=(X+1)/N$，记
$$
    \xi=1/d,\quad h=\xi D,\quad w=\ell d-1,\quad
    y=x+(\ell-\xi)D,\quad \delta=(\ell-\xi)D/x,
    \qquad L=s+q .
$$
按[长度比证明](07-search-growth.md)第 5 节，$T/(b_i b_j)\le E(\tau)$，$\tau=a_i c_j/(b_i b_j)$。这次保留两项改进。首先 $Y-2-X\le w$。其次在二项式比中用 $q'+1\ge q+2d$，
$$
 \frac{q(m'+1)}{m(q'+1)}
 \le\frac{q(q+i+d)}{(q+i)(q+2d)}
 =1-\frac{d(q+2i)}{(q+i)(q+2d)}
 \le\frac{1-2D}{1-D}=M_0 .
$$
最后一步由 $q+2i\le N,\ i\ge d$。故在[该文](07-search-growth.md)式 (9) 及 $C_1$ 的推导中，将平移 $\ell d$ 改为 $w$，所得上界还能乘 $M_0$，因为 $E(M_0 t)\le M_0 E(t)$ 当 $M_0t\ge1$。

### 3.1　小间距与一般间距

使用[长度比证明](07-search-growth.md)第 5.1 节的 $u(a),P(a)$。写
$$
 E(\tau)\le C^2\delta^2 .
$$
由上一段，可取 $C^2=16M_0$，在 $\delta\le1$ 还可取
$$
      C^2=M_0\left(2+2p(p-1)u(y)^{p-2}y/(1-h)\right)^2 .
$$
进一步使用[部件增长率](07-search-transport.md)式 (11)。令 $g=1-pP(y)>0,\ \sigma=s/N$，则
$$
 \begin{aligned}
 \tau
 &\le \frac{M_0}{1-u(x)^p}
    \frac{(L-1)L}{(s+1+gq')(s+2+gq')}
    \frac{Y(Y-1)}{(X+1)(X+2)}\\
 &\le R_0(1+\delta)^2,\qquad
 R_0=\frac{M_0}{1-u(x)^p}
   \max_{\sigma=1-h,1}
   \left(\frac{\sigma+1-2D}{\sigma+g}\right)^2 .
 \end{aligned}                                                       \tag{2}
$$
首式用 $Y-1\le Ny$。第二步用 $s+1+gq'\ge s+g(q+2d)$ 和 $(s+q)/(s+g(q+2d))$ 随 $q$ 非减，然后取 $q\le N-2d$。关于 $\sigma$ 的一次分式在端点取最大值。于是可再取
$$
 C^2=\frac{\big[R_0+(R_0-1)/\delta+1/(1+\delta)\big]_+^2}{R_0}.       \tag{3}
$$
这是把 $\sqrt{R_0}(1+\delta)$ 减去倒数后取非负部分，再除以 $\delta$ 并平方。固定 $\delta$ 时随 $R_0$ 非减。若 $R_0=0$，则没有正的超出量。

### 3.2　保留 $d$ 的影响

在[长度比证明](07-search-growth.md)式 (2) 中保留因子 $1+\xi$，并在第 4 节使用 $h/(D+h)=\xi/(1+\xi)$ 代替上界 $1/2$。写 $t=D+h,\ r_*=\xi/(1+\xi)$，
$$
 \begin{aligned}
 l&=\frac{(1-h)(\ell-r_*)-(2+r_*)x}{(x+\ell t)(1+x)},
 &v_*&=\frac{\ell+r_*}{1-h},\\
 \Theta&\ge\max\left(\frac95,\frac{4(1+\xi)}{1+2D+4h}\right),\\
 \Theta&\ge(1+\xi)\left(
      l\sum_{a=0}^{\ell-1}(1-lt)^a-(2v_*+tv_*^2)(1-lt)^\ell\right)
            &&(l>0).
 \end{aligned}
$$
后一式还保留了 $t/D=1+\xi$。这些比较中 $\Theta$ 一律对完整中行定义，故相同界可以给各个首边的乘积使用。

### 3.3　有理矩形

沿用[长度比证明](07-search-growth.md)式 (10) 的 $H_*$ 及其下界，比较
$$
                x^2(AH_*+B\Theta)\ \ge\ (\ell-\xi)^2 C^2 .
$$
首尾区间的做法同该文，取 $x_0=1/2000,\ x_1=\ell/3$。中段 $x_0\le x\le x_1$ 用程序函数 **direct** 二分 $x,D$。当 $p=5$，分别取 $d=1,\ldots,7$ 以及 $\xi\in[0,1/8]$。其余 $p$ 取 $\xi\in[0,1]$。每个矩形用 $h=\xi D\le\min(x,1/76)$ 收紧上界。式 (2) 中 $g$ 下估、$D$ 下估、$h$ 上估，$\sigma$ 在放宽区间的两端比较。式 (3) 中先取 $R_0$ 上界，再根据 $R_0-1$ 的符号选取 $\delta$ 的相应端点，末项取 $\delta$ 下界。$C^2$ 的上界为零时无需比较，程序将相应的比值按 100 计入最小值检验。

这就处理了正向乘积和全部剩余情形。

## 4　复核

在本目录运行以下命令，仅需 Python 标准库。

~~~sh
python -B -E -S -X utf8 two_search_third.py
~~~

[记录](verification/two_search_third.txt)给出各行的有理分片数及两个分支的最小裕量比下界，单位为百万分之一。最后一行覆盖所有实际 $p\ge15$。
