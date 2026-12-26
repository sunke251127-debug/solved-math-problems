# 单格数较少的中长串，下降幂核四次比较

2026-12-21 · [倾斜与另一半区间](09-long-roots.md) · [格点核](08-mid.md) · [长串](09-tail.md) · [有理核验](mid_finite_moment.py) · [记录](verification/mid_finite_moment.txt)

**定理。** 取四方向的 $p\ge P,\ p\ge25,\ k\ge K\ge34$，令 $u=(n-\epsilon)/p,\ \lambda=z/p^2,\ \Lambda=z/P^2$。设 $3r/4\le u\le3r+4$。按[两根页](09-long-roots.md)式 (1) 取 $t\in[.36,4.6]$。若 $re\le2.5$，且
$$
      F\ge1\qquad\text{或}\qquad p>P\qquad\text{或}\qquad
                        d_j(P,\Lambda)\ge0,
$$
则 $G_{n,k}>D_K(\Lambda)$。这里 $j$ 为首个不小于 $K$ 的奇数，$d_j$ 是[长串一阶条件](03-return-long.md)。$p\ge34$ 时 $F\ge1$，可直接取 $P=p,K=k$。本页无需预设 $\lambda$ 下界。

结合[两根页](09-long-roots.md)，实际参数 $p\ge25,\ k\ge K\ge34,\ \lambda\ge50$ 时，$3r/4\le u\le3r+4$ 的两段可以共用同一倾斜。只要 $F\ge1$、$p>P$ 或[远端条件](09-tail.md) (1) 任一成立，就有 $G>D_K(\Lambda)$。

## 1　同一个中心下的四个铺砖行

采用[两根页](09-long-roots.md)的 $a=t/2,\ H=t/p,\ g,\ G_0,\ \omega,\ \phi,\ F,\ b,\ c$。特别地，单格 $Y=t(U-1/2)$ 初始在 $U=1/p,\ldots,1$ 上均匀，乘 $\exp(-Y)$ 后质量为 $F=g\phi$，其均值与方差为 $-b,c$。记 $\sigma=\operatorname{arsinh}(F/(2\sqrt\lambda)),\ e=\tanh\sigma$。有
$$
 \begin{gathered}
 .18\le a\le2.3,\qquad H\le.184,\qquad 0<e\le2.5/r,\qquad r\sigma\le2.51,\\
 2a(u-r/2)+b\mu_r=sG_0,\qquad \mu_i=\partial_{\log F}\log C_i ,
 \end{gathered}
$$
其中 $C_i$ 是单格质量 $F$、双格质量 $\lambda$ 的铺砖质量，$\mu_i$ 是单格数均值。这里 $r\sigma$ 的界用 $\operatorname{artanh}(e)/e\le1+e^2/(3(1-e^2))$。由 $F>.997$ 及 $e\le2.5/34$ 还自动有 $\lambda>45$。

对 $d=-1,0,1$ 取[下降幂核](08-mid.md)式 (6)
$$
 K_d(v)=\exp(v)\prod_{l=0}^{s+d-1}(1-v/D_l)_+,\qquad D_l=sG_0-Hl .
$$
设铺砖行 $i$ 的倾斜单格数为 $Q_i$。在该行上，核变量恰为
$$
        v_i=(i-r)a+b\mu_r+\sum_{l=1}^{Q_i}Y_l ,
$$
其中各 $Y_l$ 相互独立且独立于 $Q_i$。写
$$
 A=\epsilon\exp(a)/p,\quad W_i=C_i+A C_{i-1},\qquad \xi_i=A C_{i-1}/W_i .
$$
令 $J_d$ 为 $K_d$ 在 $v_{r+d},v_{r+d-1}$ 上期望按 $1-\xi_{r+d},\xi_{r+d}$ 的加权平均。按核公式
$$
 R=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}
  =\frac s{s+1}\frac{sg}{sg+H}
   \frac{W_{r-1}W_{r+1}}{W_r^2}\frac{J_{-1}J_1}{J_0^2}.           \tag{1}
$$
以下直接证明
$$
   \frac{s(2J_0-J_{-1}-J_1)}{2a}>
       \begin{cases}.65,&a<.25,\\ .07,&.25\le a\le2.3.\end{cases}      \tag{2}
$$

## 2　全实轴上的四次包围

固定 $d$，记
$$
 \begin{gathered}
 q=1/s,\qquad
 U=s\left(1-\sum_lD_l^{-1}\right),\quad C=s\sum_lD_l^{-2},
 \qquad D=s^2\sum_lD_l^{-3},\\
 A_0=(q U^2-C)/2,\quad
 B_0=(q U^3-3UC-2D)/6,\qquad
 P(v)=1+\frac{Uv+A_0v^2}{s}+\frac{B_0v^3+f v^4}{s^2}.
 \end{gathered}
$$
取 $d=\pm1$ 时 $f=.17$，取 $d=0$ 时 $f=-.01$。则对所有实数 $v$ 都有
$$
               K_{\pm1}(v)\le P_{\pm1}(v),\qquad K_0(v)\ge P_0(v).
                                                                    \tag{3}
$$
前三次项由核在零点处的 Taylor 展开得到。为控制四次项，在 $v<\min_l D_l$，将 $P'-(\log K_d)'P$ 的前三个系数消去，再把余下的多项式按每个 $D_l$ 拆开。记 $\beta=U/s,\ C'=C/s,\ A'=A_0/s,\ B'=B_0/s^2,\ f'=f/s^2$，则
$$
 \frac{P'-(\log K_d)'P}{v^3}
  =\sum_l\frac{D_l^{-2}}{1-v/D_l}
  \left(\frac{4f'-\beta B'-\beta f'v}{C'}(1-v/D_l)
                  +A'+\frac{\beta}{D_l}+\frac1{D_l^2}+B'v+f'v^2\right).
$$
取 $\tau=s/D_l\in[.91,1.10]$，$w=v/\sqrt{s}$。括号乘 $s C$ 后等于
$$
 \begin{aligned}
    P_0^*+\sqrt q\,P_1^*w+P_2^*w^2,\qquad
    P_0^*&=4f-qUB_0+C(A_0+q(U\tau+\tau^2)),\\
    P_1^*&=-(4f-qUB_0)\tau-Uf+CB_0,\qquad
    P_2^*=(C+qU\tau)f .
 \end{aligned}
$$
以下区间配合 $q\in[0,1/34]$ 给 $4P_0^*P_2^*-q(P_1^*)^2>.006$，且 $P_2^*$ 与 $f$ 同号，见[有理记录](verification/mid_finite_moment.txt)。

| $d$ | $U$ | $C$ | $D$ |
|---|---|---|---|
| $-1$ | $[.999,1.195]$ | $[.958,1.003]$ | $[.95,1.01]$ |
| $0$ | $[0,.093]$ | $[.994,1.003]$ | $[.991,1.01]$ |
| $1$ | $[-1.01,-1]$ | $[.994,1.04]$ | $[.99,1.052]$ |

**端点来源。** 令 $h_i(x)=(G_0-Hx)^{-i}$。对 $d=0$ 取 $s$ 等分左矩形和。$h_i$ 递增凸，故矩形和在积分减去 $(h_i(1)-h_i(0))/(2s)$ 与积分之间。$i=1,2,3$ 的积分依次为 $1,1/\omega,(G_0+g)/(2\omega^2)$。对 $i=1$ 再用梯形误差 $\|h_1''\|_\infty/(12s^2)$，得
$$
      H/(2\omega)-H^2/(6sg^3)\le U\le H/(2\omega).
$$
取 $d=-1,1$ 分别去掉 $l=s-1$ 或增加 $l=s$，故 $U$ 分别加 $1/(g+H/s)$ 或减 $1/g$。利用 $1\le(G_0+g)/2\le1+H^2/12$ 及 $H\le.184$ 即得表中界。又 $|v|\le4$ 时 $(\log K_0)''\le-(33/34)/(s(G_0+4/34)^2)$，配合 $U\le.093$ 以及对数凹性，得到 $\|K_0\|_\infty<1.001$。

于是 $(P/K_d)'$ 在正支撑上与 $f v^3$ 同号，零点处 $P/K_d=1$。离开支撑时 $x=v/s\ge.91$，两个邻行的 $P/(s x^2)$ 至少为
$-.52-.936x+.17\cdot34x^2-1.01/(34x)>0$，中心行的该量至多为 $1/(34x^2)+.093/(34x)-.496<0$，完成 (3)。

## 3　前四阶矩

固定 $i=r-2,\ldots,r+1$。令 $z_0=e^2,\ y_i=(i+1)\sigma$，若 $i$ 奇令 $h=\coth$，若 $i$ 偶令 $h=\tanh$。$Q_i$ 的前四个累积量为
$$
 \begin{aligned}
 \mu&=(i+1)e\,h(y_i)-z_0,\\
 \nu&=(1-z_0)(\mu-z_0)+(i+1)^2 e^2 h'(y_i),\\
 k_3&=(3-2\mu-5z_0)\nu+2(1-z_0)\mu(\mu-1),\\
 k_4&=(3-2\mu-5z_0)k_3-2\nu^2+(1-z_0)(4\mu-2-10z_0)\nu
                 -4z_0(1-z_0)\mu(\mu-1).
 \end{aligned}                                                     \tag{4}
$$
这是把两根式对 $\log F$ 依次求导。第二式还等于 $(i+1)^2z_0+\mu-\mu^2-z_0(1+3\mu)$，且 $\partial_{\log F}z_0=2z_0(1-z_0)$，故后两次微分无须处理双曲函数的高阶导数。由[独立 Bernoulli 分解](07-derivative.md)，$Q_i$ 为常数加若干独立 Bernoulli 之和的两倍，逐项取累积量即得
$$
                 0\le\nu\le2\mu,\qquad |k_3|\le2\nu,\qquad
                 -2\nu\le k_4\le4\nu .
$$
因 $Y$ 为倾斜等比格，它的第三、四个累积量 $c_3,c_4$ 由有限等比和的对数微分给出，
$$
 \begin{aligned}
 c_3&=\omega(G_0+g)-2a\coth(a)/\phi^2,\\
 c_4&=\omega(G_0^2+4\omega+g^2)-(4a^2+6/\phi^2)/\phi^2 .
 \end{aligned}
$$
对随机和 $v_i$，将 $Y$ 的累积量生成函数代入 $Q_i$ 的累积量生成函数，再加确定平移。依次得到均值 $m$、方差 $V$、第三和第四中心矩 $V_3,V_4$，
$$
 \begin{aligned}
 m&=(i-r)a+b(\mu_r-\mu),\qquad V=c\mu+b^2\nu,\\
 V_3&=c_3\mu-3bc\nu-b^3 k_3,\\
 V_4&=3V^2+c_4\mu+(3c^2-4bc_3)\nu+6b^2c k_3+b^4 k_4 .
 \end{aligned}
$$
故
$$
 \begin{aligned}
 s(\mathbb E P_d(v_i)-1)={}&U m+A_0(m^2+V)\\
  &+q\left(B_0(m^3+3mV+V_3)+f(m^4+6m^2V+4mV_3+V_4)\right).
 \end{aligned}                                                     \tag{5}
$$
对于 $J_d$，分别取 $i=r+d,r+d-1$ 代入 (5)。对两邻取上界，中心取下界。前缀权数用
$$
     0\le\xi_i\le\frac{2(\exp H-1)(e+1/r)}{.99(1-\exp(-2a))}
        \qquad(i=r-1,r,r+1).
$$
确实，$C_{i-1}/C_i\le\coth((i+1)\sigma)/\sqrt\lambda$，再用 $\coth v\le1+1/v$、$\sqrt{1-e^2}>.99$ 以及 $\exp(a)/(pF)=(\exp H-1)/(1-\exp(-2a))$ 即可。混合期望关于 $\xi_i$ 线性，两端取不利值。

## 4　区间核验

[程序](mid_finite_moment.py)按 $r$ 的奇偶分别核验。用 $x=r\sigma,\ h=1/r,\ v=1/p$，在
$$
       (a,x,h,v)\in[.18,2.3]\times[0,2.51]\times[0,1/34]\times[0,.04]
$$
上按以下规则取有理数外包。

1. 初始网格 $a$ 步长 $.04$，$x$ 步长 $.05$，最后一格截短，$h,v$ 先取全区间。每盒在 (5) 用 $q\in[0,\min(1/34,h_+/(1-h_+))]$，系数 $A_0,B_0$ 仍用第 2 节的通用区间。单格量用 $H=2av$ 的端点夹住 $g,G_0,\omega$，用 $a$ 两端夹住 $\phi,a\coth a$。这里 $+$ 下标表示上端点。
2. 写 $i=r+l$，用 $y_i=x(1+(l+1)h)$，$\sigma=xh$，$\tanh\sigma/\sigma\in[1-\sigma_+^2/3,1]$。在 (4) 计算 $\mu$ 时，直接夹住递增的 $y_i\tanh y_i$ 或 $y_i\coth y_i$，再乘 $\tanh\sigma/\sigma$。计算 $\nu$ 时分别用 $y_i/\cosh y_i$ 或递减的 $y_i/\sinh y_i$，前者对分子分母分别取界。零点取连续值。$i=r$ 时 $m=0$ 精确代入。
3. 若 (2) 的区间下界已通过则停止分割。$a$ 的左端点小于 $.25$ 时全盒均要求较强的 $.65$。否则依 $h,v,x,a,h,v$ 的顺序逐次二分，至多实际使用五次。

[记录](verification/mid_finite_moment.txt)共 5532 个叶盒，普通部分和加强部分在 (2) 左侧的下界分别超过 $.07038,.80876$。所有核验只用标准库有理数及[原有初等函数包围](two_derivative_middle.py)。

## 5　恢复原始三行比

由 (1)、(2) 及 $\|K_0\|_\infty<1.001$，有
$$
         J_{-1}J_1/J_0^2<1,\qquad
         \log(J_{-1}J_1/J_0^2)<-.23/s\quad(a<.25).
$$
若邻行有零则结论直接成立，否则第二式由算术几何平均及 $.65\cdot.36/1.001>.23$ 得到。按[原格点证明第 4 节](08-long.md)，
$$
 W_{r-1}W_{r+1}-W_r^2=(-1)^{r+1}\lambda^{r-1}(\lambda-AF-A^2).
$$
括号为正，因 $\lambda>45,\ AF+A^2<2$。偶行直接得 $G>Q_k$。奇行置 $w=\lambda/F^2$，$E_r(w)=w^r/C_r(1,w)^2$，其中 $C_r(1,w)$ 的单格质量为 1。标记质量的相邻比至多为 $1+E_r(w)$。由[三方向行号比较](08-tail.md)式 (6)，
$$
        G>O_r(w),\qquad O_r(w)=\frac{r+1}{r+2}(1-(r+1)E_r(w)).
$$
当 $F\ge1$ 或 $p>P$ 时 $pF\ge P$，故 $w\le\Lambda$，此即所需。

余下 $p=P,\ F<1,\ d_j(P,\Lambda)\ge0$。由[两根页第 1 节](09-long-roots.md)，$a<.25$，$\Delta=\log(w/\Lambda)\le3.04/p^2$。记 $N=r+1,\ m=j+1$。若 $N+1\ge(m+1)\exp\Delta$，由[奇列比较](08-tail.md)第 2 节得 $O_r(w)\ge O_j(\Lambda)$。否则 $N<1.009m$，因 $\exp\Delta\le1+5/p^2$、$m\ge36$。取 $\sigma_*=\operatorname{arsinh}(1/(2\sqrt\Lambda)),\ x_*=\tanh\sigma_*$，用[该页式 (8)](08-tail.md)的 $\mu_i^*,T_i$（星号表示单格质量 1）。由 $\sigma\ge F\sigma_*$ 有 $N\sigma_*<2.60$，于是
$$
 \begin{aligned}
 \mu_r^*&\le1+N\sigma_*<3.60,\\
 \mu_r^*&\le(N/m)(\mu_j^*+x_*^2)-x_*^2\le1.010\,\mu_j^*,\\
 sT_r(\Lambda)&\le1.009\cdot1.010\, mT_j(\Lambda)
                         \le1.009\cdot1.010(p+2).
 \end{aligned}
$$
中间一步用 $\mu_j^*\ge1,\ x_*^2<1/180$。末步用 $T_i=\mu_i^* E_i/(1+E_i)$，$E_i$ 对奇行号递减，一阶条件给 $mT_j\le p+2$。在 $\Lambda$ 至 $w$ 上 $\mu_r^*$ 不增，$\partial_{\log w}\log T_r\le\mu_r^*(\Lambda)$，所以
$$
 s\log\frac{1+E_r(w)}{1+E_r(\Lambda)}
   \le sT_r(\Lambda)\Delta\exp(3.60\Delta)<.14 .
$$
这小于上面的 $.23$，故 $R<s(1+E_r(\Lambda))/(s+1)$，完成严格比较。

~~~sh
python -B -E -S -X utf8 mid_finite_moment.py
~~~
