# 有限格距下对全部高列的统一证明

2026-12-20 · [任意截断的明确起点](03-effective.md) · [前 270 列](03-effective-local.md) · [连续鞍点](03-frontier-saddle.md) · [有理边界核验](effective_bounds.py)

取 $v=1/p$，$0\le v\le v_*=1/381288$，$\lambda=z/p^2\in[70.125,73]$。$N=n-\epsilon$，$u=N/p$。本页在中心区域以 $(N+1)/p$ 为长度坐标。以 $j=-1,0,1$ 指三行。$k$ 始终是正整数。

## 1　外围

$u\ge5r/2+4$ 或 $n/k\le p/96$ 见[长串](03-discrete-long.md)、[短串](03-discrete-short.md)。其余情形且 $k\ge240$ 用[有限格距高列证明](03-discrete-high.md)选 $t'$ 满足
$$
 t'(u+v)=r M(t',\lambda,v)+m-7/4,\qquad
 m=s+1-r,\quad 2/5\le t'\le200.
$$
该文的 $M,V$ 保持不变。$t'\notin(11.5,12.5)$ 时有 $G>Q_k$。[程序](effective_far.cpp)对 $\lambda\in[70.125,73]$ 使用相同的积分下和。[常数证书](effective_tails.py)中 $t'\ge10$ 时将 $4\lambda\eta/g_0^2$ 的上界换成 1.33，$e$ 的下界为 0.654，指数衰减中的 0.297 换成 0.294，仍有 $V>1.65$，小弧 $P>0.76$。四项损失以 $10^{-6}$ 为单位的预算仍为 $(1,15,15,3)$，低半段的预算也不变。[50 组、3220 个终端盒](verification/check_effective_far.txt)覆盖所有指定的 $t'$ 以及公共的 $[48,200]$。

当 $t'\in[11.5,12.5]$，写 $\rho=\mathbf1_{m=0}$，则
$$
 \frac{u+v}k=\frac{M(t')}{t'}+\frac{\rho M(t')+m-7/4}{k t'} .
$$
$M/t$ 对 $t$ 的导数是 $-V/t^2$，且在 $11.45\le t\le12.55$ 有 $V>1$。由下节的显式式子，它对 $\lambda,v$ 都递增。$2<M(t')<3$，第二项绝对值至多 $5/(4kt')$。据此
$$
 u\in I_k=[3k/16,31k/128],\qquad
 (u+v)/k=M(t)/t\quad(k\ge384)
$$
后式的解唯一且在 $[11.45,12.55]$，因为 $5/(4\cdot384\cdot11.5)<0.05/12.55^2$。上述端点用[有理数计算](verification/effective_bounds.txt)。因此第 240 至 383 列可用[局部估计](03-effective-local.md)，第 384 列起只需处理 $11.45\le t\le12.55$。

## 2　积分与变量

写
$$
 F(x)=\frac{e^x-1}x,\ F(0)=1,\quad
 B(t)=\frac1{t F(tv)},\quad U(t)=B(t)(1-e^{-t}),\quad
 \xi_\pm(t)=\frac{U(t)\pm\sqrt{U(t)^2+4\lambda e^{-t}}}{2},\quad R=B\xi_+ .
$$
$M=-t(\log R)',\ V=t^2(\log R)'',\ H=M^2/V$。写
$$
 \begin{gathered}
 x=tv,\ g_0=1/F(x),\quad G_0=x+g_0,\quad
 \alpha=t/(e^t-1),\quad \eta=\alpha(t+\alpha),\quad e=(1+4\lambda\eta/g_0^2)^{-1/2},\\
 a=G_0-\alpha,\quad b_0=t/2-a,\qquad
 M=G_0+e a+(1-e)t/2,\quad
 V=g_0G_0+e(g_0G_0-\eta)+b_0^2e(1-e^2).
 \end{gathered}
$$
这里 $b_0>0$，$e$ 随 $\lambda,v$ 下降，$G_0$ 随 $v$ 上升。坐标取实值时以
$$
 (N+1)/p=k M/t                                                     \tag{1}
$$
定义实长度。原整数长度的值由此限制到格点，不能对 $k$ 或 $N$ 随意作解析延拓后再把它们当整数使用。

令 $s=\mathrm i y,\ b=1+s,\ i=k+\rho+j$。写 $W_{-1}=0,W_0=1,W_{i+1}=U(tb)W_i+\lambda e^{-tb}W_{i-1}$。归一化振幅 $a_*(t)=(\xi_+(t)+\epsilon v)/(\xi_+(t)-\xi_-(t))$。由[格点系数反演](03-discrete-high.md)，去掉关于 $j$ 成等比的正因子后，
$$
 \begin{aligned}
 I_j &=\sqrt{k/\pi}\int_{-Y}^Y f_j(y)\,dy,\qquad Y=\pi/(tv),\\
 f_j(y)&=\exp(kMs)\left(\frac{B(tb)}{B(t)}\right)^{m+i}
       \frac{W_i+\epsilon v W_{i-1}}{\xi_+(t)^i a_*(t)} .
 \end{aligned}                                                    \tag{2}
$$
$v=0$ 时积分上下限取无穷。即使不是格点，仍以 (2) 作实长度、实格距插值，在格点给出原始 $G=(k+1)(1-I_-I_+/I_0^2)$。为避免 $v$ 与积分变量混淆，以下用 $w=\sqrt k\,y$。

## 3　有参数导数的 22 项展开

小弧上取
$$
 \mathcal R=R(tb)/R(t),\quad
 A_j=(B(tb)/B(t))^m\mathcal R^{\rho+j}a_*(tb)/a_*(t),\quad
 L(s)=(\log\mathcal R+Ms)/s^2,\quad L(0)=V/2.
$$
置 $\omega=\xi_-(tb)/\xi_+(tb),\ D_b=1+4\lambda e^{-tb}/U(tb)^2,\ \delta_b=v/\xi_+(tb)$。则
$$
 f_j=e^{-w^2L(s)}A_j(s)\left(1-\omega^i\frac{\omega+\epsilon\delta_b}{1+\epsilon\delta_b}\right).
$$
沿用[连续 22 项公式 (2)](03-frontier-saddle.md)，$q=1/k$，
$$
 I_j=\sum_{\ell=0}^{21}q^\ell(-1)^\ell(1/2)_\ell
       [s^{2\ell}]A_j(s)L(s)^{-\ell-1/2}+E_j .
$$
本页还需要 $v$ 导数。完整误差是
$$
 \max\left(|E_j|,\frac{|E_{j,t}|}{2048},\frac{|E_{j,tt}|}{2\cdot2048^2},
      \frac{|E_{j,\lambda}|}{128},\frac{|E_{j,v}|}{524288}\right)
 \le3\cdot10^{-14}(384/k)^{22}.                                    \tag{3}
$$

### 小弧和中弧

$t,\lambda,v$ 的复扰动半径依次为 $2^{-11},2^{-7},2^{-19}$。在 $|s|=17/64$ 上仍有
$$
 \Re D_b>0.1,\quad \Re\mathcal R>0.1,\quad
 |\omega|<1/2,\quad |\delta_b|<0.004,\quad |A_j|<16,\quad \Re L>1.6 .
$$
在 $s=\mathrm i y,\ 1/4\le|y|\le1/2$ 上前五界也成立，另有 $|\mathcal R|<0.893,\ |\Im M|<0.003$。由 $|tvb|<10^{-4}$，$F(tvb)$ 用 $1+tvb/2+(tvb)^2/6$ 和 $10^{-12}$ 绝对余量，且不为零。$|\delta_b|,|\delta_1|<0.004$ 使振幅的附加比值小于 1.01。这里 $\delta_1$ 表示 $b=1$ 处。其余解析性、圆周传至内部的论证和高斯尾估计同[连续第 2 节](03-frontier-saddle.md)。[区间程序](effective_circle.cpp)检查 [39685 个圆周块及 173 个中弧块](verification/effective_analytic.txt)。中弧用 $16\sqrt k(0.895)^k$，次根项用 $16\sqrt k\,2^{-k}$，因为 $i\ge k-1$ 且分式的模小于 0.51。

### 大弧估计和移动端点

以下先固定实 $1/2\le |y|\le Y$，上述三种参数半径均乘 $w_0=1/(1+|y|)$。也容许 $y$ 复扰动 $2^{-16}$。以撇号表示扰动后取值。由 $F(x)=\int_0^1\exp(ax)\,da$，
$$
 |\Delta(tv b)|<26\cdot10^{-6},\qquad
 |F'(x)|<0.501\quad (|\Re x|\le10^{-4}).
$$
这里 $F'$ 指函数导数。扰动前由 $|e^{tv b}-1|^2\ge(tv)^2+4\sin^2(tvy/2)$ 得 $|F(tv b)|\ge2/\pi$。所以 $F(tv b)$ 相对扰动小于 $3\cdot10^{-5}$。实轴基点 $F(tv)$ 的相对变化更小于 $3\cdot10^{-5} w_0$。

用[连续大弧的同一乘积估计](03-frontier-saddle.md)并对 $\beta=4\lambda\eta F(tv)^2<0.42$ 加上这两个基点因子，得 $\beta$ 的相对扰动小于 $10^{-3}w_0$，$|\Delta e|<0.00021w_0,\ |\Delta M|<0.003w_0$，$|\xi_+'(t')|\ge0.99\xi_+(t),\ |a_*'(t')|>1/2$。此处撇号表示复扰动。令
$$
 c=\begin{cases}0.99998,&1/2\le |y|\le10,\\ 0.4,&10\le |y|\le Y.\end{cases}
$$
[格点尾界](03-discrete-high.md)中 $|B(tb)/B(t)|\le(1+c y^2)^{-1/2}$。结合 $F$ 的比和 $|b/b'|$，扰动后右边至多多乘 $1.001$。同样 $|U'(t'b')|\le0.896 U(t)$，$|\lambda'e^{-t'b'}|\le1.001\lambda e^{-t}$。由于 $U(t)/\xi_+(t)>0.9$，递推给出 $|W_i'|\le(0.94\xi_+(t))^i$。再用 $|v'|/\xi_+(t)<10^{-4}$ 和 $|\Re(M's')|<0.003+4\cdot2^{-16}$，有
$$
 |f_j'|\le 3(0.96)^{k-1}(1+c y^2)^{-(k-1)/2}.                    \tag{4}
$$
这一步始终用完整递推，外弧上不分根。

参数偏导经 Cauchy 和 (3) 的因子缩放后至多额外乘 $(1+|y|)^2\le5(1+c y^2)$。按 $|y|\ge1/2$ 积分，大弧内部总误差上界为
$$
 160\sqrt k (0.96)^{k-1}
 \frac{(1+0.99998/4)^{-(k-5)/2}+41^{-(k-5)/2}}{k-5}.
$$
关于 $t$ 求二次导数，单侧移动边界增加的项绝对值至多为
$$
 2|Y_t f_{j,t}|+Y_t^2 |f_{j,y}|+|Y_{tt}f_j| .
$$
前两阶 $t$ 导数的 $Y$ 因子均不超过 $Y$，$|Y_v|\le5Y^2$。对 $f_{j,y}$ 用半径 $2^{-16}$。以 (3) 的因子缩放并计及两侧后，端点总误差不超过
$$
 200\sqrt k (0.96)^{k-1}\,41^{-(k-3)/2}.
$$
这里 $Y>10$，$Y^2\le(1+0.4Y^2)/0.4$。因此 $v\downarrow0$ 时移动边界项也趋于零，积分及相应偏导有连续极限。

[有理计算](effective_analytic.py)逐一复核以上常数，$k=384$ 处六个误差依次小于 $(18250,445,102,1,1,1)\cdot10^{-18}$。乘 $k^{22}$ 后各项自 384 起不增，证明 (3)。

## 4　内带极小点和相邻列差

沿用[连续鞍点第 3、4 节](03-frontier-saddle.md)消去两阶抵消，再把 $h=384/k$ 的帽量多项式与 (3) 的误差一起代入，得到
$$
 G-Q_k=H-1+qC .
$$
[有限格距程序](effective_saddle.cpp)有三处改动。

1. 区间系数增加 $v$ 导数。形式变量 $w$ 令 $s=w/8$，$F(tv b)=\sum_{i=0}^{10}(tv b)^i/(i+1)!$ 加余项。在 $|w|\le1$ 和上述参数复圆盘上，$|tv b|<10^{-4}$，余项小于 $2\cdot10^{-44}$。用 $w$ 和参数的 Cauchy 估计，每个保留系数连同所有指定导数均可加 $10^{-34}$ 绝对余量。
2. 写 $X=bF(tv b),\ E=\exp(-tb),\ \phi=(1-E)^2+4\lambda t^2X^2 E,\ J=1-E+\sqrt\phi$。以 $[f]=f(s)/f(0)$ 表示归一化。则
$$
 \mathcal R=[J][X]^{-2},\qquad
 A_-=[\phi]^{-1/2}[X]^{2-m}\mathcal R^{\rho}
       [1+2\epsilon vtX/J].
$$
这由 $B(tb)=1/(tX)$、$\xi_+(tb)=J/(2tX)$ 直接得到。分别验证两种 $m=1$ 的方向。
3. 参数盒包含整个 $v$ 区间。内带上收窄系数值的中心估计加入 $v$ 偏移乘偏导项。$h$ 导数仍只对有理主部求。

[2284 个终端盒](verification/check_effective_saddle.txt)给出和[连续版第 4 节](03-frontier-saddle.md)表格完全相同的开区间，另有 $|G_v|<1000$ 于 $11.9\le t\le12.1$。导数在本节都固定 $t$ 坐标或其余独立参数。特别地，四方向均有
$$
 0.051<G_{tt}<0.49,\quad G_t(11.9)<-10^{-4},\quad
 G_t(12.1)>10^{-4}.
$$
内带上 $-0.00399<G_\lambda<-0.00071$，$C_{\rm I}<-0.25$，另三方向 $C>0.02$。所有极小点都在内带，距内带两端各超过 $0.0002$。相同 $t$ 处另三方向均至少高出 $0.27/k$。

参考导数与 $Q_k-D_k$ 的上界只需要 $\theta<0.89$，在 $\lambda\le73$ 时仍成立。因此若
$$
 d_k(\lambda,v)=\min_t (G_{\rm I}-D_k),
$$
[主部相邻差论证](03-frontier-saddle.md)原样给出
$$
 -0.004<\partial_\lambda d_k<-0.0005,\qquad
 0.19<k(k+1)(d_{k+1}-d_k)<1.02 .                                \tag{5}
$$
$k\ge384$ 时参考恰为偶数 $Q_k$、奇数 $O_k$。

**第 384 列的衔接。** 将 $[0,v_*]$ 等分为 128 片。在 $t=11.98875$ 逐片验证
$$
 \begin{array}{c|l}
 \lambda&\text{第 384 列}\\\hline
 71.992+5500v &G-Q_{384}>2\cdot10^{-6},\quad |G_t|<0.0002\\
 71.994+5700v &G-Q_{384}<-3\cdot10^{-7}
 \end{array}
$$
前者扣去 $0.0002^2/0.1$ 后仍严格为正。另在 $t=12.011,\lambda=72.95$ 用 $h=0$ 验证 $H-1<-10^{-5}$。此处 $h=0$ 的误差外扩是多余的，但包含真值。

**密度端点。** 对整数 $p$，记 $\lambda_*(v)=Z_p/p^2$。由[密度定理](03-density.md)和上段探针，$72.86<\lambda_*(v)<72.95$。在 $\lambda=\lambda_*$ 的内带存在 $H=1$。证明如下。令 $\lambda\downarrow\lambda_*$ 从上方趋近。由[密度判别](03-onset.md)，每个这样的权重有 $H<1$ 的内点，故可取趋于无穷的 $k$ 以及相应整数串长使 $G$ 的极限小于 1。外围估计与 $D_k\to1$ 强制这些长度最终落入第 1 节的鞍点区间。用一致展开取子列得到区间内 $H<1$。各个 $\lambda$ 的区间极小点都在 $[11.9,12.1]$，因为取 $h=0$ 仍有端点导数符号与严格凸性。最后再让 $\lambda$ 降到端点，利用定义 $H\ge1$ 得等号。$v=0$ 用[连续密度接触](03-density.md)。于是
$$
 d_k(\lambda_*,v)<-0.25/k+10^{-4}/k^2 .
$$
若只为比较实格距插值的根，则对整个 $[0,v_*]$ 用 $\lambda=72.95$ 的负探针即可，不必为非整数模式赋予计数含义。

综上，$d_k$ 的根 $\alpha_k(v)$ 唯一，严格低于整数 $p$ 的密度端点。由 (5)
$$
 \frac{47}{k(k+1)}<\alpha_{k+1}(v)-\alpha_k(v)<\frac{2040}{k(k+1)}.
                                                                    \tag{6}
$$
$|\partial_v\alpha_k|\le 2\cdot10^6$，直接比较 $\lambda,v$ 两个方向的变化也可得到这一 Lipschitz 界。

## 5　取整及整数根

固定 $v,\lambda$。由 $V>1$，在实极小点两边取整时，每个相邻点的 $t$ 偏移至多 $160v/k$，因为 (1) 对 $t$ 的导数绝对值至少是 $k/12.55^2$。两侧都有合法长度，事实上在整个区间有 $1/10<M/t<1/3$，由 $p\ge381288$ 可知远离最短支持。四个方向的取整损失各不超过
$$
 0.49(160v/k)^2/2<10000v^2/k^2 .                               \tag{7}
$$
方向 I 的损失远小于其他方向的间隔 $0.27/k$，也小于密度端点的负余量。第 384 列右探针仍在真实整数根的右侧。

还须说明取整后不会反复穿越基准。内带内方向 I 的整数最小值是实极小点两侧的格点值之较小者。固定 $n$ 沿 (1) 求导，
$$
 \left|\frac{dt}{d\lambda}\right|=\frac{t|M_\lambda|}{V}
 \le \frac{t^2}{4\lambda}<1 ,
$$
因为 $M_\lambda=b_0 e(1-e^2)/(2\lambda)$。每个正在取最小的格点有 $|G_t|<0.49\cdot160v/k<10^{-5}$。故其随权重的间隙导数小于 $-0.0005$。局部只有有限个格点参与，且均距内带边界有正距离。连续的最小值因此严格下降，可在每个参数点取邻域，只保留该点的取小项并使用其导数界，再由紧性分段。故整数根 $\widehat\alpha_k$ 唯一且其右侧至 73 有严格违例。结合 (7) 与 (5)，
$$
 0\le\widehat\alpha_k-\alpha_k\le 2\cdot10^7 v^2/k^2 .
$$
所以 (6) 对整数根仍成立于将 47、2040 分别放宽到 46、2041 之后。所有格距及取整常数见[有理核验](effective_bounds.py)。对固定 $p$，$\widehat\alpha_k\uparrow\lambda_*(v)$，否则取极小点子列，在极限较小权重得到 $H=1$，与密度定义矛盾。
