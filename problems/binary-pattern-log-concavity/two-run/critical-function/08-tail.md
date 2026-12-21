# 有限模式下，首个奇列的一阶条件与长串二阶余量

2026-12-21 · [四方向](03-window-full.md) · [离散长串](03-discrete-long.md) · [原斜线估计](03-window-tail.md) · [奇列一阶项](03-return-long.md) · [常数核验](mid_finite_tail.py) · [记录](verification/mid_finite_tail.txt)

记
$$
 p\ge P\ge10000,\quad k\ge K\ge124,\quad v=1/p,\quad
 u=(n-\epsilon)/p,\quad\lambda=z/p^2,\quad\Lambda=z/P^2 .
$$
令 $j=K+\mathbf1_{2\mid K}$ 为首个保留奇数，$m=j+1$。用[单截断参考值](03-single.md) $D_K(\Lambda)$，$d_j(P,\Lambda)$ 为[长串一阶项](03-return-long.md)第 1 节的量，以下会重写定义。

**定理。** 取四方向之一，$u\ge3r+4$。若 $d_j(P,\Lambda)\ge0$，并且下面三条中至少有一条成立，则 $G_{n,k}>D_K(\Lambda)$。
$$
 \boxed{\quad
 D_K(\Lambda)\le0.90
 \quad\text{或}\quad
 \log m\le P^2/1000
 \quad\text{或}\quad
 m\operatorname{arsinh}(1/(2\sqrt\Lambda))\le P^2/900 .
 \quad}                                                        \tag{1}
$$

* 当 $j\le P$ 时，全部权重都满足长串严格比较。
* 当 $j>P$ 时，按[全轴定理的记号](03-return.md)，$W=z_m(P)$ 是[一阶根](04-critical.md)，$d_j\ge0$ 等价于 $z\le W$。在 $z=W$ 处，**若 (1) 在 $\Lambda=W/P^2$ 成立**，方向 IV、$p=P,k=j$ 的二阶系数严格为正。超过该根时，该方向的充分长串严格低于 $D_K$。
* 实际参数 $p>P$、实际行 $r$ 偶数、$\lambda\le605$ 三者中只要有一条成立，结论无须 $d_j$ 或 (1) 的假设。这也包含 $z=0$。
* 在 $P\ge381289,\ \Lambda\ge200$ 上，若原安全集取等，已有[密度界](07-structure.md)给出 $D_K(\Lambda)<0.8914$。故即使 $m$ 任意大，判定这些点能否取等时，也可直接使用 (1) 的第一条。

证明分三步。先在每个单格上保留方差项，使可能损失缩小到 $s/u<21/p$。再把首个奇列的一阶符号传给仅存的实际列。最后以独立块插值控制相邻行的均值差，保留精确的一次项及严格的二次余量。

## 1　逐个单格的方差增益

记 $s,r,\epsilon$ 如[方向表](03-window-full.md)。用[离散长串](03-discrete-long.md)的记号，$H_i$ 是 $i$ 格的铺砖测度，单格耗时在 $v,2v,\ldots,1$ 均匀，双格耗时 1、质量 $\lambda$。$W_i=H_i+\epsilon vH_{i-1}$。令
$$
 f_l(a)=\prod_{\nu=0}^{l-1}(a-\nu v),\qquad
 C_i^l=H_i f_l,\quad B_i^l=W_i f_l ,
$$
其中乘法表示在 $u$ 处卷积。省略上标时取 $l=s$。记 $m_{i,l},\widetilde m_{i,l}$ 为用 $f_l(u-X)$ 对 $H_i,W_i$ 加权后的耗时均值。置 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$，$R_*=B_{r-1}B_{r+1}/B_r^2$。有
$$
 R=\frac s{s+1}R_*
      \frac{u-sv-\widetilde m_{r+1,s}}{u-(s-1)v-\widetilde m_{r-1,s-1}} .
                                                                    \tag{2}
$$
由[原斜线估计](03-window-tail.md)第 1、2 节，最后一个分式小于 $\exp(-0.268/u)$。当 $\lambda\le605$ 时由该页定理已有 $G>D_k(\lambda)\ge D_K(\Lambda)$。以下设 $\lambda>605$。偶行 $r$ 有 $R_*\le1$，同样得证。奇行由两步 Cassini 比较得
$$
                 R_*\le1+\frac{\lambda^r f_s(u-r/2)^2}{B_r^2}.
                                                                    \tag{3}
$$
这些预备界的第 1、2 节所用估计对任意权重成立，详见该页或[全权重应用](03-recovery-finite.md)第 1 节。

以下 $r$ 为奇数，$M=r+1\ge m$。记 $A_i(w)=\sum_g\binom{i-g}g w^g$，$E_r(w)=w^r/A_r(w)^2$。写
$$
 t=s/u<1/3,\quad
 \tau=\frac{s}{u-r(1+v)/2-sv},\qquad
 \Delta=v\tau-2\log(1+0.03t^2),\qquad
 \beta=\epsilon v C_{r-1}/C_r .
$$
则
$$
                  R_*\le1+\frac{E_r(\lambda\exp\Delta)}{(1+\beta)^2}.
                                                                    \tag{4}
$$

**证明。** 固定铺法及除一个单格以外的耗时。令该单格取均值时 $u$ 减全部耗时为 $a$，与均值之差为 $\zeta$。有 $|\zeta|\le1/2,\ \mathbb E\zeta=0,\ \mathbb E\zeta^2=(1-v^2)/12$。在该单格的整个变化区间，$|(\log f_s)'|\le s/(u-r-sv)<0.54$，$f_s''/f_s\ge s(s-1)/u^2$，后者从乘积中对两个不同因子微分得到。因此
$$
 \mathbb E f_s(a-\zeta)
 \ge f_s(a)\left(1+\frac{(1-v^2)\exp(-0.27)}{24}(1-1/s)t^2\right)
 > f_s(a)(1+0.03t^2).
$$
若有 $q=r-2g$ 个单格，逐一取均值，所得增益是 $(1+0.03t^2)^q$。所有单格都改成均值后，$f_s$ 的自变量为 $u-r/2-qv/2$。由对数导数上界 $\tau$ 得
$$
 C_r\ge f_s(u-r/2)
       \sum_g\binom{r-g}g \lambda^g\exp(-q\Delta/2)
     = f_s(u-r/2)\exp(-r\Delta/2)\,A_r(\lambda\exp\Delta).
$$
将 $B_r=(1+\beta)C_r$ 代入 (3) 即得 (4)。

$\tau=t/(1-At)$，其中 $A=r(1+v)/(2s)+v<0.505$。由 $\log(1+x)\ge x/(1+x)$ 得
$$
 \Delta\le1.21vt-0.059t^2.
$$
若 $\Delta>0$，则 $t<21v$，进而 $\tau\le t+0.51t^2$，故
$$
     \Delta\le vt-0.058t^2\le5v^2,\qquad
     \exp\Delta\le1+6v^2 .                                      \tag{5}
$$

## 2　只剩最短模式的少数奇列

设 $O_i(w)=\frac{i+1}{i+2}(1-(i+1)E_i(w))$ 为奇列参考。用 (2)、(4)，逐一代入 $(r,s)=(k+1,k),(k,k),(k,k+1)$ 得
$$
                  G>O_r(\lambda\exp\Delta).                     \tag{6}
$$
若 $\Delta\le0$ 则已完成，以下只看 (5)。当 $p>P$，$2\log(p/P)\ge 2/p>\Delta$，故 $\lambda\exp\Delta<\Lambda$，(6) 足够。这里只用到了奇列参考随权重递减、随奇数行号递增，这些性质也可由下式直接得到。

以下 $p=P$。置 $\sigma=\operatorname{arsinh}(1/(2\sqrt\Lambda)),\ x=\tanh\sigma$，则 $x\le\sigma<0.021$。有
$$
 E_j(\Lambda)=\frac{\cosh^2\sigma}{\sinh^2(m\sigma)} .
$$
若 $\sigma'$ 对应于 $\Lambda\exp\Delta$，则 $\sigma'\ge\exp(-\Delta/2)\sigma$。当 $M+1\ge(m+1)\exp\Delta$，有 $M\sigma'\ge m\sigma$，由 $\sinh y/y$ 递增，
$$
 \frac{M^2 E_r(\Lambda\exp\Delta)/(M+1)}
      {m^2 E_j(\Lambda)/(m+1)}
       \le \frac{m+1}{M+1}\exp\Delta\le1 .
$$
所以 (6) 仍给 $G>O_j(\Lambda)\ge D_K(\Lambda)$。因此余下的列都满足
$$
       M-m<6v^2(m+1),\qquad M\le1.000001m .                       \tag{7}
$$

## 3　把参考行的一阶条件传给实际行

令 $\mu_i$ 表示未按下降幂加权时 $H_i$ 的平均单格数。由[两根公式](03-return-long.md)第 1 节，在实际奇数 $r$ 上写
$$
 \begin{aligned}
 y&=M\sigma,\qquad \mu_r=Mx\coth y-x^2,\qquad
 J_r=\frac{\mu_{r+1}-\mu_{r-1}}2,\\
 \omega_r&=\frac{E_r}{1+E_r}=\frac1{1+(1-x^2)\sinh^2 y},\qquad
 T_r=\partial_{\log\Lambda}\log(1+E_r)=\mu_r\omega_r,\\
 d_{r,s}&=p+1-sT_r+J_r,\qquad d_r=d_{r,r+1}.
 \end{aligned}                                                     \tag{8}
$$
将 $(r,p)$ 换成 $(j,P)$ 得到 $d_j(P,\Lambda)$。由[原斜线估计](03-window-tail.md)式 (4)，$T_r\le1$。偶行均值为 $\mu_i=(i+1)x\tanh((i+1)\sigma)-x^2$，所以 $0<J_r\le2x<1$。这也说明 $j\le P$ 时 $d_j\ge0$。

**行号比较。** 若 $M=m$，则 $d_{r,s}\ge d_j\ge0$。若 $M>m$，由 (7) 及 $M-m\ge2$ 得 $m>p^2/4$。此时必须有 $m\sigma>3$。否则 $\mu_j\ge1$，$\omega_j\ge1/\cosh^2(3)>0.009$，将有 $mT_j>p+2$，与 $d_j\ge0$ 矛盾。

在 $M\sigma\ge3$ 区间将 $M$ 连续化，固定 $\sigma$，用撇号表示对 $M$ 的导数。$\mu_r\ge0.99Mx$ 且 $\mu_r'\le x$，后一式由 $y\coth y$ 的导数小于 1。又
$$
 \frac{\omega_r'}{\omega_r}
  =-\frac{2\sigma(1-x^2)\tanh y}{1-x^2\tanh^2 y}
  \le -1.95\sigma,\qquad
 (\log(MT_r))'\le 2.02/M-1.95\sigma<-1.2\sigma .
$$
令 $f(y)=y\tanh y$，则 $J_r=x(f(y+\sigma)-f(y-\sigma))/(2\sigma)$。由 $f''(y)=2(1-y\tanh y)/\cosh^2 y$，得
$$
 |J_r'|\le\frac{2x\sigma(1+y+\sigma)\exp(2\sigma)}{\cosh^2 y}
 \le3x\sigma(1+y)\omega_r<1.2\sigma M T_r .
$$
末步用 $y<0.021M$ 及 $M\ge126$。故 $d_r$ 严格递增。综上
$$
                  d_{r,s}\ge d_r\ge d_j\ge0 .                    \tag{9}
$$

**条件 (1) 的作用。** 首先，若 $D_K(\Lambda)\le0.90$，那么 $O_j(\Lambda)\le0.90$，$mE_j\ge0.092$。结合 $mT_j\le p+2$，有
$$
 \mu_j\le(1/0.092+1/m)(p+2),\qquad
 m\sigma\le(\mu_j+x^2)/0.999<11p\le p^2/900 .
$$
这里 $x\ge\sigma(1-\sigma^2/3)>0.999\sigma$。只要 $m\sigma\le p^2/900$，由 (7) 得
$$
                     \mu_r\le M\sigma+1\le p^2/800.               \tag{10}
$$

若 $m\sigma>p^2/900$ 且 $\log m\le p^2/1000$，则直接排除。事实上，对 $\Lambda$ 至 $\Lambda\exp\Delta$ 之间任一权重，对应的 $y_*=M\sigma_*$ 都至少为 $0.99m\sigma>0.0011p^2$。由 (8)，
$$
   T_r\le10(1+y_*)\exp(-2y_*)\le\exp(-y_*).
$$
只用 $y_*>10$，$\sigma_*\le0.021$ 和 $\mu_r\le1+y_*$。因 $s\le M\le2m$，有 $sT_r<1$。在对数权重上积分，$\log(1+E_r)$ 增量至多 $\Delta/s\le vt/s=v/u$。这比 (2) 损失的 $0.268/u$ 小，故 $R<s(1+E_r(\Lambda))/(s+1)$，$G>O_r(\Lambda)$。

## 4　斜线均值差的一阶精度

以下 $p=P,\ 0<t<21v\le0.0021$。本节证明
$$
 v+\widetilde m_{r+1,s}-\widetilde m_{r-1,s-1}
              \ \ge\ 1+v+vJ_r-8t-2\beta .                      \tag{11}
$$
较粗的正常数下界足以处理上一节末尾的情形。现在需要保留常数项中的 $vJ_r$，以便一阶根处也能消去线性误差。

### 独立块与单调加权

由[单格数分解](07-derivative.md)第 2 节，在任一偶行 $i$ 上，耗时减 $i/2$ 是独立块之和。块为
$$
 Y=\operatorname{Bernoulli}(p_{i,a})(U_1+U_2-1),\qquad
 p_{i,a}=(1+4\Lambda\cos^2(a\pi/(i+1)))^{-1},\quad
       1\le a\le i/2 ,
$$
其中 $U_1,U_2$ 分别在 $v,2v,\ldots,1$ 上均匀，彼此及与选择变量独立。由 $p_{r+1,a+1}\ge p_{r-1,a}$，补一个 0 参数后，可逐块升高参数从 $r-1$ 行达到 $r+1$ 行。升高量之和正好是 $J_r$。

以下允许任意中间参数，或去掉一个块。置 $S$ 为相应的和，$F(D)$ 为用 $f_l(D-S)$ 加权后的 $S$ 均值。取 $l=s,s-1$，$D$ 介于 $u-(r+1)/2-1$ 和 $u-(r+1)/2+2$ 之间，所有因子的自变量至少 $u-r-3-sv>0.99u$。加权后有
$$
       \operatorname{Var}S\le(r+1)/2,\qquad 0\le F'(D)\le t^2 .  \tag{12}
$$
确实对某块 $Y$，令 $A=S-Y$。条件在 $A$ 上，$Y$ 原分布乘 $f_l(D-A-Y)$。因 $f_l$ 对数凹，$A$ 增加时两次权重之比随 $Y$ 递减，所以条件均值也递减。故 $\operatorname{Cov}(Y,A)\le0$，求和得 $\operatorname{Var}S\le\sum\operatorname{Var}Y\le(r+1)/2$。均值的导数为 $S$ 与 $\sum_{\nu<l}(D-S-\nu v)^{-1}$ 的协方差，后者对 $S$ 的斜率介于 0 与 $s/(0.99u)^2$ 之间，得 (12)。

### 改变单个参数

先取 $l=s,\ D=u-(r+1)/2$。去掉待变的块，记剩余各块定义的均值为 $F$，质量为 $C(D)=\mathbb E f_s(D-S)$。新增固定值 $\zeta\in[-1,1]$ 时，加权均值变为 $\zeta+F(D-\zeta)$。由 (12)，它与 $F(D)+\zeta$ 的差至多 $t^2$。同时
$$
      \exp(-2t)\le C(D-\zeta)/C(D)\le\exp(2t)
$$
因为对数导数至多 $s/(0.99u)$。令选择变量固定在 0 或 1 时的两对质量及均值为 $(C_0,F_0),(C_1,F_1)$。由于 $\mathbb E(U_1+U_2-1)=v$，且对新增值重加权的归一化密度落在 $[\exp(-4t),\exp(4t)]$，有
$$
      |F_1-F_0-v|\le\exp(4t)-1+t^2\le5t .
$$
当块的选择参数为 $\pi_0$ 时，均值对 $\pi_0$ 的导数为
$$
      \frac{C_0C_1}{((1-\pi_0)C_0+\pi_0C_1)^2}(F_1-F_0).
$$
前因子落在 $[\exp(-2t),\exp(2t)]$ 内，故整个导数至少为 $v-6t$。累加全部块，再用 (12) 把 $r-1$ 行的 $D$ 增加 1，得到
$$
         m_{r+1,s}-m_{r-1,s}\ge1+(v-6t)J_r-t^2\ge1+vJ_r-7t .
$$
将 $r-1$ 行的下降幂改为 $s-1$，均值增量为加权方差除以 $u-(s-1)v-m_{r-1,s-1}$，由 (12) 至多为 $t$。

### 首边标记

由[离散长串](03-discrete-long.md)第 3 节的平移次序，$\widetilde m_{r-1,s-1}\le m_{r-1,s-1}$，$m_{r+1,s}-m_{r,s}\in[0,1]$。后一上界也可直接从单格及双格分支看出，移位后的原均值不增，而横向减一行也不增。令 $\alpha=(1+\sqrt{1+4\Lambda})/2$。由[原斜线估计](03-window-tail.md)第 1 节，奇行有
$$
        0.58\le C_r/C_{r-1}\le\alpha,\qquad
        C_{r+1}/C_r\ge0.58\alpha .
$$
从而 $0\le\beta\le2v$，在 $r+1$ 行中首边项的质量份额至多 $\epsilon v C_r/C_{r+1}\le2\beta$。这证明了 (11)。

## 5　合并斜线增量与二阶余量

现在由 (9)、(10) 及 (11) 完成证明。简写 $E=E_r(\Lambda),\ T=T_r(\Lambda)$。对 $\log\Lambda$ 求导，$\partial\log E=\mu_r$，$\partial\mu_r\le0$，后者来自单格数等于 $r$ 减两倍双格数，双格数均值的导数是其方差。故沿权重上升方向，
$$
       \partial\log T_r=\partial\log\mu_r+\mu_r/(1+E_r)
                 \le\mu_r(\Lambda)
$$
其中右端取上升前的值。利用 $\mu_r(\Lambda)\Delta\le5/800$ 及 (5) 得
$$
 \begin{aligned}
 \log\frac{1+E_r(\Lambda\exp\Delta)}{1+E}
 &\le T\Delta\exp(\mu_r\Delta)
 \le T(\Delta+2\mu_r\Delta^2)\\
 &\le T(vt-0.055t^2).
 \end{aligned}                                                     \tag{13}
$$
保留 (4) 的首边项。由 $1-(1+\beta)^{-2}\ge\beta$，$\log(1-x)\le-x$ 以及 $E_r$ 递增，有
$$
 \log R_*\le\log(1+E_r(\Lambda\exp\Delta))-\beta\omega_r .
$$
令 $R_0=s(1+E)/(s+1)$，将 (11) 代入 (2)，分式的分母至多为 $u$，合并得
$$
 \log(R/R_0)
 \le-\frac{t}{sp}d_{r,s}
     +\left(\frac8s-0.055T\right)t^2
     +\frac{\beta}s(2t-s\omega_r).                              \tag{14}
$$
若 $sT\le0.9p$，右端至多 $(t/s)(0.9-1+8t+4v)<-0.08t/s$。若 $sT>0.9p$，则 $s\omega_r=sT/\mu_r\ge720/p>2t$，且 $8/s<0.005T$，故
$$
           \log(R/R_0)\le-\frac{t}{sp}d_{r,s}-0.05T t^2<0.       \tag{15}
$$
两种情形均有 $G>O_r(\Lambda)\ge D_K(\Lambda)$，证毕。

**一阶根处。** 由[一阶根公式](04-critical.md)，$d_j$ 随权重严格递减，极限为 $P-j$。当 $j\le P$ 时，$\log(j+1)\le P^2/1000$，故主定理没有附加条件。当 $j>P$，取一阶取等点及 $p=P,\ k=j,\ (r,s,\epsilon)=(j,j+1,0)$。此时 $\Lambda>605$。事实上在 $\Lambda=605$，$\sigma>1/50$，$y=m\sigma>200$，由 $mT_j<50y\exp(-y)<1$ 可知 $d_j>0$。在取等点 $sT=p+1+J_r>p$，所以若 (1) 成立，在 $t=0$ 右邻域可使用 (15)。这里当 $t$ 充分小时 $\Delta>0$，(7) 自动成立，第 3 节末尾 $sT<1$ 的另一个分支与取等矛盾。

**以下二阶断言要求 $z=W$ 且 (1) 至少一条成立。** 固定权重使 $u=s/t$，长串各下降幂是关于 $u$ 的多项式，$R$ 在 0 处解析延拓。以上长串估计沿格点趋于 0 即足够。无首边标记时 $R(0)=R_0$，且由[精确一阶展开](03-return-long.md)第 1 节，
$$
       (\log R)'(0)=-d_{r,s}/(sp)=0,\qquad
       (\log R)''(0)\le-0.10T .
$$
该文的参数 $s/(u-r/2)$ 与这里的 $t$ 相差 $O(t^2)$，一次系数不变。因此
$$
               G''(0)\ge0.10(k+1)R_0T>0 .
$$
对 $d_j\le0$，无须 (1) 即有 $D_K=O_j$。事实上 $mT_j\ge P+1$，又 $T_j=\mu_j E_j/(1+E_j)\le jE_j$，所以 $mE_j\ge(P+1)/j$。即使 $K=j-1$，其参考差 $Q_j-Q_K=1/((j+1)(j+2))$ 也小于 $Q_jmE_j$。因而 $d_j<0$ 时，由同一精确一次项，方向 IV 上所有充分长的串都满足 $G<O_j(\Lambda)=D_K(\Lambda)$。

## 6　复算

~~~sh
python -B -E -S -X utf8 mid_finite_tail.py
~~~

[程序](mid_finite_tail.py)以整数和有理数检查上述端点常数。指数沿用[连续中段的有理包围](two_derivative_middle.py)。[记录](verification/mid_finite_tail.txt)不依赖实际 $j$ 的枚举。定理没有对 $j>P$、$\log(j+1)>P^2/1000$ 且另外两项也都不成立时的全部权重作出结论。 [一阶根处的二阶变号定理](08-tail-phase.md)给出不能直接取消 (1) 的例子和精确的变号位置估计。
