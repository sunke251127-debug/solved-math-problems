# 长串在较小模式上的统一比较

2026-12-21 · [前一版长串界](08-tail.md) · [原斜线估计](03-window-tail.md) · [有理常数](mid_finite_tail_low.py) · [记录](verification/mid_finite_tail_low.txt)

设 $p\ge P,\ k\ge K\ge34$，四方向任意。记 $u=(n-\epsilon)/p,\ \Lambda=z/P^2,\ \lambda=z/p^2,\ v=1/p$。沿用[前一版](08-tail.md)的 $r,s,j,m=j+1,\ M=r+1$ 及 $E_i,T_i,d_i$，特别地 $j$ 为首个不小于 $K$ 的奇数。

**定理。** 若 $p\ge25,\ u\ge3r+4$，以下任一条件都给出 $G_{n,k}>D_K(\Lambda)$。

* $p>P$，或实际 $r$ 为偶数，或 $\lambda\le50$。
* $p=P$，且
  $$
  d_j(P,\Lambda)\ge0,\qquad
   \big(\Lambda\le10^{26}\ \text{或}\ D_K(\Lambda)\le0.2\big).       \tag{1}
  $$

若 $P\ge25$，在每个全局安全点，(1) 自动满足。若 $j>P$，在该列自身的一阶根 $W$ 处满足 (1)，则方向 IV、$p=P,k=j$ 的二阶修正严格为正。超过 $W$ 时已知必有失效。若 $j\le P$ 则没有这一上端限制。

## 1　安全点与对称单格

$d_j<0$ 时[一阶展开](03-return-long.md)给充分长串低于参照。对于 $\Lambda\ge10^{26}$ 取允许模式 $p'=\lceil P\sqrt{\Lambda/10^{16}}\rceil\ge2500000$，则
$0.999999\cdot10^{16}<z/(p')^2\le10^{16}$。在[密度公式](03-density.md)中取指数倾斜 $t=48$，即实半径 $\exp(-48/p')$。使用[中段式 (2)](08-mid.md)在 $p',z/(p')^2$ 上的 $M,V$（仅此处 $M$ 表示对数导数），$H=48/p'$。有
$$
 1\le G_0<1.00001,\quad .99999<g\le1,\quad .999999<\omega\le1 .
$$
代入得 $\Gamma_{P,K}\le M^2/V<.192$，见[有理复核](mid_finite_tail_low.py)。故在 (1) 不成立时必有失效。

**权重变化。** 由[原斜线估计](03-window-tail.md)第 1、2 节，偶行的结论已对 $p\ge8$、全部权重成立。余下 $r$ 奇，$M\ge m\ge36$。置 $t=s/u\le1/3$，$R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$。用[前页式 (2) 至 (4)](08-tail.md)并加强单格均值估计，得到
$$
 \begin{aligned}
 R&=\frac s{s+1}R_*
   \frac{u-sv-\widetilde m_{r+1,s}}{u-(s-1)v-\widetilde m_{r-1,s-1}},
 &R_*&\le1+\frac{E_r(\lambda\exp\Delta)}{(1+\beta)^2},\\
 \beta&=\epsilon v C_{r-1}/C_r,&
 \Delta&=\frac{vt}{1-At}-2\log(1+.0403t^2),\qquad
 A=\frac{r(1+v)}{2s}+v .
 \end{aligned}                                                       \tag{2}
$$
这里 $C_i$ 为无首边标记的行，$R_*$ 为均用 $f_s$ 加权时的三行比，波浪号为含首边标记的加权均值。末分式小于 $\exp(-.268/u)$。加强处如下。设某一单格的耗时减其均值为 $\zeta$，其余耗时固定，把此格取均值后的下降幂参数记为 $a$。将 $f_s(a-\zeta)$ 展开，奇次矩为零，所有偶次贡献非负。因 $a\le u$，得
$$
 \mathbb E f_s(a-\zeta)\ge f_s(a)
 \left(1+\frac{(1-v^2)(1-1/s)}{24}t^2\right)
 \ge f_s(a)(1+.0403t^2).
$$
逐一使用后同前页推出 (2)。$A<.576$ 给
$$
 \Delta\le vt-.0515t^2\le4.86v^2,\qquad
 \exp\Delta\le1+5v^2 .                                             \tag{3}
$$
这里用 $\log(1+x)\ge x/(1+x)$，第二式用 $v\le1/25$。由 (2) 得 $G>O_r(\lambda\exp\Delta)$。若 $p>P$，则 $2\log(p/P)\ge2v>\Delta$，立即得证。$\Delta\le0$ 或 $z=0$ 也直接得证。

对于 $0<\lambda\le50$，对 $w\in[\lambda,\lambda\exp\Delta]$ 有 $\sigma=\operatorname{arsinh}(1/(2\sqrt w))>.07$。由[原斜线估计式 (4)](03-window-tail.md)
$$
 sT_r\le M^2\frac{\sinh(2\sigma)}{\sinh(2M\sigma)}
 \le36^2\frac{\sinh(.14)}{\sinh(.14\cdot36)}<4 .
$$
第二步先用双曲函数比对 $\sigma$ 递减，再用右侧对 $M\ge36$ 递减。故 $\log(1+E_r)$ 增量至多 $4\Delta/s\le4v/u<.268/u$，由 (2) 得证。下文取 $p=P,\ \lambda=\Lambda>50,\ \Delta>0$。

## 2　奇行号与单格均值

按[前页第 2 节](08-tail.md)，$M+1\ge(m+1)\exp\Delta$ 时已有 $G>O_j(\Lambda)$。余下
$$
 M-m<5v^2(m+1),\qquad M<1.009m .
$$
记 $\sigma=\operatorname{arsinh}(1/(2\sqrt\Lambda))<.071$，$x=\tanh\sigma>.998\sigma$，$y=M\sigma$。用前页式 (8) 的 $\mu_r,J_r,\omega_r$，有 $0<J_r\le1.21x<.086$。事实上令 $f(y)=y\tanh y$，有
$J_r=x(f(y+\sigma)-f(y-\sigma))/(2\sigma)$，而 $f'$ 在 $y\tanh y=1$ 处取最大值，等于该处的 $y<1.21$。

若 $M>m$，则 $m>2p^2/5-1\ge9.95p$。必有 $m\sigma>1.75$，否则 $\mu_j\ge1,\ \omega_j\ge1/\cosh^2(1.75)>.113$，给 $mT_j>p+2$，违反 (1)。固定 $\sigma$，在 $M\sigma\ge1.75$ 的区间内同前页求导，有
$$
 \mu_r\ge.998Mx,\quad \mu_r'\le x,\qquad
 (\log(M T_r))'\le2.01/M-1.86\sigma<-.70\sigma ,
$$
$$
 |J_r'|\le3x\sigma(1+y)\omega_r<.70\sigma M T_r .
$$
其中 $\omega_r'/\omega_r\le-2\sigma(1-x^2)\tanh y$，$J_r'$ 的界用 $f''=2(1-f)/\cosh^2 y$。故 $d_r$ 严格递增。连同 $M=m$ 的情形，
$$
             d_{r,s}=p+1+J_r-sT_r\ge d_j\ge0 .                    \tag{4}
$$

**均值控制。** 若 $D_K(\Lambda)\le.2$，则 $mE_j\ge.8-.2/m>.794$，由 (1)
$$
 \mu_j\le(p+1.086)(1/.794+1/m)<1.35p,\qquad
 \mu_r\le1+y\le1+1.009(\mu_j+x^2)/.998<1.45p .
$$
若 $\mu_r>1.45p$，则 $\Lambda\le10^{26}$。在 $\Lambda$ 至 $\Lambda\exp\Delta$ 的任一归一权重上，记对应变量为 $\sigma_*,y_*=M\sigma_*$。有
$$
 y_*\ge(1-2.43v^2)y>(1-2.43v^2)(1.45p-1)>35,\qquad
 1/\sigma_*<3\cdot10^{13} .
$$
故 $sT_r\le15\cdot10^{13}y_*(1+y_*)\exp(-2y_*)<.001$。同第 1 节对数增量比较即得证。以下假定 $\mu_r\le1.45p$。

## 3　均值差与首边标记

按[前页第 4 节](08-tail.md)的独立块插值，两个无标记偶行 $r-1,r+1$ 的耗时减行号的一半后，是独立块
$Y=\operatorname{Bernoulli}(\pi)(U_1+U_2-1)$ 的和。各 $\pi$ 的总增加量为 $J_r$。$U_1,U_2$ 独立均匀于 $v,2v,\ldots,1$。

**方差。** 在任一中间参数、允许删去一个块时，记块之和为 $S$，用 $f_l(D-S)$ 加权后的均值为 $F(D)$，$l=s,s-1$。设 $|D-(u-(r+1)/2)|\le1$。所有因子均不小于 $u-r-2-sv>.64u$，因 $u\ge3r+4$。此时
$$
     \operatorname{Var}_{f_l} S\le.1(r+1),\qquad
                  0\le F'(D)\le.26t^2 .                          \tag{5}
$$
为证第一式，照[原倾斜证明第 2 节](03-discrete-long.md)取 $c$ 满足
$c=\sum_{a<l}(D-T(c)-av)^{-1}$，$T(c)$ 为乘 $\exp(-cS)$ 后的均值。由连续性可取 $0\le c\le1.57t$。此时块仍独立，每块相对 $v$ 的二次矩至多 $\cosh(c)/6+v^2\exp(c)<.194$，故方差和至多 $.097(r+1)$。再乘 $f_l(D-S)\exp(cS)$，把它在 $T(c)$ 处的最大值归一为 1。对数二阶导数下界为 $-s/(.64u)^2$，故其期望至少为 $1-.097(r+1)s/(2(.64u)^2)$。用这个下界除入方差上界即得第一式。第二式用协方差公式和 $.1(r+1)s/(.64u)^2<.26t^2$。

**增添一个块。** 固定 $l=s,\ D=u-(r+1)/2$。令 $C(D),F(D)$ 为剩余块的质量、均值，$\zeta=U_1+U_2-1$。将选择变量固定为 0 或 1，记两对质量、均值为 $(C_0,F_0),(C_1,F_1)$。有
$$
 e^{-1.57t}\le C(D-\zeta)/C(D)\le e^{1.57t},\qquad
 C_1=\mathbb E C(D-\zeta)\ge C(D-v)\ge e^{-1.57vt}C(D),
$$
因 $C$ 凸且对数导数至多 $1.57t$。把 $\zeta$ 按 $C(D-\zeta)$ 加权后，其均值至少为
$$
 v-\frac{1.57t\exp(1.57(1+v)t)}6 .
$$
确实 $\mathbb E(\zeta-v)C(D-\zeta)$ 中可先减去常数 $C(D-v)$，再用导数界和 $\operatorname{Var}\zeta\le1/6$。新增确定值 $\zeta$ 后的均值为 $\zeta+F(D-\zeta)$，故由 (5)
$$
 F_1-F_0\ge v-.54t .
$$
均值对 $\pi$ 的导数是此差乘 $C_0C_1/((1-\pi)C_0+\pi C_1)^2$，乘子介于 $\exp(\pm1.57t)$，于是导数至少为 $v-t$。累加插值，再将 $r-1$ 行的 $D$ 增加 1，均值差至少为 $1+(v-t)J_r-.26t^2$。把左行下降幂从 $s$ 改为 $s-1$ 的损失至多 $.1(r-1)/(.64u)$，这是加权方差除以平均剩余长度。因 $r-1\le s$，三项总损失小于 $.33t$。

按[原斜线估计](03-window-tail.md)的首边标记次序，左行的混合使均值不增，右行的改变量至多为首边份额。后者同时不超过 $2\beta$ 和 $v/(.58\alpha)<.01$，其中 $\alpha=(1+\sqrt{1+4\Lambda})/2$，因为 $C_r/C_{r-1}\le\alpha,\ C_{r+1}/C_r\ge.58\alpha$。故
$$
 v+\widetilde m_{r+1,s}-\widetilde m_{r-1,s-1}
 \ge1+v+vJ_r-.33t-\min(2\beta,.01) .                              \tag{6}
$$

## 4　保留一阶取等的比较

简记 $T=T_r,\ E=E_r$，均在 $\Lambda$ 求值。按[前页第 5 节](08-tail.md)，随对数权重增加，$\partial\log T_r\le\mu_r(\Lambda)$。因为 $\mu_r\Delta<.29$，在 $0\le a\le.29$ 用 $\exp a-1\le a+.56a^2$，积分得
$$
 \log\frac{1+E_r(\Lambda\exp\Delta)}{1+E}
 \le T(\Delta+.56\mu_r\Delta^2)\le T(vt-.019t^2).
$$
末步用 (3) 和 $\mu_r\le1.45p$。又 $\beta\le2v$，所以 (2) 中的 $\log R_*$ 上界还能扣去 $\beta\omega_r$。令 $R_0=s(1+E)/(s+1)$，由 (2)、(6)
$$
 \log(R/R_0)
 \le\frac ts\left(-v d_{r,s}+(.33-.019sT)t
            +\min(2\beta,.01)-\frac st\beta\omega_r\right).
$$
若 $sT\le.8p$，括号至多 $-.2+.33/3+.01<0$。若 $sT>.8p$，则 $s\omega_r>.8/1.45>.54$，当 $t\le.27$ 时末两项之和非正，否则至多 $.01<.038t$。因此由 (4)
$$
              \log(R/R_0)\le-\frac{t}{sp}d_{r,s}-.01t^2/s<0 .
$$
这给 $G>O_r(\Lambda)\ge D_K(\Lambda)$，也在 $sT=p+1+J_r$ 的一阶取等处保留了严格二阶余量。此时 $sT>.8p$，上面 $\mu_r>1.45p$ 的微小增量情形不可能发生，且充分小的正 $t$ 有 $\Delta>0$，故可沿格点取极限。

[有理检查](mid_finite_tail_low.py)依次复算位移、密度、奇列比较、均值和二阶余量，指数包围沿用[连续中段程序](two_derivative_middle.py)。

~~~sh
python -B -E -S -X utf8 mid_finite_tail_low.py
~~~
