# 有限格距的短串比较，倾斜参数从 64 至 1000

2026-12-21 · [反演记号和低倾斜段](08-integral.md) · [连续证明](07-short.md) · [有理常数程序](short_finite.py) · [结果](verification/short_finite.txt)

## 1　结论

取整数 $p\ge10000,\ k\ge124$，四方向任一，$N=n-\epsilon,\ r=k$ 或 $k+1,\ s=k$ 或 $k+1$。沿用[有限格距反演](08-integral.md)式 (1)，特别是
$$
 \begin{gathered}
 H=t/p,\quad G_0=H/(1-e^{-H}),\quad g=G_0-H,\quad\omega=G_0g,\\
 \alpha=t/(\exp t-1),\quad\eta=\alpha(t+\alpha),\quad
 b=t/2-G_0+\alpha,\quad e=(1+4\lambda\eta/g^2)^{-1/2},\\
 M=G_0+t/2-be,\quad V=\omega+e(\omega-\eta)+b^2 f,\quad
 f=e(1-e^2),\qquad H(N+1)=rM .
 \end{gathered}
$$
**定理。** 设 $64\le t\le1000,\ 200\le\lambda=z/p^2\le100k^2,\ be\ge1$。若 $G(n)\le0.8914$ 且同列 $G(n+1)\ge G(n)$，则
$$
                     \lambda G_\lambda(n)>-0.17 .                \tag{1}
$$
导数保持实际串长及 $p,k$ 不变。以下只用 $0<H\le0.1$，其中 $t\le100$ 时 $H\le0.01$。

## 2　列号 $r\le64t^3$ 时实际有 $G>1$

写 $D=r+s,\ \rho=n/p$。由 $M=2G_0-\alpha+b(1-e)$、$1-e\le2\lambda\eta/g^2$ 和 $g\ge1-H/2$，得
$$
 1.998r/t\le\rho\le A_0 r/t<r/30,\qquad
 (A_0,\gamma)=
 \begin{cases}
 (2.0101,0.974),&64\le t\le100,\\
 (2.102,0.925),&100<t\le1000.
 \end{cases}
$$
特别地 $(D+2)/n<0.11$。归一三行时分别除以 $\binom n{D+2d}$，$d=-1,0,1$。先定义上界 $Z_d=\sum_{0\le l<\rho}a_l(d)$，其中
$$
 a_l(d)=\binom{r+d-l}l z^l
       \frac{\binom{n-pl}{D+2d-2l}}{\binom n{D+2d}} .
$$
以 $l$ 表示双格数。由[精确整数行](03-all-pair.md)或直接用容斥，在不限制单格长度上限时，若 $\epsilon=0$，上述就是归一行。若 $\epsilon=1$，有两项，上标均为 $n-1-pl$，下标依次为 $D+2d-2l$ 及其前一数，双格组合数分别是 $\binom{r+d-l}l,\binom{r+d-1-l}l$。因此每个非零的 $a_l(d)$ 还须乘
$$
            1-\epsilon\frac{l}{r+d-l}\frac{D+2d-2l}{n-pl}.          \tag{2}
$$
系数非负，故两邻只用上界即可。中心行因任一单格超过允许上限造成的相对损失至多 $r\exp(-\gamma t)$。确实每个坏单格等于将上标再减 $p$，每项的比值至多 $\exp(-p(D-2l-1)/(n-pl))\le\exp(-\gamma t)$，再用并集界。

**双格矩。** 对 $d=0,-1$ 和 $l\ge1$，
$$
 l a_l(d)\le A\,a_{l-1}(0),\qquad A=150r^3t^2\exp(-\gamma t).
$$
只需考虑非零项。令 $h=D+2d-2l>1.9r,\ y=n-p(l-1),\ a=2-2d$。双格组合数之比至多 $r/l$。余下的比值含
$$
 \frac{\binom{y-p}h}{\binom y{h+a}}
 \le\left(\frac{h+a}{y-a}\right)^a
       \exp\left(-\frac{(p-a)h}{y-a}\right).
$$
置 $x=(p-a)h/(y-a)$，有 $x\ge(1-4/p)(2r-5)/\rho>\gamma t$，因为 $h/(y-a)$ 随 $l$ 递增。对 $d=-1$ 另乘 $\binom nD/\binom n{D-2}\le(n/(D-1))^2$。由 $z\le100p^2r^2$ 及 $x^a e^{-x}$ 在 $x\ge\gamma t$ 递减得到所列上界。于是
$$
      \sum_l l a_l(0)\le A Z_0,\qquad
      \sum_l l^2a_l(d)\le(A+A^2)Z_0 \quad(d=0,-1).
$$

**相邻行的差。** 用 $(x)_{\underline m}$ 表示下降幂。上式中两个关于 $n$ 的二项式之比为
$$
  (D+2d)_{\underline{2l}}\,
  (n-D-2d)_{\underline{(p-2)l}} / (n)_{\underline{pl}} .
$$
在因子全正的区间上 $\log a_l(d)$ 凹。当 $l=0$ 时 $a_0(d)=1$。当 $l>0$ 时对数导数为负，因为两处正贡献之和至多 $4l/r$，负项的绝对值至少为 $2(p-2)l/n$。对 $l\le\rho/2$ 全部因子为正，在零处的导数 $L_l$ 满足
$$
 |L_l|\le 2(p-2)l/(0.39n)\le 5.2l/\rho,\qquad \exp(|L_l|)<14 .
$$
故两邻和减两倍中心至多 $14(5.2l/\rho)^2a_l(0)$，用 $2(\cosh L_l-1)\le L_l^2\exp(|L_l|)$。对更大的 $l$ 只用 $a_l(1)\le a_l(0)$，即使支撑截断为零仍成立。该组差至多 $4(l/\rho)^2a_l(-1)$。所以
$$
  \frac{Z_-+Z_+}{2Z_0}\le1+192(A+A^2)/\rho^2<1+0.101/r .
$$

(2) 在 $l\le\rho/2$ 时的中心相对损失和至多 $1.04(2D/n)A/r$，其余至多 $2.08(A+A^2)/(r\rho)$。加上单格损失不到 $0.054/r$。上述界在 $r\le64t^3$ 内先用 $r=64t^3$，再在两段左端 $t=64,100$ 分别代入。涉及 $r$ 的负幂和 $A$ 联用时先约去相应正幂，$r\ge124$ 用于分母的常数比较。各次幂乘指数的上界随 $t$ 递减。[有理程序](short_finite.py)逐项检查。

最后，三行的二项式基值之比至多 $D(D-1)/((D+1)(D+2))<1-1.9/r$，故
$$
 R< (1-1.9/r)
   \left(\frac{1+0.101/r}{1-0.054/r}\right)^2
   <(1-1.9/r)(1+0.32/r).
$$
由 $k+1\ge r$ 得 $G>1$。

## 3　高列的实弧与尾部

现在 $r>64t^3$。在[有限格距反演](08-integral.md)第 2 节改用 $x$ 使复变量为 $w=\mathrm i x/t$，积分区间固定为 $|x|\le\pi p$。置
$$
 h=\frac{t}{\sqrt{rV}}<0.016,\qquad y=x/h,\qquad
 c=\frac{M}{\sqrt{rV}}\le0.52h,\qquad m=s+1-r .
$$
这里用到 $\omega>0.999,\ V\ge\omega,\ M\le G_0+t/2<0.52t$。如[连续证明](07-short.md)第 3 节，以 $dy/\sqrt{2\pi}$ 为积分测度。点号固定 $p,e,x$，沿 (1) 前的长度方程与权重关系对 $\log t$ 求导。求导时冻结 $h,c$，在取值点计算导数。

取 $T,Q,D,S_\pm,\delta,A_\pm$ 如[有限格距反演](08-integral.md)式 (4) 前，$D$ 在以下节只表示复判别式。对 $|x|\le1/2$ 取在零点为正的根。写
$$
 E=eQ/\sqrt D,\quad F=E(1-E^2),\quad \Psi=\log(TS_+),\qquad
 A=T^m\left((1-\delta)\frac{1+E}{1+e}+\frac{\delta}{\sqrt D}\right),
 \quad U=A e^{r(\Psi-Mw)}.
$$
记 $R_w=H/(1-\exp(-H(1-w))),\ \omega_w=R_w(R_w-H)$，
$\alpha_w=t/(\exp(t(1-w))-1),\ \eta_w=\alpha_w(t+\alpha_w),\ b_w=t/2-R_w+\alpha_w$。
$Q$ 是支撑在 $[0,1]$ 的单格特征函数，$1\ge |Q|\ge |T|\ge(1+(x/t)^2)^{-1/2}$。与[连续证明](07-short.md)相同，有
$$
 |D|>0.968,\quad |E|\le1.02e,\quad |F|\le1.055 f,\quad
 |1-3E^2|\le2.1,\quad |b_w|\le1.001 b .
$$
撇号表示对 $w$ 微分。$R_w'=\omega_w$，$|\omega_w|\le\omega$，$|R_w|\le G_0<1.051$，$|\omega_w'|\le2.102\omega$。直接求导有
$$
 \begin{aligned}
 E'&=-b_w F,\qquad \Psi'=R_w+t/2-b_w E,\\
 \Psi''&=\omega_w+E(\omega_w-\eta_w)+b_w^2 F,\\
 \Psi'''&=\omega'_w(1+E)-E\eta_w'-3b_w(\omega_w-\eta_w)F-b_w^3 F(1-3E^2).
 \end{aligned}
$$
从而 $|\Psi''|\le1.11V,\ |\Psi'''|\le1.4tV,\ |E-e|\le0.53 f|x|$。又 $V\le tM$，因 $f\le2(1-e)$ 且 $M=2G_0-\alpha+b(1-e)$。上述导数界及零点处的 $M,V$ 正好是[连续证明](07-short.md)第 4 节所用的界。

**振幅与导数。** $\delta\le H/(g(1-e^{-t}))<0.106$。由 $|\partial_x D|\le1$ 有 $|1/\sqrt D-1|\le0.53|x|$，这里 $\partial_x Q$ 的模至多 $(G_0+\alpha)/t$。于是 $|A-1|\le0.31|x|$。固定 $x$ 有
$$
 \frac{\dot T}{T}=G_0-R_w,\quad L=\frac{\dot Q}Q=G_0-R_w+\alpha_w-\alpha,\quad
 \dot\Psi=G_0-R_w+EL,\quad \dot E=FL,
$$
$$
 \dot\delta=\delta(1-\delta)(G_0-\alpha),\qquad
 \dot{(Mw)}=-A_0 w,\quad A_0=\omega+e(\omega-\eta).
$$
故 $|\dot\Psi|\le1.02M|w|$。又
$$
 |\dot\Psi+A_0w|\le(1.051(1+1.02e)\omega+0.53tf+10^{-18})|w|^2
 \le1.11 V|w|^2.
$$
这里用 $|R_w-G_0-\omega w|\le1.051\omega|w|^2$。由 $|\dot D|=|2e^2 Q^2 L|\le2.001|w|$，$\dot\delta<0.112$，求导得 $|\dot A|\le0.14|x|$。令 $\phi(y)=\exp(-y^2/2)$，由与连续证明式 (4)、(5) 相同的指数线段积分可得
$$
 \begin{aligned}
 |U-\phi|&\le h(0.31|y|+0.25|y|^3)\exp(-0.38y^2),\\
 |\dot U|&\le1.11y^2|U|+0.14h|y|\exp(-0.38y^2).
 \end{aligned}                                                     \tag{3}
$$
展开指数差时先写 $(A-1)e^{r(\Psi-Mw)}+e^{r(\Psi-Mw)}-\phi$，故三次项不再乘振幅。主根中央差与一阶差乘子 $P=2(1-\cosh\Psi)/c^2,\ Z=\sinh\Psi/c$ 仍满足[连续证明](07-short.md)式 (6) 的四个界。

**尾部。** 次根比的平方至多 $1-2e/3$，$e>1/t$。即使有前缀，$A_-$ 及其点导数在此弧仍有绝对常数界。点导数的根幂只需使用 $\dot S_-/S_-=-EL$。三行次根与其点导数均不超过 $40r\exp(-(r-1)e/3)$。外弧则用整行的非负系数表达式，见[格点证明](08-integral.md)式 (4)。设 $\theta=x/t$，有
$$
 |T|\le (1+0.4\theta^2)^{-1/2},\qquad
 |F_d|+|\dot F_d|\le 40r(1+|\theta|)|T|^{r-1}
$$
其中 $F_d$ 指整行被积式。第一个界来自 $4\omega/\pi^2>0.4$，第二个界用 $|\dot T/T|\le2.102,\ |\dot Q|\le2.103$ 与 $\delta$ 的导数。对 $a=1/(2t)$ 有
$$
 \int_a^\infty (1+\theta)^3(1+0.4\theta^2)^{-(r-1)/2}d\theta
 \le\frac{100t}{0.4(r-7)}\exp(-r/(21t^2)).
$$
确实 $(1+\theta)^3\le50(1+0.4\theta^2)^2$，再乘 $\theta/a$ 积分。用 $V\le t^2,\ c^{-2}\le rt^2$，即使再乘 $1+y^2$，对下文每个积分的次根和外弧总误差也小于 $r^8\exp(-r/(21t^2))<10^{-20}$。最后一步用 $\log r\le r/(240t^2)$，可在 $t=64,\ r=64t^3$ 核验后比较导数。截去的高斯尾从 $|y|>31$ 开始，可以忽略在同一误差内。

## 4　相邻长度给出的单侧导数

在取值点，给每行额外乘 $\exp(-\mathrm i a y)$ 再积分，结果记为 $I_d(a)$。定义
$$
 J=I_0,\quad B=(2I_0-I_{-1}-I_1)/c^2,\qquad L=(I_1-I_{-1})/(2c),
$$
$$
 A=B/J,\quad d=L/J,\quad Z_0=A-c^2 A^2/4+d^2,\qquad
             \mathcal G(a)=(k+1)c^2 Z_0 .
$$
本节 $d$ 表示比值，行偏移仅以数字下标标出。$\mathcal G(0)=G(n)$，$\mathcal G(a_1)=G(n+1)$，其中 $a_1=H/\sqrt{rV}<0.000025$。原因是 $a_1 y=x/p$，正好平移一次系数提取。以下撇号表示对 $a$ 求导。

由 (3) 和连续证明的中央差及一阶差界，得到
$$
\begin{array}{c|rrr}
 &J&B&L\\\hline
 a=0\text{ 时距 }(1,1,0)\text{ 的误差}&0.02&0.12&0.05\\
 a=0\text{ 时点导数绝对值}&1.2&6.4&3\\
 \text{一阶导数绝对值}&0.84&1.88&1.10\\
 \text{二阶导数绝对值}&1.08&3.73&1.84
\end{array}
$$
后两行对整个平移区间有效。具体地，用[原高斯矩](07-short.md)第 6 节的 $\mu_i,\nu_i$，置
$$
 \delta_i=0.016(0.31\nu_{i+1}+0.25\nu_{i+3}),\quad
 X_i=\mu_i+\delta_i,\qquad
 Y_i=1.11X_{i+2}+0.14\cdot0.016\nu_{i+1}.
$$
前两行按该节六个式子，将 $1/90$ 换为 $0.016$。最后两行取 $i=1,2$，因为一次微分只多一个模为 $|y|$ 的因子，依次用
$$
 X_i,\quad X_{i+2}+1.4\cdot0.016 X_{i+3},\quad
 X_{i+1}+0.65\cdot0.016 X_{i+2}.
$$
全部另加 $0.0001$，见[有理计算](short_finite.py)。

因此整段 $J>0.979,\ |B|<1.121,\ |L|<0.051$。用商的微分式 $J A'=B'-AJ'$ 和 $J A''=B''-A J''-2A'J'$ 及 $d$ 的对应式，得到
$$
 Z_0(0)>0.85,\qquad |\dot Z_0(0)|<10 Z_0(0),\qquad
 \sup_{0\le a\le a_1}|Z_0''(a)|<20.
$$
这里点导数按第 3 节冻结 $c$，商恒等式对这一固定缩放在邻域仍成立。

沿保持 $p,e$ 的路径，$\dot\lambda/\lambda=2b$，而 $\dot{(rM/t)}=-r A_0/t$。要保持原来长度不变，须在相位平移中补上 $\dot a=\sqrt{r/V}\,A_0$。因此
$$
 \lambda G_\lambda(n)=
      \frac{\dot{\mathcal G}(0)}{2b}
          +\frac{\sqrt r A_0}{2b\sqrt V}\,\mathcal G'(0).
$$
只用 $G(n+1)\ge G(n)$，由 Taylor 公式
$\mathcal G'(0)\ge-a_1 \sup|\mathcal G''|/2$。故 $A_0\le V$ 和 $b>30.94$ 给出
$$
 \lambda G_\lambda(n)
 \ge-\frac{G(n)}{2b}\left(10+\frac{20H}{2\cdot0.85}\right)>-0.17 .
$$
这完成了 (1)。所用单侧差分保留了有限格距的损失，未设 $\mathcal G'(0)=0$。

~~~sh
python -B -E -S -X utf8 short_finite.py
~~~
