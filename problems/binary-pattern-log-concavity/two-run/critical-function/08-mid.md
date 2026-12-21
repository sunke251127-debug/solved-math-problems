# 有限格距下的中段三行比较

2026-12-21 · [单截断基准](03-single.md) · [连续中段](07-derivative-middle.md) · [格点反演](03-discrete-high.md) · [有理核验](mid_finite.py) · [运行记录](verification/mid_finite.txt)

**定理。** 取四个方向之一，$p\ge10000,\ k\ge124$，$N=n-\epsilon,\ u=N/p$，$\lambda=z/p^2$。若 $b_{n,k}>0$，则在下列两个范围的并集上，均有严格比较
$$
 G=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)>D_k(\lambda).
$$

| 长度 | 权重 |
|---|---|
| $r/2\le u\le3r/4$ | $\lambda\ge200$ |
| $0<u\le3r/4$ | $\lambda\ge100k^2$ |

这里 $r=k+1$ 在方向 I 成立，其余方向取 $r=k$。方向 IV 取 $s=k+1$，其余取 $s=k$。$\epsilon$ 见[方向表](03-window-full.md)。证明没有使用 $k\le p$。若 $k\ge K,\ p\ge P$，则 $D_k(\lambda)\ge D_K(z/P^2)$，故同样可以排除指定截断的接触。[低权重补充](08-mid-low.md)另证首行的长度范围在 $50\le\lambda\le200$ 时 $G>1.4$。

## 1　大权重可直接配对

在 $0<u\le3r/4$ 证明关于 $z$ 的逐系数不等式
$$
 b_{n,k-1}b_{n,k+1}
      \preceq \left(128+\frac{1.6z}{k^2p^2}\right)b_{n,k}^2.      \tag{1}
$$
使用[高列配对证明](03-recovery-pair.md)第 1 至 3 节。该文把首边标记扣入 $r$，本节改用 $\widehat r=r-a_0,\ \widehat r'=r-b_0$ 表示其两个行号，$a_0,b_0\in\{0,\ldots,\epsilon\}$。其余记号沿用原文。特别地 $\ell=p-2,\ q=\widehat r-2i,\ q'=\widehat r'-2j$，左侧相应的中心余量为 $X=N-s-\widehat r-\ell i$。

**需要改变系数的一支。** 在 $j=i+1,\ q=1,\ q'=-1$ 时 $a_0=b_0$，采用原平移 $(0,-1)$，组合数比为 $4/(\widehat r+1)^2\le4/k^2$，权重多出一份 $z$。由[原公式](03-recovery-pair.md)，部件比等于
$$
 \frac{s(s+1)AB}{(X+2)(X+3)(B-A)^2},\qquad
 B=\binom{X+s+1}{s+1},\qquad A=\binom{X+s-p+1}{s+1}.
$$
非零项有 $X\ge p$。写 $v_0=1+(s+1)/X$，$B/A\ge v_0^p$。又
$$
 X+s+1=N-(\widehat r-1)p/2\le p(r/4+1),\qquad
 p\log v_0\ge p(s+1)/(X+s+1)\ge4(k+1)/(k+5)>3.86 .
$$
故
$$
 \begin{aligned}
 \frac{B-A}{\sqrt{AB}}
 &\ge(v_0-1)\sum_{j'=0}^{p-1}v_0^{j'-p/2}\\
 &\ge(v_0-1)(p-1)\left(1+\frac{p^2-2p}{24}\log^2 v_0\right).
 \end{aligned}
$$
舍首项后，余下的指数关于零对称，方均值为 $(p^2-2p)/12$，用 $\cosh x\ge1+x^2/2$ 即得。连同组合数比，本支小于 $1.56z/(kp)^2$。

**原有各支的常数。** 以下逐项列出把原起点缩至 $10000,124$ 后用到的界，以便复核。

* 同指标比较仍取 55。两组常数分别至多 $36(1+2/(k-1))$ 及 $54(1+2/(k-1))$。
* $j-i\ge2$ 的平移 $(1,-1)$ 中，两类指数上界仍为 $3.01,2.01$，因为 $3p/\ell<3.01,\ 2p/\ell<2.01$。原文的组合数比至多 $1/2,1$，乘以部件中另一因子 2 后，统一取 22。$j=i+1,\ q=2,\ q'=-1$ 时用同一平移和原有的对数凹比较。
* $1\le i-j\le4$ 且须平移 $(-1,0)$ 时，组合数比至多 $2k$，右部件比至多 $36p^2/k^2$。左侧新增 $US^3$ 只保留总和不超过 $\lfloor\ell/5\rfloor$ 的项，至少 $p^4/16000$ 种。剩余步数至少 $\lfloor0.79p\rfloor$，增长因子至少
  $$
   (1+(k-1)/(3p))^{\lfloor0.79p\rfloor}
    \ge (0.26(k-1))^{25}/25!>10^{10}k.
  $$
  用二项式展开的第 25 次项即可，末式从 $k=124$ 起按比值递增。故本支小于 $0.001z/(kp)^2$。
* $D=i-j\ge5$ 的平移 $(-1,1)$ 中，组合数比小于 $4.14$。原文的位移比较使用 $(0.49D-1)\ell-5.04\ge1.02(\ell-2)$ 及 $s+q'-2\le2k-1\le2.02(s-1)$。余下分子至多 $0.751p^4$。分母至少为
  $$
    \binom p4\left(1+\frac{(1-2/\ell)(k-1)}{5(k/4+1)}\right)
           >1.74p^4/24 .
  $$
  本支小于 $4.14(1+0.751\cdot24/1.74)<48$。

各标记和平移仍按原文在有序对上单射。相同平移取最大值，不同平移相加即得 (1)。由[奇行比较](07-structure-pair.md)第 4 节，$\lambda\ge100k^2$ 时 $1-D_k(\lambda)/(k+1)>3.8\lambda/k^2$，而 (1) 的上界至多 $2.88\lambda/k^2$。这证明第二个范围。

## 2　中段的倾斜参数

现在固定 $r/2\le u\le3r/4,\ 200\le\lambda\le100k^2$。沿用[连续中段](07-derivative-middle.md)的符号，几何分布修正如下。
$$
 \begin{gathered}
 t=2a,\quad H=t/p,\quad G_0=\frac H{1-\exp(-H)},\quad
 g=G_0-H=G_0\exp(-H),\quad \omega=gG_0,\\
 \phi=\sinh(a)/a,\quad \phi_v=g\phi,\quad \alpha=t/(\exp t-1),\\
 b=a-G_0+\alpha,\quad c=\omega-\phi^{-2},\quad
 d=\sinh\sigma=\phi_v/(2\sqrt\lambda),\quad e=\tanh\sigma,\quad y=re,\\
 L=b^2+c,\quad M=G_0+a-be,\quad V=\omega+e(L-b^2e^2),\qquad h=1/\sqrt r .
 \end{gathered}                                                    \tag{2}
$$
令单格耗时在 $1/p,\ldots,1$ 上均匀，双格耗时为 1、质量 $\lambda$。对单格乘倾斜 $\exp(-Y)$，其中 $Y=t(\text{单格耗时}-1/2)$，质量变为 $\phi_v$。新分布下 $\mathbb EY=-b,\ \operatorname{Var}Y=c,\ \mathbb EY^2=L\le a^2$。

取 $t>0$ 使 $tu=rM$。由[格距导数](03-discrete-high.md)的 $tM_t=M-V$，$M/t$ 从无穷大严格递减到 $2/p$。故参数存在且唯一，$be\le G_0$。$a=1.8$ 时用 $g\le1,\ b\le a\coth a-1$ 得 $be<0.1$，因此所取的 $a>1.8$。共用以下简单界
$$
 \begin{gathered}
 H\le0.0002 a,\quad 1\le G_0\le1+H,\quad \exp(-H)\le\omega\le1,\\
 a\le12\quad\Longrightarrow\quad
 H\le0.0024,\quad G_0\le1.0013,\quad g\ge0.9987,\quad \omega\ge0.999999 .
 \end{gathered}                                                     \tag{3}
$$
用 $G_0\le1+H/2+H^2/12,\ G_0\ge1+H/2$ 以及 $\omega\ge1-H^2/12$。前两式由 $q\coth q$ 的正项比较，末式由 $(\sinh q/q)^2\le(1-q^2/3)^{-1}$，其中 $q=H/2$ 且 $q^2<3$。

在 $a\le4.3$ 用 $\lambda\ge200$，在 $4.3\le a\le12$ 用 $e\le G_0/b$，在 $a\ge12$ 用 $G_0/a\le1/12+0.0002$，可得
$$
 e<0.31,\qquad B=\frac{e}{\sqrt{1-2e^2}}\le1.113 e,\qquad
 h^2\le\min\left(\frac1{124},\frac{20d}{g\phi}\right).            \tag{4}
$$
在[连续中段](07-derivative-middle.md)式 (3) 中改用
$$
 U=(r+2)d/(g\phi),\quad E=\exp(-2U),\quad \delta=0.985(\coth U-1).
$$
该式仍成立，因为 $d/(g\phi)=1/(2\sqrt\lambda)$。以下只需证明三行相邻比 $R$ 的平方根严格小于 $T_*=\sqrt{1-D_k(\lambda)/(k+1)}$。

## 3　$y\le2$ 的格点核

写 $i=r+q,\ l=s+q,\ q\in\{-1,0,1\}$。记 $H_i^v$ 为 (2) 的铺砖测度，$X_i$ 为耗时之和。由[原始行](03-discrete-high.md)提取系数，
$$
 \frac{b_{n,k+q}}{p^{i+l}}=
   \sum_{j=0}^{\epsilon}p^{-j}\int
      \frac1{p^l}\binom{N-pX_{i-j}}{l}\,dH_{i-j}^v.                \tag{5}
$$
上标小于 $l$ 时记零。记 $C_i=C_i(\phi_v)$ 为倾斜后质量，$\mu_i$ 为单格数均值。按[连续中段](07-derivative-middle.md)第 2 节，$e\le1/62,\ d\le1.001e,\ \phi_v\le40.04$，故 $a<6.3$。最后一步用 $\phi_v\ge\exp(-0.0002a)\phi$，右端在 $a\ge6.3$ 已递增且大于 $40.04$。仍有
$$
 \mu_r\le2.26,\qquad |\mu_r-y|\le1.02,\qquad
 \sqrt{C_{r-1}C_{r+1}}/C_r\le1.001\coth y .
$$

令
$$
 K_q(v)=\exp(v)\prod_{\nu=0}^{s+q-1}
             \left(1-\frac v{sG_0-H\nu}\right)_+,\qquad
           v=sG_0-H(N-pX_{i-j}) .
$$
格点上这是下降阶乘的精确核。将 (5) 改用倾斜测度后，其右侧为
$$
 \frac{\exp(tu-ti/2-sG_0)}{t^l l!}
 \prod_{\nu=0}^{l-1}(sG_0-H\nu)
 \sum_{j=0}^{\epsilon}\left(\frac{\exp a}{p}\right)^j C_{i-j}\,
                         \mathbb E K_q(v).                       \tag{6}
$$
期望在 $i-j$ 格的倾斜分布下取。前置因子的三行相邻比为 $s/(s+1)$ 乘 $sg/(sg+H)$，小于 1。

**核界。** 记 $\beta_q=(\log K_q)'(0)$。函数 $x\mapsto1/(G_0-Hx)$ 在 $[0,1]$ 上递增，积分恰为 1。比较左右矩形和可得
$$
 0\le\beta_0\le H/(s\omega)<0.0013/s,\qquad
 |\beta_{\pm1}|\le1.003/s .
$$
这里 $H<0.00126$。在 $|v|\le2$，$(\log K_q)''\le-(s-1)/(sG_0+2)^2<-0.95/s$。核在正支撑上对数凹，故极大点在该区间内部，三核的上界均小于 $\exp(1.003^2/(1.9s))<1.005$。另有
$$
                  K_0(v)\ge1+\beta_0 v-0.60v^2/s .
$$
在 $|v|\le\sqrt{2s}$ 内，逐因子使用 $\log(1-z)\ge-z-z^2/(2(1-|z|))$ 及 $\exp(w)\ge1+w$，二次系数乘 $s$ 后至多 $1/(2g^2(1-\sqrt{2/s}/g))<0.60$。其余范围右端非正。

中心仅保留 $j=0$，记相应的期望为 $J$。此时 $\mathbb Ev=(s-r)G_0+b(y-\mu_r)$，$\operatorname{Var}v\le(c+2b^2)\mu_r$。写 $b_c=a\coth a-1,\ A_0=1.0013+1.02b_c$，有
$$
 \begin{aligned}
 J&\ge1-\frac{0.60\left(2.26(1+2b_c^2)+A_0^2\right)+0.0013A_0}{124}\\
 &>1.014\coth(2)\tanh(2.04/\phi).
 \end{aligned}                                                     \tag{7}
$$
末式仍用 $1.8,2.4,3,4,5,6.3$ 的分段端点，最小差大于 $0.015$。两邻行中的前缀至多将质量放大 $1+\exp(a)/(p\phi_v)<1.0014$，由 $C_i\ge\phi_v C_{i-1}$ 可知。故
$$
       \sqrt R\le\frac{1.005\cdot1.0014\cdot1.001\coth y}{J}
                      <\sqrt{0.99}\coth U\le T_* .
$$
这里 $U\le1.02 y/\phi$，按连续页用 $\coth y\tanh(1.02 y/\phi)$ 的单调性和 (7) 即得。

## 4　$y\ge2$ 的有限反演

沿用[连续中段](07-derivative-middle.md)第 3 节的两根表示，取 $\theta\in[0,\pi/H]$，$x=\theta\sqrt{rV}$，$\ell=s+1-r$。为与原权重 $z$ 区分，单格特征函数改用 $z_1$。设
$$
 \begin{aligned}
 T&=\frac{\exp H-1}{\exp(H(1-\mathrm i\theta))-1},&
 z_1&=\mathbb E\exp(\mathrm i\theta Y)
          =T\left(\cos(a\theta)-\mathrm i\coth(a)\sin(a\theta)\right),\\
 S&=\operatorname{arsinh}(d z_1),&
 \Psi&=\log T+\mathrm i a\theta+S-\sigma,\\
 \rho&=\epsilon\exp(a)/(p\sqrt\lambda),&
 P_\pm&=\frac{1\pm \rho\exp(\mp S-\mathrm i a\theta)}
                 {1+\rho\exp(-\sigma)} .
 \end{aligned}
$$
以 $i=r+q$ 记行号，用 $\mathrm i$ 记虚数单位。两根的振幅为
$$
 \begin{aligned}
 A&=\exp(r(\Psi-\mathrm i M\theta)) T^\ell
    \exp(S-\sigma)\frac{\cosh\sigma}{\cosh S}\exp(-\mathrm i H\theta)P_+,\\
 A^-_i&=T^{i+\ell}\frac{\cosh\sigma}{\cosh S}
       \exp\!\left(\mathrm i(ia-tu-H)\theta-(i+1)(S+\sigma)\right)P_- .
 \end{aligned}
$$
由[格点反演](03-discrete-high.md)第 1 节，写
$$
 I_q=\int_0^{\pi\sqrt{rV}/H}
         \Re\!\left(A\exp(q\Psi)+(-1)^i A^-_i\right)dx .
$$
令 $L_0=1/(\exp H-1),\ \xi_+=p\sqrt\lambda\exp(\sigma-a)$，$l=s+q$。则
$$
 b_{n,k+q}=\frac{H\exp(H(N+1))}{\pi\sqrt{rV}}\,
 L_0^{l+1}\xi_+^i\frac{\exp\sigma+\rho}{2\cosh\sigma}\,I_q .
$$
所以三行分别为 $I_q$ 乘以关于 $q$ 成正等比的常数，$R=I_{-1}I_1/I_0^2$。具体地，原生成函数取 $N+1$ 次系数，故 $tu=rM$ 之外还有 $\exp(-\mathrm i H\theta)$。原铺砖多项式为 $i$ 格的项加上 $\epsilon$ 倍的 $i-1$ 格项，故分别带因子 $P_\pm$。这些因子不随行偏移 $q$ 改变。

下文证明与连续页式 (6) 相同的三项估计，积分区间全部改为 $0\le x\le\pi\sqrt{rV}/H$，
$$
 \begin{aligned}
 1.12<Z&=\int\Re A\,dx<1.45,\\
 \Delta&=\frac{rV}{M^2}\int\Re\left(A(1-\cosh\Psi)\right)dx>0.26,\\
 \mathcal S&=\max_{i=r-1,r,r+1}\int|A^-_i|\,dx\le1.10E+0.10/r .
 \end{aligned}                                                     \tag{8}
$$
同时有 $V/M^2\le0.25$。因此完全沿用该页第 3 节的代数比较，
$$
 (1-0.51/r+\delta)I_0-(I_{-1}+I_1)/2>0.0505/r .
$$
原始中心为正，两邻行非负。由算术几何平均和 $1-0.51/r+\delta\le T_*$ 即得定理。

## 5　前缀与导数界

仍有 $|\Re S|\le\sigma,\ |\tanh S|\le B,\ 1\le|\cosh\sigma/\cosh S|\le1.113$。前缀满足
$$
  \left|\frac{\cosh\sigma}{\cosh S}P_\pm\right|\le1.12,\qquad
           |P_+|\ge0.996\quad(0\le x\le7).                       \tag{9}
$$

* $H\le1$ 时 $\rho\le4ad/(pg(1-\exp(-2a)))\le0.0016$。在 $a\le4$ 用 (3)、(4)，在 $a\ge4$ 用 $b\ge0.749a,\ d\le G_0/(b\sqrt{1-e^2})$ 和 $G_0/g=\exp H$。故 $\rho\exp\sigma\le0.0016\cdot1.38$，给出 (9)，且 $|\arg P_+|\le0.003(a+B\sqrt L)\theta$，由 $\log P_+$ 的导数界即可。
* $H>1$ 时 $a>5000$，$e\le G_0/(a-G_0)\le4/(p-4)<0.0005$。故 $|P_\pm|\le\exp(2\sigma)$ 给出 (9) 的上界。下界用
  $$
    P_+=(1-\nu)+\nu\exp(\sigma-S-\mathrm i a\theta),\qquad
    \nu=\rho\exp(-\sigma)/(1+\rho\exp(-\sigma)).
  $$
  由下述 (11)，$(a+B\sqrt L)h/\sqrt V<0.0001$。第二项的相位绝对值至多 $0.0001x$，而 $\Re S\le\sigma$。因此在 $x\le7$ 时 $\Re P_+\ge\cos(0.0007)$ 且 $|\arg P_+|\le0.0001x$。

**导数。** $\Psi'(0)=\mathrm i M,\ \Psi''(0)=-V$。本节 $Q,P,C_3,C_4$ 为 $\Psi$ 前四阶导数的模上界，取[连续中段](07-derivative-middle.md)第 4 节的原公式，仅将各式第一项 $1,1,2,6$ 分别换为
$$
                G_0,\quad \omega,\quad 2\omega G_0,\quad 6\omega G_0^2.
$$
这是 $\log T$ 的导数贡献。将 $-\log(1-\exp(-H+\mathrm i H\theta))$ 展开成幂级数逐项取模即可，首次微分还要加 $\mathrm i H$。

需要以下参数表。第一项中的 $D_0=0.003(a+B\sqrt L)$，若 $H>1$ 则取零并对第一项另加 $0.0001$。
$$
 \begin{array}{c|rc|r}
 (2G_0+H+(1+B)B\sqrt L+D_0)h/\sqrt V& .20&C_3h/(6V^{3/2})& .055\\
 C_3h^2/(6VM)& .0023&C_4h^2/(24V^2)& .0055\\
 Ph/(\sqrt V M)& .060&Mh/\sqrt V& .58\\
 (\omega+P)h^2/(2V)& .010&Q/M&1.60\\
 V/M^2& .25& a^2/r& .64\\
 L/r& .50&a^2V/r& 6.2
 \end{array}                                                       \tag{10}
$$

在 $1.8\le a\le12$ 时，[有理程序](mid_finite.py)沿用连续页的步长，在 9880 个保留的 $(a,e)$ 盒上核验 (10)。用 (3) 限制 $G_0,g,\omega$，用 $b_c=a\coth a-1$ 夹住 $b_c-0.0013\le b\le b_c$。每格上 $e$ 还不超过 $1.0013/(b_c-0.0013)$ 及 $\phi/\sqrt{\phi^2+800}$ 的各自上界。用 $V=\omega+e(c+b^2(1-e^2))$ 直接包围。各项上界乘 $10^6$ 后向上取整见[记录](verification/mid_finite.txt)，顺序从左到右逐行。

当 $a\ge12$，有
$$
 \begin{gathered}
 G_0/a<0.084,\qquad b\ge a-G_0,\qquad e<0.092,\qquad
 \omega+0.82ea^2\le V\le1.1+aG_0\le1.2a\exp H,\\
 h^2\le\frac{20G_0}{g\phi\sqrt{b^2-G_0^2}}\le46\exp(-0.9998a),\qquad
 \frac{h^2}{\omega}\le46\exp(-0.9996a),\\
 \frac{a^2}{r\omega}<0.042,\qquad
 \frac{a^2 V}{r\omega^2}<0.60 .
 \end{gathered}                                                    \tag{11}
$$
首行用 $be\le G_0$，第二行用 $\sqrt{b^2-G_0^2}\ge0.91a$ 和 $\phi\ge0.499\exp(a)/a$，末行只需在 12 处核对。由 $B\le1.02e,\ L\le a^2,\ M\ge a$，可取
$$
      Q\le1.2a,\quad P\le1.30V,\quad C_3\le1.4aV,\quad C_4\le1.5a^2 V .
$$
例如四阶中的 $B$ 项合计至多 $1.02(1+13B^2+27B^4+15B^6)ea^4\le1.5\cdot0.82ea^4$，几何项至多 $6\omega(0.084a)^2$。第一项的括号至多 $0.28a$。其余直接代入 (11)，所有带衰减的项在 $a\ge12$ 递减，端点均已核对。

## 6　主弧与尾部

$0\le x\le7$ 都在反演范围内，由 (3)、(11) 及 $H\le0.0002a$ 可见。写 $\xi=\Re\Psi,\ \tau=\Im\Psi$。由于
$$
 |T|^{-2}=1+\omega\theta^2\operatorname{sinc}^2(H\theta/2),\qquad
           \operatorname{sinc} w=\sin(w)/w ,
$$
有 $|T|^\ell\ge\exp(-\omega\theta^2)$。沿用[连续中段](07-derivative-middle.md)第 5 节的 Taylor 界，(9)、(10) 给
$$
 \begin{aligned}
 |A|&\ge 0.996\exp(-0.51x^2-0.0055x^4),\\
 |A|\exp(|\xi|)&\le1.12\exp(-0.495x^2+0.0055x^4),\\
 |\arg A|&\le0.20x+0.055x^3,\qquad
 |\tau-M\theta|\le0.0023 M\theta x^2 .
 \end{aligned}
$$
上界中的 $\xi\le0$。下界中额外的二次项来自 $(\omega+P)\theta^2/2$，相位包含 $\exp(-\mathrm i H\theta)$ 及 $P_+$ 的贡献。对相邻差使用连续页式 (8)，只需把其中的下界函数乘 $0.996$。在 $[0,7]$ 上改用长度 $1/256$ 的矩形估计。由[有理记录](verification/mid_finite.txt)，这段的中心积分介于 $1.1405$ 与 $1.4397$，差积分大于 $0.2924$。

**主根余弧。** 以下所有积分只在原弧长内估计，随后放大为正半轴的尾积分。记 $g_1(w)=(1+w^2/124)^{-61}$。只要 $|T|^{-2}\ge1+w^2/r$，就有 $|T|^{r-1}\le g_1(w)$。同连续页，估计 $x\ge7$ 上的
$$
                    \int x^2 \exp((r-1)\xi)\,dx .
$$
令 $a\theta\le\pi$。因 $H\theta\le2\pi/p$，有 $\log |T|^{-2}\ge0.4\omega\theta^2$，用 $\theta\le\pi/1.8,\ \operatorname{sinc}^2(H\theta/2)\ge0.999$ 及 (3) 即得。连续页式 (9) 仅使用 $|z_1|\le1$，仍给
$$
 \sigma-\Re S\ge e(1-d^2)(1-\Re z_1)\ge 2e(1-d^2)L\theta^2/\pi^2 .
$$
结合 $V\le\omega+eL$，有 $(r-1)\xi\le-0.17x^2$。

对 $a\theta\ge\pi$ 分两组。

* $a\le12$ 且 $H\theta\le0.1$，取 $w=0.999\theta\sqrt r$，(3) 保证适用 $g_1$。若 $a\theta\le3\pi/2$，则 $\Re z_1\le0$。事实上 $\Im T\ge0$ 且 $\Re T\ge0$，后者由 $\cos(H\theta)\ge1-H^2\theta^2/2\ge\exp(-H)$ 可知，因为 $H\le0.0024,\ \theta\le3\pi/(2\cdot1.8)$。由 $V\le1+y/2$ 得 $V^{3/2}\exp(-(r-1)\sigma)\le1$，这一段用 $w\ge3.9$。若 $a\theta\ge3\pi/2$，则 $w\ge5.85,\ w\ge1.8\sqrt V$，用 (10) 最后两行。
* $a\ge12$ 时改用 $w=0.63\theta\sqrt{r\omega}$，整弧上 $\operatorname{sinc}(H\theta/2)\ge2/\pi$。由 (11)，只要 $a\theta\ge\pi$，就有 $w>5.85,\ x/w=\sqrt{V/\omega}/0.63\le w/1.5$。这一组无需判断 $\Re z_1$ 的符号。

余下 $a\le12,\ H\theta>0.1$ 的弧用 $w=\theta\sqrt r/2$，有 $w>20\sqrt r>200$，$x/w=2\sqrt V$，$V\le12.5$。其贡献小于 $400\int_{200}^\infty w^2g_1(w)dw<10^{-100}$。下节中同一弧的次根模积分乘 $r$ 后也满足此界，用 $r\le w^2$ 即可。

综上，在 $x\ge7$ 上
$$
 \begin{aligned}
 \int x^2\exp((r-1)\xi)\,dx
 &\le\int_7^\infty x^2\exp(-0.17x^2)dx+10^{-100}\\
 &\quad +0.999^{-3}\left(\int_{3.9}^\infty w^2g_1(w)dw+
         1.5^{-3}\int_{5.85}^\infty w^5g_1(w)dw\right)<0.011 .
 \end{aligned}
$$
第一、二个含平方的积分把平方放大为立方除以左端点，随后直接积分。由 $|A|\exp(|\xi|)\le1.12\exp((r-1)\xi)$ 与 $|1-\cosh\Psi|\le|\Psi|^2\exp(|\xi|)/2$，$Z,\Delta$ 的余弧模分别小于 $1.12\cdot0.011/49$ 和 $1.12\cdot1.6^2\cdot0.011/2$。得到 (8) 的前两项。

## 7　次根的模积分

取 $\alpha_*$ 为[连续中段](07-derivative-middle.md)第 6 节同一表中的切点，$a\ge12$ 时取 $\alpha_*=2.1$。同该节，令 $f=1+\min(\cos\alpha_*,1.12\cos\alpha_*)$。由 Jensen 不等式和 $|\Re S|\le\sigma$，对 $i=r-1,r,r+1$ 均有
$$
  |A^-_i|\le1.12\,|T|^{r-1}
  \begin{cases}
    \exp(-fy),&\theta\sqrt L\le\alpha_*,\\
    1,&\theta\sqrt L>\alpha_* .
  \end{cases}
$$
这里仅使用单格特征函数的二阶矩和 $B/e\le1.12$，不需要单格测度有密度。

**$a\le12$。** 除去上节已处理的 $H\theta>0.1$，仍用 $w=0.999\theta\sqrt r$。内段模积分至多
$$
 1.122\cdot1.28\sqrt{1+y/2}\exp(-fy)\le E.
$$
用到 $2U/y\le2.15/\phi$，$f-2.15/\phi>0.36$，以及 $1.122\cdot1.28\sqrt2<\exp(0.72)$。外段从 $w_0=0.999\alpha_*\sqrt{r/L}$ 开始，贡献至多
$$
            H_1(w_0,V)=
         1.122\sqrt V\,\frac{124}{120w_0}(1+w_0^2/124)^{-60}.
$$
按连续页的表记 $[A_1,A_2],\ L_*=(A_2-1)^2+1,\ R_0$。因 $b\le b_c,\ c\le1-\phi^{-2}$，仍有 $L\le L_*$。由 $V\le1+e+bG_0$ 及 (3)，可取 $V_*=12.5$。

* $r\ge R_0$ 时，$W=0.999\alpha_*\sqrt{R_0/L_*}>4$，$rH_1(w_0,V)\le R_0H_1(W,V_*)<0.07$。
* $r<R_0$ 时必有 $A_1\ge6$。取 $r_0=124$，在 $A_1\ge9$ 时改用 $\max(124,\exp(0.9998A_1)/46)$。由 $b\ge a-G_0$ 及 $G_0\le1+H$，(11) 中 $h^2\le46\exp(-0.9998a)$ 一项从 $a=9$ 已成立。取 $W=0.999\alpha_*\sqrt{r_0/L_*}$，$G_*=1.0013,\ g_*=0.9987$。则
  $$
  \frac{H_1(w_0,V)}{E}\le
   H_1(W,V_*)\exp\!\left(\frac{2(R_0+2)G_*}
           {g_*\phi(A_1)\sqrt{(A_1-G_*)^2-G_*^2}}\right)<0.07 .
  $$

其中 $\phi(A_1)=\sinh(A_1)/A_1$。两组右端最大值分别小于 $0.059$ 和 $0.045$，见[运行记录](verification/mid_finite.txt)。加回远弧后即得 (8)。

**$a\ge12$。** 取 $w=0.63\theta\sqrt{r\omega}$。由 (11) 得 $V/\omega\le1+0.05y$。又
$$
 g\phi\ge0.499\exp(0.9998a)/a,\qquad
 y\ge g\phi\sqrt{1-e^2}/20>100,\qquad
 2U/y<0.001,\qquad f>0.43 .
$$
因此内段模积分至多 $(1.12/0.63)\cdot1.28\sqrt{1+0.05y}\exp(-fy)< E$。外段用
$$
 r_0=\exp(0.9998a)/46,\qquad W=1.3\sqrt{\exp(0.9996a)/46}/a>6 .
$$
下端 $w_0=0.63\alpha_*\sqrt{r\omega/L}\ge W\sqrt{r/r_0}$。将外段积分乘以 $r$，与前面同样地用单调性放大到
$$
      r_0\,\frac{1.12}{0.63}
       \sqrt{1.2a\exp(0.0004a)}\,
       \frac{124}{120W}(1+W^2/124)^{-60}<0.001 .
$$
只需在 12 处代入，因为右侧表达式的对数导数为
$$
      0.5002+\frac{3}{2a}
             -60\frac{W^2}{124+W^2}(0.9996-2/a)<0.
$$
这完成了 (8) 的最后一项，定理得证。

## 8　复算

~~~sh
python -B -E -S -X utf8 mid_finite.py
~~~

[程序](mid_finite.py)使用整数和有理数，导入[连续中段程序](two_derivative_middle.py)中的基础函数做有方向的指数、余弦、平方根及双曲函数估计。格点核、参数表、积分和余弧单独核验，不读取已有运行记录。本文没有声称模式长度起点 10000 最优。

**第二种核验。** [补充脚本](mid_finite_cross.py)用 python-flint 0.9 的 Arb 区间算术，在有限 $a$ 段对参数自适应二分，主弧用 4096 个等宽区间，次根切点随 $a$ 盒左端变化。加入余弧后仍有 $1.141<Z<1.439$ 和 $\Delta>0.279$。与[连续页的交叉检查](07-derivative-middle.md)一样，这一部分检查有限区间的常数。无界 $a$ 的单调估计见正文。

脚本还在 $p=10000$、$k\in\{124,125\}$、$u\in\{r/2,3r/4\}$、$\lambda\in\{200,100k^2\}$ 的四个方向上逐行比较。左侧用[原始行的容斥公式](03-recovery-finite.md)计算整数 $b_{n,k+q}$，按第 4 节显式因子归一。另一侧对两根积分用 $J=2(N+1)$ 个等角节点的离散傅里叶和。实际只取近原点的节点。若 $x_0=\exp(-H)$，用 $F$ 表示对应非负生成函数，$B_0=L_0^{l+1}\xi_+^i(\exp\sigma+\rho)/(2\cosh\sigma)$，则负向混叠没有支撑，正向混叠之和至多
$$
 \frac{\pi\sqrt{rV}}{H B_0}\,x_0^{(N+1+J)/2} F(\sqrt{x_0}).
$$
这是把各项的半次幂权重移到半径 $\sqrt{x_0}$ 后求和。截断节点的总误差至多 $2.24\pi\sqrt{rV}\,|T|^{r-1}/H$，其中 $|T|$ 取首个遗漏节点的值，由它在正半弧上递减及两根模界即得。用 208 位区间算术复算的 96 个行值，归一化后两法的差均小于 $10^{-18}$，见[记录](verification/mid_finite_cross.txt)。此项只检验所列参数的移位、前缀和符号。

~~~sh
python -B -E -S -X utf8 mid_finite_cross.py /path/to/python-flint-parent
~~~

末项为包含 flint 包的目录。主证明的有理核验不需要这个包。
