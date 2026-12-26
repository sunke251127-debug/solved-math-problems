# 固定得分截断、让最短模式任意增大时的安全集

[模型](03-window-full.md) · [已知的前段](03-single.md) · [全轴有限归约](03-all-axis.md) · [大截断定理](03-return-fixed.md) · [后续综合定理](07-finite.md)

以下 $K\ge116$ **固定**，允许 $P$ 任意大。$K\le115$ 的大 $P$ 情形已有[全轴定理](03-recovery.md)。设 $j=K+\mathbf1_{2\mid K}$，$\Lambda=z/P^2$，用 $D=D_K(\Lambda)$ 表示[单截断基准](03-single.md)。把 $\Gamma_{P,K}<D$ 称为失效。用 $b(P,K)$ 表示安全集的连通分支数，孤立点也计一个。

## 1　结论与范围

**定理 1。** 给定 $K$，可计算整数 $P_0,J,U$，$U>200$，使 $P\ge P_0$ 时有以下结论。

1. $\Lambda\ge U$ 全部安全。对 $200\le\Lambda\le U$，要决定是否失效，只须检验四方向上的
   $$
      K\le k\le J,\qquad P\le p\le P\sqrt{U/70},\qquad 1\le u=(n-\epsilon)/p\le 3r+4 .
   $$
   这里对 $p,k,n$ 仍取整数。行号 $r,s$ 和标志 $\epsilon$ 使用[方向表](03-window-full.md)。
2. 任何左端在 $200<\Lambda<U$ 的失效分支，都有**实际参数 $p=P$** 的见证。在左端该中心取等，在紧邻的右侧严格失效。
3. 因而
   $$
      b(P,K)\le 2+P\sum_{\delta}\sum_{k=K}^{J}(3r+4)(j+r+1),
      \qquad b(P,K)=O_K(P).
   $$
   其中 $\delta$ 枚举四方向。这个上界不会因有约 $P^2$ 个模式与串长的整数对而再多一个 $P$ 因子。

**定理 2。** 第 5 节给出只含有限实代数条件的检验。若系统 (8) 无解，则该 $K$ 在所有充分大的 $P$ 上恰有两个安全分支。即使 (8) 有解，若 $b(P,K)$ 随 $P$ 无界，则 (8) 还必须同时满足 (10) 的一阶、二阶退化条件。两种排除检验一旦成功，都可给出有效的 $P$ 起点和相应界。

**量词与后续使用。** 本文的目标是把固定 $K$ 的额外失效分支归约到排除检验 (8)。单用定理 1，结合[大截断定理](03-return-fixed.md)和[固定参数全轴定理](03-all-axis.md)，已有绝对常数 $C$ 使 $b(P,K)\le CP$。确实，设 $K_0$ 为大截断定理的绝对起点，对 $116\le K<K_0$ 的有限多个截断逐个用定理 1，余下的有限多个参数对用固定参数全轴定理，$K\le115$ 的大 $P$ 情形用[原全轴定理](03-recovery.md)。

这个线性界只说明本步归约的作用。[后续综合定理](07-finite.md)对 $K\ge124$ 使用定理 2 及分段比较排除 (8)，而 $116\le K\le123$ 已有[八列全轴定理](07-window.md)。逐个截断所得的 $P$ 起点允许依赖 $K$。

## 2　让权重与模式一起增大

记 $w=1/p,\ \lambda=z/p^2=\Lambda(P/p)^2$。在 $a\le u\le a+1$ 的一个整数片，用以下多项式表示除以 $p^{i+l}$ 的行，其中 $i=r+d,\ l=s+d,\ d=-1,0,1$。
$$
 B_{i,l}=\sum_{b=0}^{\epsilon} w^b
  \sum_{2g+b\le i}\binom{i-b-g}g\lambda^g
  \sum_{\substack{0\le q\le i-b-2g\\ g+q\le a}}
   (-1)^q\binom{i-b-2g}q
   \frac{\prod_{\nu=0}^{i+l-b-2g-1}(u-g-q-\nu w)}
        {(i+l-b-2g)!}.                                      \tag{1}
$$
这里 $g\ge0$。这是[精确行](03-recovery-finite.md)的下降幂形式。正整数格点上，若上标不足，乘积含零。片端额外的移位项也含零。写 $B_d=B_{r+d,s+d}$，
$$
 R=B_{-1}B_1/B_0^2,\qquad G=(k+1)(1-R).
$$
$w=0$ 的函数记为 $G^0$。固定 $k$ 时，$u\ge1$ 上各行在 $w=0$ 都为正，单取 $g=0$ 用[均匀变量积分](03-discrete-grid.md)即可。

先在 $\Lambda\ge8(j+1)^2$ 上工作。[右射线估计](03-all-axis.md)给 $-D/\Lambda>2/(j+2)$，而[全权重尾界](03-all-scale.md)给 $-G/\lambda\le2C_*/k$，$C_*=2^{32786}$。故 $G\le D$ 必须有
$$
              k(p/P)^2<C_*(j+2).                            \tag{2}
$$
于是 $k,p/P$ 都有仅依赖 $K$ 的上界。以下令 $P$ 大到 $p>10(r+1)$。由[长串估计](03-window-tail.md)式 (2) 至 (4)，奇行的对数增量至多 $1.3s/(pu)<0.268/u$，偶行用该文的偶行比较。故 $u\ge3r+4$ 对任何权重均有 $G>D$。$u<1$ 由[无平移二项式](03-recovery-finite.md)严格排除。

**移动格点的最高次项。** 现在固定 $k$ 和方向，在
$1\le u\le3r+4,\ w\to0,\ \lambda\to\infty$ 上证明
$$
                 \limsup\frac{(k+1)R}{\lambda}<\frac4{j+2}.    \tag{3}
$$
极限沿合法格点作。可取收敛子列，固定 $a=\lfloor u\rfloor$。记 $T=u-a$。

若 $2a\le r$，中心 $\lambda^{a-1}$ 系数一致远离零，因 $w=0$ 时其均匀变量积分的自变量 $u-a+1\ge1$。三行中 $g<a$ 的系数一致有界。写 $d_0=r+s-2a\ge s$。$g=a$ 的系数中只有 $q=0$，在第 $d$ 行至多为 $C_1 T^{d_0+2d}$。这里使用 $0\le\prod_{\nu<h}(T-\nu w)\le T^h$ 在格点成立，$b=1$ 的项在 $T>0$ 时另用 $w\le T$。当 $T\ge 2(d_0+2)w$ 时，中心该系数还至少为 $c_1 T^{d_0}$。所以
$$
 \frac R\lambda\le
 \frac{C_2(1+\lambda T^{d_0-2})(1+\lambda T^{d_0+2})}
      {\lambda(1+\lambda T^{d_0})^2}=o(1).
$$
确实 $T$ 离零有界时这是 $O(1/\lambda)$，而 $T\to0$ 时是 $O(1/\lambda+T^{d_0-2})$。当 $T<2(d_0+2)w$，若右行的 $g=a$ 系数非零，则 $T/w\ge d_0+2-\epsilon$，中心下界仍成立，只需改小 $c_1$，因为 $T/w$ 只有有限种此类整数值。若该右行系数为零，直接用 $C_3(1/\lambda+T^{d_0-2})$。

若 $2a>r$，各行最高可能次数 $\lfloor(r+d)/2\rfloor$ 的系数均有界，中心的最高系数还有正下界。偶数 $r$ 直接给 $R/\lambda\to0$。奇数 $r=2m+1$ 时令 $x=u-m\ge1$。由 (1) 在 $w=0$ 的三个最高系数得
$$
 \frac R\lambda=
 \frac{s(s+1)}{(m+1)^2}
 \frac{x^{s-1}(x-1)^{s+1}}{(x^{s+1}-(x-1)^{s+1})^2}+o(1).
$$
$x=1$ 时主项为零。$x>1$ 时用
$\sinh((s+1)y)\ge(s+1)\sinh y$，其中 $2y=\log(x/(x-1))$，主项至多
$$
         \frac{s}{(s+1)(m+1)^2}\frac{x-1}{x}.
$$
检查 $r,s$ 的三个取法可得 $(k+1)s/((s+1)(m+1)^2)\le4/(r+2)\le4/(j+2)$，且 $x$ 有上界。这就给出 (3) 的严格余量。

由 (2) 及 $\lambda/\Lambda\le1$，结合 $-D/\Lambda\to4/(j+2)$，得到对某些整数 $P_1,U$，$P\ge P_1,\ \Lambda\ge U$ 时全无 $G\le D$。**有效性**可直接由 (1) 和实闭域判定实现。枚举增大的 $P_1,U$，把 $P/p$ 放大到 (2) 允许的闭实区间，$0<w\le1/P_1$。在 $2a\le r$ 的片，离节点至少 $2(d_0+2)w$ 的部分使用实数 $T$，其余逐个列出 $T=iw$ 的有限整数 $i$。在 $2a>r$ 的片可用全部实 $T$，因为最高系数的极限与下界论证仍成立。检验中心正且 $G>D$。上述证明在这些放大域上逐字成立，故必终止。这里特意保留了紧靠节点的格点条件，任意实数上的下降幂未必非负。

## 3　紧权重区间的列数可以统一截断

设 $200\le\Lambda\le U$。若 $\lambda\le70.125$，用[首段前的严格界](03-single.md)及 $D_k(\lambda)\ge D_K(\Lambda)$ 排除。所以 $p/P\le\sqrt{U/70}$ 足够。

**从同圆估计得到有效单侧界。** 在[二次尺度上的高列估计](03-saddle.md)第 3、4 节取 $C_0=U$，不需要该文第 5 节的低分端插值。$n>2k$ 时取鞍点 $x$ 满足 $n=k\mu(x)$，写
$$
    h=p(1-x),\qquad M=(1-x)\mu,\qquad N=(1-x)^2V,\qquad
    H=M^2/N .
$$
对每个有理 $0<\delta<1$，有可计算的 $T_\delta$，使 $kN\ge T_\delta$ 时 $G\ge(1-\delta)H$。这里既不要求 $H>1$，也不要求它已有一致正间隔。为说明量词，令 $I_i$ 是该文第 4 节三个同圆积分，$J_1=(I_{-1}+I_1)/2$。第 3 节的有效常数只依赖 $U$，代入[对称平均估计](../envelope-tail.md)第 3 节式 (5) 的证明，得到
$$
   1-\frac{J_1}{I_0}
        =\frac{M^2}{2kN}(1+E),\qquad |E|\le C(U)/\sqrt{kN}.
$$
具体地，内弧误差按该证明的六次高斯矩积分，外弧与次根的归一化误差按 $(kN)^{3/2}\exp(-c(U)kN)$ 控制。这里用了 $x\le N\le C(U)x$，半径和常数以[高列估计](03-saddle.md)第 3 节构造。把 $|E|$ 和 $M^2/(kN)$ 都压到 $\delta/4$，用 $I_{-1}I_1\le J_1^2$ 即得所述单侧界。

$kN<T_\delta$ 时 $kx<T_\delta$。充分大的 $k$ 上 $x\le1/2$，由 $\mu(0)=2,\ x\mu'=V\le C(U)x/(1-x)^2$ 积分知
$n-2k\le2C(U)T_\delta$。把 $n=2k$ 也列入。因 $p\ge P$，令 $P$ 再大于这个上界加 4。相邻三列的余量 $n-2(k+i)-\rho-d$ 都小于 $p-2$，其中 $\rho=r-k,\ d=s-k$。由[原始行](03-all-pair.md)第 1 节，任何双格或非零容斥平移都无支撑，故三行就是 $\binom n{r+s+2i}$。它们的相邻比小于 $Q_k$，所以 $G>Q_k\ge D$。$n<2k$ 无正中心。

**小 $h$ 和大 $h$。** 取 $\delta=1/(4(K+2))$。由[高列估计](03-saddle.md)第 2 节的方差公式，截断几何分布的方差至多 $p^2$，其中 $|b|\le p,\ 0\le e(1-e^2)\le1$，从而 $M\ge1,\ N\le1+2h^2$。若 $0<h\le h_0=1/(4(K+2))$，则
$$
        (1-\delta)H\ge(1-\delta)/(1+2h_0^2)>Q_K .
$$
若 $h\ge10$，用该节的 $a,B,e$，有 $a\ge1-h/(\exp h-1)>0.99,\ 0<B\le h/2$ 及 $1-e\le2Uh^2\exp(-h)/(1-\exp(-h))^2$。故
$$
     M\ge1.99,\qquad N\le2+Uh^4\exp(-h)/(1-\exp(-h))^2 .
$$
取整数 $h_1\ge10$ 使最后的附加项小于 1，之后该项只会递减，仍有 $(1-\delta)H>Q_K$。

**紧区间。** 在 $h_0\le h\le h_1$ 上，对每个有理 $\eta>0$，$p,k$ 充分大时一致有
$$
           G\ge H_\infty(h,\lambda)-\eta.                    \tag{4}
$$
这里 $H_\infty$ 是[归一化密度公式](03-density.md)第 2 节在 $v=0$ 的值。取 $p>2h_1$ 则 $N\ge x>1/2,\ M\le2+h_1/2$。令上文单侧界的 $\delta$ 更小，使 $2\delta(2+h_1/2)^2<\eta/2$，并令 $k>2T_\delta$。再由
$$
        0\le\exp(-h)-(1-h/p)^p
          \le \exp(-h)\, h^2/(2(p-h))
$$
及密度公式的分母远离零，有效地使 $|H-H_\infty|<\eta/2$。例如在 $h\ge h_0$ 时 $1-\exp(-h)\ge h_0/(1+h_0)$，所以可直接对有限次四则运算和正根传播上式的误差。这给出 (4)。

为用 (4) 排除任意大的 $k$，**仅在无穷列密度严格大于 $D$ 时才直接排除**。考虑紧参数盒
$$
            200\le\Lambda\le U,\quad 70\le\lambda\le\Lambda,
            \quad h_0\le h\le h_1 .
$$
在每一点至少有以下一种严格不等式成立。

* $H_\infty(h,\lambda)>D_K(\Lambda)$。
* 存在某个固定整数 $l\ge K$ 及有理 $1<u'<3(l+1)+4$，在方向 I 有 $G^0_l(u',\Lambda)<D_K(\Lambda)$。

证明第二种可能性时，若第一种不成立，则 $H_\infty(h,\lambda)\le D_K(\Lambda)<1$。[有界尺度内点极小值](03-phase-density.md)第 2 节表明 $\lambda$ 至少为密度阈值，且在更大的 $\Lambda$ 上，内点极小值 $\gamma(\Lambda)$ 只会更低。因此 $\gamma(\Lambda)\le D_K(\Lambda)$。即使等号成立，该节证明的方向 I 一阶修正 $\mathcal C_{\rm I}<0$ 仍给出严格的有限列违例。具体地，在 $v=0$ 及此固定 $\Lambda$ 下，对极小点 $y_*$ 用[邻列展开](03-corner.md)式 (5)，取方向 I 的 $u'=l y_*$，有
$$
       G^0_l(u',\Lambda)
        =\gamma(\Lambda)+\mathcal C_{\rm I}/l+O_\Lambda(l^{-2}).
$$
这里 $0<y_*<1$，因为极小点的参数 $t>10$ 且 $y_*=M/t\le1/2+1/t$。取一个足够大的有限 $l$，再以邻近有理数代替 $u'$ 即可。此处用的是连续密度和一阶系数，未使用大 $K$ 的全轴分类。

以上严格不等式给出开覆盖，故可取有限子覆盖及共同正余量。该步骤也有终止算法。在不断细分的有理盒上分别试证第一项，或试证枚举到的有限个有理探针中的一项，使用指数函数的有理级数包围和有理区间四则运算。求值时只需使用 (4) 中 $H_\infty$ 的显式式子和正根，分母在紧盒上远离零。探针按列和分母高度同时增大。有限子覆盖的存在保证细分最终成功。取 (4) 的误差小于共同余量，将第二项的探针换成实际 $p=P$ 并将 $P u'$ 取最近整数。由 (1) 的一致收敛，充分大的 $P$ 保留全部这些严格违例。所需 $P$ 起点还可用实闭域判定求出。

因此高列若失效，则某个有界列已经失效。把高列截断值和有限见证列号的最大值记为 $J$。再令 $P_0$ 足够大，保证 $p>10(J+2)$。第 2 节的长串和短串比较适用于全部保留列。由此证明定理 1 第 1 项。这个推理只需保留失效判据，不需要对失效区内的实际最优位置作任何额外假设。

## 4　失效分支从哪里开始

**密度的统一上界。** 只要 $P\ge381289,\ \Lambda\ge200$，就有 $\Gamma_{P,K}<0.891375$。取 $p=\lceil P\sqrt{\Lambda/200}\rceil$，则 $200/(1+1/P)^2\le\lambda\le200$。在[密度公式](03-density.md)第 2 节取 $h=13.173$。置
$$
 x=1-hw,\quad R_0=x^p,\quad Y=R_0/(1-R_0)^2,\quad
 a=1-\frac{h R_0}{1-R_0},\quad B=h/2-a,\quad
 e=(1+4\lambda h^2Y/x^2)^{-1/2}.
$$
将 $0\le w=1/p\le1/381289$ 等分成 32 个区间 $[w_0,w_1]$，各记 $x_0=1-hw_1,\ x_1=1-hw_0$。对数级数给出
$$
 \exp(-h)\left(1-\frac{h^2 w_1}{2x_0}\right)
 \le R_0\le\frac{\exp(-h)}{1+h^2w_0/2}.
$$
按单调性代入求 $a,B,Y,e$ 的上下界，下标 0、1 分别表示下界和上界。在每片有 $e_0>3/5,\ x_0>h^2Y_1$。因 $e(1-e^2)$ 在此递减，
$$
 H=\frac{(1+a+B(1-e))^2}
         {x+e(x-h^2Y)+B^2e(1-e^2)}
 \le \frac{(1+a_1+B_1(1-e_0))^2}
          {x_0+e_0(x_0-h^2Y_1)+B_0^2e_1(1-e_1^2)}
 <0.891375 .
$$
最后一步由[分数程序](two_structure.py)逐片核对。在这个固定模式和权重下使列号趋于无穷即可。

**奇列参考的斜率。** 对所有奇数 $j\ge117$，将 $O_j$ 的模式参数归一为 1，记 $y=\log\Lambda$。有
$$
 O_j''(\Lambda)<0\quad(\Lambda>0),\qquad
 O_j(\Lambda)\le0.8914\quad\Longrightarrow\quad
 O_j-\partial_yO_j>1.313 .                                    \tag{5a}
$$
令 $m=j+1,\ A=m/(m+1)-O_j$。递推的两根公式给出
$C_j(1,\Lambda)=\prod_{h=1}^{(j-1)/2}(1+4\Lambda\cos^2(h\pi/m))$，可对各负根直接代入核对。因此 $A$ 是正数乘 $\Lambda\prod_h(1+c_h/\Lambda)^{-2}$，其中 $c_h=1/(4\cos^2(h\pi/m))$。记 $S_i=2\sum_h(c_h/(\Lambda+c_h))^i$。对数微分得
$$
       \partial_y A=A(1+S_1),\qquad
       \Lambda^2 A''=A(S_1^2+S_2)>0 .
$$
故 $O_j-\partial_y O_j$ 随 $\Lambda$ 严格递增，只需检查 $O_j=0.8914$ 的唯一一点。取 $\sigma=\operatorname{arsinh}(1/(2\sqrt\Lambda))$，$b=\tanh\sigma$。由[奇列参考的两根式](03-return.md)，在此点
$$
 \sinh(m\sigma)=\frac{m\cosh\sigma}{\sqrt{0.1086m-0.8914}},
 \qquad
 \partial_y A=A\big(m b\coth(m\sigma)-b^2\big).
$$
因 $m/\sqrt{0.1086m-0.8914}$ 在 $m\ge118$ 递增，故 $2\sinh(m\sigma)>68.1>\exp(4.22)$。另一方面 $\operatorname{arsinh}t\le\log(1+2t)$ 给
$m\sigma\le\sigma+\log(7\sqrt m)$，且 $\log(7\sqrt m)<(m-1)/25$，只须在 118 比较函数值，再比较导数。于是 $m\sigma>4.22,\ \sigma<1/25$。利用 $b\ge\sigma-\sigma^3/3$，
$$
  O_j-\partial_yO_j>
  0.8914+\left(\frac{118}{119}-0.8914\right)
  \left(4.22(1-1/1875)-1/625\right)>1.313 .
$$
[有理常数核验](two_structure.py)将以上指数函数展开至 80 阶，用几何级数界尾。

**额外左端的必要条件。**

设 $\Lambda_*$ 是 $200$ 右侧一个失效分支的左端。由第 3 节的有限表，某个中心在 $\Lambda_*$ 取等，在右侧一个邻域严格低于基准。于是
$$
         D_K(\Lambda_*)<0.8914,\qquad
         \partial_\Lambda(G-D_K)(\Lambda_*)\le0.               \tag{5}
$$
因 $Q_K>0.8914$，此处 $D_K=O_j$。由 (5a)，
$$
      G-\partial_yG>1.313,\qquad
      \partial_\Lambda G\le O_j'(\Lambda_*)<-0.421/U .
$$
这里 $\partial_y$ 保持中心的 $n,p,k$ 及起点 $P$ 不动。以下取 $c=0.421/U$。

**排除 $p>P$。** 对第 3 节的有限个 $k$，在 $1/2\le u\le3r+5,\ 70\le\lambda\le U+1$ 上，(1) 给出
$$
 G(u,\lambda,w)=G^0(u,\lambda)+wG^1(u,\lambda)+O(w^2)
$$
以及关于 $u,\lambda$ 的逐片微分式。其中 $G^0$ 至少二次连续可微，$G^1$ 至少一次连续可微。这是因为相邻片在 $w=0$ 处的截断幂次数至少 $s-1$，足够容纳这些导数。全局统一余量和导数界都可在有限片上用有理数包围。邻近一个整数节点时，两片的低阶系数仍按相同的 Taylor 界比较。

在取等中心的两个长度邻居 $u\pm w$ 都有 $G\ge D_K$，故
$$
                  |G^0_u|=O(w),\qquad |G_u|=O(w).           \tag{6}
$$
由 (5) 又有 $G_\lambda\le-c$，因为 $\partial_\Lambda G=(P/p)^2G_\lambda$。若 $p>P$，在 $p-1$ 的格上将 $(p-1)u$ 取最近整数，得到新坐标 $u'=u+O(w)$、$\lambda'=\lambda+2\lambda w+O(w^2)$、$w'=w+O(w^2)$。于是
$$
       G(u',\lambda',w')-G(u,\lambda,w)
          =2\lambda w G_\lambda(u,\lambda,w)+O(w^2)<0 .
$$
这与左端安全矛盾。故 $p=P$。

每个这样的左端都是某个 $p=P$ 中心的 $G-O_j$ 清分母后的零点。由 (1) 对权重的次数，该多项式次数至多 $j+r+1$。它在紧邻的右侧严格负，故不恒为零。每列只有至多 $(3r+4)P$ 个格点。[前段定理](03-single.md)保证 $[0,200]$ 只开始一个失效分支，第 2 节保证右侧最终恢复。每个多出的失效分支增加一个安全分支，包括两次失效恰被一个安全点隔开的情形。这证明定理 1 的其余两项。

## 5　从大量分支提取退化方程

今后只看 $p=P$，写 $v=1/P$，在每个闭片用 (1) 定义有理函数
$$
            f(u,\Lambda,v)=G(u,\Lambda,v)-O_j(\Lambda).
$$
这里 $O_j$ 的模式参数归一为 1。在 $v=0$ 使用连续模型。定义 $\mathscr L$ 为 $200\le\Lambda\le U$ 中同时满足以下实代数条件的点，第二行对全部所列参数成立。
$$
 \begin{split}
    O_j(\Lambda)&\le0.8914,\\
    G^0_{k,\delta}(t,\lambda)&\ge O_j(\Lambda)
       \quad \left(
        \begin{array}{l}
        K\le k\le J,\ \delta\text{ 为四方向},\\
        1\le t\le3r+4,\quad 70\le\lambda\le\Lambda
        \end{array}
       \right).
 \end{split}                                                    \tag{7}
$$
括号内 $k,\delta$ 仍是有限枚举，$t,\lambda$ 取实数。把第二行右侧改为 $O_j(\Lambda)-Av$ 得 $\mathscr L_v$，其中 $A$ 是可取足够大的固定有效常数。第 4 节所考察的左端都在 $\mathscr L_v$ 里。事实上，对每一个 $\lambda\le\Lambda$，取 $p'=\lceil P\sqrt{\Lambda/\lambda}\rceil$ 并把 $p't$ 取最近整数。实际归一化权重和长度分别为 $\lambda+O(v),t+O(v)$，由 (1) 的一致界及左端安全即得。必要时把第 4 节导数盒的权重下端从 70 放宽至 69。

**两段判据。** 检验在某个保留列、方向和闭片上能否有
$$
     \Lambda\in\mathscr L,\quad 1\le u\le3r+4,\qquad
     f=0,\quad f_u=0,\quad f_{uu}\ge0,\quad f_\Lambda\le0
     \qquad(v=0).                                               \tag{8}
$$
由 (5a)，(8) 自动要求 $G^0-\Lambda\,\partial_\Lambda G^0>1.313$。这给出一个无须先求奇列参考根的排除办法。

若无解，则充分大的 $P$ 全部只有两个安全分支。确实，沿任何 $P\to\infty$ 的额外左端序列，(5) 至 (7) 取极限即得 (8)。二阶号可由左右格点二阶差分得到，或由 (7) 的同列同权重比较得到。$u=1$ 和 $u=3r+4$ 在连续极限已有严格余量，见[连续比较](03-grid.md)第 1、2 节。所有取极限前的必要条件都能写成实代数条件，包括 (6) 用 $|f_u|\le Av$、二阶差分用 $f_{uu}\ge-Av$。后一界在跨片时也成立，因新加的下降幂总阶至少为 $s-1$，在节点的 $v$ 邻域是 $O(v^{s-1})$。故 (8) 无解时，可枚举 $P_0$ 用量词消去排除 $0<v\le1/P_0$ 上的这些必要条件。

**有界分支数判据。** 设
$$
     H=\operatorname{Hess}_{u,\Lambda} f,\qquad
     \widehat H=\operatorname{Hess}_{u,\Lambda,v} f .             \tag{9}
$$
如果 $b(P,K)$ 随 $P$ 无界，(8) 的某个解必须同时满足
$$
 \boxed{\quad
     f_\Lambda=f_v=0,\qquad
     H\succeq0,\qquad \det H=\det\widehat H=0 .
 \quad}                                                        \tag{10}
$$
因而无解是一个只涉及 $K$ 的有效充分条件。下文证明这个较强判据。

### 5.1　斜率较大的左端只能贡献有界多个分支

取有理数 $M\ge1$ 大于 $|f_{\Lambda\Lambda}|$ 的统一界，导数盒沿权重右移外扩 1。增大 $A$ 以包含 (6) 等全部常数。取固定 $B$ 使 $B^2>2AM$。考察一个片中的半代数集合
$$
                  f=0,\qquad |f_u|\le Av,\qquad f_\Lambda<-Bv .
$$
沿 $u$ 分解为有限个光滑图 $\Lambda=\psi(u)$ 与有限个点，图和点的数目有独立于小正 $v$ 的界。这是以 $v,u,\Lambda$ 为变量次序的柱形代数分解，也可在 $f_\Lambda\ne0$ 处分解实根图后按其余多项式的符号细分。每张图有 $|\psi'|\le A/B$，在该根右侧长 $Bv/M$ 的开区间内 $f<0$。对满足 $O_j(\psi)\le0.8914$ 的根，右侧仍为奇列参考。

在分解前加入 $O_j(\Lambda)\le0.8914$ 和 $200\le\Lambda\le U$，以便整张图上都有此前提。取属于同一张图的所有长度格点 $u=Nv$。相邻点的根相距至多 $Av/B<Bv/M$，故它们右侧的失效区间首尾相交。即使中间有些根本身并非分支端点，这些开区间也都是真正的失效权重。每张图至多贡献一个失效分支，孤立的图点也至多一个。斜率限制因此可收紧为
$$
                 |f_u|\le Av,\qquad |f_\Lambda|\le Bv.          \tag{11}
$$
同样，对任意固定 $\delta>0$，$f_{\Lambda\Lambda}<-\delta$ 的左端右侧有固定正长度的一段失效，由三阶导数的统一界即得。这类左端数也一致有界。

### 5.2　近驻点的格距导数也必须消失

考虑 $f=0$、(11) 和前述取极限前的实代数条件。任何 $v\downarrow0$ 的极限点都满足 $f_v=0$。否则在一个小闭有理盒上有 $|f_v|\ge c>0$，并且有任意小的正 $v$ 满足这些条件。半代数投影和选取给出一条定义在 $0<v<v_0$ 上的有界光滑半代数曲线 $(u(v),\Lambda(v))$。此处只需对柱形分解的一个胞腔，依次在两个界函数间取中点或在图上取值，再缩小区间避开有限个分段点。

每个有界的一元光滑半代数函数 $a(v)$ 都满足 $va'(v)\to0$。因为 $va'(v)$ 分段单调，若极限非零或无界，$a'$ 最终定号且绝对值至少为 $c/v$，积分即矛盾。对 $f=0$ 微分得
$$
              f_v=-f_u u'(v)-f_\Lambda\Lambda'(v)=o(1),
$$
也矛盾。因此 $f_v=0$ 必须成立。

### 5.3　两种非退化情形的长度投影都只有格距量级

若 $\det H\ne0$，由局部逆函数定理，(11) 在这个极限点的小邻域内给出
$|u-u_0|+|\Lambda-\Lambda_0|=O(v)$，每个 $P$ 只有有界多个长度格点。

若 $\det H=0$ 而 $\det\widehat H\ne0$，则 $H$ 秩一。平移极限点并在线性坐标 $(x,t)$ 中使 $x$ 沿非零特征方向，$t$ 沿核方向。由 $f_x=0$ 解出解析图 $x=\phi(t,v)$。记
$$
        h(t,v)=f(\phi(t,v),t,v),\quad
        h_0(t)=h(t,0),\quad h_1(t)=h_v(t,0).
$$
由 (11) 有 $|x-\phi(t,v)|=O(v)$，再由 $f=0$ 有 $|h(t,v)|=O(v^2)$。在原点，$h_0$ 的常数、一次、二次项全为零，$h_1(0)=0$。又因 $f_{xt}=0$，
$$
    \det\widehat H=-f_{xx} f_{tv}^2\ne0,\qquad h_1'(0)=f_{tv}\ne0
$$
（行列式在正交坐标下写出）。故
$$
                  |h_0(t)+v h_1(t)|\le C v^2.                \tag{12}
$$
若 $h_0$ 恒零，则 $|t|=O(v)$。否则设 $h_0$ 的首个非零项为 $a t^m$，$m\ge3$。除去 $|t|\le C_0 v$ 后，可取 $C_0$ 充分大，使 (12) 蕴含
$$
         |q(t)-v|\le C'v^2/|t|\le v/2,\qquad
          q(t)=-h_0(t)/h_1(t).
$$
于是 $|t|\asymp v^{1/(m-1)}$，且在两侧各自的这个范围内 $q'$ 定号并有 $|q'|\asymp v/|t|$。中值定理给出两侧各自的 $t$ 投影直径至多 $C''v$。由于 $\phi$ 的导数有界，投回 $u$ 坐标仍只有有界多个长 $O(v)$ 的区间。这证明了第二种情形。

若 (8)、(10) 无共同解，由紧性可先取一个有效有理 $\delta>0$，使把 (10) 中的半正定换为 $f_{\Lambda\Lambda}\ge-\delta$ 后仍无解。这里用到 $f_{uu}\ge0,\ \det H=0$。由第 5.1 节可只看 $f_{\Lambda\Lambda}\ge-\delta$ 的近驻点。全部极限点都落在第 5.3 节的两种情形中，有限子覆盖与每个格点的根数界给出统一有限分支数。

最后这个界也可有效求出。在每片的上述实代数条件中投影到 $(v,u)$，枚举整数 $M_0,P_0$，要求 $0<v\le1/P_0$ 时所有 $u$ 纤维都可由 $M_0$ 个长 $M_0v$ 的区间覆盖。该条件由实闭域判定，前述证明给出终止性。结合第 5.1 节图数和固定单中心的根数界，即得结果。对 $P<P_0$，逐一使用[全轴算法](03-all-axis.md)。

## 6　不展开格距多项式的一阶恒等式

用 $y=\log\Lambda$，所有下式在 $p=P,\ v=0$ 计算。记 $F_{i,l}=B_{i,l}|_{v=0}$，并对 $d=-1,0,1$ 置
$$
 \beta_d=\partial_u\log F_{r+d,s+d},\qquad
 \mu_d=\partial_y\log F_{r+d,s+d},\qquad
 \gamma_d=\frac{F_{r+d-1,s+d}}{F_{r+d,s+d}},\qquad
 \Delta a=a_{-1}+a_1-2a_0 .
$$
在 $G_u=0$ 的点有
$$
 \boxed{\quad
 G_v=G_{uy}+\beta_0G_y+
 (k+1)R\left[
 (\beta_1-\beta_{-1})\left(1-\frac{\mu_1-\mu_{-1}}2\right)
 -\epsilon\Delta\gamma
 \right].
 \quad}                                                       \tag{13}
$$
这可把 (10) 中的格距条件改写为仅用连续各行的等式。

事实上由 (1) 的下降幂一次项，
$$
 \left.\partial_v B_{i,l}\right|_{v=0}
   =-\frac{i+l-1}{2}\partial_u F_{i,l}
       +\partial_{uy}F_{i,l}+\epsilon F_{i-1,l}.
$$
对三行除以自身并取 $\Delta$，使用 $\Delta\beta=0$ 及
$\Delta(\beta\mu)=\beta_0\Delta\mu+
(\beta_1-\beta_{-1})(\mu_1-\mu_{-1})/2$。又 $G_y=-(k+1)R\Delta\mu$，$R_u=0$，即得 (13)。在退化候选处还必须有 $G_y=\partial_y O_j$，$G_{uy}^2=G_{uu}(G_{yy}-\partial_{yy}O_j)$。这些等式给出额外的逐行检验，不预设 $\beta_d$ 或 $\mu_d$ 对列号的单调性。

**消去混合导数。** 在 $i=r+d,\ l=s+d$ 时写
$$
      a_d=\frac{(i-\partial_y)F_{i-1,l}(u-1,\Lambda)}
                      {F_{i,l}(u,\Lambda)} .
$$
这里的微分算子仅作用于分子中的连续行。对 (1) 在 $v=0$ 的每个截断幂，用 $u=(u-g-q)+g+q$ 以及 $q\binom{i-2g}q=(i-2g)\binom{i-2g-1}{q-1}$，得到
$$
 u\partial_u F_{i,l}
     =(i+l-2\partial_y)F_{i,l}+\partial_{uy}F_{i,l}
           -(i-\partial_y)F_{i-1,l}(u-1,\Lambda).
$$
其中 $(i-2g)\binom{i-g}g=(i-g)\binom{i-1-g}g$，最末项的第二下标仍是 $l$。代回上面 $\partial_v B_{i,l}$ 的表达式，就有无需驻点假设的恒等式
$$
 \boxed{\quad
 G_v=2G_y+\left(u-\frac{r+s-1}{2}\right)G_u
      +(k+1)R(\beta_1-\beta_{-1}-\Delta a-\epsilon\Delta\gamma).
 \quad}                                                        \tag{14}
$$
在 (8)、(10) 的共同解处，最后一项必须恰好等于 $-2\partial_y O_j>0$。

[整数实现](two_structure.py)以不同分母的有理坐标对 (14) 及两个单行恒等式作[精确交叉检查](verification/two_structure.txt)，包括整数分片节点。四方向合计 40 个三行组，检验实现用，证明依据仍为上面的逐项恒等式。

~~~sh
python -B -E -S -X utf8 two_structure.py
~~~

**检验的用途。** 式 (13)、(14) 给出退化条件 (10) 的辅助检查。[后续综合定理](07-finite.md)直接排除较弱的必要条件 (8)，无需先控制单个中心对下包络贡献的根数。逐个固定 $K$ 的实代数检验与确定一个可执行的绝对 $K_0$ 是不同的问题。本文不作优先权认定。
