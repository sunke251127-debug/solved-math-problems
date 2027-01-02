# 三位起点的支撑端，实际模式参数 4 至 9

2026-12-21 · [全轴结论](15-axis.md) · [中间长度](15-body.md) · [整数系数](two_tip_poly.py) · [实弧区间核](two_tip_edge.cpp) · [分组](two_tip_edge.py) · [有理常数](axis_tip.py)

沿用[原始四方向](03-window-full.md)，令 $r=k+\rho,\ s=k+\delta,\ n'=n-\rho-\delta,\ l=n'-2k$。本页取
$$
          4\le p\le9,\qquad k\ge352,\qquad 1\le z\le\min(1\,187\,500,1.015k).
$$
若相邻列均正且 $\mu(x)=n'/k$ 在 $0<x\le0.16$ 有解，则 $G>1$。这里 $\mu$ 是[中间长度式 (2)](15-body.md)的均值，$x$ 是取系数的半径。若邻列有零，直接用 $G=k+1$。

## 1　小整数偏移

有 $l\ge2$。在 $p=4,5,6\ldots9$ 时分别将 $l\le60,14,12$ 单独检验。以 $(u)_a$ 记下降幂，$F=(l+2)!$。行偏移 $i=-1,0,1$，首边标记 $c=0,\ldots,\epsilon$，双格数 $g=0,\ldots,\lfloor(l-2i)/(p-2)\rfloor$。由[容斥行](finite.py)，$F b_{n,k+i}$ 是以下各项之和。
$$
 \begin{gathered}
 d=l-2i-\epsilon+c-(p-2)g-pa,\qquad a\ge0,\ d\ge0,\\
 \frac{(-1)^a F z^g}{g!a!d!}
 (k+\rho+i-c-g)_g(k+\rho+i-c-2g)_a
 (2k+\rho+\delta+2i-c-2g+d)_d .
 \end{gathered}
$$
这里 $a$ 是容斥中扣除的超长单格数。$g+a+d\le l+2$，各分母整除 $F$，且 $k\ge352$ 使 $a+2g+c\le k+\rho+i$。

写三行为 $A,B,C$。以 $k=352+u$ 代入 $kB^2-(k+1)AC$，优先检查其关于 $u,z$ 的系数全非负，常数严格正。其余用 $z=203k y/(200(1+y))$，乘上 $(200(1+y))^{\lfloor 2l/(p-2)\rfloor}$。检验关于 $u,y$ 的系数全非负，且各次 $y$ 的常数系数严格正。最高次项还给出 $z=1.015k$ 的严格性。[记录](verification/two_tip_poly.txt)含全部 464 组。

## 2　鞍点和两个坐标

现在 $l$ 超过第 1 节的界。设 $y=1-x,\ S=1+\cdots+x^{p-1}$，$J$ 在 $0,\ldots,p-1$ 取值，概率为 $x^j/S$。记
$$
 a=(p-2)/2,\quad b=a-\mathbb E J,\quad
 e=(1+4zx^{p-2}/S^2)^{-1/2},\quad d=(1-e^2)/x,\quad h=(kx)^{-1/2}.
$$
[均值和方差公式](13-compact.md)给
$$
 \mu=2+x/y+a(1-e)+e\mathbb E J,\qquad
 m=y\mu,\quad W=1+y^2e(\operatorname{Var}(J)/x+d b^2).
$$
$\partial_{\log x}\mu=xW/y^2$。本节 $m$ 只表示缩放均值。若 $kx\le4$，由 $\mathbb E J\le x/y,\ 1-e\le2zx^{p-2}$ 有
$$
             l=k(\mu-2)\le 8/0.84+1.015(p-2)16(4/352)^{p-4}
$$
小于第 1 节之后的最小 $l$。因此 $h<1/2$。当 $k\ge10^{18}$ 可直接用[有界权重定理](13-compact.md)的 $n/k<10^5$ 一段给 $G>1$，此处 $\mu\le2/0.84+3.5$。

余下 $k<10^{18}$，所以 $2^{-30}<h<1/2$。在 $e\ge3/4$ 使用 $d\in[0,4096]$，因为 $d\le\min(1/x,4Zx)\le2\sqrt Z$，$Z=1\,187\,500$。在 $e\le3/4$ 使用 $e$ 本身，这时 $x>0.0002$。两种盒子都用
$$
      S^2d\le4Z x^{p-3}e^2,\qquad
      S^2d h^2\le4.06 x^{p-4}e^2,\qquad xh^2=1/k\le1/352 .          \tag{1}
$$
代码中的 $4.061$ 略作外扩。取 $x$ 的下端为零时，计算 $\mathbb E J/x,\mathbb E J^2/x$ 用取消首因子的多项式。核内要求 $I=xW/m^2<0.96$，不满足就细分。两个坐标中始终有 $W<250^2$，因为 $d\le5001,\ |b|\le3.5,\ \operatorname{Var}(J)/x\le(1+x)/y^3<3$。

## 3　三行积分与支撑平移

令 $q\ge0,\ w=qh/\sqrt W,\ \theta=yw,\ E=\exp(\mathrm i\theta)$，$U=y/(1-xE),\ Q=\mathbb E(E^J)$。以下用 $D$ 表示判别式平方根，取两种符号各一份。
$$
 D^2=e^2Q^2+(1-e^2)E^{p-2},\quad G_*=(eQ+D)/(1+e),\quad
 \mathcal R=E^2 U G_*,\quad \xi=xS(1+e)/(2e),\quad
 T=(1+\xi E G_*)/(1+\xi).
$$
这里 $\xi$ 是实半径上的正根。复半径上的两根除以 $\xi$ 分别为 $E G_*$。令 $\mathcal A=U G_*/D$。把关于 $i$ 成等比的实正因子去掉后，三行 $i=-1,0,1$ 的积分为
$$
 I_i=\int_{0}^{\pi\sqrt W/(yh)}
  \Re\sum_{\pm} L_\pm\mathcal R_\pm^{k+i}\exp(-\mathrm i n'\theta)\,dq ,
 \qquad
 L_\pm=\mathcal A_\pm
 \begin{cases}
 T_\pm &\mathrm{I},\\
 T_\pm/G_{*,\pm}&\mathrm{II},\\
 1&\mathrm{III},\\
 U&\mathrm{IV}.
 \end{cases}                                                       \tag{2}
$$
从[生成函数](13-compact.md)的前因子 $x^\epsilon(1-x)^{-1}(x/(1-x))^\delta \xi^\rho(\xi+\epsilon)/(\xi-\nu)$ 得到 (2)。这里 $\nu$ 是实负根，比较各行时用同一归一因子分开两根。特别地，在 I、IV 中把额外的一次 $E$ 吸入 $n'=n-1$，在 II、III 中 $n'=n$，从而 $L_\pm$ 如上。根重合时使用整行极限。

只须证明
$$
             I\{(2k-1)I_0-k(I_{-1}+I_1)\}>0.                        \tag{3}
$$
因 $I>0$，由算术几何平均，$R<(1-1/(2k))^2<k/(k+1)$。对计算中保留的那个根，置
$$
 R_1=\frac{\mathcal R-1}{\mathrm i w},\qquad
 Z_1=\frac{\log\mathcal R-\mathrm i m w}{-xw^2}.
$$
由 $n'y=km$，(3) 对应的被积函数恰为
$$
 \Re\left\{ L\exp(-q^2 Z_1/W)
       \left(q^2\frac{(R_1/m)^2}{\mathcal R}-I\right)\right\}.        \tag{4}
$$
对数的支路只要指数还原正确即可，因为原来的幂次是整数。

## 4　实弧上的区间计算

**避免在 $w=0$ 相减。** 令 $v=\mathrm i\theta$，$E_j=\exp(jv)$。用 $E_{j,1}=(E_j-1)/v,\ E_{j,2}=(E_{j,1}-j)/v$。整数下标时可由相乘递推
$$
 E_{j+1,1}=E_{j,1}+E_j E_{1,1},\qquad
 E_{j+1,2}=E_{j,2}+E_{j,1}+E_j E_{1,2}.
$$
直接式按 $\sin t/t$ 等除差计算，原点取连续延拓。$U=1/(1-x\mathrm i w E_{1,1})$。计算对数时用
$$
 L_2(u)=\frac{u-\log(1+u)}{u^2}
 =\frac1{2+u}-\frac{2v_*}{(2+u)^2}\sum_{j\ge0}\frac{v_*^{2j}}{2j+3},
 \qquad v_*=\frac{u}{2+u}.
$$
函数 **ell** 要求 $|v_*|^2<0.67$，用首略项系数和几何和包住余项。以下列出[程序](two_tip_edge.cpp)中两种分解的推导，所有除差均先代数约去小因子。

* 当 $e\le3/4$，置 $Y=Q E_{-a}=1-bv+v^2 Y_2,\ D_0=\sqrt{1+e^2(Y^2-1)},\ B=(eY+D_0)/(1+e)$。取实部正的根，若区间不能判明则使用整行界。$G_*=E_a B,\ D=E_a D_0$。$Y_2$ 的实部以 $\mathbb E(J-a)^2/2$ 为中心向下放宽 $\theta^2\mathbb E(J-a)^4/24$，虚部以 $\theta\mathbb E(J-a)^3/6$ 为中心向两侧放宽 $\theta^3\mathbb E|J-a|^5/120$。四、五次绝对矩用二次矩乘支撑半径的相应幂。由 $D_0-1=e^2(Y-1)(Y+1)/(1+D_0)$ 得其一、二阶除差，再得 $B=1-ebv+v^2 B_2$。记 $B_1=(B-1)/v$。则 $\mathcal R=E_{a+2} U B$ 并有
  $$
    Z_1=yE_{1,2}+x E_{1,1}^2 L_2(-x\mathrm i w E_{1,1})
      +(y^2/x)(B_2-B_1^2 L_2(v B_1)).
  $$
* 当 $e\ge3/4$，用 $Q=1+xv Q_1,\ Q_1=\mathbb E J/x+v Q_2$，取 $F=E_{p-2}/Q^2$。因 $F=1+2bv+v^2 F_2$，先展开分子 $E_{p-2}-Q^2$ 求除差。放 $D_0=\sqrt{1+xd(F-1)},\ B=(e+D_0)/(1+e)$，于是 $G_*=QB,\ D=QD_0$。同样用平方差得到 $B=1+xv B_1,\ B_1=B_1(0)+v B_2$。上式最后一项换成
  $$
      y^2\{Q_2-x Q_1^2 L_2(xv Q_1)+B_2-x B_1^2 L_2(xv B_1)\}.
  $$
  这些表达式都能延拓到 $x=0$。

两种情况的 $R_1$ 直接由 $\mathcal R$ 的乘积式约去 $\mathrm i w$。计算 $|\mathcal R|$ 时还可用 $|1+v A_1|^2=1+\theta^2(|A_1|^2-2\Re A_2)$，其中 $A_1=A_1(0)+v A_2$ 且 $A_1(0)$ 实。

**整行与根的衰减。** 置 $c=\operatorname{sinc}^2(\theta/2)$，$\phi(t)=(et+\sqrt{1-e^2+e^2 t^2})/(1+e)$。则
$$
 |U|^k=(1+c q^2/(kW))^{-k/2},\quad
 |G_{*,\pm}|\le\phi(|Q|),\qquad
 -\log\phi(|Q|)\ge e(1-|Q|^2)/2 .
$$
最后一式由 $(\log\phi)'(t)\ge e$ 得到。对两个根还能用[相位差公式](03-window-arcs.md)第 1 节，
$$
 -\log|G_{*,\pm}|
 \ge\frac{e}{2}\{1-|Q|^2+(1-e^2)(\Im Y)^2\}.
$$
$Y$ 沿用第一种分解的定义。两个独立 $J$ 相减，在 $1-|Q|^2$ 中保留相邻的 $0,1$ 项得 $1-|Q|^2\ge c x\theta^2/S^2$。另由余弦四次界，$(1-|Q|^2)/(x\theta^2)\ge (\operatorname{Var}(J)/x)(1-(p-1)^2\theta^2/12)$。又
$$
 \frac{\Im Y}{\theta}=-b-\theta^2\mathbb E(J-a)^3/6+\Delta,\qquad
 |\Delta|\le\theta^4(p/2)^3\mathbb E(J-a)^2/120.
$$
也可用 $|\Im Y|/\theta\ge [b\operatorname{sinc}(b\theta)-\theta\operatorname{Var}(J)/2]_+$。这些界给 (4) 的指数实部下界；$|U|$ 项用 $\log(1+s)\ge s/(1+s)$。若指数衰减量已超过 40，用 $\exp(-40)<5\cdot10^{-18}$ 即可。

整行直接取绝对值时，每个原始行的实半径归一因子至多引入 2。把单格质量乘上 $|Q|$，递推给出 $\phi(|Q|)$ 的幂，指数至少 $k-2$。若也使用 $\Im Y$ 的增强，须保证根分母不引入额外放大。下段说明如何在整行层面处理这一点。


这里要区分整行的普通估计和带相位的估计。普通估计足够控制远尾。程序在实弧回退时还用相位，记
$$
 J_0=[b\operatorname{sinc}(b\theta)-\theta\operatorname{Var}(J)/2]_+,
 \qquad L_0=\frac{e y^2}2(c/S^2+d J_0^2).
$$
计算的 **crd** 是下式的上界，$c$ 可用弧段上的下界。
$$
  12 kI(1+c q^2/(kW))^{-k/2}
       \exp\big(-(1-2/352)L_0 q^2/W\big).                          \tag{5}
$$
若 $|D|\ge2/3$，每个 $L_\pm$ 的模至多 $1.5|U|$，因为 $|T|\le1$，II 中的 $G_*$ 先约掉。两根相加并用 (3) 的系数绝对值和小于 $4kI$，便得到 (5)。若 $|D|<2/3$，两根都满足 $|G_{*,\pm}|\le(e+2/3)/(1+e)\le5/6$。用
$(u^j-v^j)/(u-v)=\sum_{a=0}^{j-1}u^a v^{j-1-a}$ 处理两根相减，含重根。包括可能的首边标记，每行归一后至多 $2(k+3)(5/6)^{k-2}$，由 $G_{*,+}-G_{*,-}=2D/(1+e)$ 即得。故若回退用 (5)，另在整个长度至多 8192 的积分上扣除
$$
             8192\cdot8k(k+3)(5/6)^{k-2}<10^{-16}.
$$
此处没有用单根的相位估计直接代替整行递推。

**未保留的根。** 凡使用 (4) 处，程序要求 $|D|>0.1$，且另一根的模
$$
   \frac{1-e}{(1+e)|G_*|}<0.92\qquad\text{或}\qquad
               (1+e)|G_*|\ge1 .
$$
第二种情况的模至多 $1-e$，而
$(k-1)e\ge(k-1)/\sqrt{1+4\cdot1.015 k(0.16)^2}>56\sqrt{k/352}$。
此时两根的前因子模均小于 10。因此略去一根所需总预算至多
$$
 8192\cdot80 k\max(0.92^{k-1},\exp(-56\sqrt{k/352}))<0.0001 .
$$
两个上界乘 $k$ 后均递减，故可在 $k=352$ 检验。整行界与 (4) 下界取较大者时，用这两项总预算同时覆盖，无须预先知道每个点选用哪一个。

**积分区间。** 由 $q=0$ 起用二进制有理步长逐段取矩形下界。遇 $\theta$ 跨越 $\pi$ 的区间时对整个区间用负的整行界，若下端已经大于 $\pi$ 则停止。若先到 $32\sqrt{W_{\rm upper}}$，用 $c\ge0.4,\ kI\le10^{18}$ 和普通整行界放大余尾。因 $(1+h/k)^k$ 对 $k$ 递增，代 $v=q/\sqrt W$ 后，余尾至多
$$
 12\cdot10^{18}\cdot250\int_{32}^\infty(1+0.4v^2/352)^{-176}\,dv<10^{-20}.
$$
用 $v/32$ 放大后直接积分。这里 $W_{\rm upper}$ 是盒上的上界，连同最后一段的额外步长总长度小于 8192。上述严格常数见[有理检验](verification/axis_tip.txt)。

## 5　覆盖与复算

程序以 (1) 排除参数盒，其余按 $x,h,d$ 或 $x,h,e$ 分割。$h$ 的分点是 $2^{-30},1/64,1/32,1/16,1/8,1/4,1/2$，$d$ 从 0 至 4096，首个正分点 $1/8$，以后逐次加倍。程序使用严格二进制浮点区间及[原三角函数和指数核](03-window-arcs.md)的外扩。所有盒须有严格大于 $0.003$ 的积分下界，足以支付上述全部预算。若提前终止一个很差的积分下界试算，只能转向细分，不能接受该盒。由 (3) 即得结论。

~~~sh
python -B -E -S -X utf8 two_tip_poly.py --flint-dir PATH
python -B -E -S -X utf8 two_tip_edge.py 3
python -B -E -S -X utf8 axis_tip.py
~~~

第一项使用 python-flint。第二项的[记录](verification/two_tip_edge.txt)覆盖 20,377 个末盒，共 10,483,327 次实弧节点计算。
