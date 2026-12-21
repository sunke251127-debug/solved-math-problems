# 由离散反演控制实际长串的两条邻行

2026-12-21 · [连续核的中心化比较](07-derivative.md) · [较短一侧](08-mid.md) · [更长一侧](08-tail.md) · [有理常数复核](long_lattice.py) · [输出](verification/long_lattice.txt)

**定理。** 取实际整数 $p\ge10000,\ k\ge124$，$\lambda=z/p^2\ge200$。沿用[四方向](01-zeta2.md)的 $r,s,\epsilon$，记 $v=1/p,\ u=(n-\epsilon)/p$。则
$$
              3r/4\le u\le3r+4\quad\Longrightarrow\quad
              G_{n,k}>D_k(\lambda).
$$
由单调性也严格高于任意 $P\le p,\ K\le k$ 的基准。证明直接比较三个格点行。若按行独立估计相对误差，再乘以 $k+1$，误差可能随列号无界。下文同时估计三行的二阶差。

## 1　精确的格点反演

使用[精确行](03-discrete-long.md)。单格是均匀于 $v,2v,\ldots,1$ 的代价，双格的代价恒为 1、质量为 $\lambda$。铺砖行 $H_i$ 在方向标记下改为 $H_i+\epsilon v H_{i-1}$。若总代价为 $X$，行号 $i=r+d,\ l=s+d,\ d=-1,0,1$，则积分核为 $\binom{(u-X)/v}{l}$，上标小于下标一律取零。省去的行因子关于 $d$ 成等比，参见[格点行表示](03-window-tail.md)。

取倾斜参数 $t>0$，记 $H=tv$，并写
$$
 \phi(x)=\frac{\sinh(x/2)}{x/2},\quad b(x)=(x/2)\coth(x/2)-1,\quad
 c(x)=1-\phi(x)^{-2},\quad g(x)=\frac{x}{1-e^{-x}} .
$$
对每行按 $\exp(-t(X-i/2))$ 倾斜。单格的倾斜质量及倾斜后 $t(U-1/2)$ 的负均值、方差依次为
$$
 \Phi=e^{-H/2}\phi(t)/\phi(H),\quad B=b(t)-b(H)-H/2,\quad C=c(t)-c(H).
$$
这由有限等比和及两次对数微分得到。令
$$
 C_i=\sum_g\binom{i-g}{g}\lambda^g\Phi^{i-2g},\quad
 \mu_i=\partial_{\log\Phi}\log C_i,\quad
 A=\epsilon v e^{t/2},\quad W_i=C_i+A C_{i-1}.
$$
$W_i$ 即标记后倾斜质量，$\mu_i$ 是未标记行的倾斜单格数均值。选择 $t$ 满足
$$
                 t(u-r/2)+B\mu_r=S,\qquad S=s g(H).              \tag{1}
$$
存在 $0.35<t<4.04$ 的解。在该区间 $0<H<0.00041$，$0\le B\le0.272t,\ 0\le C\le0.18t,\ \Phi\ge1$。上界沿用[连续核证明](07-derivative.md)第 5 节。下界用 $b(t)\ge t^2/(12+t^2)$、$b(H)\le H^2/12$、$\phi(t)\ge1+t^2/24$ 和 $e^{H/2}\phi(H)\le e^H$。两个 $b$ 的界由双曲级数比较，前者也可由 $\coth x\ge1/x+x/(3+x^2)$ 直接得到。因此在 0.35，左侧至多 $0.35r(2.5+4/r+0.272)<s$。在 4.04，左侧至少 $1.01r>s(1+H/2+H^2/12)$。这给 (1)。另外 $C$ 的正性来自方差。

写 $Z_i=t(X-i/2)+B\mu_i$，其中 $X$ 服从**未标记**的倾斜概率。令
$$
 \delta_i=(i-r)t/2-B(\mu_i-\mu_r),\qquad q_i=A C_{i-1}/W_i .
$$
实际 $S-t(u-X)$ 的分布是按 $1-q_i,q_i$ 混合的 $Z_i+\delta_i,Z_{i-1}+\delta_{i-1}$。两者的 $Z$ 都已中心化。

**反演。** 写 $a=1-e^{-H},\ T_H(w)=a/(e^{\mathrm i Hw}-e^{-H})$，$T_0(w)=(1+\mathrm i w)^{-1}$。置 $A_s=\exp(s)s!/s^s$，$D_d=(s+d)!/(s!s^d)$，下标 $d$ 在本页局部表示核的常数。于是 $D_{-1}=D_0=1,\ D_1=1+1/s$。定义
$$
 K_{H,d}(x)=\frac{A_s D_d}{2\pi}
 \int_{-\pi/H}^{\pi/H}
       e^{\mathrm i w(S+H-x)}T_H(w)^{s+1+d}\,dw .
$$
在 $m=(S-x)/H$ 为整数时，这等于
$$
       \frac{A_sD_d}H\,a^{s+d+1} e^{-H(m-s-d)}\binom m{s+d}.
$$
确实将 $T_H$ 展开为几何分布的特征函数即可。$H=0$ 时约定在实轴上积分，$S=s$，由 Gamma 密度反演得 $K_{0,d}(x)=\exp(x)(1-x/s)_+^{s+d}$，正是[连续核](07-derivative.md)。实轴上的这些延拓只用于估计期望差值。

令 $J_d$ 为 $K_{H,d}$ 在上述实际混合分布下的期望。去掉倾斜并约去公因子，原始行比满足
$$
          R=\frac{s}{s+1}\frac{W_{r-1}W_{r+1}}{W_r^2}
                  \frac{J_- J_+}{J_0^2}.                         \tag{2}
$$
只须证明 $J_-+J_+<2J_0$。

## 2　核改变的误差

记 $L_d=K_{H,d}-K_{0,d}$，$L=L_0$。在本页参数范围内有
$$
 \begin{aligned}
 s\|L_d''\|_\infty&<0.20H,&s^{3/2}\|L_d'''\|_\infty&<0.36H,\\
 s|L'(0)|&<0.61H,&s\|L_\pm'-L'\|_\infty&<1.1H,\\
 s\|L_-+L_+-2L\|_\infty&<2H,&
 s\|K_{H,\pm}'-K_{H,0}'\|_\infty&<1.3 .
 \end{aligned}                                                   \tag{3}
$$

**绝对矩。** 先限于 $|Hw|\le0.1$。由
$$
 |T_H|^{-2}=1+\frac{\sin^2(Hw/2)}{\sinh^2(H/2)}
$$
有 $|T_H|,|T_0|\le(1+0.999 w^2)^{-1/2}$。用
$Y(w)=(1+0.999 w^2)^{-s/2}$，把 $A_sY(w)/(2\pi)$ 对实轴积分，各阶绝对矩乘 $s^{j/2}$ 的上界按 $j=0,\ldots,6$ 顺次取
$$
                  1.03,\ 1.06,\ 1.08,\ 1.95,\ 3.50,\ 8.2,\ 19 .
$$
与[连续情形](07-derivative.md)相同，零阶至多 $\exp(1/(12s))\sqrt{s/(0.999(s-2))}<1.02$，第 $j$ 阶偶矩由第 $j-2$ 阶乘 $(j-1)s/(0.999(s-1-j))$，奇数阶用 Cauchy 不等式。

在 $0.1<|Hw|\le\pi$，用 $\sin(x)\ge2x/\pi$（$0\le x\le\pi/2$）可得 $|T_H|\le1/(0.63|w|)$。$T_0$ 在整个尾部也有此界。对 (3) 的组合，分别用各核上界，乘至多 $|w|^3$ 后直接积分。因 $A_s<3\sqrt{s}$，尾部各项总和乘 $s^2/H$ 后小于 $20s^4(10H/0.63)^{s-5}<10^{-60}$，只需在 $s=124$ 比较。

**指数的差。** 写 $n=s+1+d$，$Y_d=T_0^n\exp(\mathrm i ws)$，$Y_{H,d}=T_H^n\exp(\mathrm i w(S+H))$。在内弧
$$
 \begin{aligned}
 Y_{H,d}&=Y_d e^{E_d},\\
 E_d&=\mathrm i w\left((1-d)H/2-(d+1)b(H)\right)+n L_*,\\
 L_*&=\log\phi(H)-\log\phi(H+\mathrm i Hw)+\mathrm i w b(H).
 \end{aligned}
$$
这是把 $T_H$ 写为 $T_0 e^{-\mathrm i Hw/2}\phi(H)/\phi(H+\mathrm i Hw)$。在复圆盘 $|z|\le0.11$ 上，$\phi(z)=\int_{-1/2}^{1/2}e^{zx}dx$，故 $|\phi(z)-1|<0.06$，前三阶导数模至多 $1.06/2^j$。对数二、三阶导数模分别小于 2 和 6。Taylor 展开给 $|L_*|\le H^2w^2,\ |\Im L_*|\le H^3|w|^3$。沿指数线段两端的模都不超过 $Y$，所以
$$
 |Y_{H,d}-Y_d|\le Y(1.01H|w|+1.02sH^2w^2).
$$
$d=0$ 时把 1.01 改为 $0.5$。绝对矩直接给 (3) 第一行。

为估计 $L'(0)$，只需控制 $Y_{H,0}-Y_0$ 的虚部。$Y_0$ 可取相角 $sw-(s+1)\arctan w$，其绝对值至多 $|w|+s|w|^3/3$。对 $\int_0^1Y_0 e^{a'E_0}E_0\,da'$ 先估 $E_0$ 的虚部，再估实部所乘相位的正弦。结果除以 $Y$ 后至多
$$
 H|w|/2 +1.02sH^3|w|^3
 +1.02sH^2w^2(1.001|w|+0.34s|w|^3).
$$
乘 $|w|$ 后用同一矩表，得 $s|L'(0)|<0.61H$。

**共同差分。** 写 $U_H=1/T_H,\ U_0=1/T_0$。由指数函数一次展开有
$$
 |U_H-U_0|\le0.51H(|w|+w^2),\qquad |U_H-1|\le1.001|w|.
$$
对该两组核，以 $Y_{H,0}$ 或 $Y_0$ 为公共项，一阶差的乘子分别为 $U-1$ 和 $(1+1/s)/U-1$，模均至多 $1.01|w|+1/s$。对旧核，用 $U_0=1+iw$ 直接得到更紧的 $|w|+1/s$。两组对应乘子之差至多 $1.01|U_H-U_0|$。二阶差的乘子为
$$
           F(U)=\frac{(U-1)^2+1/s}{U},\qquad
 |F(U_H)-F(U_0)|\le |U_H-U_0|(2.01|w|+1/s).
$$
后式把差提出 $U_H-U_0$ 后直接用 $|1-(1+1/s)T_HT_0|$。又有 $|F(U_0)|\le w^2+1/s$。将公共项的差乘旧乘子的模，另加新公共项的模乘乘子差。对一阶差还要乘 $|w|$ 再积分。用矩表即得 (3) 其余三项，全部代入见[有理数程序](long_lattice.py)。

## 3　未标记的两邻与前缀代价

先在未标记行使用 $K_{0,d}$，令 $J_d^0=\mathbb E K_{0,d}(Z_{r+d}+\delta_{r+d})$。虽然单格现在是离散的，[连续证明](07-derivative.md)第 2 至 5 节仍逐式给出
$$
                      s(J_-^0+J_+^0-2J_0^0)<-0.05t .             \tag{4}
$$
理由是单格只用中心化后的方差 $C$，以及 $B,C$ 的上界。铺砖部分的 Bernoulli 分解只需用 $\Phi$ 替换 $\phi(t)$，此时 $e=\Phi/\sqrt{\Phi^2+4\lambda}<0.065$。有
$$
 X=C+2B^2<0.78t,\quad \mathcal V=\operatorname{Var}Z_r\le X\mu_r,\quad
 T_i=|\mu_{i-1}+\mu_{i+1}-2\mu_i|/2,\quad
 T_i\le1,\quad T_i\mu_i<1.001
$$
（用到 $i=r-1,r$）。相邻均值之差绝对值至多 1。因此 $h_*=0.772t$ 控制任意相邻两次平移之差，$|\delta_{r+1}+\delta_{r-1}|=2BT_r$，且 $0<\delta_{r+1}-\delta_{r-1}\le t$。

**换核。** 先不加前缀，只把 (4) 的核换为 $K_{H,d}$。对误差核 $L_d$，将 $Z_{r\pm1}$ 换为 $Z_r$。由[中心化比较](07-derivative.md)式 (7)，计入两次单格变动及总和至多 1 的 Bernoulli 参数改变量，乘 $s$ 后成本至多
$$
        H\big(0.20(C+X)+0.72BC/\sqrt s\big).
$$
在同一个 $Z=Z_r$ 处把误差核的平移展开至一次。常数项用 (3) 中的二阶差界 $2H$，二次余项用 $0.20Hh_*^2$。线性项中
$$
 s|\mathbb E L'(Z)|\le H\left(0.61+0.18\mathcal V/\sqrt s\right)
$$
因 $\mathbb E Z=0$。两次线性项的和乘 $s$ 后至多
$$
 H\left(2B(0.61+0.18\cdot1.001X/\sqrt s)+1.1t\right).
$$
于是换核的合计成本小于 $12H$。

**加前缀。** 现在使用 $K_{H,d}$。二、三阶导数的归一化上界可用 $1.041,1.861$，中央核的三阶界还可用 $1.822$。由 (3) 和连续核导数表即得。令
$$
 l_i=\delta_{i-1}-\delta_i,\qquad
 q_i=\frac{A C_{i-1}}{C_i+A C_{i-1}}\le A .
$$
每个前缀改变量等于 $q_i$ 乘两个期望之差。先在这些差中把所有中心化变量换为 $Z_r$，保留其各自平移。两邻与双倍中心合计至多六次相邻行更换，因行距之和为 $(2+1)+2(1+0)+(0+1)=6$。每步乘 $s$ 后用
$$
      1.041(C/2+X)+2BC\cdot1.861/\sqrt s .
$$
全体再乘 $A$。对换完后的表达式按平移在 $Z_r$ 处展开。常数项在各差内抵消，二次余项乘 $s$ 后至多 $4\cdot1.041 A h_*^2$，因各行的平方位移之和至多 $8h_*^2$。线性项先将两邻核导数换成中心核导数，由 (3) 乘 $s$ 后成本至多 $2\cdot1.3 A h_*$。

线性项的剩余系数是 $\Delta(q l)=q_{r-1}l_{r-1}+q_{r+1}l_{r+1}-2q_r l_r$。粗界为 $4Ah_*$，还需
$$
                        \mu_r|\Delta(q l)|<4At                    \tag{5}
$$
（$A=0$ 时用等号）。事实上由 Cassini 差及[单格数的交错](07-derivative.md)式 (5)，有
$$
 |q_{i+1}-q_i|\le A\frac{\lambda^i}{C_iC_{i+1}},\qquad
 \mu_i\frac{\lambda^i}{C_iC_{i+1}}=\frac{C_{i-1}}{C_i}T_i\le1 .
$$
第一个分数 $\lambda^i/(C_iC_{i+1})$ 也是两个介于 0 与 1 的相邻行逆比之差的绝对值。因此对 $i=r-1,r$ 将两个 $q$ 的相邻差乘 $\mu_r$ 后相加至多为 $3A$。又 $|l_{i+1}-l_i|=2BT_i$，所以 (5) 左侧至多
$A(3h_*+2B(1+2\cdot1.001))$。配合
$$
 s|\mathbb E K_{H,0}'(Z_r)|\le0.61H+0.911\mathcal V/\sqrt s
$$
即可控制线性项，特别是当 $\mu_r$ 很大时也没有随行号增长的误差。

全部前缀成本乘 $s$ 后小于 $22At$。[有理核对](verification/long_lattice.txt)给出
$$
 s(J_-+J_+-2J_0)<-0.05t+12H+22At<-0.032t .
$$

## 4　恢复原始相邻比

由中心核期望为正、两邻非负和算术几何平均，$J_-J_+<J_0^2$。标记质量的递推给
$$
 W_{r-1}W_{r+1}-W_r^2=(-1)^{r+1}\lambda^{r-1}(\lambda-A\Phi-A^2).
$$
其中括号为正，因为 $A<7.55/p,\ \Phi<2,\ \lambda\ge200$。偶行的比值小于 1。奇行因 $W_r\ge C_r$ 且 $\Phi\ge1$，比值不超过
$1+\lambda^r/C_r(1,\lambda)^2$，这里 $C_r(1,\lambda)$ 表示把单格质量取为 1 的铺砖多项式。由 (2) 与[连续证明末段](07-derivative.md)的三组 $r,s$ 比较即得结论。

~~~sh
python -B -E -S -X utf8 two_derivative.py
python -B -E -S -X utf8 long_lattice.py
~~~
