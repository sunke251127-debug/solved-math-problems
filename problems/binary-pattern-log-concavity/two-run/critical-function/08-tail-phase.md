# 一阶根上的长串二阶项何时变号

2026-12-21 · [有限长串定理](08-tail.md) · [一阶根](04-critical.md) · [原始行](03-discrete-long.md) · [矩与根的独立复核](mid_finite_tail_cross.py) · [记录](verification/mid_finite_tail_cross.txt)

本页解释为什么[有限长串定理](08-tail.md)在一阶取等时还需要控制权重或列数。只研究每列**自身的一阶根** $W$。整数列的严格变号已有[二阶定理](06-second.md)和[不消失定理](04-rigidity.md)。这里从格距矩公式另行推导，并给出 $p\ge10000$ 的显式对数误差和超大列证书。符号变化本身不说明全局安全集出现额外区间。

## 1　结论

设 $p=P\ge10000$，$j>p$ 为奇数，$m=j+1$。令 $K=j$ 或 $j-1$，取 $d_j(p,\Lambda)=0$ 的唯一根 $\Lambda=W/p^2$。只看方向 IV，$k=r=j,\ s=m,\ \epsilon=0$，以 $t=s/u$ 为变量。把三行相邻比 $R$ 按长串多项式在 $t=0$ 延拓，写
$$
   G(t)=m(1-R(t)),\qquad \mathcal C=m(\log R)''(0).
$$
由[精确一阶式](03-return-long.md)，$G(0)=O_j(\Lambda)=D_K(\Lambda)$ 且 $G'(0)=0$。因此 $G''(0)=-R(0)\mathcal C$。又 $t=mp/n$，$m-G(0)=mR(0)$，比较 $1/n^2$ 的系数即得与[原二阶项](06-second.md)的换算
$$
                 S_2(p,m)=-\frac{mp^2}{2}\mathcal C .
$$

**定理。** 定义
$$
 y_*=\frac{p^2}{6}+\frac p2+\frac56+\frac1{2(p+1)},\qquad
 L_*=2y_*+\log\frac{p+1}{4y_*}.
$$
存在第 4 节定义的实阈值 $L_c(p)$，满足
$$
 \begin{gathered}
 |L_c(p)-L_*|\le (2p+1)\exp(-(y_*-1)/2),\\
 \operatorname{sgn}\mathcal C=\operatorname{sgn}(\log m-L_c(p)).
 \end{gathered}                                                     \tag{1}
$$
其中 $L_c$ 是明确给出的实解析延拓的唯一变号点。特别地
$$
 L_c(p)=\frac{p^2}3+p-\log p+\frac53+\log(3/2)+O(1/p).
$$
因 $m>p+1$ 为偶数，[不消失定理](04-rigidity.md)给出 $S_2(p,m)\ne0$。故 $\log m\ne L_c(p)$，且 $\log m<L_c$ 时该方向的全部充分长串严格高于 $D_K$，$\log m>L_c$ 时全部充分长串严格低于 $D_K$。由此最后一个正号偶格为 $m_+(p)=2\lfloor\exp(L_c(p))/2\rfloor$。这里的 $y_*$ 正是[原渐近式](06-second.md)的 $U_0$，该页第 6 节还给出了 $m_c$ 在原尺度上的下一项。实际取整须用能分开偶格的区间，不能直接以 $L_*$ 代替 $L_c$。

例如 $p=381289$ 时，取 $m=2^{69914177649}$、$j=m-1$，在该列的 $W$ 处 $\mathcal C>0$。这是对“$d_j\ge0$ 就足以排除任意高列的全部长串”的反例。此时 $D_K>0.99$，而[密度界](07-structure.md)已给 $\Gamma_{P,K}<0.8914$，故这里的反例不影响两区间猜想。在 $\log m>L_c$ 的全部范围，$D_K>0.90$ 也可由[有限长串定理](08-tail.md)取逆否命题得到。

## 2　从下降幂独立求二阶差

以下先将 $p,m,\Lambda$ 固定，不要求一阶项为零。记
$$
 v=1/p,\quad \sigma=\operatorname{arsinh}(1/(2\sqrt\Lambda)),\quad
 y=m\sigma,\quad x=\tanh\sigma,\qquad
 E=\cosh^2\sigma/\sinh^2 y .
$$
在 $i$ 格的铺砖概率分布中，写 $\mu_i,\nu_i$ 为单格数的均值和方差。中行记 $\mu=\mu_{m-1},\ \nu=\nu_{m-1}$，两侧差记
$$
 J=(\mu_m-\mu_{m-2})/2,\qquad J_\nu=(\nu_m-\nu_{m-2})/2 .
$$
若 $X_i$ 为总耗时，由条件方差公式，
$$
        \mathbb EX_i=i/2+v\mu_i/2,\qquad
        \operatorname{Var}X_i=(1-v^2)\mu_i/12+v^2\nu_i/4.
$$
用 $w=1/u=t/m$，第 $l$ 行（$i=l-1$）除去最高次项后为
$\mathbb E\prod_{a=0}^{l-1}(1-w(X_i+av))$。其对数在 $w=0$ 的二阶导数是
$$
 l(l-1)\operatorname{Var}X_i
    -\frac l4\big((l-1)(1+v)+v\mu_i\big)^2
    -\frac{v^2} {12}(l^3-l).
$$
直接对两个不同因子求导，再减去一阶系数的平方即得。

令 $\Delta f=f(m-1)+f(m+1)-2f(m)$。置
$$
 T=\frac{\mu E}{1+E},\quad F=\frac{\mu}{1+E}-\frac{\nu}{2\mu},\quad
 T_1=\partial_{\log\Lambda}T=TF.
$$
这是因为 $\partial_{\log\Lambda}\log E=\mu,\ \partial_{\log\Lambda}\mu_i=-\nu_i/2$。由[质量 Cassini 的导数](03-return-long.md)再微分一次，
$$
       \Delta\mu_{l-1}=-2T,\qquad
       \Delta\nu_{l-1}=4T_1.
$$
写 $A=\Delta(l(l-1)\mu_{l-1})/m,\ B=\Delta(l(l-1)\nu_{l-1})/m,\ C=\Delta(l\mu_{l-1}^2)/m$。展开为
$$
 \begin{aligned}
 A&=-2(m-1)T+(4-2/m)J+2(\mu-T)/m,\\
 B&=4(m-1)T_1+(4-2/m)J_\nu+2(\nu+2T_1)/m,\\
 C&=2(-2\mu T+T^2+J^2)+4(\mu-T)J/m.
 \end{aligned}                                                     \tag{2}
$$
于是精确二阶式为
$$
 \mathcal C=
 \left(\frac{1-v^2}{12}-\frac{v(1+v)}2\right) A
 +\frac{v^2}4(B-C)
 -\frac{(1+v)^2}{4}(6-4/m)-\frac{v^2}2 .                         \tag{3}
$$
这里从关于 $w$ 的二阶导数换成关于 $t$ 的导数需除以 $m^2$，而 $\mathcal C$ 又乘了一次 $m$。

## 3　两个实方程的统一误差

现回到一阶根。$p+1+J=mT$。若 $y\le p^2/900$，由[前页](08-tail.md)第 5 节已知 $\mathcal C<0$。故只须研究
$$
                 y\ge Y_0:=p^2/900,\qquad L=\log m\ge y .
$$
第二个条件在第一个条件下自动成立。事实上由前页 $\sigma<0.021$，所以 $T\le10(1+y)\exp(-2y)\le\exp(-y)$，代入一阶根方程即可。

令 $m=\exp L$，把 $L,y$ 视为独立实变量，$\sigma=y/m$。两根公式及 $\nu_i=-2\partial_{\log\Lambda}\mu_i$ 给出的延拓为
$$
 \begin{aligned}
 \mu&=mx\coth y-x^2,&
 \nu&=(1-x^2)(mx\coth y-2x^2)-(mx)^2/\sinh^2 y,\\
 \mu_\pm&=(m\pm1)x\tanh(y\pm\sigma)-x^2,&
 \nu_\pm&=(1-x^2)\big((m\pm1)x\tanh(y\pm\sigma)-2x^2\big)
                  +((m\pm1)x)^2/\cosh^2(y\pm\sigma).
 \end{aligned}
$$
左右邻行取 $\pm$，故 $J=(\mu_+-\mu_-)/2,\ J_\nu=(\nu_+-\nu_-)/2$。

在 (2) 的第一行将 $(m-1)T$ 换成 $p+1+J-T$，第二行将 $(m-1)T_1$ 换成 $(p+1+J-T)F$，所得 (3) 记作 $\mathcal C_0(L,y)$。一阶取等处 $\mathcal C_0=\mathcal C$。引入
$$
 \begin{aligned}
 \epsilon_1(L,y)&=\log(1+J/(p+1))-\log\left(T/(4y\exp(-2y))\right),\\
 \epsilon_2(L,y)&=\mathcal C_0(L,y)-\frac{p+1}{p^2}(y-y_*).
 \end{aligned}
$$
则在上述实区域，两误差及各自对 $L,y$ 的一阶偏导绝对值都在 $\exp(-y/2)$ 以下。

**误差证明。** 固定实中心 $(L,y)$。对复变量 $(L',z)$ 取 $|L'-L|\le1,\ |z-y|\le1$，用 $m'=\exp L',\ \sigma'=z/m',\ x'=\tanh\sigma'$ 代入。下文这一步的函数都取复参数，记 $q=\exp(-y)$。有
$$
 |1/m'|\le3q,\quad |\sigma'|\le6yq,\quad
 |x'|\le12yq,\quad |m'x'-z|\le144y^3q^2 .
$$
末两式由 $|\tanh w/w-1|\le2|w|^2$（$|w|\le0.01$）得到，用 $\sinh,\cosh$ 级数逐项取模即可。由 $\Re z,\Re(z\pm\sigma')\ge y-2$，下列量均至多 $1000q^2$，
$$
 |\coth z-1|,\quad |\sinh^{-2}z|,\quad
 |\tanh(z\pm\sigma')-1|,\quad |\cosh^{-2}(z\pm\sigma')| .
$$
这些倒数幂仅表示幂的倒数。直接代入上面的矩公式，利用 $y/2\le|z|\le2y$，得到
$$
 \begin{aligned}
 |\mu-z|,\ |\nu-z|&\le10^5y^3q^2,\\
 |\mu_\pm-z|,\ |\nu_\pm-z|&\le10^5y^3q .
 \end{aligned}
$$
例如在 $\nu_\pm$ 中，主项 $(m'\pm1)x'$ 与 $z$ 的差至多 $144y^3q^2+12yq$，乘双曲函数造成的误差至多 $4000yq^2$，平方项分母造成的误差至多 $16000y^2q^2$。其余项用 $|x'|^2\le144y^2q^2$。

再用
$$
 \frac{E}{4\exp(-2z)}=\frac1{(1-(x')^2)(1-\exp(-2z))^2}
$$
可得右侧与 1 的差至多 $1000y^2q^2$，且 $|E|\le40q^2$。因此 $T/(4z\exp(-2z))$ 与 1 的差至多 $10^6y^3q^2$，$F$ 与 $z-1/2$ 的差也至多 $10^6y^3q^2$。以上各函数都在该复邻域解析，两个对数取 1 附近的分支。

令 $\eta=10^7y^4q$。则 $|J|,|J_\nu|,|T|,|T_1|,|1/m'|$ 均小于 $\eta$ 且 $|\epsilon_1|\le4\eta$。在已经替换后的 (2) 中，三项分别与
$$
                   -2(p+1),\qquad 4(p+1)(z-1/2),\qquad 0
$$
相差至多 $20y\eta,50y\eta,32y\eta$，由 $p\le y$ 和 $|\mu|,|\nu|,|F|\le3y$ 即可逐项比较。将三项主值代入 (3)，另令 $1/m'=0$，所得主项恰为
$$
 (p+1)\left(-\frac16+\frac1p+\frac{z+2/3}{p^2}\right)
       -\frac32(1+1/p)^2-\frac1{2p^2}
        =\frac{p+1}{p^2}(z-y_*) .
$$
所以 $|\epsilon_2|\le100y\eta$。由于 $y\ge Y_0>10^5$，$100y\eta=10^9y^5\exp(-y)<\exp(-y/2)$。在两个半径为 1 的圆上分别用 Cauchy 导数估计，便得所需的函数及导数界。

## 4　唯一变号点

对 $y\ge Y_0$，一阶根方程等价于
$$
 L=2y+\log\frac{p+1}{4y}+\epsilon_1(L,y).                        \tag{4}
$$
固定 $y$，右边在 $L=y$ 处大于 $y$，而 $L$ 趋于无穷时右边有界。由误差的导数界，两边之差严格单调，所以有唯一解 $L=L(y)\ge y$。由隐函数微分，
$$
        1<L'(y)=\frac{2-1/y+\partial_y\epsilon_1}
                         {1-\partial_L\epsilon_1}<3 .
$$
沿这条曲线，
$$
 \mathcal C_0(L(y),y)=\frac{p+1}{p^2}(y-y_*)+\epsilon_2(L(y),y)
$$
的导数大于 $(p+1)/p^2-4\exp(-y/2)>1/(2p)$。在 $Y_0$ 处此式为负，随 $y$ 增长趋于正无穷。故有唯一实零点 $y_c$，令 $L_c(p)=L(y_c)$。由误差界
$$
 |y_c-y_*|\le p\exp(-y_c/2)<1,\qquad
 |L_c(p)-L_*|\le(2p+1)\exp(-(y_*-1)/2).
$$

每个满足 $\log m\ge L(Y_0)$ 的实际偶整数 $m$ 都在这条曲线上对应唯一的 $y$。由 (4)，该点正是这列的一阶根，因[原一阶项的严格单调性](04-critical.md)排除了另一根。相反，若 $\log m<L(Y_0)$，其一阶根处只能有 $y<Y_0$，此时由[有限长串比较](08-tail.md)直接得 $\mathcal C<0$。这就证明了 (1)。

## 5　有限参数与极高列的交叉检查

[复核脚本](mid_finite_tail_cross.py)首先对 $p\in\{2,7,10000,381289\}$、七个偶数 $m$ 和三个有理权重，直接递推铺砖耗时的前两阶原点矩，按下降幂的所有成对因子求二阶差。另一侧从单格数分布计算 (2)、(3)。共 84 组精确有理等式，包括一阶系数。小模式仅在此用于恒等式核对。

第二组使用 python-flint 0.9 的 256 位 Arb 区间算术。取 $y$ 的初始区间 $[2^{-30},2\log m+1]$，直接对 $p+1+J-mT$ 二分 140 次，再代入**未消去 $mT$ 的** (2)、(3)。所有根均为该行自身的一阶根。下表只列[运行记录](verification/mid_finite_tail_cross.txt)中的几项，数值为近似值，区间符号由程序另行断言。

| $p$ | $m$ | $\mathcal C$ | $D_K(\Lambda)$ |
|---:|---:|---:|---:|
| 10000 | $2^{48104251}$ | $-1.20725\cdot10^{-5}$ | $0.999400120$ |
| 10000 | $2^{48104252}$ | $2.25883\cdot10^{-5}$ | $0.999400120$ |
| 381289 | $2^{69914177648}$ | $-8.86208\cdot10^{-7}$ | $0.999984264$ |
| 381289 | $2^{69914177649}$ | $2.27467\cdot10^{-8}$ | $0.999984264$ |

~~~sh
python -B -E -S -X utf8 mid_finite_tail_cross.py
python -B -E -S -X utf8 mid_finite_tail_cross.py /path/to/python-flint-parent
~~~

第一条只做标准库的有理等式检查。第二条另核查一阶根和二阶符号，末项是包含 flint 包的目录。解析证明不依赖表格的数值精度。
