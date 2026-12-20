# 对下确界作比较的高列积分证明

[全局定理](03-sharp.md) · [有限列与长串](03-grid.md) · [基本积分记号和运算](03-fourier.md) · [C++ 源码](envelope_high.cpp) · [完整分组](check_envelope_high.py) · [尾项有理数核算](envelope_tails.py)

## 1　结论和反演

在[有限列附录](03-grid.md)的三种 $(r,s)$ 中，若
$$
 k\ge240,\quad 0<u\le5r/2+4,\quad 0\le\lambda\le70.13616,
$$
则
$$
 \frac{f_{r-1,s-1}f_{r+1,s+1}}{f_{r,s}^2}<Q_k=\frac{k+1}{k+2}.
 \tag{1}
$$
这比严格高于 $D_k$ 的要求稍强。以下为计算机辅助的统一证明，包含无穷多列和全部实参数。

沿用[中短串附录](03-fourier.md)第 1、2 节定义的 $U(t),\xi_\pm,R(t),a(t),\rho(t),I_j,\mathcal R,\mathcal A$。在本页 $R(t)$ 专指拉普拉斯变换的主根因子。令
$$
 m=1+s-r\in\{0,1,2\},\quad q=1/r,\quad
 \alpha=\frac{t}{e^t-1},\quad \eta=\frac{t^2 e^{-t}}{(1-e^{-t})^2},
 \quad e=(1+4\lambda\eta)^{-1/2}.
$$
记 $a_1=1-\alpha,\ b=t/2-a_1,\ W=1-\eta,\ f=e(1-e^2)$。直接微分给出
$$
 M=-t(\log R)'=1+ea_1+(1-e)t/2,\qquad
 V=t^2(\log R)''=1+eW+b^2 f.
$$
取 $t\ge2/5$ 使 $tu=rM+m-7/4$。在 $t=2/5$ 有 $M>1.15$，右侧大于 $tu$，在无穷端右侧有界，故一定有解。取
$$
 h=\begin{cases}119/1000,&m=0,\\609/1000,&m\ge1,\end{cases}
 \qquad T=1/2-hq,\qquad B=1+qT .
$$
$m=0$ 时 $k+1=r$，其余两种 $k=r$。直接展开有 $B^2\ge1+1/(k+1)$。因此只须证明
$$
 r[I_0-B(I_1+I_{-1})/2]>0 . \tag{2}
$$
确实，$I_j$ 的归一因子关于 $j$ 成等比，故由算术几何均值即得 (1)。

在复直线 $t'=t(1-\mathrm i y)$ 上反演，$v=\sqrt r\,y$。$I_j$ 是
$$
 (1-\mathrm i y)^{-m}\mathcal A\mathcal R^{r+j}
 \exp(-\mathrm i tuy)\left(1-\rho(t')^{r+j+1}\right)
$$
实部对 $0\le v<\infty$ 的积分。两根不分开时直接用完整的行变换 $H_{r+j}(t')$。绝对可积性来自 $(1+y^2)^{-(r-1)/2}$ 的界。

## 2　剥去可精确积分的高斯项

小弧取 $0\le y\le y_0=3/10$，令
$$
 P=-\frac{\log|\mathcal R|}{y^2},\quad
 J=\frac{\arg(\mathcal R e^{-\mathrm i My})}{y^3},\quad
 L=\frac{V/2-P}{y^2},\qquad Q=\frac{1-(\mathcal R+1/\mathcal R)/2}{y^2}.
$$
在 0 取连续延拓。写
$$
 A_m=\mathcal A\left(\frac{\exp(-\mathrm i y)}{1-\mathrm i y}\right)^m,
 \quad \psi=7/4+v^2J,\quad
 Z=A_m[-T+Bv^2 Q],\quad Z_0=-1/2+v^2 M^2/2 .
$$
先略去第二根幂，则 (2) 的被积函数为 $U=E\Re(e^{\mathrm i y\psi}Z)$，$E=\exp(-Pv^2)$。再设
$$
 G=\exp(-Vv^2/2),\quad D=(\Re Z-Z_0)/q,\quad Y_1=\Im Z/y,\quad x=y\psi,
$$
$$
 C(x)=(1-\cos x)/x^2,\qquad S(x)=\sin(x)/x.
$$
由 $y^2=qv^2$ 和指数函数的中值定理，存在介于 $E,G$ 之间的实数 $\theta$ 使
$$
 U=G Z_0+q\left\{
 E\left[\cos x\, D-v^2\big(\psi^2 C(x) Z_0+\psi S(x)Y_1\big)\right]
 +\theta v^4 L Z_0\right\}. \tag{3}
$$
高斯项的积分精确为
$$
 I_*=\int_0^\infty G Z_0\,dv
 =\sqrt{\pi/2}\frac{M^2-V}{2V\sqrt V}.
$$
程序只对大括号作下和，整个和再乘 $q$。最靠近临界点时，保留这个因子可显著减小区间外扩误差。

## 3　外部误差预算

[区间程序](envelope_high.cpp)在小弧的全部参数格上同时核验
$$
 |\mathcal A|\le3,\quad |Q|\le15,\quad |\rho(t')|\le0.911,\quad
 0.12<|\mathcal R|^2\le(1+y^2)^{-1},\quad
 \Re(\mathcal R e^{-\mathrm i My})>0.15 .
$$
根的上界来自 $|\xi_\pm(t')|^2\le U(t)|\xi_\pm(t')|+\lambda e^{-t}$。故小弧有 $P\ge0.47$。

若 $t\ge10$，则 $\eta<0.005$ 且 $\beta=4\lambda\eta<1.28$，$e>0.66$，$V\ge1.65$。写 $\delta=|U(t')/U(t)|$，由 $2(1-\cos ty)\le t^2y^2$，
$$
 \delta^2\le\frac{1+\eta y^2}{1+y^2},\qquad
 \delta\le1-0.45\min(y^2,y_0^2).
$$
把 $U(t)$ 换成 $\delta U(t)$ 后，正根缩小因子是
$$
 \phi(\delta)=\frac{\delta+\sqrt{\delta^2+\beta}}{1+\sqrt{1+\beta}}
 \le\exp[-0.297\min(y^2,y_0^2)].
$$
因为 $(\log\phi)'=1/\sqrt{\delta^2+\beta}\ge0.66$。这给出小弧 $P\ge1/(2+y_0^2)+0.297>0.76$。以下记 $p_0$ 在两段分别为 $0.47,0.76$，$b_0=23/5<y_0\sqrt r$。

1. 第二根幂在小弧上的损失至多
$$
 3r\left(1+1.01\frac{1+1/\sqrt{0.12}}2\right)
 (0.911)^r\int_0^\infty e^{-p_0 v^2}\,dv .
$$
2. 在小弧上 $v>b_0$ 的主根部分损失至多
$$
 3\int_{b_0}^\infty (1/2+15.04v^2)e^{-p_0v^2}\,dv .
$$
3. 在 $y>y_0$ 上用完整行变换。对 $i=r+j$，有 $|H_i(t')|\le \xi_+(t)^i\phi(\delta)^i$，由递推和 $H_0=1$ 归纳。$1/a(t)\le2$，故损失至多
$$
 \frac{2(2r+1/2)\sqrt r}{(r-3)y_0}(1+y_0^2)^{-(r-3)/2}
 \times\begin{cases}1,&t<10,\\ \exp[-0.297 y_0^2(r-1)],&t\ge10.\end{cases}
$$
这里对几何项积分时额外乘 $y/y_0$。第 1、3 项界均从 $r=240$ 开始递减，比较相邻比即可。
4. $I_*$ 包含 $v>b_0$ 的积分，故应扣除该段的绝对值。$t<10$ 时 $M\le6$，$t\ge10$ 时 $M\le2+\lambda t\eta<6$，于是损失至多
$$
 \int_{b_0}^\infty (1/2+18v^2)e^{-V_0v^2/2}\,dv,\qquad
 V_0=\begin{cases}1,&t<10,\\1.65,&t\ge10.\end{cases}
$$

用 $\int_b^\infty e^{-pv^2}dv\le e^{-pb^2}/(2pb)$ 和一次分部积分。[有理数复算](envelope_tails.py)以指数正项级数的倒数作上界，四项按 $10^{-6}$ 为单位分别小于下表所列数值。

| 区间 | 第二根 | 小弧尾 | 外弧 | 高斯尾 | 合计上界 | 程序扣除 |
|---|---:|---:|---:|---:|---:|---:|
| $t<10$ | 1 | 11,140 | 7,690 | 2,210 | 21,041 | 25,000 |
| $t\ge10$ | 1 | 15 | 13 | 2 | 31 | 50 |

## 4　区间程序中各量的来源

基本四则、平方根、$\exp,\cos,\sin$ 除差以及 $P$ 的级数与[先前反演的第 5、6 节](03-fourier.md)相同。所有运算使用 binary64 最邻近舍入，禁止快速重排和融合乘加。每次四则外扩 $2^{-49}|x|+2^{-90}$，平方根另以平方的上下界检查。指数函数使用 17 次 Taylor 式再反复平方，参数超过 120 时也可直接用 $[0,10^{-48}]$。$\sqrt{\pi/2}$ 用 $[1.2533,1.2534]$ 包围，尾项脚本用 Machin 公式和交错级数核验。中间式无法验证时细分外参数，任何终端格均须通过所有检查。

**高斯积分。** Param.bound 给出 $F=M^2-V$ 的下界。固定 $t$ 时 $F_e=-2Mb-W-b^2(1-3e^2)$，若有固定符号则在 $\lambda$ 相应端点取下界。否则先在 $t$ 中点对 $e$ 用中值定理。再固定 $\lambda$，在整个 $t$ 区间用以下导数的区间扩展
$$
 M'=(M-V)/t,\quad e'=fb/t,\quad a_1'=(a_1-W)/t,\quad
 W'=2b\eta/t,\quad f'=(1-3e^2)e'.
$$
与直接区间代入得到的下界取较大者。程序只将改进后的下界用于 $I_*$。

**复数除差。** 代码 J 的含义为
$$
 Z=a+\mathrm i y b+y^2 c+\mathrm i y^3 d=X+\mathrm i y H,\quad
 c=c_0+y^2 g,\quad
 |Z|^2=a^2+y^2 n_2=a^2+y^2 n_0+y^4 n_4,
$$
$$
 n_0=2ac_0+b^2,\quad n_4=2ag+c^2+(H+b)d .
$$
字母在本段仅指局部变量。乘法按恒等式展开，求逆时从 $|Z|^2(1/Z)=\overline Z$ 比较实部，开方则从 $(\sqrt Z)^2=Z$ 比较。以求逆所得各量加星为例，
$$
 g_*=(g-X_*n_4-c_*n_0)/a^2 .
$$
除差与原式可同时计算的地方取区间交集。对 $\exp(\mathrm i t y)$ 用
$$
 0\le\frac{\cos x-1+x^2/2}{x^4}\le1/24,\qquad
 \frac{\cos x-1+x^2/2}{x^4}\ge1/24-x^2/720
$$
给出第四项。这些全实轴界可从 $\cos x\le1$ 逐次积分。对 $U(t')/U(t)$ 再用其为截断指数分布的特征函数，四阶矩至多 $1/5$，故 $g\in[0,t^4/120]$。

用[基本变换的公式](03-fourier.md)计算 $\mathcal R,\mathcal A$。程序中第二根比值用两根乘积求模。记 $n=|\mathcal R|^2$，则 $n_0=-V$，故
$$
 L=\frac{n_4}2-\frac{n_2^2}4
 \frac{2(-\log n+n-1)}{(1-n)^2}.
$$
最后一个因子是 $\sum_{i\ge0}2(1-n)^i/(i+2)$，保留到 $i=14$，余下用等比上界。$J$ 用旋转后虚部的三阶除差求得，见[基本反演第 5 节](03-fourier.md)。

令 $Q=X_1+\mathrm i y Y_2$，在 $\mathcal R=X+\mathrm i yH$ 的局部记号下
$$
 \mathcal R Q=(H-\mathrm i y c)^2/2,\qquad
 \frac{X_1-M^2/2}{y^2}
 =\frac{(d(M+H)-c^2)/2-cM^2/2+H Y_2}{X}.
$$
后一式的分母严格为正由程序检验。由此算出 A.c、A.h、A.bx、A.bh、A.bc，依次表示
$$
 \frac{\Re A_m-1}{y^2},\quad\frac{\Im A_m}{y},\quad
 \Re(A_m Q),\quad\frac{\Im(A_m Q)}y,\quad
 \frac{\Re(A_m Q)-M^2/2}{y^2}.
$$
按此顺序记为 $c_1,h_1,X_2,H_2,c_2$。于是
$$
 D=v^2(-c_1/2+v^2c_2+T X_2)+h(1+y^2c_1),\qquad
 Y_1=-T h_1+Bv^2 H_2.
$$
这避免了在 $q=0$ 或 $y=0$ 附近的精度损失。

**无穷端。** 对 $t\ge48$，统一取 $1-e\le10^{-12}$，$|M-2|,|V-2|\le10^{-6}$。对 $(1-e^{-t'})/(1-e^{-t})-1$ 与 $(1-e^2)\exp(\mathrm i ty)$ 的各阶系数和除差至四阶分别用 $t^j e^{-t}/((1-e^{-t})j!)$ 与 $4\lambda t^{j+2}e^{-t}/((1-e^{-t})^2j!)$ 界定，均小于 $10^{-8}$。它们由 $t=48$ 处的有理界及单调性保证。第一式的常数项是 0。计算时去掉所有显式无界 $t$ 的运算，以这些界代入。

## 5　覆盖与复算

在每个 $(t,\lambda)$ 参数格上，将 $y\in[0,0.30]$ 等分成 48 至 1500 段，预先包住第 4 节的各项。再将 $\sqrt{240/r}\in[0,1]$ 等分成 1 至 22 段，$v\in[0,23/5]$ 等分成 72 至 2250 段。每个小格取 $y=v\sqrt q$ 对应的所有预计算区间的凸包，用 (3) 大括号的区间下界求下和。检验 $I_*$ 加该下和乘 $q$ 严格大于第 3 节的扣除量。三个 $m$ 逐一检验。格数依据可用余量选取，未通过就细分参数并重新计算。参数 $t$ 的第一段从 $0.4$ 向下外扩，$\lambda$ 右端也向上外扩。

[分组脚本](check_envelope_high.py)检查 $t$ 的全部初始分组恰好覆盖所需整数段及每个 $1/64$ 子段，第 0 段只取 $[0.4,1]$。再核验每个分组实际输出、终端盒数及无穷段状态。对每一个外参数格的判号都是严格比较，显示位数未参与判断。

~~~sh
python -B -E -S envelope_tails.py
python -B -E -S check_envelope_high.py 7
~~~

[运行记录](verification/check_envelope_high.txt)中共有 **44,647** 个有限终端参数盒，另含 $[48,\infty)$ 的统一验证。结合[误差记录](verification/envelope_tails.txt)即得 (2) 和 (1)。
