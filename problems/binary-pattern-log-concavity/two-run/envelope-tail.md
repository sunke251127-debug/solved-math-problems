# 可计算的大列截断

[任意截断的有限归约](envelope-effective.md)需要一个能保证搜索终止的一致估计。这里用相邻两列归一化后的算术平均，只估一侧，避免高阶渐近式中没有写出的起点。

**引理。** 给定整数 $U\ge1$ 及有理数 $0<\delta<1$，可以算出整数 $J_0$。对所有 $1\le z\le U$、所有 $p\ge1$、四个方向及所有支持的 $k>J_0$、$n$，有

$$
 G_{n,k}\ge (1-\delta)\min\big(1,\inf_{0<x<1}H_p(x,z)\big).
 \tag{1}
$$

证明中的常数只要求能由 $U$ 求得有理上、下界。下面说明如何构造这些界，不用在无限个 $p$ 上搜索误差常数。

## 1. 积分变量与一致解析界

用[正根公式](length-saddle.md) (1) 的 $P(x),A(x)$，$P(x)=x\lambda/(1-x)$，正负根满足 $\lambda+\nu=x+\cdots+x^p,\ \lambda\nu=-zx^p$。此处 $P(x)$ 表示生成函数比。取

$$
 \begin{array}{c|cc}
 &\beta&\gamma\\ \hline
 p=1&2&3\\
 p\ge2&1&2
 \end{array}
 \qquad x=t^\beta,\quad y=1-t,\quad
 R(t)=P(t^\beta),\quad B(t)=A(t^\beta).
$$

对 $0<t<1$ 令 $\partial=t\,d/dt,\ m=y\partial\log R,\ v=y^2\partial^2\log R$。因此 $m^2/v=H_p$。存在可计算的 $C\ge2$ 和 $r>0$，使

$$
 1/C\le m\le C,\qquad t/C\le v\le Ct .\tag{2}
$$

对 $|u|\le r$，$w=t\exp(\mathrm i y u)$，选连续对数，令 $L(u)=\log(R(w)/R(t))$，有

$$
 L(u)=\mathrm i m u-vu^2/2+E(u),\qquad
 |E(u)|\le Ct|u|^3,\qquad |B(w)/B(t)-1|\le C|u| . \tag{3}
$$

允许逐步放大 $C$、缩小 $r$。这里给出一种取法。

* $p\ge2$。设 $S(t)=1+\cdots+t^{p-1},\ a=zt^{p-2}/S(t)^2,\ D=(1+4a)^{1/2}$，则 $\lambda=t S(t)(1+D)/2$。在复圆盘 $|u|\le1/4$，有
$$
 |S(w)/S(t)-1|\le 8t|u|,\quad
 |w^j-t^j|\le 3t|u|\ (j\ge1),\quad
 |(1-w)/y-1|\le 2t|u|.
$$
第一式将截断几何分布下 $jy e^{jy/4}$ 的均值放大至未截断的均值，用 $1-te^{y/4}\ge y/2$。第二式用 $t^{j-1}\le e^{-(j-1)y}$。先取 $r_0=1/(10^5(U+1)^2)$，则 $|a(w)-a(t)|\le100Ut|u|$，$|D(w)-D(t)|\le400Ut|u|$，$\Re D(w)\ge0.9$。$|\nu(w)/\lambda(w)|=|(1-D(w))/(1+D(w))|\le1-1/(20(U+1))$，由两模平方之差 $4\Re D(w)$ 即得。将这些相对变化代回根式和
$$
 B(t)=\frac{x^\epsilon}{1-x}
 \left(\frac{x}{1-x}\right)^d\lambda^\rho
 \frac{\lambda+\epsilon}{\lambda-\nu}
$$
得到 $|L(u)-\mathrm i\gamma y u|\le10^4(U+1)t|u|$，$|B(w)/B(t)-1|\le10^4(U+1)|u|$。例如 $|\log(1+b)|\le2|b|$ 在 $|b|\le1/2$ 上成立，$\lambda+\epsilon$ 的相对变化不超过 $\lambda$ 的相对变化。对 $v$，几何分母单独给出下界 $t$，见[密度公式](density-shape.md) (1)。
* $p=1$。写
$$
 F(t)=(t+\sqrt{t^2+4z})/2,\qquad
 \lambda=tF(t),\quad R(t)=t^3 F(t)/(1-t^2).
$$
这里 $\nu=t^2-\lambda$，平方根取在零点为正的支。因 $|w|<1,\ z\ge1$，$|w^2+4z|\ge3$，同样的 $r_0$ 和两条 $10^4(U+1)$ 界仍成立。可用 $F'/F=1/\sqrt{t^2+4z}$ 及 $1-w^2=(1-w)(1+w)$。另有
$$
 \partial^2\log R=\frac{4t^2}{(1-t^2)^2}
     +\frac{4zt}{(t^2+4z)^{3/2}}.
$$
$t\ge1/2$ 时用第一项，$t<1/2$ 时用第二项，得 $v\ge t/(4U+1)^2$。

两种情形均有 $m\ge1$，来自 $p\ge2$ 时 $\mu\ge3/2+x/(1-x)$ 及 $p=1$ 的显式式子。用半径 $r_0$ 的 Cauchy 系数界估计去掉 $\mathrm i\gamma y u$ 的函数，取 $C=10^6(U+1)^2/r_0^3,\ r=\min(r_0/2,1/(4C^2))$ 足够。特别地，实 $|u|\le r$ 时 $\Re L(u)\le-vu^2/4$。本节的极粗常数仅用来说明可计算性。

## 2. 外弧与第二根

若 $\beta n>\gamma k$，取唯一的 $t$ 使 $\partial\log R=\beta n/k$。对 $i=0,\pm1$，在同一圆上取 $t^{\beta n}$ 的系数。把 $b_{n,k+i}$ 除以 $B(t)R(t)^{k+i}t^{-\beta n}$，$p=1$ 时再除以 2，所得记为 $I_i$。有 $I_1 I_{-1}/I_0^2=b_{n,k+1}b_{n,k-1}/b_{n,k}^2$。设

$$
 M=kv,\qquad \phi=yu,\qquad s=\sqrt M\,u .
$$

主根在 $|u|\le r$ 内的贡献是

$$
 \frac{y}{2\pi\sqrt M}
 \int_{|s|\le r\sqrt M}
 e^{k(L(u)-\mathrm i m u)}
       \frac{B(w)}{B(t)}\, e^{i L(u)}\,ds . \tag{4}
$$

上式最后一项中的 $i\in\{-1,0,1\}$ 是列偏移量，$\mathrm i$ 才是虚数单位。$k\ge8$ 时，忽略部分的绝对值至多为 $C_1 y\exp(-c_1 kt)$，其中 $C_1,c_1>0$ 可计算。

对于 $p\ge2$，小弧负根由第 1 节的模比几何衰减，另一个振幅比 $(\nu(w)+\epsilon)/(\lambda(w)+\epsilon)$ 模有界，例如可取 4。外弧对完整生成函数用非负系数，得到模界

$$
 2\left(1+4t\sin^2(\phi/2)/y^2\right)^{-(k+i+d+1)/2}.
$$

在 $|\phi|\ge yr$ 时取其中一半指数，利用 $\sin(|\phi|/2)\ge|\phi|/\pi$ 得指数衰减。$t\ge1/2$ 时余下一个分母幂的积分至多为常数乘 $y$，$t<1/2$ 时直接用 $2\pi\le4\pi y$。

对 $p=1$，原生成函数在 $x=w^2$ 上恰为 $B(w)R(w)^{k+i}+B(-w)R(-w)^{k+i}$，因为换号交换两根。提取偶次幂时两个积分相同，这解释了因子 2。此时在整圆上都有

$$
 \log\frac{F(t)}{|F(te^{\mathrm i\phi})|}
 \ \ge\ \frac{t(1-\cos(\phi/2))}{\sqrt{4U+1}} \qquad (|\phi|\le\pi).
$$

确实设 $F(w)=a e^{\mathrm i\theta}$。因 $\Re\sqrt{w^2+4z}\ge\sqrt3$，有 $|\theta|<\pi/2$。由 $F-z/F=w$ 得 $(a+z/a)\sin\theta=t\sin\phi$，故 $\theta$ 与 $\phi$ 同号或为零，且 $|\sin\theta|\le|\sin\phi|/2\le\sin(|\phi|/2)$。将等式乘 $e^{-\mathrm i\theta}$ 后取实部，得到
$$
 a-z/a\le a-(z/a)\cos(2\theta)=t\cos(\phi-\theta)\le t\cos(\phi/2).
$$
于是 $\log a\le\tfrac12\log z+\operatorname{arsinh}(t\cos(\phi/2)/(2\sqrt z))$。与 $\phi=0$ 时的等式相减，在 $0\le q\le t$ 上用 $d\operatorname{arsinh}(q/(2\sqrt z))/dq\ge1/\sqrt{4U+1}$ 即得。由此 $|B(w)/B(t)|\le2$，其中根差之比用 $\sqrt{(4z+1)/(4z-1)}<2$。此外还有分母给出的因子

$$
 \left(1+\frac{4t^2\sin^2\phi}{(1-t^2)^2}\right)^{-(k+i)/2}.
$$

在 $t<1/2$ 或 $|\phi|\ge\pi/2$ 时用 $F$ 的损失。在 $t\ge1/2,\ yr\le|\phi|\le\pi/2$ 时用分母的一半指数。$t\ge1/2$ 时仍保留一个分母幂积分，两个峰的总宽度为 $O(y)$。这些界只涉及 $\sin a\ge2a/\pi$（$0\le a\le\pi/2$）、$\log(1+b)\ge b/(1+b)$ 及 $\int_{\mathbb R}(1+a^2)^{-1}da=\pi$，例如统一可取 $C_1=10^3,\ c_1=r^2/(10^4(U+1))$。

## 3. 不用相邻列各自的一阶修正

记 $J=(I_1+I_{-1})/2,\ N=\sqrt{2\pi M}/y$。当 $M\ge1$ 时，存在可计算的 $C_2$ 使

$$
 |NI_0-1|+
 \left|N\frac{2M}{m^2}(I_0-J)-1\right|\le C_2/\sqrt M. \tag{5}
$$

证明要点在于对称平均的被积函数多出 $\cosh L$。在 (4) 的积分区间上，

$$
 \begin{aligned}
 \left|e^{k(L-\mathrm i m u)}-e^{-s^2/2}\right|
   &\le C^2 |s|^3 e^{-s^2/4}/\sqrt M,\\
 |B(w)/B(t)-1|&\le C |s|/\sqrt M,\\
 \left|\frac{2M}{m^2}(1-\cosh L)-s^2\right|
   &\le 100C^6 |s|^3/\sqrt M .
 \end{aligned}
$$

第一式沿两个指数间的线段积分，第三式用 $|L-\mathrm i m u|\le2C u^2,\ |L|\le2C|u|\le1$ 和余弦双曲函数的幂级数。高斯的零阶矩与二阶矩相同，所以 (5) 两个主项均为 1。这里给出取 $C_2$ 的具体办法。内弧误差可在全实线上积分 $10^4 C^{10}(1+|s|^6)e^{-s^2/4}/\sqrt M$。高斯尾用 $\mathbf1_{|s|>r\sqrt M}\le |s|/(r\sqrt M)$。第 2 节误差至多 $100 C_1 C^2 M^{3/2} e^{-c_1 M/C}$，用 $M^2 e^{-aM}\le4/a^2$。将这三项乘 $\sqrt M$ 后相加取有理上界即可。

取 $M_0\ge1$ 足够大，使 $C_2/\sqrt{M_0}\le\delta/8$ 及 $C^2/M_0\le\delta/4$。对 $M\ge M_0$，由 (5) 得

$$
 d=1-J/I_0\ \ge\ (1-\delta/4)m^2/(2M),\qquad 0\le d\le1 .
$$

因为 $I_i\ge0$，算术平均不等式给出

$$
 G_{n,k}\ge(k+1)\big(1-(J/I_0)^2\big)
 =(k+1)(2d-d^2)\ \ge\ (1-\delta)m^2/v .
$$

最后一步用 $2d-d^2$ 在 $[0,1]$ 递增，代入 $d$ 的下界。大参数情形已证。

## 4. 余量有界时的有效处理

剩下 $M<M_0$ 的位置，含 $\beta n=\gamma k$ 时约定 $t=M=0$。当 $k>2CM_0$ 时 $kt\le CM_0,\ t\le1/2$。由 (2) 积分 $\partial^2\log R$，得

$$
 0\le b=\beta n-\gamma k\le4 C^2 M_0 .
$$

低于 $\gamma k$ 的系数为零。只需考虑有限多个整数 $b$。置 $h=\rho+d$（$p\ge2$）或 $h=\rho+2d+\epsilon$（$p=1$），$j=b-h$。正根可写成

$$
 R(t)=t^\gamma R_0(1+\alpha t+\cdots),\qquad
 B(t)=t^h B_0(1+\cdots),\qquad R_0,B_0,\alpha>0.
$$

对于 $p\ge2$，$\alpha\ge1$ 来自几何分母和非降的 $\lambda/t$。对于 $p=1$，$\alpha=1/(2\sqrt z)$。$j<0$ 不在支撑上。$j\ge0$ 时，提取主根的这一项，除去 $R_0^k B_0$，得到 $k$ 的 $j$ 次多项式，首项为 $\alpha^j k^j/j!$。$p=1$ 时还要乘 2。相邻列对应 $k\pm1$ 与 $j\mp\gamma$。因而相邻乘积比趋于

$$
 \begin{cases}
 (j!)^2/((j-\gamma)!(j+\gamma)!),&j\ge\gamma,\\
 0,&j<\gamma ,
 \end{cases}
$$

严格小于 1。下面说明为何可以算出一致起点。

* $p\ge3$ 时，负根比含 $t^{p-2}$ 因子，故 $k>j+\gamma+2$ 后没有贡献。只截到 $j+\gamma$ 次时，所有 $p>j+\gamma+2$ 的主根系数也都相同，取一个代表即可。
* $p=2$ 时负根也给出同样次数上界的多项式，另乘 $(\nu_0/\lambda_0)^{k+i}$，这里 $\lambda_0,\nu_0$ 是 $\lambda/t,\nu/t$ 的常数项。其模比至多 $1-1/(20(U+1))$。负根归一化后可直接以绝对系数和乘该几何幂控制。
* 每个多项式由有限次幂级数运算得到，其系数是 $1\le z\le U$ 上连续的代数函数。以实量词消去或直接的区间界求首项的正下界及其余系数绝对值的上界。除以首项后，误差因此至多 $A/k+A(1-1/(20(U+1)))^{k-1}$，$A$ 可由前述有限表取上界。右邻余量为负时直接使用零系数。

将误差压到使相邻乘积比小于 1 与所列极限的中点，再增大 $k$ 使 $G>1$。所有取界都有有限步骤。合并两段得到 (1)。
