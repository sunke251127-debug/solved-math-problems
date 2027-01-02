# 小模式与有界权重下的显式列截断

2026-12-21 · [原始四方向](03-window-full.md) · [密度分离与长串](12-uniform.md) · [大列估计](../envelope-tail.md) · [有理核验](compact_bound.py) · [记录](verification/compact_bound.txt)

**命题。** 若
$$
 1\le p\le54,\qquad 1\le z\le Z=1\,187\,800,\qquad k\ge k_0=10^{18},
$$
则四方向的全部正中心都有
$$
                      G_{n,k}>D_k(z/p^2).
$$
这里用实际的 $p,k$ 取基准。若 $n/k\ge10^5$，则 $(n-\epsilon)/p\ge1000(k+\rho+1)$，直接用[长串比较](12-uniform.md)第 5 节。余下范围将证明更强的 $G_{n,k}>1$。

## 1　把密度余量和方差一起估计

沿用[大列估计](../envelope-tail.md)第 1、2 节。$p=1$ 时 $(\beta,\gamma)=(2,3)$，$p\ge2$ 时取 $(1,2)$。置 $x=t^\beta,\ y=1-t,\ \partial=t\,d/dt$，$r=k+\rho,\ s=k+d$。设 $\lambda,\nu$ 是和为 $x+\cdots+x^p$、积为 $-zx^p$ 的正负根，记
$$
 R(t)=\frac{x\lambda}{1-x},\quad
 B(t)=\frac{x^\epsilon}{1-x}\left(\frac{x}{1-x}\right)^d
              \lambda^\rho\frac{\lambda+\epsilon}{\lambda-\nu},
 \quad m=y\partial\log R,\quad v=y^2\partial^2\log R,\quad M=kv .
$$
若 $\beta n>\gamma k$，取唯一的 $t\in(0,1)$ 满足 $\partial\log R=\beta n/k$。等号时取 $t=0$，直接到第 5 节。更小的次数没有支撑。

按[密度公式](../density-shape.md)取 $T=x/(1-x)$，$\bar m,w_0$ 为 $0\le j<p$ 按 $x^j$ 加权的均值、方差，设
$$
\begin{gathered}
 S=\sum_{j=0}^{p-1}x^j,\quad a=zx^{p-2}/S^2,\quad
 e=(1+4a)^{-1/2},\quad f=e(1-e^2),\quad c=(p-2)/2,\quad b=c-\bar m,\\
 \mu=2+T+c(1-e)+e\bar m,\qquad V=T(1+T)+ew_0+b^2f,\qquad
 F=\mu^2-V .
\end{gathered}
$$
则 $\mu=n/k,\ T<10^5,\ m=\beta y\mu,\ v=\beta^2y^2V$。令 $H=m^2/v$。我们要用的余量为
$$
              (H-1)M=k\beta^2y^2 F>2.5\cdot10^{-7}k.                \tag{1}
$$
事实上，[密度分离](12-uniform.md)第 2 节已证 $p\le54,\ 0<z\le Z'=1\,188\,000$ 时 $F>0$。在 $T\ge0.15$ 时固定 $e$，把 $T$ 降低 $h=10^{-6}T(1+T)$。因 $\partial_T\log z=-2b/(T(1+T))$、$|2b|\le54$，新权重至多 $Z\exp(54\cdot10^{-6}/0.89^2)<Z'$。用固定 $e$ 时的 $F_T\ge2$ 得 $F>2h$，再用 $\beta^2 y^2 T(1+T)\ge x\ge3/23$。在 $T<0.15$ 时，$p\le13$ 用[密度分界](../density-shape.md)第 2 节的平方和得 $F(0,e)>0.004$，$p\ge14$ 用 $c^2 f\le26^2\cdot4Z(3/23)^{12}<0.08$。此时 $y>1/2$，也足够。

直接有
$$
 \begin{array}{c|cc}
 &m&v\\ \hline
 p\ge2&[1,30]&[t,m^2)\\
 p=1 &[1,4]&[10^{-4}t,m^2)
 \end{array}
$$
第一行用 $\bar m\le(p-1)/2$。第二行来自
$$
 F_1(t)=\frac{t+\sqrt{t^2+4z}}2,\quad
 \lambda=tF_1(t),\quad R=\frac{t^3F_1(t)}{1-t^2},\quad
 v=\frac{4t^2}{(1+t)^2}+\frac{4zty^2}{(t^2+4z)^{3/2}},
$$
在 $t\ge1/2$ 用第一项，在 $t<1/2$ 用第二项。另有 $y^{-1}<200002$。

## 2　主要半径上的复圆盘和外弧

将 $b_{n,k+i}$ 除以 $B(t)R(t)^{k+i}t^{-\beta n}$ 得到 $I_i$，$p=1$ 时另除以 2。后一情形根的交换正好是 $t\mapsto-t$，偶次系数只需保留正根。记
$$
 J=(I_{-1}+I_1)/2,\qquad \Delta=1-J/I_0.
$$
若 $0\le\Delta\le1$，算术平均给出
$$
               G_{n,k}\ge(k+1)(2\Delta-\Delta^2).                  \tag{2}
$$

本节和下节取下表中的 $t$ 范围。表中 $r_0$ 是复圆盘半径，$m_0$ 是 $m$ 的上界。
$$
 \begin{array}{c|c|ccccc}
 &t\text{ 下界}&r_0&C&A_0&m_0&M\text{ 下界}\\ \hline
 p\ge2&2.2\cdot10^{-10}&0.004&3&2&30&2.2\cdot10^8\\
 p=1&2\cdot10^{-8}&0.1&2&3&4&2\cdot10^6
 \end{array}                                                        \tag{3}
$$
置 $w=t\exp(\mathrm i y u)$，$L(u)=\log(R(w)/R(t))$ 取 $L(0)=0$，$A(u)=B(w)/B(t)$。对 $|u|\le r_0$ 有解析界
$$
                    |L''(u)|\le Cv,\qquad |A(u)|\le A_0 .          \tag{4}
$$

**核对 $p\ge2$。** 用 $|e^\xi-1|\le|\xi|\exp|\xi|$ 与 $y\bar m\le1$ 得
$$
 |S(w)/S(t)-1|<0.005,\quad
 |(1-w)/y-1|<0.005,\quad
 |a(w)/a(t)-1|\le
 \frac{\exp(52r_0)-1+2\cdot0.005+0.005^2}{0.995^2}<0.25 .
$$
令 $D=\sqrt{1+4a}$，则 $|D(w)/D(t)-1|\le0.25/(1+\sqrt{0.75})$。由 $\lambda=tS(1+D)/2$，$\lambda,\lambda+\epsilon$ 的相对误差均小于 $0.15$，根差的模至少为原值的 $0.85$ 倍。代入 $B$ 得振幅界。

在复圆盘上用 $w_0=\sum_{i,j}(i-j)^2 x^{i+j}/(2S^2)$，其模至多为实值的 $\exp(106r_0)/0.995^2<1.56$ 倍。由 $x\,d\bar m/dx=w_0$ 及 $y\sqrt{w_0}\le1$ 得 $|b(w)-b(t)|\le0.0063\sqrt{w_0(t)}$。又 $|e(w)/e(t)|<1.16$，$|f(w)/f(t)|\le1.25/(0.75)^{3/2}<1.93$。把
$$
 |b(w)|^2\le1.1 b(t)^2+11\cdot0.0063^2 w_0(t),\qquad f(t)\le e(t)
$$
代入 $L''=-y^2 V(w)$，连同几何项的模比 $\le\exp(r_0)/0.995^2$，即得 (4)。

**核对 $p=1$。** 此时 $|w|<1$，$|w/t-1|<0.106$，$(1-w^2)/(1-t^2)$ 与 1 的差至多 $2t^2r_0\exp(2r_0)/(1+t)<0.123$。$(w^2+4z)/(t^2+4z)$ 与 1 的差小于 $0.056$。将这些界用于 $\partial^2\log R$ 的两项并乘原来的 $y^2$ 即得 (4) 第一式。用 $F_1'/F_1=1/\sqrt{w^2+4z}$ 沿直线积分，得 $|\lambda(w)/\lambda(t)|<1.18$，根差的模比大于 $0.87$。代入 $B$ 得第二式。

**去掉外弧。** 取 $\phi=yu$ 为实转角，仅保留 $|\phi|\le yr_0/2$ 的正根积分。对 $I_i$ 的误差统一小于 $20\exp(-170 k/k_0)$。以下使用[大列估计](../envelope-tail.md)第 2 节的整圆界。

* $p\ge2$ 时，外弧模至多 $2(1+4t\sin^2(\phi/2)/y^2)^{-k/2}$，用 $\sin(|\phi|/2)\ge|\phi|/\pi$ 与 (3) 即可。内弧有 $\Re D(w)>0.85,\ |D(w)|<2\sqrt{1+4Z}$，故 $|\nu(w)/\lambda(w)|\le1-1/(20(Z+1))$。另有 $|(\nu(w)+\epsilon)/(\lambda(w)+\epsilon)|<2$，正根幂模比至多 1，见下节的 $\Re L\le0$。
* $p=1$ 时，$|B(w)/B(t)|\le2$，正根幂给出的模比至多 $\exp(-(k-1)t(1-\cos(\phi/2))/\sqrt{4Z+1})$。当 $t<1/2$ 或 $|\phi|\ge\pi/2$ 时用 $|\phi|\ge0.025$ 和 $1-\cos(\phi/2)\ge\phi^2/10$。当 $t\ge1/2,\ yr_0/2\le|\phi|\le\pi/2$ 时，分母另给 $(1+4t^2\sin^2\phi/(1-t^2)^2)^{-(k-1)/2}$，用 $\sin|\phi|\ge2|\phi|/\pi$。

## 3　对称平均差的实部

令 $N=\sqrt{2\pi M}/y$。本节证明
$$
 |NI_0-1|+\left|\frac{2M}{m^2}N(I_0-J)-1\right|\le\frac{E}{M},
 \quad E=\begin{cases}10^8,&p\ge2,\\130000,&p=1.\end{cases}       \tag{5}
$$
用 $q=\sqrt M\,u$ 作变量，令
$$
 P=\exp(k(L-\mathrm i m u)),\quad P_0=\exp(-q^2/2),\quad
 D_0=\frac{2M}{m^2}(1-\cosh L).
$$
据[系数积分](../envelope-tail.md)式 (4)，在 $|q|\le r_0\sqrt M/2$ 上分别积分 $PA$ 和 $PAD_0$，测度为 $dq/\sqrt{2\pi}$。只需比较其实部与 $P_0$ 和 $P_0 q^2$。

**局部误差。** 由 (4) 对 $L''$ 用 Cauchy 界。实 $|u|\le r_0/2$ 时
$$
 L=\mathrm i m u-vu^2/2+\mathrm i c_3u^3+R_4,\quad c_3\in\mathbb R,\quad
 |c_3|\le\frac{Cv}{6r_0},\qquad |R_4|\le\frac{Cv u^4}{6r_0^2}.
$$
奇次系数纯虚来自 $L(-u)=\overline{L(u)}$，振幅也有此性质。于是 $\Re L\le-vu^2/4$。记
$$
 a_1=2A_0/r_0,\quad a_2=a_1/r_0,\quad
 b_1=C/(4r_0),\quad b_2=C/(6r_0^2),\quad W=\exp(-q^2/4).
$$
振幅用几何级数，指数沿两指数之间的线段积分，实部再用 $1-\cos\theta\le\theta^2/2$，得到
$$
\begin{aligned}
 |A-1|&\le a_1 |q|/\sqrt M,&
 |\Re A-1|&\le a_2 q^2/M,\\
 |P-P_0|&\le b_1 |q|^3 W/\sqrt M,&
 |\Re P-P_0|&\le (b_2 q^4+b_1^2 q^6/2)W/M .
\end{aligned}
$$
因此 $|PA-P_0|\le (a_1 |q|+b_1 |q|^3)W/\sqrt M$，并且
$$
 |\Re(PA)-P_0|\le
  \big(a_2 q^2+(b_2+a_1b_1)q^4+b_1^2q^6/2\big)W/M.
$$

再令 $\eta=1+C m_0 r_0/4$，$c_0=\eta^4/10+C^2/4$。有
$$
 \begin{aligned}
 |D_0-q^2|&\le d_1 |q|^3/\sqrt M,&
 d_1&=Cm_0+c_0m_0^2r_0/2,\\
 |\Re D_0-q^2|&\le d_2 q^4/M,&
 d_2&=2b_1m_0+c_0m_0^2 .
 \end{aligned}
$$
确实，令 $E_2=L-\mathrm i m u$，则 $|E_2|\le Cv u^2/2,\ |\Im E_2|\le b_1v|u|^3$，而 $v<m^2$。由 $|L|\le\eta m|u|<1$ 可用 $|\cosh L-1-L^2/2|\le|L|^4/20$。展开 $L^2$ 时交叉项在实部中只取 $\Im E_2$，就给出 $d_2$ 中的第一项。

**合并。** 在 $PAD_0-P_0 q^2$ 中分别估计 $(PA-P_0)q^2$、$P_0(D_0-q^2)$ 与两个差的乘积。$W\,dq/\sqrt{2\pi}$ 的零到八阶偶矩为 $\sqrt2$ 乘以 $1,2,12,120,1680$。因此两个局部误差乘以 $M$ 之和至多为
$$
 \sqrt2\left(14a_2+132(b_2+a_1b_1)+900b_1^2+12d_2+
                        d_1(12a_1+120b_1)\right).
$$
高斯补尾乘 $M$ 后至多 $16/r_0^2$，用外弧指示函数不超过 $4q^2/(r_0^2 M)$。第 2 节去掉部分归一化后再乘 $M$ 至多
$$
 20MN(1+4M/m^2)\exp(-170 k/k_0)
 \le 10^{14} k^3\exp(-170 k/k_0)<1
$$
（用 $M\le900k,\ y^{-1}<200002$）。三项相加即得 (5)。

**从积分回到计数。** 有
$$
       \Delta\ge \frac{m^2}{2M}\frac{M-E}{M+E}>0 .
$$
右端不超过 $m^2/(2M)$，由 (2) 得
$$
        G_{n,k}\ge H\frac{M-E}{M+E}\left(1-\frac{m^2}{4M}\right).
$$
当 $H\ge4$，由 (3) 的 $M$ 下界直接大于 1。当 $H<4$，由 (1) 得 $(H-1)M>2.5\cdot10^{-7}k>4(2E+m^2/4)$，同样大于 1。

## 4　余下小半径的整圆估计

现在 $t$ 小于表 (3) 相应下界。在零点附近写
$$
 R(w)=w^\gamma R_0\exp\!\left(\alpha w+\sum_{j\ge2}\ell_j w^j\right),
 \qquad B(w)=w^h B_0 A_*(w),\qquad A_*(0)=1 .
$$
这里 $R_0,B_0>0$，$p=1$ 时 $h=\epsilon+\rho+2d$，$p\ge2$ 时 $h=\rho+d$。以下取
$$
\begin{array}{c|ccc}
 &\alpha&D_*&C_*\\ \hline
 p=1&1/(2\sqrt z)&4&10^4\\
 p=2&1+1/\sqrt{1+4z}&16&10^4\\
 p=3&2+z&6\alpha&6\\
 p\ge4&2&4400&6
\end{array}
$$
在 $|w|\le1/D_*$ 上，$|\log(R(w)/(w^\gamma R_0))|\le1$，$|A_*(w)|\le C_*$。因此
$$
 |\ell_j|\le D_*^j\ (j\ge2),\qquad
 |[w^j]A_*|\le C_*D_*^j\ (j\ge1).                                   \tag{6}
$$

逐项核对如下。

* $p=1$ 用 $F_1'/F_1$，$|\log(F_1(w)/\sqrt z)|\le1/(4\sqrt3)$，另加 $-\log(1-w^2)$ 的模至多 $1/15$。振幅中把根差除以 $w$，得到 $\sqrt{w^2+4z}$，若 $\epsilon=1$ 还有 $|1+wF_1(w)|\le1+\sqrt Z\exp(1/(4\sqrt3))/4$。
* $p\ge2$ 记 $D_1=\sqrt{S(w)^2+4zw^{p-2}}$，$U=(S(w)+D_1)/2$。则 $R/w^2=U/(1-w)$，而
  $$
       B/w^h=\frac{U^{\rho+1-\epsilon}(1+wU)^\epsilon}
                         {(1-w)^{1+d}D_1}.
  $$
  $p=2$ 时 $|S-1|\le1/16$，$|D_1^2-D_1(0)^2|\le33/256$，故 $|D_1-D_1(0)|<0.03$。正、负根除以 $w$ 后在零点的模都大于 $0.6$，相对误差小于 $0.08$。正根振幅和以同一 $B_0$ 归一化的负根振幅均满足所列模界，负根 $R$ 除以其自身的 $w^2$ 首项后也满足对数界。
* $p\ge3$ 时 $|S-1|\le1/17$，$|4zw^{p-2}|\le2/3$，故 $|D_1^2-1|<0.79$，$|D_1|>0.45$，$|U-1|<0.31$。由 $|\log(1+\xi)|\le|\xi|/(1-|\xi|)$ 得到所需的对数界，代入振幅得模小于 6。表中 $\alpha$ 均由一阶项直接求得。

对 $p\ge2$，在实际的小圆 $|w|=t$ 上还可用 $|\nu(w)/\lambda(w)|\le1-1/(20(Z+1))$。这是因为此时 $|S(w)-1|<10^{-9}$，$p\ge3$ 时 $|4zw^{p-2}|<0.0011$，或直接将第 2 节的根比证明用于 $D_1/S$。同样 $|(\nu(w)+\epsilon)/(\lambda(w)+\epsilon)|\le2$，用 $|\lambda(w)|<10^{-5}$ 或 $\epsilon=0$。

**整圆。** 设 $t>0$，记 $a_*=\partial\log R$，$V_*=\partial^2\log R$，$M_*=kV_*$。四行都满足
$$
 D_*/\alpha\le9000,\quad D_*t\le0.0016,\quad
 D_*^2 t/\alpha\le0.01,\quad \alpha t<0.0003,\quad
 C_*D_*t\le0.0096.
$$
令 $\ell_1=\alpha$。由 (6)，$j\ge2$ 部分的 $\sum j^l|\ell_j|t^j$ 除以 $\alpha t$，对 $l=1,2,3$ 分别小于 $0.021,0.041,0.081$。因此
$$
 0<a_*-\gamma<1.03\alpha t,\qquad
             0.95\alpha t<V_*<1.05\alpha t<0.001.                 \tag{7}
$$
在 $w=t\exp(\mathrm i\phi),\ |\phi|\le\pi$，令
$$
 L=\mathrm i\gamma\phi+\sum_{j\ge1}\ell_j t^j(e^{\mathrm i j\phi}-1),
 \qquad P=\exp(k(L-\mathrm i a_*\phi)),\qquad A=B(w)/B(t).
$$
用 $1-\cos(j\phi)\le j^2(1-\cos\phi)$，$|\sin q-q|\le |q|^3/6$，可得
$$
\begin{aligned}
 -1.1 V_*(1-\cos\phi)&\le\Re L\le-0.9 V_*(1-\cos\phi),\\
 |\Im L-a_*\phi|&\le0.2V_*|\phi|^3,\qquad
 |L-\mathrm i\gamma\phi|\le0.001|\phi|,\\
 |A\exp(-\mathrm i h\phi)-1|&\le0.011|\phi|.
\end{aligned}                                                       \tag{8}
$$
最后一行用 $|A_*(t)|\ge1-C_*D_*t/(1-D_*t)$ 和 $\sum_{j\ge1}j C_*(D_*t)^j$。

**设 $M_*\ge1000$。** 置 $q=\sqrt{M_*}\phi$，用 $dq$ 作积分测度。于是 $2\pi\sqrt{M_*}I_0$、$2\pi\sqrt{M_*}(I_0-J)$ 分别是 $PA$、$PA(1-\cosh L)$ 的积分，加上可能的负根贡献。上面的根比及 $|A|\le1.04,\ \Re L\le0$ 表明这两个误差都小于 $0.001/M_*$，例如同时用
$$
        100k^{3/2}\exp(-(k-1)/(20(Z+1)))<0.001
$$
控制误差乘 $M_*$ 后的值。

当 $|q|\le3$，有 $|\phi|<0.1$，且 $|k(\Im L-a_*\phi)+h\phi|\le(0.2\cdot27+9)/\sqrt{1000}<0.46$。由 (8) 得
$$
 \Re(1-\cosh L)\ge0.48\gamma^2\phi^2,\qquad
 |\Im(1-\cosh L)|\le0.001\gamma^2\phi^2 .
$$
这里用 $|\Im L|\le0.301$，$1-\cos b\ge b^2/2-b^4/24$ 和 $|\Re L|\le0.55 V_* \phi^2$。在整圆上另有
$|1-\cosh L|\le|L|^2\cosh(\Re L)/2\le0.51\gamma^2\phi^2$。
故中心区间给出
$$
    \Re\big(PA(1-\cosh L)\big)
                 \ge0.4\gamma^2\phi^2\exp(-0.55 q^2).
$$
乘以 $M_*/\gamma^2$ 后，积分下界用 $[0,1],[1,2],[2,3]$ 的右端指数，至少为
$$
      \frac{0.8}{3}\big(e^{-0.55}+7e^{-2.2}+19e^{-4.95}\big)>0.39.
$$
在 $|q|>3,\ |\phi|\le1$，用 $|P|\le e^{-0.4 q^2}$ 得相同单位的损失至多
$$
  1.08\int_3^\infty q^2 e^{-0.4 q^2}\,dq
   \le 1.08\left(\frac{3}{0.8}+\frac1{12\cdot0.4^2}\right)e^{-3.6}<0.13 .
$$
若 $|\phi|>1$，则 $|P|\le e^{-0.4M_*}$，积分损失至多 $20M_*^{3/2}e^{-0.4M_*}<0.001$。同样取绝对值得 $2\pi\sqrt{M_*}I_0<4$，用 $1.04\sqrt{\pi/0.4}<3$。故 $\Delta\ge0.05\gamma^2/M_*$，由 (2)、(7) 有 $G_{n,k}\ge(k+1)\Delta>1$。

## 5　支撑端的阶乘比较

余下 $M_*<1000$，也包括 $t=0$。置 $j=\beta n-\gamma k-h$。由 (7)，$j\le 1000\cdot1.03/0.95$。若 $j<0$ 则中心系数为零，若 $0\le j<\gamma$ 则右邻为零。以下取 $j\ge\gamma$，令 $a=k+i,\ l=j-\gamma i$，其中 $i=-1,0,1$，于是 $0\le l<1200$。

提取正根的系数，以
$$
             B_0R_0^a\frac{(a\alpha)^l}{l!}
$$
为单位。$p=1$ 时照旧把总系数除以 2。把 $\exp(a\alpha w)$ 的取系数次数降低 $b$ 后，系数比至多是 $q^b$，其中 $q=l/(a\alpha)$。因此将 (6) 的绝对系数和代入，有
$$
 \left|\frac{[w^{\beta n}]B(w)R(w)^a}{B_0R_0^a(a\alpha)^l/l!}-1\right|
   \le (1+2C_*D_* q)\exp(2aD_*^2 q^2)-1 <0.00024 .
$$
此处 $D_*q\le9000\cdot1200/a$，$a\ge10^{18}-1$。

$p\ge3$ 时负根多出至少 $(p-2)a$ 次，无贡献。$p=2$ 时，负根在零点除以 $w$ 后与正根的模比至多 $1-1/(20(Z+1))$。用第 4 节的负根对数及振幅系数界，且 $(a\alpha)^l/l!\ge q^{-l}$（$l=0$ 时按 1），得负根贡献的绝对比例至多
$$
            2C_*\exp(-a/(20(Z+1))+2aD_*q)<10^{-6}.
$$
故三列的相对误差都小于 $\xi=0.00025$。相邻乘积比至多为
$$
\begin{aligned}
 &\left(\frac{1+\xi}{1-\xi}\right)^2
  (1-1/k)^{j+\gamma}(1+1/k)^{j-\gamma}
     \frac{(j!)^2}{(j-\gamma)!(j+\gamma)!}\\
 &\qquad\le
   \left(\frac{1+\xi}{1-\xi}\right)^2
      \left(\frac{1200}{1201}\right)^2 <1-\frac1{k+1}.
\end{aligned}
$$
最后用 $\gamma\ge2$，将阶乘比写成 $\gamma$ 个至多 $j/(j+1)$ 的因子。故 $G_{n,k}>1$，证明完毕。

## 6　常数核验

~~~sh
python -B -E -S -X utf8 compact_bound.py
~~~

[程序](compact_bound.py)使用有理运算检查 (1)、复圆盘、外弧、(5) 的矩界，以及小半径和阶乘比较中的常数。[输出](verification/compact_bound.txt)仅记录这些标量不等式，无穷参数范围的推导见正文。
