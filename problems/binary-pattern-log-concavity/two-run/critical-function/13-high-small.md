# 小模式在大权重段的严格比较

2026-12-21 · [定义与斜率](09-axis.md) · [有界权重段的积分估计](13-compact.md) · [长串比较](09-tail.md) · [有理核验](high_small.py) · [记录](verification/high_small.txt)

取 $1\le P\le54,\ K\ge10^{18}$，$j$ 为首个不小于 $K$ 的奇数，$m=j+1$。记 $\Lambda=z/P^2$，$D=D_K(\Lambda)$，$W$ 为[方向 IV 的一阶根](04-critical.md)，用原始权重表示。

**定理。** 若 $0<z\le W$ 且 $D\le0.2$，则 $\Gamma_{P,K}(z)<0.129$。若进一步有 $D<0.13$，则 $P\ge18$，对四方向的每个正中心都有
$$
             G_{n,k}>D\qquad(P\le p\le54,\ k\ge K).                \tag{1}
$$
在 $z=W,\ D<0.13$ 时，方向 IV、$p=P,k=j$ 的长串二阶修正严格为正。

所以这一段的安全点满足 $D<0.13$，而且 (1) 在安全点相对于 $0<z\le W$ 的一个邻域内也成立。此处仅处理实际参数 $p\le54$，没有对 $p\ge55$ 的有限串作排除。

## 1　参考列和密度的两个界

令
$$
 \sigma=\operatorname{arsinh}\frac1{2\sqrt\Lambda},\quad
 y=m\sigma,\quad \xi=\tanh\sigma,\quad
 E_j=\frac{\cosh^2\sigma}{\sinh^2 y},\quad
 \mu_j=m\xi\coth y-\xi^2,\qquad T_j=\mu_j E_j/(1+E_j).
$$
由[奇列公式](08-tail.md)式 (8) 和 $z\le W$，
$$
 D=Q_j(1-mE_j),\qquad Q_j=m/(m+1),\qquad
 mT_j\le P+1+J_j,\qquad 0<J_j\le2\xi .
$$
选奇列是因为 $D\le0.2<Q_K$。这时 $z>10^{32}$。否则 $\sigma\ge4.9\cdot10^{-17}$，所以 $mE_j\le5m\exp(-2(m-1)\sigma)<0.001$，与 $D\le0.2$ 矛盾。

**大模式给出的上界。** 取允许的 $p'=1500$，$z_0=10^{32}$，用[密度公式](../density-shape.md)在 $x=\exp(-71.3/1500)$ 求值。使用[有界权重段](13-compact.md)第 1 节的 $T,\bar m,e,b,\mu,V$。直接有 $20.54<T<20.55,\ 0.9522<e<0.9524$，所以
$$
 \frac{\mu^2}V\le
 \frac{(2+20.55+749\cdot0.0478+0.9524\cdot20.55)^2}
 {20.54\cdot21.54+(749-20.55)^2\cdot0.9522(1-0.9524^2)}<0.129 .
$$
因 $b>0$，保持 $e$ 不变降低 $x$，由 $\partial_{\log x}\log z=-2b$ 可遍及 $z\ge z_0$。固定 $e$ 时 $\mu^2-0.129 V$ 随 $T$ 严格递增，故以上严格上界保持。由[密度上界](../envelope-finite.md)即得 $\Gamma_{P,K}<0.129$。

以下均取 $D<0.13$。我们将用
$$
\begin{gathered}
 18\le P\le54,\quad 20<y<\min(64,1.22P),\quad
 0.869<mE_j\le1.002(P+1.001)/y<3,\\
 m<\exp(130),\qquad z<2m^2<3k^2 .
\end{gathered}                                                     \tag{2}
$$
确实 $\sigma<10^{-13}$，$\mu_j\ge\max(1,0.999 y)$，$E_j/(1+E_j)\ge1/\cosh^2 y$。若 $y\le20$，取 $y\le1$ 或 $1\le y\le20$ 分别用 $1$ 和 $0.999y$ 作均值下界，得 $mT_j>55.001$（$y/\cosh^2 y$ 在 $y\ge1$ 递减）。故 $y>20$，$E_j<10^{-15}$。由 $D<0.13$ 有 $mE_j>0.869$，于是
$$
                 0.867 y < mT_j <P+1.001 .
$$
若 $P\le17$，同样用 $y/\cosh^2 y$ 得 $y>21.4$，而 $0.867\cdot21.4>18.001$。这就给出 $P,y$ 的范围及 $mE_j$ 的上界。最后用 $E_j\ge4e^{-2y}$ 和 $z=P^2/(4\sinh^2\sigma)$ 即得其余界。

**小模式自身的密度下界。** 在 $18\le p\le54$ 对任意正权重及 $0<x<1$，有
$$
                H_p(x,z)=\mu^2/V>8/(p-2)\ge2/13 .                  \tag{3}
$$
固定 $e$ 取 $T=0$ 比较，用 $a=4/(p-2)$，有 $(1+a-e)^2\ge4a(1-e)\ge2a e(1-e^2)$。再用[密度分界](../density-shape.md)第 2 节 $\mu^2-2aV$ 对 $T$ 严格递增。

## 2　中短串的正根误差

取 $u=(n-\epsilon)/p<3r+4,\ r=k+\rho,\ s=k+d$，方向参数见[四方向表](03-window-full.md)。沿用[有界权重段](13-compact.md)的 $R,B,\partial$ 和 $I_i,J,\Delta$，将该文半径 $t$ 改记为 $x$，$1-t$ 改记为 $Y$，$m$ 改记为 $a_0$，积分变量 $u$ 改记为 $w$。此处 $p\ge18$，即 $\beta=1,\gamma=2$。当 $n>2k$ 取唯一鞍点
$$
 \partial\log R=\mu=n/k,\qquad
 a_0=Y\mu,\qquad v=Y^2 V,\qquad M=kv,\qquad H=a_0^2/v .
$$
否则在支撑端直接处理。第 1 节和密度公式给出
$$
       1\le a_0\le30,\quad x\le v<6.5a_0^2,\quad 1/Y\le\mu<3p+0.001.
$$
全页中的 $e$ 都是实密度参数，指数函数有时写作 $\exp$。

**支撑端及小半径。** 若 $0\le x<10^{10}/k$，用[有界权重段](13-compact.md)第 4、5 节的 $\alpha=2,\ C_*=6$，将 $D_*$ 改为 $4k^{1/8}$。确实 $|w|\le1/D_*$ 时 $|S(w)-1|\le1/17$ 且
$$
               |4zw^{p-2}|\le 12k^2/D_*^{16}=12/4^{16}.
$$
所以原式 (6) 的对数和振幅系数界都适用。实际小圆上 $|S(w)-1|<2\cdot10^{-8}$，$|4zw^{p-2}|<10^{-80}$，负根比小于 $1/2$。有
$$
 D_* x\le4\cdot10^{10}k^{-7/8}<0.00001,\qquad
 D_*^2 x/\alpha\le8\cdot10^{10}k^{-3/4}<0.01 .
$$
故原式 (7)、(8) 及整圆比较仍给 $G>1$。其中 $D_*/\alpha\le9000$ 仅用于支撑端，需要替换。在 $l<1200,\ q=l/((k+i)\alpha)$ 时
$$
       D_*q\le2401 k^{-7/8},\qquad
       2(k+i)D_*^2 q^2\le1.16\cdot10^7 k^{-3/4}.
$$
这仍给正根相对误差小于 $0.00024$。负根多出至少 $(p-2)(k+i)$ 次，无贡献，原阶乘比较不变。

**其余半径。** 下文取 $x\ge10^{10}/k$，故 $M\ge10^{10}$。令
$$
 w_*=x\exp(\mathrm iYw),\quad L=\log(R(w_*)/R(x)),\quad
 A=B(w_*)/B(x),\quad \mathcal P=\exp(k(L-\mathrm i a_0w)),\quad q=w\sqrt M .
$$
取复圆盘半径 $r_0=0.004$。原文式 (4) 的 $|L''|\le3v,\ |A|\le2$ 只用 $p\le54$ 及 $e\in(0,1)$，故仍成立。内弧为实 $|w|\le r_0/2$。令 $N=\sqrt{2\pi M}/Y$，记 $I_i^-$ 为内弧的负根贡献（包含符号），$I_i^+=I_i-I_i^-$，$J^+=(I_{-1}^++I_1^+)/2$。则
$$
 |NI_0^+-1|+\left|\frac{2k}{H} N(I_0^+-J^+)-1\right|
                 \le\frac{1.4\cdot10^8}M .                         \tag{4}
$$
以下列出相对原文式 (5) 的全部变动。

1. 在 $|L|\le\eta a_0 |w|$ 中改取 $\eta=1+6.5 C m_0 r_0/4$，其中 $C=3,\ m_0=30$，仍有 $|L|<1$。指数和振幅的 $a_1,a_2,b_1,b_2$ 不变。双曲余弦项使用
   $$
    c_0=\eta^4/10+(6.5 C)^2/4,\quad
    d_1=6.5 C m_0+c_0m_0^2r_0/2,\quad d_2=13 b_1m_0+c_0m_0^2 .
   $$
   这是将 $v<a_0^2$ 改为 $v<6.5a_0^2$。代入原文合并后的矩界并加高斯补尾，所得小于 $1.32\cdot10^8$。
2. 外弧按整行估计，模至多 $2\exp(-8\cdot10^{-7}kx)$，由 $\sin(|\phi|/2)\ge|\phi|/\pi$、$\phi=Yw$ 得到。为允许任意大的 $k$，用 $f=e(1-e^2)\le4zx^{p-2}$、(2) 和 $w_0\le T(1+T)$ 得 $v\le2x+676\cdot4zx^{p-2}<\exp(271)x$。因此外弧在 (4) 左侧的误差乘 $M$ 后至多
   $$
    10^4 M^{5/2}\exp(-8\cdot10^{-7}kx)
     \le 10^4\exp(678)(kx)^{5/2}\exp(-8\cdot10^{-7}kx)<1 .
   $$
   $I_i^+$ 已扣除内弧负根，无须将它计入这里。

## 3　内弧的负根与首个奇列

本节仍取 $x\ge10^{10}/k$。用 $\lambda_+,\lambda_-$ 表示正负特征根。按原文积分，$NI_i^-$ 的被积函数为
$$
  -\mathcal P A\exp(iL)
     \frac{\lambda_-(w_*)+\epsilon}{\lambda_+(w_*)+\epsilon}
     \left(\frac{\lambda_-(w_*)}{\lambda_+(w_*)}\right)^{k+\rho+i},
           \qquad\frac{dq}{\sqrt{2\pi}} .                            \tag{5}
$$
其中 $i=-1,0,1$ 为列偏移。由前页同一复圆盘上的估计，$\mathcal D(w_*)=1/e(w_*)$ 满足
$$
 \Re\mathcal D(w_*)\ge0.86/e,\quad
 |\mathcal D(w_*)|\le1.14/e,\quad
 -\log|\lambda_-/\lambda_+|\ge
             \frac{2\Re\mathcal D(w_*)}{1+|\mathcal D(w_*)|^2}>0.7e .
$$
最后用 $\lambda_-/\lambda_+=(1-\mathcal D)/(1+\mathcal D)$。式 (5) 中不含根比幂的部分模至多 $8\exp(-q^2/4)$，用 $|L|\le1.585\cdot30|w|<0.1$ 及正根的相对变化小于 $0.15$。

**当 $ke\ge100\log k$。** 有 $|NI_i^-|<k^{-60}$，故 (4) 换回完整的 $I_0,J$ 后右端至多 $0.015$。由[算术平均不等式](13-compact.md)式 (2) 和 $H/(4k)=a_0^2/(4M)$ 得
$$
 G_{n,k}\ge H\frac{1-0.015}{1+0.015}
               \left(1-\frac{a_0^2}{4M}\right)>0.14>D.
$$

**当 $ke<100\log k$。** 由 $e\ge1/\sqrt{1+4z}>1/(4m)$ 和 (2) 得 $k<400\exp(130)\log k$，故 $\log k<150$。从
$$
 e<15000/k,\qquad
 1-e^2\le 4zx^{p-2}e^2\le12k^2 x^{16} e^2
$$
得 $x>0.1,\ M>0.1k$。此时要保留负根幂的指数常数 2。我们有
$$
                   |NI_i^-|\le1.001\exp(-2ke)+k^{-2}.              \tag{6}
$$

确实在 $|q|>40$ 用 $8\exp(-q^2/4)$ 积分即小于 $k^{-2}$。在 $|q|\le40$ 有 $|w|\le1.3\cdot10^{-7}$。因 $|e(w_*)|\le1.16e$ 在复圆盘上成立，且奇次系数纯虚，故
$$
 \Re e(w_*)\ge e(1-2\cdot1.16|w/r_0|^2)\ge e(1-2.5\cdot10^{-9}).
$$
用 $\operatorname{arctanh} a=a+O(a^3)$（$|a|<0.01$ 时余项模不超过 $|a|^3$），得
$$
  -\log|\lambda_-/\lambda_+|
       =2\Re\operatorname{arctanh} e(w_*)\ge 2e(1-3\cdot10^{-9}).
$$
因此根比幂至多 $\exp(-2ke+0.0001)$。正根在该短弧上的相对误差由 Cauchy 界至多 $2\cdot1.15 |w|/r_0<0.000075$，所以 (5) 中首边因子模小于 $1.00016$。再用
$$
 |A|\le1+1000|w|,\quad
 |\exp(iL)|\le\exp(1.585\cdot30|w|),\quad
 |\mathcal P|\le\exp(-q^2/2+q^2|w/r_0|^2/2)
$$
即得 (6)。末式取自原文 $R_4$ 的实部误差。

**指数变化的上界。** 令 $h=-p\log x$，
$$
  A_p(h)=\frac{S(x)}{p x^{(p-2)/2}}
      =\frac1p\sum_{l=0}^{p-1}\exp\!\left((p/2-1-l)h/p\right).
$$
有 $A_p(h)\ge1-2/p^2$。在 $0\le h\le1$ 将指数按中心配对，用 $\cosh q\ge1+q^2/2$ 得
$$
 A_p(h)\ge(1-h/(2p))(1+(1-p^{-2})h^2/24)
            \ge1-h/(2p)+h^2/25 .
$$
右端最小值为 $1-25/(16p^2)$。又 $A_p(1)>1=A_p(0)$，故 $h>1$ 用凸性即可。

由于 $e/\sqrt{1-e^2}=(p/P)A_p(h)\sinh\sigma$，有 $e\ge(1-10^{-20})(1-2/p^2)y/m$。记右端为 $c$。函数 $k\exp(-2ck)$ 在 $k\ge m-2$ 递减，故由 (2)
$$
    4k\exp(-2ke)\le 1.00001\,mE_j\exp(4y/p^2).                   \tag{7}
$$
这里用 $E_j\ge4\exp(-2y)$ 和 $4y/m+2\cdot10^{-20}y<10^{-6}$。

**与基准比较。** 由 (4)、(6)、(7)，$M>0.1k$ 且 $H\le9000$，得到
$$
 |NI_0-1|<10^{-8},\qquad
 |2kN(I_0-J)-H|\le10^{-8}H+1.002\,mE_j\exp(4y/p^2).
$$
故 $|\Delta|<5000/k$。无论 $\Delta$ 取何符号，$I_{-1}I_1\le J^2$ 均给出
$$
 G_{n,k}\ge(k+1)(2\Delta-\Delta^2)
    \ge H-1.003\,mE_j\exp(4y/p^2)-0.001 .                          \tag{8}
$$
这里由 (2) 有 $4y/p^2<0.272$。再用 $\exp q-1\le1.16 q$ 于 $0\le q\le0.272$，可得
$$
 mE_j(1.003\exp(4y/p^2)-1)
 \le1.002(p+1.001)\left(\frac{0.003}{20}
                     +\frac{1.003\cdot1.16\cdot4}{p^2}\right)<0.28 .
$$
对 $18\le p\le54$ 逐一代入即可。另一方面，$1/Y\le\mu<3p+0.001$，从而
$$
 a_0=1+pY/2-Ybe\ge1+pY/2-26e>1.166,\qquad
 v\le x+(1+676)e<1.000001 .
$$
故 $H>1.35$，而 $D=Q_j(1-mE_j)\le1-mE_j+10^{-15}$。代回 (8) 证明了 $u<3r+4$ 时的 (1)。

## 4　长串在 $p\ge18$ 的加强

余下 $u\ge3r+4$。只在本节中，$v=1/p$，$M=r+1$，$\lambda=z/p^2$。沿用[长串比较](09-tail.md)的下降幂 $f_s$、单格耗时 $U$、铺砖质量 $C_i^s$ 和均值 $\widetilde m_{i,l}$。原[斜线比较](03-window-tail.md)第 1、2 节适用于 $p\ge8$，偶数 $r$ 因 $\lambda>1$ 已完成。下设 $r$ 为奇数，写
$$
 \begin{gathered}
 t=s/u\le1/3,\quad \beta=\epsilon v C_{r-1}^s/C_r^s,\quad
 R=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2},\\
 R=\frac{s}{s+1}R_*
 \frac{u-sv-\widetilde m_{r+1,s}}{u-(s-1)v-\widetilde m_{r-1,s-1}},
 \qquad
 R_*\le1+\frac{E_r(\lambda\exp\Delta_*)}{(1+\beta)^2},\\
 A_*=\frac{r(1+v)}{2s}+v<0.584,\qquad
 \Delta_*=\frac{vt}{1-A_*t}-2\log(1+0.0415t^2)
     \le vt-0.0423t^2 .
 \end{gathered}                                                    \tag{9}
$$
这里 $R_*$ 是三行均用 $f_s$ 的比。原[逐格方差增益](09-tail.md)只须把 $0.0403$ 换成 $0.0415$，因为 $(1-v^2)(1-1/s)/24>0.0415$。末式用 $\log(1+a)\ge a/(1+a)$ 和 $v\le1/18$。

若 $p>P$ 或 $\Delta_*\le0$，由 $\Delta_*\le v/3<2\log(p/P)$（当 $p>P$）和[奇列比较](08-tail.md)第 2 节即得结论。下设 $p=P,\ \Delta_*>0$。当 $M+1\ge(m+1)\exp\Delta_*$ 时同页已给 $G>D$，故可取 $M<1.019m$。用第 1 节的 $\sigma,\xi$，照[一阶项的传递](08-tail.md)第 3 节，在 $m\sigma>20,\ M\ge m$ 下有
$$
 \begin{gathered}
 \mu_r=M\xi\coth(M\sigma)-\xi^2<1.001\cdot1.019\cdot1.22p<1.25p,\\
 E=E_r(\Lambda),\quad \omega=E/(1+E),\quad T_r=\mu_r\omega,\quad
 d_{r,s}=p+1+J_r-sT_r\ge d_j\ge0,\qquad 0<J_r\le2\xi<10^{-12}.
 \end{gathered}
$$
该处关于 $M$ 的导数比较只需 $\sigma<0.021,\ M\sigma\ge3$。因 $\mu_r\Delta_*\le1.25/3$，在该范围 $\exp a-1\le a+0.58a^2$，由[权重积分](09-tail.md)第 4 节得到
$$
 \log R_*-\log(1+E)\le
    T_r(\Delta_*+0.58\mu_r\Delta_*^2)-\beta\omega
    \le T_r(vt-0.002t^2)-\beta\omega.                            \tag{10}
$$
确实 $0.0423-0.58\cdot1.25/18>0.002$，且 $\beta\le2v$。

**均值差。** [独立块插值](08-tail.md)第 4 节在本范围给出
$$
 v+\widetilde m_{r+1,s}-\widetilde m_{r-1,s-1}
       \ge 1+v+vJ_r-0.30t-\delta,\qquad
 \delta=\min(2\beta,10^{-12}).                                   \tag{11}
$$
核对常数如下。偶行耗时减去行号一半后是若干独立的
$\operatorname{Bernoulli}(\pi)(U_1+U_2-1)$ 之和，在两个相邻偶行间逐个增加参数，总增量为 $J_r$。删除一个块或取中间参数时，[方差证明](03-discrete-long.md)第 2 节和[原界](03-window-tail.md)第 1 节照用。所有下降因子至少 $u-r-3-sv>0.64u$，指数倾斜不超过 $t/0.64<0.54$。因 $\cosh(0.54)/6+v^2\exp(0.54)<2/9$，加权方差至多 $(r+1)/8$，加权均值对剩余长度的导数介于 0 与 $(r+1)s/(8(0.64u)^2)<0.31t^2$ 之间。

像原插值证明那样，固定新增块的选择变量为 0 或 1，再将剩余质量和均值分别记为 $(C_0,F_0),(C_1,F_1)$。对新增耗时 $|\zeta|\le1$，质量模比在 $\exp(\pm2t)$ 之间，剩余均值的变化至多 $0.31t^2$。故
$$
 |F_1-F_0-v|\le\exp(4t)-1+0.31t^2\le9t .
$$
均值对 $\pi$ 的导数为 $(F_1-F_0)C_0C_1/((1-\pi)C_0+\pi C_1)^2$，乘子在 $\exp(\pm2t)$ 之间，所以导数至少为 $v-20t$。最后把剩余长度增加 1，及把左列下降幂从 $s$ 改为 $s-1$，两步损失至多 $0.31t^2$ 与 $(r-1)/(8\cdot0.64u)$。连同 $20tJ_r$，总损失小于 $0.30t$。首边标记的损失同原证明至多 $2\beta$，也至多 $v/(0.58\alpha)<10^{-12}$，其中 $\alpha=(1+\sqrt{1+4\Lambda})/2$。这就得到 (11)。

**保留分母。** 对左列任一确定铺法和任一单格，固定其他耗时。按 $f_{s-1}$ 加权的单格分布除以按 $\exp(-0.54U)$ 倾斜的分布，其比随 $U$ 非减，由下降幂对数导数上界即知。因此单格均值至少为 $1/2-0.54/4=0.365$，这里用倾斜均值的导数是方差的负值，且方差至多 $1/4$。双格每格耗时 $1/2$。计首边标记，左列至少有 $r-2$ 格，故
$$
 u-(s-1)v-\widetilde m_{r-1,s-1}
       \le u-0.365(r-2)\le u(1-0.36t).
$$
这消去了 (11) 中的 $0.30t$ 损失，还留有严格余量。

**合并。** 取 $R_0=s(1+E)/(s+1)$。由 (9) 至 (11) 和刚得的分母界，
$$
 \log(R/R_0)
    \le\frac ts\left(-v d_{r,s}-(0.06+0.002sT_r)t+
                  1.14\delta-\frac{s\beta\omega}{t}\right)
    \le -0.05t^2/s .                                              \tag{12}
$$
若 $sT_r\le0.8p$，则 $v d_{r,s}\ge0.2$。若 $sT_r>0.8p$，则 $s\omega>0.64$，当 $t\le0.25$ 时末两项之和非正，否则用 $1.14\delta<0.01t$。故 $G>O_r(\Lambda)\ge D$，完成 (1)。

在 $z=W,\ D<0.13$，取 $r=k=j,\ s=m$ 和方向 IV，沿足够小的正 $t$ 有 $\Delta_*>0$，$M=m$，故 (12) 适用。此时 $R(0)=R_0$ 且一阶项为零，按[长串二阶比较](08-tail.md)第 5 节沿格点取极限得 $G''(0)\ge0.1(k+1)R_0/s>0$。从 $t$ 改写为 $1/n$ 只乘以正的平方因子。

## 5　常数复算

~~~sh
python -B -E -S -X utf8 high_small.py
~~~

[有理脚本](high_small.py)核对密度见证、参数范围、矩界、双根积分和长串余量的标量不等式。[记录](verification/high_small.txt)中的结果使用正文推导和所引各页的比较公式。
