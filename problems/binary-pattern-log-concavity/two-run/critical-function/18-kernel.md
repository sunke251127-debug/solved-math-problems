# 小倾斜双根的区间实现

2026-12-21 · [命题](18-contact.md) · [积分](18-integrals.md) · [求积余项](18-error.md) · [区间核](two_shallow.hpp) · [覆盖](two_shallow.cpp) · [记录](verification/two_shallow.txt)

在本目录运行

```text
python -B -E -S -X utf8 verify.py --processes 4 two-shallow
```

计算的对象是积分页式 (4)、(5)、(6) 以及接触页式 (3)，用绝对误差 $6\cdot10^{-6}$ 包住各积分，包括混合导数。以下说明怎样在 $u$ 或 $y$ 接近零时也做这些运算。

## 1　实数与复数

沿用[原区间核](window_high.cpp)中的 I、Trig、eminus 及基本运算，二进制 64 位浮点，最近舍入，关闭快速数学和乘加收缩。四则运算端点外扩 $2^{-49}|x|+2^{-90}$，开平方用平方反查。$q=\sqrt u$ 的下端接近零时直接用零，右端可用 $\sqrt{u_{\max}+10^{-10}}$。额外函数
$$
 \operatorname{exprel}(x)=\int_0^1\exp(vx)\,dv
$$
单调，导数在 $[0,\operatorname{exprel}(x)]$。近零端点将自变量除以 256 后用至 17 次的 Taylor 多项式，再由 $f(2x)=f(x)(1+xf(x)/2)$ 恢复。初始误差预算 $2\cdot10^{-16}$ 足够，因为 $|x/256|\le.1/256$。余下端点直接求商。$\operatorname{sinc}(x)$ 与 $(1-\cos x)/x^2$ 的导数模分别不超过 $|x|/3,|x|/12$，用余弦积分即得。

D 记录函数值和初段 $t$ 导数，Weight 记录这种数对及其点号导数。对不含 $t$ 导数的后段，两者的运算仍保持同一顺序。用两种复数表示
$$
      \text{Z 型}\quad A+\mathrm i qB,\qquad
      \text{W 型}\quad A+\mathrm i B/q .
$$
两种类型相乘的实部为 $A_1A_2-B_1B_2$，从而可以先保留奇阶虚部，直到最终取实部才消去 $1/q$。ZW、WW 是带点号导数的相应类型。代码中的字母 Z 作类型名时与积分页的函数 $Z$ 区分。

## 2　中心化对数和有限和

以 $\omega=(G_0-H)G_0,\ S_0=\operatorname{sinc}^2(Hqh/2),\ x=u\omega h^2 S_0$，有
$$
 \begin{aligned}
 \Re B &=-\frac12\omega h^2 S_0\frac{\log(1+x)}x,\\
 \Im B/q &=-h^3(G_0-H/2)\omega
   \int_0^1\frac{v^2\operatorname{sinc}^2(Hqhv/2)}
   {1+\omega u h^2 v^2\operatorname{sinc}^2(Hqhv/2)}\,dv .
 \end{aligned}
$$
第二式由对 $\arg T$ 求导后扣去均值再积分。第一式用
$\log(1+x)/x=2\sum_{j\ge0}(x/(2+x))^{2j}/((2+x)(2j+1))$，从 $j=3$ 起用几何余项。第二式只需把 $\operatorname{sinc}^2$ 放在 $[S_0,1]$，分母放在 $[1,1+\omega u h^2]$。初段求导用
$$
   0\le G_0'-1/2\le H/6,\qquad 0\le-\omega'\le H/6,
   \qquad |\partial_H S_0|\le H u h^2/6 .
$$
前两式可将 $G_0-H/2=(H/2)\coth(H/2)$ 求导，并用 $\coth v-1/v\le v/3$（乘以 $\sinh v$ 后比幂级数）。也可由 $(G_0-H/2)'=(G_0-H/2-\omega)/H$ 及 $1-\omega\le H^2/12$ 得到。零点附近 $G_0=1+H/2+[.08,.084]H^2$ 在 $[0,.25]$ 成立，乘以 $1-\exp(-H)$ 后用交错级数至七阶即可。

以 $M_j$ 表示按 $\exp(-X_i)$ 归一化的 $X_i$ 的 $j$ 阶矩，直接求和得到 $b=-M_1$。分离
$$
       v=U-1=-b\zeta+u T_n .
$$
在 $T_n$ 的实部、虚部除以 $q$ 后，另提出 $h^2,h^3$，分别用余弦至 18 次、正弦至 19 次。所提因子以外的误差界为
$$
       \frac{(u h^2)^9 M_{20}}{20!},\qquad
       \frac{(u h^2)^9 M_{20}t}{42\cdot20!}.
$$
这是 Taylor 余项及 $|X_i|\le t/2$。初段对余项求导还要考虑权重。归一化权重的对数导数绝对值至多 1，矩幂由 $t^j$ 求导，故导数误差在这两个位置均小于 $10^{-18}$，用 $u h^2\le400/192,\ t\le1/8$ 即可。

## 3　根因子与小差分

由 $dZ/dU=C$，
$$
  C=\sum_{j\ge0}c_jv^j,\qquad Z=\sum_{j\ge0}\frac{c_jv^{j+1}}{j+1},
  \qquad c_0=1,\quad c_1=-e^2,\quad
  c_{j+1}=-e^2\frac{(2j+1)c_j+jc_{j-1}}{j+1}.
$$
$|c_j|\le e^j$，例如对 $0\le\theta\le\pi$ 平均
$(1+ev(e+\mathrm i\sqrt{1-e^2}\cos\theta))^{-1}$，用半角正切代换可得 $C$，而幂级数系数直接满足该界。实际在提去 $v^2$ 或 $v^3$ 后截到 $j=14$。取 $M\ge|\Im v/q|$，设 $d=e_{\max}^{15}2^{13}/.83$，则这些余项的实部和虚部除以 $q$ 分别用 $d,9Md$ 控制，初段 $t$ 导数用 $16d,1024(1+M)d$。确实 $|v|\le2$，
$|\Im(v^j)/q|\le j2^{j-1}M$，初段有 $|v_t|\le2,\ |\Im v_t/q|\le20$，后两式分别将有限和与其正弦部分求导，使用 $h\le20,\ |X_i|\le1/16$。代入几何级数和其前两阶导数即得。

程序分别抽出 $C-1,Z,D_1$ 的一次虚部 $-c_1 b\zeta,-b\zeta,(1-e^2)b\zeta/2$。剩余项带因子 $u$，用
$$
      v^2/u=u(\Re T_n)^2-(\Im v/q)^2+2\mathrm i q(\Re T_n)(\Im v/q)
$$
形成。以 $Z_c=(Z+b\zeta)/u$ 为例，主振幅中 $bQ\zeta+QZ=eZ_c$，但求点号导数仍用 $Q D_1$。这样避免在估计振幅时出现两个大的相反相位。

置 $R=\exp(u A+\mathrm i q B_1)$，则 $A=\Re B+e\Re Z_c,\ B_1=h(G_0+a)+\Im(B+eZ)/q$。用 W 型形成
$$
 f=\frac{R-1}{u},\qquad
 \Re f=A\operatorname{exprel}(uA)\cos(qB_1)
        -B_1^2\frac{1-\cos(qB_1)}{(qB_1)^2},\quad
 q\Im f=B_1\operatorname{sinc}(qB_1)\exp(uA).
$$
两个差分即 $-u f^2/(2R)$ 和 $(1+R^{-1})f/2$，点号微分用 $\dot R/R=e D_1$。处理 $\mathcal N_i$ 时，未标记部分为 $-2\sinh(y_i Z)/(uy)$，用 $\sinh x/x=(\operatorname{exprel}(x)+\operatorname{exprel}(-x))/2$ 及正弦比形成；其点号微分为 $-2(y_i/y)\cosh(y_i Z)D_1/u$。标记部分显式抽取 $\nu/(uy)=w/((1+u)(1+e+ew))$，求点号导数时分母 $uy$ 固定，如[积分页](18-integrals.md)约定。

## 4　由积分推出不等式

三个方向偏移中的 $\ell$ 依次按四种方向取 $0,1,1,2$。先求积再加误差，后段的差分先乘 $E_i$ 再加误差。Result 用积分页式 (4)、(5) 计算两种奇偶性的下界，初段另查 $1+uy l_i>0$。置 $d=\operatorname{artanh}(e)/e$，用幂级数及几何余项。中行的系数 $y/(\exp(2dy)-1)$ 对 $d,y$ 都递减，在 $y<.001$ 用 $[1/(2d)-y,1/(2d)]$。后段预乘 $E_0$ 时改用此系数加 $y$。其余行分母没有零点。偶数行的 $h_i$ 用 $\max(0,-E_i/u-y E_i l_i)$ 上界，在第一项可把 $u$ 换成盒的右端点。

对每个 $p$ 从 $u\in[0,1/192],y\in[0,40]$ 及两段 $t$ 出发，在 $y_0,12$ 处切分，$p=2$ 的后段另在 $t=3$ 切分。先用 $yu/(1+u)\le.08$ 缩小盒。每盒只在所需各下界均严格正时通过，否则二分，无法在给定深度内完成则报错。只在盒内可能有 $F<1$ 且 $y>y_0$ 时才要求斜率，$\mu$ 的分母此时有正下界。[驱动程序](two_shallow.py)分别调用两个编译版本并按整数模式排序。记录中的 margin 是不同不等式下界与 1 取小后的诊断量，证明只用其符号。
