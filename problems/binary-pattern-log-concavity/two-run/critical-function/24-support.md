# 短串的权重上限和支撑附近的整系数检验

2026-12-21 · [全轴范围](24-axis.md) · [短串归约](23-belt.md) · [程序](two_support.py) · [整系数记录](verification/two_support.txt) · [有理常数](two_cone_limits.py)

## 1　参数

沿用[短串归约](23-belt.md)第 6 节。取小参数表以外的 $2\le P\le24,\ K<10^{18}$，实际 $\max(3,P)\le p\le24,\ k\ge R=\max(192,K)$，$0<z\le W$。四方向 $(\epsilon,\rho,\delta)$ 如[原模型](03-window-full.md)，$r=k+\rho,\ s=k+\delta,\ \ell=n-r-s$。在两邻列均正时 $\ell\ge2$。只须讨论 $\lambda=z/p^2<R^2/4$。

若 $3\le p\le7$，有更强的
$$
 \frac{z}{P^2}<\min\left(\frac{k^2}{24},\frac{1.44k^2}{\log^2 k}\right).
 \tag{1}
$$
当 $p=3$ 时可将 24 换成 36。当 $p=3,4$ 时分别取 $C=.36,.55$，还有
$$
 \sigma_*=\operatorname{arsinh}\frac P{2\sqrt z}>\frac{\log(r/C)}{2r}.
 \tag{2}
$$

**证明。** 由[小参数表](07-small.md)，$j=j(K)>P,\ 18\le m=j+1\le k+2$。用[斜率页](18-contact.md)式 (8) 前的长串一次项，右端保留原起点 $P$。若 $\sigma_*\le a/u$，其中 $u\ge k$ 且 $a/u\le3.14/192$，写 $\xi=\tanh\sigma_*,\ \psi(s)=2s/\sinh(2s)$，则
$$
 P+1.033>P+1+2\xi\ \ge\
 m(m\xi\coth(m\sigma_*)-\xi^2)
 \frac{\cosh^2\sigma_*}{\cosh^2\sigma_*+\sinh^2(m\sigma_*)}
 \ \ge\ .999m\psi(ma/u).
$$
确实分数至少为 $\operatorname{sech}^2(m\sigma_*)$，且 $\xi/\sigma_*\ge1-\sigma_*^2/3,\ m\sigma_*\coth(m\sigma_*)\ge1$。函数 $m\psi(ma/u)$ 先升后降，故在 $18,u+2$ 两端取下界。第一端超过 16。第二端用 $.999\cdot4ua\exp(-2a-4a/u)$，得到下表。

| $u$ | $a$ | 下界 | 适用 $p$ |
|---|---|---:|---|
| $k$ | $2.45$ | 13 | 3 至 7 |
| $k$ | $(5/12)\log k$ | 19 | 3 至 7 |
| $k$ | $3$ | 5.35 | 3 |
| $r$ | $\log(r/.36)/2$ | 4.2 | 3 |
| $r$ | $\log(r/.55)/2$ | 6 | 4 |

各行的 $a/u$ 递减，$ua\exp(-2a)$ 递增，故代 192 即可。均与 $P\le p$ 矛盾。用 $\operatorname{arsinh}(v)\le v$ 和 $2.45>\sqrt6$ 得 (1)，末两行即 (2)。

## 2　短串支撑

在 $2\le\ell\le45$ 有 $G>1$。本节的计算只使用 $k\ge192$ 和 $0\le z\le p^2 k^2/L$，其中 $p\le7$ 时 $L=24$，其余 $L=4$。

沿用[支撑容斥](15-edge.md)第 1 节的整系数行。令 $i=-1,0,1$，$F=(\ell+2)!$，$(x)_a$ 为下降幂。对首边标记 $0\le c\le\epsilon$、双格数 $g\ge0$ 和容斥数 $a\ge0$，置 $d=\ell-2i-\epsilon+c-(p-2)g-pa$，只取 $d\ge0$。则 $F b_{n,k+i}$ 为下式的和
$$
 \frac{(-1)^a F z^g}{g!a!d!}
 (k+\rho+i-c-g)_g(k+\rho+i-c-2g)_a
 (2k+\rho+\delta+2i-c-2g+d)_d .
$$
此处 $g+a+d\le\ell+2$，$2g+a+c\le2(\ell+2)+1<k-1$，所以分母整除且支撑约束自动成立。

记三行为 $A,B,C$。代 $k=192+u$ 后检查 $T=kB^2-(k+1)AC$ 关于 $u,z$ 的系数。若均非负且常数正则完成。否则以 $J=\lfloor2\ell/(p-2)\rfloor$ 为次数上界，把
$$
          L^J(1+v)^J T\left(u,\frac{p^2 k^2 v}{L(1+v)}\right)
$$
展开为 $u,v$ 的多项式。每项系数非负，且每个 $v^i,\ 0\le i\le J$ 的系数在 $u=0$ 严格正。最高次给出权重右端。故 $G>1$。程序以整数运算覆盖 $22\cdot4\cdot44=3872$ 组。
