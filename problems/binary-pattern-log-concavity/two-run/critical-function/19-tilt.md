# 实际模式参数 2 至 24 的小倾斜全范围

2026-12-21 · [接触与导数](18-contact.md) · [双根积分](18-integrals.md) · [另一种倾斜](15-body.md) · [小单格参数](19-tiny.md) · [计算记录](verification/two_tilt.txt)

仍用[原始四方向](03-window-full.md)和[接触页](18-contact.md)的记号，$p\ge P\ge2,\ k\ge K$。本页取 $K<10^{18}$，故 $m'=j(K)+1\le10^{18}$。实际得分没有上限。只讨论 $z>0$ 且中心及两邻列都为正的情形，其余用零权重的已知严格性或 $G=k+1$。

**定理。** 若 $2\le p\le24,\ k\ge192,\ z\le W$，用 $t$ 表示
$$
              t(N+1)/p=rM(t),\qquad H=t/p
$$
的解。在 $0<t\le6,\ H\le2$，每个 $G=D$ 的点都满足
$$
       p=P,\quad r\text{ 为奇数},\quad F<1,\quad
       e\le.08,\quad (r+1)e\le40,\qquad (G-D)'_-<0 .
$$
解的存在唯一性见[格距方程](10-integral.md)。具体地，$M/H$ 是自由几何均值与铺砖正根的对数导数之和，随 $H$ 从零到无穷由无穷严格降至 2。右邻列正保证 $N+1>2r$。在 $e\le.08,\ y=(r+1)e\le40$ 时已由[接触定理](18-contact.md)给出，以下证明余域严格。

## 1　 $0<t\le1/8$ 时保留长度的一阶项

写 $u_0=N/p,\ v=1/p,\ \lambda=z/p^2$。由 $M=G_0+t/2-be\ge1$，有 $u_0\ge8r-1/2$。若 $z\le3p$，用[共同安全段](03-window-full.md)的严格性即可，因 $Z(2)>34,\ Z(3)>130$，从 3 起共同下界已超过 $3\cdot24$。以下 $z>3p$。实际 $p>P$ 时用[格距余量引理](15-axis.md)第 2 节。取 $p=P$，沿用该引理的斜线和两步行列式，得
$$
 R<\frac s{s+1}\exp(-.04/u_0)
 \begin{cases}
         1,&r\text{ 偶},\\
         1+E_r(\lambda\exp\Delta),&r\text{ 奇},
 \end{cases}
 \qquad
 E_r(x)=\frac{x^r}{C_r(1,x)^2},\qquad
 \Delta=\frac{vs}{u_0-r(1+v)/2-sv}\le1.2vs/u_0<.077 .              \tag{1}
$$
确实斜线分式见[长串式 (2)](08-tail.md)，其分母不大于 $u_0$，分母减分子大于
$$
     .94/(2\exp(.4)(1+\exp(.4)/2))-1/(3\cdot2.5)>.04.
$$
两步行列式只需把原引理的 $0.4$ 下降幂对数导数上界换为 $\Delta/v$，因为只在 $u_0-r/2-qv/2$ 和 $u_0-r/2$ 之间比较，$q$ 为单格数。偶行立即严格。

设 $r$ 奇，$m=r+1$。如果 $m+1\ge2(m'+1)$，就有 $m+1>(m'+1)\exp\Delta$，由[奇列号比较](08-tail.md)第 2 节已得 $G>D$。否则 $m<2.1\cdot10^{18}$。在 $\lambda\le x\le\lambda\exp\Delta$ 令
$$
  \sigma_x=\operatorname{arsinh}(1/(2\sqrt x)),\quad
  Y_x=m\sigma_x,\quad
  \mu_x=m\tanh\sigma_x\coth Y_x-\tanh^2\sigma_x .
$$
由于 $F\le\exp(1/16)$，$\tanh\sigma_x\ge e/(\exp(1/16+.077/2))>.90 e$。又 $z>3p$ 给 $\lambda>1/8$，故 $\cosh^2\sigma_x<3$。本节只需 $e>.08$ 或 $y>40$。前者给 $Y_x>.072m$，后者给 $Y_x>36$。因此
$$
 m\frac{d\log(1+E_r(x))}{d\log x}
 \le m\mu_x E_r(x)\le 13mY_x\exp(-2Y_x)<.001 .
$$
末步分别用 $m\ge193$ 和 $m<2.1\cdot10^{18}$。于是 (1) 中奇行因子的增长小于 $\exp(.001\Delta/m)$，被斜线因子吸收。由 $R<s(1+E_r(\lambda))/(s+1)$、$m\ge m'$ 即得 $G>O_j(P,z)\ge D$。

## 2　两种积分半径的对照

以下 $1/8\le t\le\min(6,2p)$。若 $e\le.0011$，则本页余域必有 $y>40$，此时用[实弧估计](19-tiny.md)。取 $e\ge.0011$。记 $\ell=s+1-r$，令 $\widehat t$ 满足
$$
 \widehat t(N+1)/p=rM(\widehat t)+\ell-c(\widehat t),\qquad
 c(w)=7/4+\min(5/4,3w/p).
$$
记 $L=\min(6,2p)$。在 $L$ 处 $c(L)\ge2$。对 $w\le L$ 有
$$
 \frac{d}{dw}(M(w)/w)=-V(w)/w^2,\qquad
 V=\omega+e(\omega-\eta)+b^2e(1-e^2)\ge.724 ,
$$
用[方差记号](15-body.md)以及 $\omega\ge\eta$。故任取 $w$ 在 $t$ 左侧或右侧，两侧均有
$$
          |w(N+1)/p-rM(w)|\ge .724 r\,|1-w/t|.
$$
在 $[t(1-3/(.724r)),\min(L,t(1+3/(.724r)))]$ 两端加上 $c(w)-\ell$ 后异号或有零。于是可取
$$
         .119<\widehat t\le L,\qquad |\log(\widehat t/t)|<.022 .
$$
由 $d\log e/d\log t=(1-e^2)b$、$|b|\le t/2\le3$，得到 $\widehat e>.936e>.001$。若 $e>.08$，则 $\widehat e>.074,\ r\widehat e>14$。若 $y>40$，则 $r\widehat e>36$。

## 3　带平移的积分核验

因此在带帽的参数上只需要
$$
 .119\le \widehat t\le L,\quad .001\le\widehat e\le1,\qquad
 r\ge192,\quad r\widehat e\ge14,\qquad
 \widehat e\le.073\ \Longrightarrow\ r\widehat e\ge36.               \tag{2}
$$
用[原高列求积](03-window-high.md)的普通配置，半径 12，512 阶，误差扣除 $0.000008$。[中间长度证明](15-body.md)第 2 节在 $\widehat H\le2,\ \widehat t\le6$ 只用到了单格支撑、$\widehat e\ge.001$ 和 $\widehat t(1-u_*)<22$，故其关于余项、根号及相位的论证不变。低至 $p=2$ 时，$H\le t,\ |b|\le t/2$ 及单格支撑 $[0,t]$ 仍然成立。近零消去所需的根模比上界 $.99962$ 对 $\widehat e=.001$ 也适用。节点处按[弧上区间公式](03-window-arcs.md)第 1 至 4 节，根的次项用逐盒下界，无法用根时用整行。这里没有用原程序的 $\lambda$ 上限推断 $\widehat e$。

[驱动](two_tilt.cpp)在 (2) 中分别以 $\widehat e$ 的两个区间为自由坐标，$\widehat t$ 按整数分段。对每个盒的 $\widehat e$ 上端 $b_0$，用 $192$ 与 $\lfloor14/b_0\rfloor$ 的较大者作 $r$ 下界，$b_0\le.073$ 时改用 $\lfloor36/b_0\rfloor$，除法下取整前向下包围。使用[原核](window_high.cpp)的 test，对 $1/\sqrt r$ 从零起全区间、三种 $\ell$、两种首边标记的有效组合同时核实原页式 (3)。盒内不能确认即二分，有深度上限。由算术几何平均得 $R<Q_k$，即 $G>Q_k\ge D$。

~~~text
python -B -E -S -X utf8 verify.py two-tilt
~~~
