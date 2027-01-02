# 有限模式长度下的高列证书

[连续积分的除差与下和](03-envelope-high.md) · [最短串](03-discrete-short.md) · [长串](03-discrete-long.md) · [程序](discrete_high.cpp) · [覆盖记录](verification/check_discrete_high.txt)

## 1　结论和格点反演

对每个 $p\ge381288,\ 0\le z/p^2\le70.151,\ k\ge240$，四方向所有有限支持中心都满足 $G>D(p,z,k)$。在 $u=(n-\epsilon)/p\le5r/2+4$ 时还满足 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2<Q_k$。本页说明由连续模型转回有限格点的改动。区间计算保留整个 $0\le1/p\le1/381288$。

长串由[离散估计](03-discrete-long.md)处理。以下 $u\le5r/2+4$，并假定 $n/k>p/96$，另一种情形见[支撑边缘证明](03-discrete-short.md)。令
$$
 t>0,\quad H=t/p,\quad x=\exp(-H),\quad
 L=\frac{x}{1-x},\quad U=L(1-x^p),\quad
 \xi_\pm=\frac{U\pm\sqrt{U^2+4zx^p}}2 .
$$
以下用 $\lambda=z/p^2$，$m=s+1-r\in\{0,1,2\}$。按[行计数](01-zeta2.md)，三行都是在同一次数 $N+1=n-\epsilon+1$ 提取系数
$$
 L^{s+1+j} W_{r+j}
 = L^m (L\xi_+)^{r+j}\frac{\xi_++\epsilon}{\xi_+-\xi_-}
 \left(1-\frac{\xi_-+\epsilon}{\xi_++\epsilon}
              (\xi_-/\xi_+)^{r+j}\right),\quad j=-1,0,1.
$$
外圆弧可直接用完整行，避免分开两根。

记
$$
 \begin{aligned}
 G_0&=\frac H{1-\exp(-H)},&g_0&=G_0-H,&
 \omega&=G_0g_0,\\
 \alpha&=\frac t{\exp(t)-1},&\eta&=\frac{t^2\exp(-t)}{(1-\exp(-t))^2},&
 e&=(1+4\lambda\eta/g_0^2)^{-1/2},\\
 a&=G_0-\alpha,& b&=t/2-a,&W&=\omega-\eta,\quad f=e(1-e^2).
 \end{aligned}
$$
在 $H=0$ 取连续值。令 $M,V$ 为 $\log(L\xi_+)$ 的一阶、二阶导数分别乘 $-t,t^2$，有
$$
 M=G_0+ea+(1-e)t/2,\qquad V=\omega+eW+b^2 f .
$$
取 $t\in[2/5,200]$ 使 $t(N+1)/p=rM+m-7/4$。左端点有 $M>1.15$，右端点有 $M<2.002$，由 $u\le5r/2+4,\ n/k>p/96$ 和 $k\ge240$ 知有解。

在 $t'=t(1-\mathrm i y)$ 上反演，$0\le y\le\pi/H$，以 $v=\sqrt r\,y$ 积分。用 $T=L(t')/L(t),\ S=\xi_+(t')/\xi_+(t)$，令 $\mathcal R=TS$，以 $\mathcal A$ 表示 $(\xi_++\epsilon)/(\xi_+-\xi_-)$ 在 $t'$ 与 $t$ 的比。则同[连续证明第 1、2 节](03-envelope-high.md)，主根核为
$$
 T^m\mathcal A\,\mathcal R^{r+j}\exp(-\mathrm i y t(N+1)/p).
$$
该文 (2)、(3) 的对称平均、剥去高斯项及其余量公式保持原样，改用 $A_m=(T\exp(-\mathrm i y))^m\mathcal A$ 以及这里的 $M,V,\mathcal R$。三个完整积分归一化时除去的因子关于 $j$ 成等比，故对称平均的严格性确实给出 $R<Q_k$。

## 2　有限步长的区间运算

保持[连续积分](03-envelope-high.md)第 4 节的复数除差格式。由双曲函数的正项级数，对 $0\le H\le0.00053$ 有
$$
 1+H/2\le G_0\le1+H/2+H^2/12,\qquad 1-H^2\le\omega\le1 .
$$
前者等价于 $1\le q\coth q\le1+q^2/3$，$q=H/2$，乘 $\sinh q$ 逐项比较。后者用 $\omega=(q/\sinh q)^2$。程序将 $G_0,g_0$ 的界分别代入。

计算 $M^2-V$ 的中值下界时，固定 $e$ 的多项式形式不变。固定 $\lambda,p$ 求导需要
$$
 M'=(M-V)/t,\quad e'=fb/t,\quad a'=(a-W)/t,\quad
 \omega'=\omega(2+H-2G_0)/t,\quad W'=\omega'+2(t/2-1+\alpha)\eta/t .
$$
程序在固定 $t$ 端点也保留全部 $1/p$ 区间，端点差估计允许相关性损失。

非零格距处的 $T$ 取下式的逆，其中 $C(q)=(1-\cos q)/q^2,\ S_0(q)=\sin(q)/q$，
$$
 T^{-1}=1-G_0H y^2 C(Hy)-\mathrm i yG_0 S_0(Hy).
$$
对其四阶除差用 $G_0H^3(\cos(Hy)-1+(Hy)^2/2)/(Hy)^4$。截断几何项 $Q_U=U(t')/U(t)$ 是 $[0,t]$ 上随机变量的特征函数，其二、三、四阶除差分别可夹在 $[-t^2/2,0],[-t^3/6,0],[0,t^4/24]$。令
$$
 B=\sqrt{e^2 Q_U^2+(1-e^2)\exp(\mathrm i ty)},\quad
 S=\frac{e Q_U+B}{1+e},\quad
 \delta=\frac{\epsilon}{\xi_+(t)+\epsilon},\quad
 \mathcal A=\frac{(1-\delta)S+\delta}{B}.
$$
这里 $1/\xi_+(t)=2eH/((1+e)g_0(1-\exp(-t)))$。程序检验小弧根式所用分支，执行同一复数除差和相位计算。本节的 $B$ 只指判别式平方根的比。

## 3　新尾界

取 $c=0.99998,\ y_0=0.3$。由
$$
 |T|^{-2}=1+4\omega\sin^2(Hy/2)/H^2
$$
知 $y\le10$ 时 $|T|^{-2}\ge1+c y^2$，整段 $y\le\pi/H$ 上至少为 $1+0.4 y^2$。$|Q_U|^2\le(1+\eta y^2)|T|^2$。故小弧上 $|\mathcal R|\le |T|$，其 $P=-\log|\mathcal R|/y^2\ge c/(2+c y_0^2)>0.47$。若 $t\ge10$，有 $\eta<0.005,\ 4\lambda\eta/g_0^2<1.28$，于是 $e>0.66,\ V>1.65$。此时
$$
 |Q_U|\le1-0.45\min(y^2,y_0^2)
$$
在整个圆弧成立，$y>10$ 用 $(1+0.005 y^2)/(1+0.4 y^2)$ 即可。如[连续证明第 3 节](03-envelope-high.md)，主根模另有因子 $\Phi\le\exp[-0.297\min(y^2,y_0^2)]$，小弧上 $P>0.76$。

1. 小弧上程序检验 $|\mathcal A|\le3,\ |\mathcal R|^2>0.12,\ |\xi_-/\xi_+|\le0.91$。因 $\epsilon/\xi_+(t)<0.002$ 且 $|S|>0.34$，第二根前因子 $|(\xi_-(t')+\epsilon)/(\xi_+(t')+\epsilon)|<0.93$，故完整相对误差至多 $0.93\cdot0.91^{r-1}\le0.911^r$。
2. 小弧 $v>23/5$ 的主项尾界不变。
3. 外弧上 $H_i$ 的模至多 $\xi_+(t)^i\Phi^i$，$t<10$ 时取 $\Phi=1$。加入 $\epsilon H_{i-1}$ 后按实轴归一化，至多 $2\Phi^{i-1}$。故损失上界为
$$
 \frac{2(2r+1/2)\sqrt r}{r-3}\Phi_0^{r-2}
 \left\{\frac{(1+c y_0^2)^{-(r-3)/2}}{c y_0}
       +\frac{41^{-(r-3)/2}}4\right\},
$$
其中 $\Phi_0=1$ 或 $\exp(-0.297 y_0^2)$。两项分别从 $y_0,10$ 积分到无穷。
4. 高斯尾改用 $M<6.1$、$V\ge c$（$t\ge10$ 用 $V\ge1.65$），绝对值多项式因子为 $1/2+18.7v^2$。

随 $r$ 递减的项均在 $r=240$ 取界，直接比较相邻比即可。[有理数复算](discrete_tails.py)按 $10^{-6}$ 为单位给出四项上界，$t<10$ 时为 $(1,11140,7750,2350)$，总和小于 25000。$t\ge10$ 时为 $(1,15,15,3)$，总和小于 50。这些预算在逐格验证中已扣除。

## 4　覆盖

[分组器](check_discrete_high.py)核对 $0.4\le t\le48$ 的全部初始格及分组输出，并要求每次程序调用都通过 $48\le t\le200$ 的另一个完整参数盒。$\lambda$ 覆盖 $[0,70.151]$，$1/r$ 覆盖 $[0,1/240]$。下和的实现和外扩规则见[连续算法第 4、5 节](03-envelope-high.md)，每个成功终端格均重新检验。共通过 45,542 个有限分组终端格和公共的 $[48,200]$ 盒。复算命令为

~~~sh
python -B -S verify.py --processes 7 lattice
~~~
