# 高列在归一化权重 200 以上的恢复证明

2026-12-20 · [高列原反演公式](03-window-high.md) · [节点运算](03-window-arcs.md) · [原单截断证明](03-single-high.md) · [常数脚本](recovery_bounds.py)

**定理。** $p\ge381288,\ k\ge240,\ \lambda=z/p^2\ge200$ 时，任意四方向和正中心均有 $G>D_{115}(\lambda)$。这里 $G=(k+1)(1-R)$，$D_{115}$ 是[单截断定理](03-single.md)的固定列参考值。

## 1　有界的权重带与反演参数

只需 $1\le u=(n-\epsilon)/p\le3r+4$ 且右邻非零，其余由[低列与长串](03-recovery-finite.md)或直接比较得到。$200\le\lambda\le400$ 时取
$$
 A(\lambda)=683/500-\lambda/400.
$$
有 $D_{115}<A$。确实将差乘 $2000\cdot117 C_{115}^2$ 后，按 $\lambda-200$ 的幂展开有 116 个正系数，由[整数核验](verification/recovery_bounds.txt)。$0<A<1$，所以[单截断的反演和误差证明第 1、2 节](03-single-high.md)原样适用，权重上界改为 400。具体说，短边 $n/k\le p/96$ 由[两处短串指数的核验](verification/check_recovery_far.txt)处理。其余可在 $[0.35,200]$ 内选到相同的 $t$，在 $t=200$ 时 $M\le 2(1+tv)+400t\eta/(1-tv)^2<2.002$。这时 $H=t/p<0.001,\ e>0.024,\ re>5$，落在[普通求积配置](03-window-high.md)。代入新的 $A,A'$，其余盒和导数界不变。[程序](recovery_band.cpp)经[检查器](check_recovery_band.py)覆盖 256 个起始分段，[465 盒、408,576 节点](verification/check_recovery_band.txt)均有 $G>A$。

余下 $\lambda\ge400$。由[逐系数新界](03-recovery-pair.md)可设 $\lambda\le10^4k$。取 $N=n-\epsilon,\ H=t/p,\ x=\exp(-H),\ m=s+1-r,\ c_0=7/4+\min(5/4,3H)$。令
$$
 G_0=H/(1-x),\quad g=G_0-H,\quad \alpha=t/(\exp(t)-1),\quad
 \eta=\alpha(t+\alpha),\quad e=(1+4\lambda\eta/g^2)^{-1/2},
$$
$$
 b=t/2-G_0+\alpha,\quad f=e(1-e^2),\quad
 M=G_0+t/2-be,\quad V=gG_0+e(gG_0-\eta)+b^2 f.
$$
选 $t\ge0.35$ 使 $H(N+1)=rM+m-c_0$。左端点处右方较大，与原证明相同。因实际 $p,\lambda$ 固定，当 $t\to\infty$ 时 $M/H\to2$，而 $N+1\ge2r+1$，故连续性足够。若 $t\ge128$，由[极短串证明](03-recovery-short.md)得 $G>0>D_{115}$。若 $re\le4$ 或 $re^2\le1/16$，由[条件概率估计](03-recovery-kernel.md)得证。以下假设
$$
 0.35\le t\le128,\quad H<0.000336,\qquad re\ge4,\quad re^2\ge1/16.
$$

## 2　新的比较因子

仍用[同圆公式 (2)](03-window-high.md)中的 $I_j$。取 $B=1-d/r$，其中无条件可取 $d=0$，在 $\lambda\ge5000$ 时还允许 $d=32$。证明
$$
 r[I_0-B(I_{-1}+I_1)/2]>0 .                                     \tag{1}
$$
$d=0$ 时即得 $R<1$。$d=32$ 时，因 $r\ge240$，
$$
 (1-32/r)^2(1+100/(r+1))>1
$$
（用 $100(208/240)^2\cdot240/241>64$）。于是 $G>-100>D_{115}(\lambda)$，最后一步用 $5000c(5000)>100$ 及 $c$ 递增。

原[单截断节点公式](03-single-high.md)用 $A=-2d$、其中 $q^2$ 项系数改成零，其余恒等式不变。现在基线是
$$
 P(h)=\exp(-Vh^2/2)(M^2h^2/2+d),\qquad
 \int_0^\infty P(h)\,dh=\sqrt{\pi/2}\,\frac{M^2+2dV}{2V\sqrt V}.
$$
保留原实轴的整行上界 $4.1r$ 和次根上界 $2.01r$，因 $0<B\le1$。

## 3　小角和积分预算

以 $s_*=\mathrm i h/\sqrt r$ 为复参数，仍用[两根和归一整行](03-window-high.md)中的 $T,Q,D,S_\pm,\mathcal R_\pm,\mathcal A_\pm,\mathcal F,\phi$。在 $|s_*|\le0.001$ 时有
$$
 |T-1|,|Q-1|\le1.1|s_*|,\quad |D-1|\le137|s_*|,\quad
 |\mathcal R_+-1|\le80|s_*|,\qquad |\mathcal A_\pm|\le1.25 .
$$
前两母函数有非负系数，沿实半径的对数导数至多 $H+1/(1-0.001)<1.01$。又 $\exp(128\cdot0.001)-1<0.137$，由显式根公式即得。用
$$
 1-|S_-/S_+|^2=\frac{4e\Re(\sqrt D\,\overline Q)}{|\sqrt D+eQ|^2}
 \ge 2e/3,\qquad
 r\exp(-(r-1)e/3)\le r\exp(-\sqrt r/13)<200 ,
$$
最后一步对 $\sqrt r$ 求极大值。主根组合的模由
$$
 r|1-B(\mathcal R_++1/\mathcal R_+)/2|
 \le32+3500|h|^2
$$
控制。依照原证明，实轴整行小角可取 $30000(1+h^2)(|T|\phi(|Q|))^{r-1}$，大角用 $4.1r\le4.1\cdot10^6h^2$。故全段可统一用 $5\cdot10^6(1+h^2)$ 代替 $4.1r$，也允许保留较小者。用于外尾时不取 $\phi$。$H<0.000336$，所以 $|T|^{-2}\ge1+C h^2/r$，当 $h\le\sqrt r$ 时 $C=0.95$，全弧可取 $C=0.39$。由 $V\ge0.99,\ M\le66$，基线在 $h\ge12$ 由 $2200h^2\exp(-0.45h^2)$ 控制。

**复椭圆。** 取同一参数 $\mathfrak r=1.085$。按 $t$ 的范围使用 512 点规则的正半或全部节点。

| $t$ | 求积区间 | 复椭圆实半轴的缩放因子 $a$ |
|---|---|---:|
| $[0.35,22]$ | $[-12,12]$ 后取一半 | 12 |
| $[22,40]$ | $[0,12]$ | 6 |
| $[40,80]$ | 左右两段各长 6 | 3 |
| $[80,128]$ | 四段各长 3 | 1.5 |

移到 $[0,12]$ 以后，仍对 $(\mathcal F(h)+\mathcal F(-h))/2-P(h)$ 求积。因为 $|h|<13,\ |\Im h|\le a(\mathfrak r-\mathfrak r^{-1})/2=:h_*<1$，$|\Re s_*|<0.07$。在实点 $u=\Re s_*$ 处 $\log\mathcal R_+$ 的前两阶导数的绝对值至多
$$
 M_*=1.001/0.93+t/2,\qquad V_*=2/0.93^2+0.385t^2/4.
$$
这是将参数换成 $t(1-u)$ 后分别除以 $1-u,(1-u)^2$ 得到的，使用 $f<0.385$。每组都有 $V_*h_*^2/2<24,\ M_*h_*\le15$。故 $r(\log\mathcal R_+(u)-Mu)\le24$。相邻行偏移及前缀的因子各至多 $\exp(15/\sqrt{240})$，$m,c_0$ 对应的对数损失总共小于 $0.4$。正系数给 $|\mathcal F|\le4.1r\exp(27)$。$|s_*|\ge0.001$ 时 $r\le10^6|h|^2$；其余用本节小角消去，得 $|\mathcal F|\le30000(1+|h|^2)\exp(27)$。基线的指数模至多 $\exp(24)$，因此椭圆上可统一取 $10^{24}$。

按[原证明第 4、5 节](03-window-high.md)，各段求积误差按实际长度相加，总上界取
$$
 48\cdot10^{24}\mathfrak r^{-1023}/(\mathfrak r-1).
$$
加上两项外尾和基线尾项，严格小于 $0.000008$。见[有理数常数核验](verification/recovery_bounds.txt)。

## 4　节点、覆盖与独立复算

使用 [recovery_high.cpp](recovery_high.cpp) 调用 [window_high.cpp](window_high.cpp) 的专用分支。参数盒以 $t,e$ 为独立坐标。$v\in[0,1/381288]$ 整体放入。对 $e$ 区间上端 $u$ 和 $\eta$ 的上界 $\eta_+$，实际
$$
 \lambda\ge L=\frac{(1-u^2)(0.999)^2}{4u^2\max(10^{-18},\eta_+)} .
$$
用 $L$ 的下端判断是否能取 $d=32$。列起点用 $240,\ 4/u,\ 1/(16u^2),\ L/10^4$ 的下界取最大值，向下取整并截小至 $10^8$。若改用当前节点组的 $1/r$ 上界进一步提高起点，截小至 $10^9$。这样没有使用不安全的整数强制转换。

除下述特例，完全采用[已有节点的区间推导](03-window-arcs.md)。当 $t>64$ 或 $u\le0.001001$，禁用小弧级数，直接作实虚部除差。若 $u\le0.001001$，程序还要求 $r\ge62000$，当 $t$ 的区间跨过 40 或在其上时要求 $r\ge10^6$。这时 $|th/\sqrt r|<2$，单格旋转后的 $Y=Q\exp(-ts_*/2)$ 有 $\Re Y\ge0$。由[节点的旋转根估计](03-window-arcs.md)得 $|S_-|\le(1-e)/\sqrt{1-e^2}$，故 $\log |S_-|\le-e$。又 $1/|\sqrt D|\le1/\sqrt{1-2e^2}$，所以第二根损失至多
$$
 3r\exp(-(r-1)e)\le 3r\exp(-\sqrt r/4+1)<10^{-17}.
$$
这里用到 $re^2\ge1/16$，不要求根参数有绝对正下界。

[分组核验](check_recovery_high.py)对 128 个 $t$ 初始片逐个核实编号、成功盒数、节点数以及扣除误差后的正性。每片从 $[0,0.001],[0.001,1]$ 开始，失败则对分，分到上限仍失败时退出报错。[实际结果](verification/check_recovery_high.txt)为 19,639 个通过的参数盒，111,157,248 个节点计算。由 (1) 得证。
