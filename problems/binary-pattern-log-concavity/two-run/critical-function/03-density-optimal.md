# 让目标间隙趋零时，哪个模式长度最早达到指定密度

2026-12-20 · [固定长度密度阈值](03-density.md) · [返回的最优模式](03-return-location.md) · [有理形式级数](return_series.py)

**和项目旧稿的关系。** [原来的实长度定理](../envelope-shape.md)已经对整个 $0<\gamma\le1$ 给出唯一连续最优点和逐个整数切换。[小间隙展开](../envelope-series.md)已有最优参数的常数项、权重的四阶项和整数偏差。本页用另一组坐标重新推导所需部分，补出最优参数的 $1/T$ 项、切换相对真实驻点的精度及若干更高阶系数。应用在[最大切换截断](03-return-integer.md)时，连续密度的取整要和分数截断的取整分别处理。

这里的密度是 $k,n$ 同阶增大、在内部比例上得到的极限 $\mathcal H=M^2/V$，定义见[反演参数](03-return-saddle.md)。令 $0<\gamma<1$。允许任意整数 $p\ge1$ 和任意倾斜参数 $t>0$，使 $\mathcal H(p,z,t)\le\gamma$ 的最低权重记为 $Z_{\mathbb Z}(\gamma)$。允许实数 $p\ge1$ 记为 $Z_{\mathbb R}(\gamma)$。实数延拓只用双曲函数式。这里没有把密度的最低权重当成全部有限串的最低权重。

## 1　结论

设 $T=8/\gamma\to\infty$。实数最优模式参数唯一，记为 $q(\gamma)$，有
$$
 \begin{aligned}
 t_*&=T+9-\frac{154}{3T}+\frac{6500}{9T^2}+O(T^{-3}),\\
 q(\gamma)&=\frac{T^2}4+\frac{13T}3-\frac{67}{36}+\frac{21301}{135T}+O(T^{-2}),\\
 \log(\gamma Z_{\mathbb R}(\gamma))
   &=T+9-\frac{161}{3T}+\frac{13735}{18T^2}
                         -\frac{6170834}{405T^3}+O(T^{-4}).
 \end{aligned}                                                     \tag{1}
$$
特别地
$$
 \boxed{\quad
 Z_{\mathbb Z}(\gamma)\sim \frac{\exp(8/\gamma+9)}{\gamma},
 \qquad p_{\rm opt}\sim16/\gamma^2 .
 \quad}
$$
所有整数最优点都在 $\lfloor q\rfloor,\lceil q\rceil$ 中。整数偏差在相对四阶首次出现
$$
 \log\frac{Z_{\mathbb Z}(\gamma)}{Z_{\mathbb R}(\gamma)}
 =\frac{16}{T^4}\operatorname{dist}(q(\gamma),\mathbb Z)^2+O(T^{-5}).
                                                                    \tag{2}
$$
当 $\gamma$ 持续减小时，从某处起整数最优模式依次经过每个整数。每两个相邻模式恰有一个切换点，切换时 $q(\gamma)=p+1/2+O(p^{-1})$，$p$ 是并列的较小参数。这是对固定长度的内部密度临界函数另作一次优化，长度 $p+2$ 始终要加回 2。

## 2　排除远处位置

写 $u=1/t,\ \theta=t^2/p,\ H=t/p=\theta u$，用 $g=H/(\exp H-1),\ G_0=g+H,\ \alpha=t/(\exp t-1),\ \eta=\alpha(t+\alpha)$。定义
$$
 b=t/2-G_0+\alpha,\quad e=(1+4(z/p^2)\eta/g^2)^{-1/2},\quad Y=b(1-e).
$$
于是 $M=2G_0-\alpha+Y,\ V=gG_0+e(gG_0-\eta)+b^2 e(1-e^2)$。$p\ge1$ 时 $0\le G_0-\alpha\le t$，前者用 $\alpha\le1$，后者用 $G_0$ 随 $H\le t$ 递增。故 $M\ge G_0\ge\max(1,t/p)$，$V\le2+t^2/4$。要有 $\mathcal H\to0$，必须 $t,p\to\infty$。此时 $b\sim t/2$。若 $e$ 离开 1，$M/t$ 有正下界，不可能。因此 $e\to1$，且 $tY\to\infty$。

先用 $\theta=4,Y=2$。由[返回展开 (3)](03-return-count.md)，$\mathcal H=8/t+72/t^2+O(t^{-3})$，有 $t=T+9+O(1/T)$ 满足等号。权重由
$$
 z=\frac{p^2\exp(t)g^2(1-\exp(-t))^2}{t^2}\frac{Y(2-Y/b)}{4b(1-Y/b)^2}.
                                                                    \tag{3}
$$
所以 $\log z=T+\log T+9-\log8+o(1)$ 可达。整数问题同样可用最邻近的 $p$，令 $Y=2$，再调整 $t$ 到等号。因为 $p=T^2/4+O(T)$，在 $t=T+9+O(1)$ 的固定带内同一展开连同导数成立。

对任何不超过上述上界（允许 $o(1)$ 的对数误差）的可行点，先有
$$
 T-O(1)\le t\le T+o(T).
$$
下界用 $\mathcal H\ge4(2G_0-\alpha)/t-8/t^2$。上界由 (3)、$tY\to\infty$、$g\ge\exp(-t/p)$ 得 $z\gtrsim p^2\exp(t-2t/p)/t^4$。再由 $M^2/(2+tY)\le8/T$ 可知 $G_0\to1,\ Y\to2$，从而 $H\to0$。此时
$$
 \log z=t+\log t+\log2-2\log\theta+o(1),\qquad
 t-T\ge (1-o(1))\theta/2-1-o(1)
$$
（后一式仍用上面下界及 $G_0\ge1+H/2$）。所以 $\theta$ 离零与无穷都有距离，$t=T+O(1)$。用 (3) 及[局部密度展开 (2)](03-return-location.md) 得 $Y-2=O(T^{-1/2})$ 且
$$
 \log z-T-\log T\ge
 \theta/2+7+\log2-2\log\theta+\frac{T(Y-2)^2}{8Y}+o(1).
$$
右侧主函数的唯一最低点为 $\theta=4$，取值 $9-\log8$。故所有接近最优的点都进入同一小邻域。特别地实数和整数的下确界都由有限点达到。

## 3　驻点与可独立复核的级数

写
$$
 \bar b=ub,\quad d=uY/\bar b,\quad
 A=\frac{(2G_0-\alpha+Y)^2}
 {u[gG_0(2-d)-(1-d)\eta]+\bar b Y(1-d)(2-d)},\quad
 R=\frac{8g^2(1-\exp(-t))^2Y(2-d)}{4\bar b\theta^2(1-d)^2}.
$$
则 $\mathcal H=uA,\ \log z=1/u-\log(8u)+B,\ B=\log R$。$u\downarrow0$ 时指数项乘任意固定幂都平坦，延拓为零后所有函数在 $(0,2,4)$ 邻域光滑。固定 $\theta,Y$ 时，增大 $u$ 使权重严格下降、密度严格上升，所以最小权重处 $\mathcal H=\gamma$。对等式约束的实数内点，消去乘子得
$$
 \begin{aligned}
 0&=(1+u-u^2 B_u) A_Y+u(A+uA_u)B_Y,\\
 0&=(1+u-u^2 B_u) A_\theta/u+(A+uA_u)B_\theta.
 \end{aligned}                                                     \tag{4}
$$
$A(0,Y,\theta)=(2+Y)^2/Y$，故 $A_\theta/u$ 可去奇点。两式在 $u=0$ 对 $Y,\theta$ 的导数矩阵为
$$
 \begin{pmatrix}1&0\\-1&1\end{pmatrix}.
$$
于是唯一光滑分支 $Y(u),\theta(u)$ 包含所有全局最优点。再由 $u A=8u+O(u^2)$ 对任意充分小 $\gamma$ 唯一确定 $u$。

计算系数时去掉全部平坦项即可。[标准库脚本](return_series.py)使用有理数截断级数和三个独立偏导。$g^{-1}=\sum_{i\ge0}H^i/(i+1)!$，在每一阶代入已知低阶值，由上面同一个矩阵决定新系数。开头几项为
$$
 \begin{aligned}
 Y&=2-28u+\tfrac{868}3u^2+O(u^3),&
 \theta&=4+\tfrac83u-\tfrac{712}9 u^2+O(u^3),\\
 A&=8+72u+\tfrac{712}3u^2+O(u^3),&
 B&=-\tfrac{34}3u+\tfrac{92}3u^2+O(u^3).
 \end{aligned}
$$
反演 $uA/8=1/T$ 即得 (1)。[记录](verification/return_series.txt)核对 (4) 至九次的残差以及反演恒等式。展开可作任意固定阶，包括有限阶的逐项微分。这里不要求去掉平坦项后的级数给出原函数的精确值。

## 4　整数最优模式与逐个切换

固定 $\gamma=8/T$，对 $p$ 在 $T^2/4$ 附近的固定相对邻域，以 $Y$ 为自由变量，$t$ 由 $\mathcal H=\gamma$ 解出。在此处先以 $t/T,\ p/T^2,\ Y,\ 1/T$ 为光滑坐标，等式写成 $t/T=A/8$，$u=1/t,\ \theta=t^2/p$。在 $1/T=0$ 右侧只含 $Y$，隐函数定理适用。由 (3)，$\log z/T$ 的首项为 $(2+Y)^2/(8Y)$，故在 $Y=2$ 附近严格凸，局部最小值唯一。其最优 $Y=2+O(1/T)$，固定 $p$ 时也无从约束内部取胜，因为在固定 $Y,p$ 下缩短 $t$ 降低权重并增大密度。

记所得 $\log z$ 为 $f(T,p)$，$a=p/T^2$。代回有
$$
 f(T,p)=T+\log T+7+\log2+2\log a+\frac1{2a}+O(T^{-1}).
$$
余项是 $1/T$ 乘关于 $a,1/T$ 的光滑函数，在 $a=1/4$ 邻域成立。故 $f_{pp}\sim32/T^4$（当 $a\to1/4$），$f_{ppp}=O(T^{-6})$，而 $f_{Tp}\sim-16/T^3$。所有可能最优模式均有 $a\to1/4$，严格凸性给出相邻整数规则。在实极小处用 $f_{pp}=32/T^4+O(T^{-5})$ 即得 (2)。

由 (1) 的光滑展开，$q$ 随 $T$ 递增至无穷。在 $q\in[p,p+1]$ 中，$f(T,p+1)-f(T,p)$ 的导数严格负，端点异号，所以只有一次切换。切换时以实最小点展开至二阶，余量除以曲率为 $O(T^{-2})$，故距半整数 $O(1/p)$。这也证明每个充分大的模式参数确实出现。
