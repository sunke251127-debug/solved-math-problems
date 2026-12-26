# 按最短模式长度给出的无恢复截断

2026-12-21 · [模型与记号](03-window-full.md) · [初等密度分离](12-uniform.md) · [小模式的有界权重](13-compact.md) · [高权重证书](uniform_high.py) · [记录](verification/uniform_high.txt)

[完整的双区间定理](13-axis.md)还在 $10^{18}\le K<M(P)$ 处理允许恢复的情形。

## 1　结论

设 $1\le P\le54$。定义
$$
 M(P)=
 \begin{cases}
 10^{18} & (1\le P\le17),\\
 \exp(2P+5+12/P) & (18\le P\le54).
 \end{cases}
$$

**定理。** 若 $K\ge M(P)$，则公式的成立集恰为
$$
             E(P,K)=[0,U],\qquad 1<U<1\,187\,800 .
$$
只用到 $K\ge10^{18}$ 和首个保留奇数 $j$ 满足 $m=j+1\ge M(P)$。特别地，对每个 $P\ge1$、$K\ge2\cdot10^{49}$ 成立集至多两段。最后一句在 $P\ge55$ 用[十二组区间中的第一行](10-axis.md)。

这里的 $M(P)$ 是保证**没有恢复**的充分上界。它没有定位最后一次可能的恢复，也未给出发生最优串长无穷切换的最后一个截断。后者的[渐近等价式](03-return-count.md)用的是 $P\to\infty$。

## 2　低权重的安全点向左延续

取 $Z=1\,187\,800$。在 $1\le z\le Z$，[有界权重估计](13-compact.md)给出 $p\le54$ 的逐中心严格比较。对 $p\ge55$ 使用[向左的延续判据](10-axis.md)。与[统一截断初版第 6 节](12-uniform.md)一样，所有实际 $\lambda=z/p^2$ 都小于 393，且 $p>P$。只要 $S_m(z/P^2)<0.03$，每个安全点就有安全的左邻域。对 $z\ge Z$，[模式 $p=55$ 的密度](12-uniform.md)给出 $\Gamma_{P,K}(z)<0.99999$。

下面把参考值维持在 $0.99999$ 之上的范围延伸到 $Z_0$，再用另一个模式把密度降到长串端点的参考值以下。这两个密度见证都可在其起始权重之后持续使用。

## 3　长串端点之前的两段参考值

记 $M=M(P),\ h=\max(32,P+12),\ Z_0=P^2 M^2/(4h^2)$，则 $Z_0\ge10^{32}$。取 $x=z/P^2$，用[斜率记号](10-axis.md)和[长串公式](08-tail.md)
$$
\begin{gathered}
 \sigma=\operatorname{arsinh}(1/(2\sqrt x)),\quad y=m\sigma,\quad
 \xi=\tanh\sigma,\quad E_j=\cosh^2\sigma/\sinh^2y,\\
 \mu_j=m\xi\coth y-\xi^2,\qquad
 S_m=Q_jm E_j\mu_j,\qquad T_j=\mu_j E_j/(1+E_j),\\
 d_j=P+1+J_j-mT_j,\qquad 0<J_j\le2\xi .
\end{gathered}
$$
令 $W$ 为 $d_j=0$ 的唯一正根，以原始权重计。这里必有 $j>P$。

**在 $0<z\le Z_0$。** 置 $s=h-0.001,\ w=(m-1)\sigma$。由 $\operatorname{arsinh} t\ge t-t^3/6$，$w\ge sm/M$。由于 $w\ge31$，
$$
 E_j\le \frac{4e^{-2w}}{(1-e^{-2y})^2}<4.01e^{-2w},\qquad
 \mu_j\le y\coth y<1.01w .
$$
故 $mE_j<5Me^{-2s}<0.000005$，$S_m<5Mse^{-2s}<0.001$。这里用 $a^2e^{-2as}$ 在 $a=m/M\ge1$ 上递减，末端的有理验算见第 4 节。于是 $D_K(x)>0.99999$，且 $mT_j\le S_m/Q_j$ 给出 $W>Z_0$。这就证明了 $[Z,Z_0]$ 整段失效。

**在 $z=W$。** 此时 $\sigma<10^{-12}$，故 $\mu_j\ge(1-10^{-12})\max(1,y)$。取
$$
 y_0=
 \begin{cases}
 21.25 & (P\le17),\\
 P+3.2+6/P & (P\ge18).
 \end{cases}
$$
若 $y\le y_0$，由 $\max(1,y)/\cosh^2y$ 递减，得到
$$
 P+1.001>P+1+J_j=mT_j
 \ge \frac{m\mu_j}{\cosh^2y}
 \ge \frac{M(1-10^{-12})y_0}{\cosh^2 y_0}>P+1.001 ,
$$
矛盾。因此 $y>y_0$，$E_j<10^{-10}$。从 $mE_j=(P+1+J_j)(1+E_j)/\mu_j$ 得到
$$
 D_K(W/P^2)>\eta_P,\qquad
 \eta_P=1-\frac{P+1.002}{y_0-0.001}.
$$
此处 $Q_K,Q_j>1-10^{-17}$，且 $0<\eta_P<0.99$。由于参考值不增，在 $[Z_0,W]$ 同样有此严格下界。

## 4　在剩余整段上压低密度

取 $p=4\max(16,P)^2$，半径 $X=\exp(-t/p)$。有理数 $t$ 取[见证表](uniform_high.py)中第 $P$ 个整数除以 1000。在 $z=Z_0$，或稍小的有理下端点，逐行有
$$
                           H_p<\eta_P-1/500 .
$$
写 $v=t/p,\ g=v/(e^v-1),\ a=t/(e^t-1),\ R=a(t+a),\ b=t/2-g-v+a$，以及 $e=(1+4(z/p^2)R/g^2)^{-1/2}$。直接将[密度公式](../density-shape.md)的均值与方差分别乘 $v,v^2$，上式即比较
$$
          \frac{(g+v+t/2-be)^2}
               {g(g+v)+e(g(g+v)-R)+b^2 e(1-e^2)}
          \quad\text{与}\quad \eta_P-1/500 .
$$
各项以有理数上下包围。指数先将自变量除以 16 再做 96 阶 Taylor 包围并取 16 次幂，较小的 $v$ 直接包围。逆平方根用整数平方根向下取整到 $10^{-14}$，上端多加一个单位。程序以 $M$ 的下界构造有理权重，在上式中使用 $b$ 的正下界、$e(1-e^2)$ 的两个端点值的较小者和其余各项的同向界。

因为 $b>0$，固定 $e$ 降低半径可以达到所有更大权重。按[固定 $e$ 时的严格单调性](../density-shape.md)，原始未缩放的 $\mu^2-\eta_P V$ 只会更小。于是[内部密度极限](../envelope-finite.md)给
$$
      \Gamma_{P,K}(z)<\eta_P<D_K(z/P^2)\qquad (Z_0\le z\le W).
$$
超过 $W$ 后长串一次项严格为负，也不可能恢复。结合第 2 节、闭性和[共同首段](03-window-full.md)即得定理。

~~~sh
python -B -E -S -X utf8 compact_bound.py
python -B -E -S -X utf8 uniform_high.py
~~~

第一份[核验](compact_bound.py)处理有界权重的估计。第二份[核验](uniform_high.py)用有理包围检查第 3 节的标量不等式和第 4 节的 54 个密度见证。均无浮点判定。
