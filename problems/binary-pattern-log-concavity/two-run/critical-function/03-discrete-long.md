# 长串的离散统一估计

[四方向与计数](01-zeta2.md) · [连续长串方法](03-grid.md) · [端点交接](03-switch.md)

## 1　包含任意分数列的结论

取 $v=1/p,\ u=(n-\epsilon)/p,\ \lambda=z/p^2,\ r=k+\rho,\ s=k+d$。对任意一个方向和任意 $k\ge1$，若
$$
 p\ge10000,\qquad 0\le\lambda\le100,\qquad u\ge5r/2+4 ,
$$
则严格有 $G_{n,k}>D(p,z,k)$。证明直接处理格点上的有限计数。偏移 $\epsilon=1$ 和双格代价不等于两次单格的平均代价这两点均需保留。

以下用 $U$ 表示在 $v,2v,\ldots,1$ 上的均匀概率测度，$V$ 表示 1 处的单位点质量，乘法表示卷积。令
$$
 H_{-1}=0,\quad H_0=\delta_0,\quad H_{i+1}=UH_i+\lambda V H_{i-1},
 \qquad W_i=H_i+\epsilon v H_{i-1}.
$$
写 $A_i$ 为 $H_i$ 的质量。设 $f_l(a)=\prod_{j=0}^{l-1}(a-jv)$，$C_i^l=H_i f_l,\ B_i^l=W_i f_l$，例如 $(H_i f_l)(u)=\int f_l(u-x)\,dH_i(x)$。下文所有因子取值均正，无须正部截断。[计数公式](01-zeta2.md)给出 $M(i,l)=p^{i+l} B_i^l(u)/l!$。设
$$
 R=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2},\qquad
 R_*=\frac{B_{r-1}^s B_{r+1}^s}{(B_r^s)^2}.
$$

## 2　均值和方差

对 $0\le i\le r+1,\ 0\le l\le s,\ a-i\ge1.4(r+1)$，记 $m_{i,l}(a),\sigma^2_{i,l}(a)$ 为按 $f_l(a-x)$ 加权后的 $H_i$ 的均值、方差。以下估计对实数 $a$ 成立
$$
 \sigma^2_{i,l}\le i/8,\qquad 0\le m_{i,l}'\le 2/25. \tag{1}
$$

由[路径行列式分解](03-long.md)，$H_i/A_i$ 是独立块之和。每个双格块是两个 $U$ 与常数 1 的混合，若有剩余单格则分布为 $U$。单格均值 $(1+v)/2$，方差 $(1-v^2)/12$。改用 $\exp(-b x)$ 倾斜，$0\le b\le3/4$。双格块相对 $1+v$ 的二次矩至多
$$
 \cosh(3/4)/6+v^2\exp(3/4)<2/9 .
$$
确实两次均匀平移的和关于 $1+v$ 对称，移去公共因子后分母至少为 1，常数分支移位后为 $-v$。剩余单格的方差至多 $\cosh(3/4)/12<1/9$。故独立块总方差至多 $i/9$。

记指数倾斜下的均值为 $T(b)$。取 $b$ 使
$$
 b=\sum_{j=0}^{l-1}\frac1{a-T(b)-jv}.
$$
右端连续，在 $[0,3/4]$ 内取值，因为 $a-i-sv\ge1.399(r+1)$。再乘 $f_l(a-x)\exp(bx)$，归一化使最大值在 $T(b)$ 为 1。其对数二阶导数不低于 $-l/(a-i-sv)^2$，故归一化因子至少为 $1-l(x-T(b))^2/(2(a-i-sv)^2)$。以 $T(b)$ 为中心计算二次矩得
$$
 \sigma^2_{i,l}\le \frac{i/9}{1-li/(18(a-i-sv)^2)}\le i/8 .
$$
均值的导数为 $X$ 与 $\sum_{j<l}(a-X-jv)^{-1}$ 的协方差，后者关于 $X$ 非减，斜率至多 $l/(a-i-sv)^2$。用两份独立拷贝即得 (1)。

## 3　平移次序和斜线收益

记 $C\preceq D$ 表示 $D/C$ 在步长 $v$ 的格点上非减。对 $0\le l\le s$，
$$
 \frac{C_i^{l+1}(a+v)}{C_i^{l+1}(a)}
   =1+\frac{(l+1)v}{a-lv-m_{i,l}(a)}.
$$
由 (1)，这给出格点对数凹性。在 $a-(i+1)\ge1.4(r+1)$ 内，逐行归纳得
$$
 C_i^{l+1}\preceq C_{i+1}^{l+1}\preceq V C_i^{l+1}.
$$
每个单格平移都夹在两端，求和保持次序。双格项用上一步的右侧不等式和左侧不等式的平移，即 $C_i\preceq VC_{i-1}\preceq VC_i$。平移至多 1，行号也至少减少 1。故 $m_{i+1,l}(a)\ge m_{i,l}(a)$。同样，由相邻 $C_i$ 的次序交叉相乘可知 $B_i^s\preceq B_{i+1}^s$。

以 $\widetilde m$ 表示 $W$ 的加权均值。$H_{r+1}$ 的单格分支相对 $m_{r,s}(u)$ 的均值增量至少
$$
 (1-2/25)\exp(-3/4)/2>21/100.
$$
这是因为平移 $x$ 后 $x+m_{r,s}(u-x)-m_{r,s}(u)\ge(1-2/25)x$，而 $C_r^s(u-x)$ 的最大最小比至多 $\exp(3/4)$，由每个下降幂的对数导数界可得。双格分支相对 $m_{r-1,s}(u)$ 的增量至少 $23/25$。上节的次序保证两者均比 $m_{r-1,s}(u)$ 高至少 $21/100$。又 $C_{r+1}^s(u)\ge\exp(-3/4)C_r^s(u)$，所以在 $W_{r+1}$ 中这部分占比至少 $1/(1+3v)$，余下的 $H_r$ 均值不低于 $m_{r-1,s}(u)$。

另一方面
$$
 \widetilde m_{r-1,s-1}\le m_{r-1,s-1},\qquad
 m_{r-1,s-1}-m_{r-1,s}
 =\frac{\sigma^2_{r-1,s-1}}{u-(s-1)v-m_{r-1,s-1}}<1/10.
$$
$r=1$ 时第一式直接取等。合并得 $\widetilde m_{r+1,s}-\widetilde m_{r-1,s-1}>1/10$，因此
$$
 R=\frac{s}{s+1} R_*
   \frac{u-sv-\widetilde m_{r+1,s}}{u-(s-1)v-\widetilde m_{r-1,s-1}}
 <\frac{s}{s+1} R_*\left(1-\frac{1}{10u}\right). \tag{2}
$$

## 4　离散 Cassini 比较

简记 $B_i=B_i^s,\ f=f_s,\ D_i=B_i^2-B_{i-1}B_{i+1}$。利用 $B_{i+1}=UB_i+\lambda VB_{i-1}$（$i\ge1$），展开可得
$$
 D_{i+2}-\lambda^2 VD_i=
 B_{i+2}UB_{i+1}-B_{i+1}UB_{i+2}
 +\lambda\{VB_i\,UB_{i+1}-VB_{i+1}\,UB_i\}\ge0 .
$$
第一个差用单格平移非负，第二个用单格平移至多 1。最差位置也满足 $u-r-2\ge1.4(r+1)$，迭代中行号每次减少 2，参数只减少 1。初值 $B_0=f,\ B_1=Uf+\epsilon v f$ 给出
$$
 D_1\ge f(\epsilon v B_1-\lambda Vf),\qquad
 D_2\ge\lambda Vf\,(\lambda Vf-\epsilon v B_1).
$$
前式用 $B_1Uf\ge fUB_1$。后式先丢弃 $B_2UB_1-B_1UB_2\ge0$，再用 $Vf\,UB_1\ge VB_1\,Uf$ 和 $Vf\,B_1\ge f\,VB_1$。

**偶数 $r$。** 当 $\epsilon=0$ 或 $\lambda\ge3v$，由 $f(a)\le\exp(3/4)f(a-1)$ 得 $D_2\ge0$，于是 $R_*\le1$。当 $\epsilon=1,\ \lambda<3v$，有 $s=k,\ r\ge2$。用 $B_r(u)\ge f(u-r)$ 和 $f(u)/f(u-r)\le\exp(3r/4)$ 得
$$
 R_*\le1+(3v)^{r-1}v(1+v)\exp(3r/2)
 <1+0.0015^r<1+\frac1{k(k+2)} .
$$
故 (2) 给出 $R<Q_k=(k+1)/(k+2)$。其余情形也有 $s/(s+1)\le Q_k$。

**奇数 $r$。** 令 $E_r=\lambda^r/A_r^2$。$H_r/A_r$ 的平均代价至多 $r(1+v)/2$。$f$ 在这里凸且对数凹，故由 Jensen 及两个相邻平移点的几何平均不等式，
$$
 R_*\le 1+E_r
 \frac{ f(u-(r-1)/2) f(u-(r+1)/2)}
      { f(u-r(1+v)/2)^2}
 \le 1+E_r\exp(1.3srv/u).
$$
最后一步用 $u-r(1+v)/2-sv>u/1.3$。因 $s\le r+1,\ u\ge2.5(r+1)$，
$$
 u E_r\{\exp(1.3srv/u)-1\}\le1.3sr v E_r\exp(0.52rv)<1/10 . \tag{3}
$$
为核对严格界，$r\le2000$ 用 $A_r$ 的最高次项得 $E_r\le4\lambda/(r+1)^2$，右端至多 $0.052\exp(0.104)<0.06$。$r>2000$ 用 $A_r\ge(1+\lambda)^{(r-1)/2}$，得 $E_r\exp(0.52rv)\le101\exp(-0.009r)$，代入后从 2000 起严格递减且已小于 $1/10$。

由 (2)、(3)，$R< s(1+E_r)/(s+1)$。当 $r=k$ 时，奇列参考给出 $1-D(p,z,k)/(k+1)\ge (k+1)(1+E_r)/(k+2)$。当 $r=k+1$ 时 $s=k$，奇列参考同样给出
$$
 1-\frac{D(p,z,k)}{k+1}\ge
 1-\frac{k+2}{(k+1)(k+3)}
 +\frac{(k+2)^2 E_r}{(k+1)(k+3)}
 >\frac{k}{k+1}(1+E_r).
$$
四种方向均得所需严格比较。
