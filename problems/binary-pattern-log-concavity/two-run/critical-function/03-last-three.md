# 三位额外模式在全部正权重上的最优线性下界

2026-12-20 · [模型与符号](01-zeta2.md) · [最终分支](03-last.md) · [差分证书](last_three.py) · [运行记录](verification/last_three.txt)

**定理。** 固定 $p=1$，允许四个方向、任意正实权重 $z$、任意正支撑中心和任意 $k\ge K\ge1$。记 $j$ 为不小于 $K$ 的最小奇数。则
$$
 \boxed{\quad G_{n,k}>-Z_j z,\quad
 Z_j=\begin{cases}
 4/3&j=1,\\
 24/25&j=3,\\
 6/7&j=5,\\
 \tfrac23(1+\tfrac2{j+2})&j\ge7 .
 \end{cases}\quad}
$$
这是过原点直线族中的精确界，即 $\sup(-G_{n,k}/z)=Z_j$。权重与串长可以同时变化。这里只讨论 $p=1$，未将结论外推到其他模式长度。

## 1　由三个测试值控制相邻比

采用[三位模式路径证明](../weighted-three.md)第 3 节的符号，以 $l=k+\rho+\epsilon,\ s=k+d$ 为路径长度和二项式下标。首双格权重 $c$ 在 $\epsilon=1$ 时为 1，其余为 $z$。写
$$
 Q_0=1,\quad Q_1=x,\quad Q_2=x^2+cx,\quad
 Q_{a+2}=x(Q_{a+1}+zQ_a)\quad(a\ge1).
$$
记 $A_l(i)=[x^i]Q_l,\ f_i=\binom{n-i}s,\ X_l=\sum_i A_l(i)f_i=b_{n,k}$。负上标取零。邻列要同时改变 $l,s$，而 $X_{l\pm1}$ 用同一列测试值 $f$。只需考虑右邻为正的情形，此时 $e=n-\lceil l/2\rceil-s\ge1$。令 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$。有
$$
 R\le\frac s{s+1}\frac e{e+1}
 \left(1-\frac{T_l}{X_l^2}\right),\qquad
 T_l=X_l^2-X_{l-1}X_{l+1}.                                      \tag{1}
$$
原文的整体结论有权重范围限制，但推到其式 (2) 为止只需 $z,c>0$。具体而言，普通路径矩阵和首块分解后的相邻二阶子式均非负。用 $l=2h+u,\ u\in\{0,1\},\ L=s+e$，对 $A_l(\lceil l/2\rceil+i)/\binom Li$ 的连续两项取比得到
$$
 \frac{h+u+i}{2(2i+2u+1)}\cdot\frac{h-i}{L-i}\cdot
 \frac{a_{i+1}}{z a_i},\qquad a_i=(h+u+i)z+(c-z)(h-i).
$$
有两项可比时 $h\ge1$，$a_i=(u+2i)z+(h-i)c$ 为正仿射函数。各比值因子均不增。由二项变换保持对数凹性以及两侧的二阶子式即得 (1)。同样，原文的递推
$$
 T_l(f)\ge z^2 T_{l-2}(Sf)\quad(l\ge4),\qquad Sf(i)=f_{i+1}
$$
只使用子式符号及 $f$ 的对数凹性。

## 2　偶路径及特殊首边

$l=2h+2$ 时，设 $a=f_{h+1},b=f_{h+2}$。展开 $T_2$ 后有
$$
 T_l\ge z^{2h}(c^2a^2+(c-z)ab).
$$
$c=z$ 时 $R<1$。若 $c=1$，保留最少砖数项，并在下一项保留以单格开头的铺法，得 $X_l\ge z^h(a+(h+1)b)$。由 (1) 和算术几何平均，
$$
 \frac{-G}{z}<\frac{(k+1)ab}{(a+(h+1)b)^2}\le\frac{k+1}{4(h+1)}\le\frac12.
$$

若 $c=1,\epsilon=1,\ l=2h+3$，直接展开
$$
 T_3=(f_3+(1+z)f_2)^2-(f_2+f_1)(f_4+(1+2z)f_3+z f_2).
$$
常数项由对数凹性非负，一次项为 $f_2^2-2f_1 f_3-f_1 f_2\ge-f_2^2-f_1 f_2$。令 $M=h+1,\ a=f_{h+2}$，则
$$
 T_l\ge z^{2h+1}a^2(z-2-s/(e+1)),\qquad X_l\ge z^h(z+M)a.
$$
$s\le2M$。若 $T_l<0$，分两项求上界得到
$$
 -\frac{T_l}{X_l^2}\le\frac{z(2-z)}{(z+M)^2}+\frac{sz}{(e+1)(z+M)^2}
 \le\frac1{M(M+2)}+\frac{s}{4M(e+1)}
 \le\frac1s+\frac1{2(e+1)}.
$$
第一项极大值在 $z=M/(M+1)$。由 (1) 得 $R<1$。$T_l\ge0$ 时也成立。

## 3　普通奇路径

余下 $\epsilon=0,\ l=k=2m+1$。令 $a=f_{m+1}$。展开 $T_1$ 或 $T_3$ 后用递推和 $f$ 的对数凹性，有
$T_l\ge-z^k f_m a,\ X_l\ge(m+1)z^m a$。因 $s=k$ 或 $k+1$，由 (1)
$$
 \frac{-G}{z}<\frac4{k+2}\frac{e(e+k+2)}{(e+1)^2}.
$$
$k\ge45,\ e\ge4$ 时右式随 $e$ 递减，至多为
$$
 \frac{16}{25}\left(1+\frac4{k+2}\right)
 \le \frac23\left(1+\frac2{k+2}\right)\le Z_j.
$$

还有 $e\le3$ 或 $m\le21$ 的两条无穷带。将左右相邻和中间三列分别除以 $z^m,z^{m+1},z^m$，并以 $1/z$ 为变量。按左、中、右顺序，系数为
$$
 L_i=\binom{m+i}{2i}\binom{s+e+1-i}{e+2-i},\quad
 M_i=\binom{m+1+i}{2i+1}\binom{s+e-i}{e-i},\quad
 R_i=\binom{m+1+i}{2i}\binom{s+e-i}{e-1-i}.
$$
对 $1\le q\le2\min(m,e)+1$，下列卷积差非负
$$
 [t^{q-1}]M(t)^2-[t^q]L(t)R(t)\ge0.                            \tag{2}
$$
该范围后全为零。以下为[可复算的有限证明](last_three.py)。

* 固定 $e=1,2,3$ 及 $d=0,1$，检验所有 $1\le q\le2e+1$。以 $m$ 为变量，左式次数至多 $2e+1+q\le4e+2$。在 $m=0$ 起取 $4e+3$ 个整数值。
* 固定 $0\le m\le21$ 及 $d=0,1$，检验所有 $1\le q\le2m+1$。第二个二项式的下标分别改写成 $s-1,s,s+1$。左式关于 $e$ 的次数至多 $2s$。在 $e=1$ 起取 $2s+1$ 个整数值。

两个写法中先用固定参数截去整项为零的指标，剩余上标始终非负，因而零边界与二项式多项式一致。998 个多项式的各阶初始前向差分全非负，由 Newton 展开得 (2)。

所以 $b_{n,k-1}b_{n,k+1}-b_{n,k}^2\le L_0R_0 z^{2m+1}$，进而
$$
 \frac{-G}{z}\le(k+1)\frac{L_0 R_0}{M_0^2}
 \le \frac{4e(e+k+2)}{(k+2)(e+1)(e+2)}=A_{1,k+2}(e+1).
$$
这里 $A$ 见[最终分支公式](03-last.md)。$m\ge1$ 时 $M_1>0$，第一步严格。$m=0$ 时右式严格小于 $4/3$。最后的表达式在每个固定 $e$ 上随 $k$ 严格递减。代入 $k=j$，按[相邻差判号](03-last-integer.md)求上确界即为 $Z_j$。

## 4　最优性

取方向 IV、$k=j$，先固定 $e$ 并令 $z\to\infty$，则 $-G/z$ 趋于 $A_{1,j+2}(e+1)$。$j=3,5$ 时可分别取 $e=4,3$，$j\ge7$ 取 $e=2$，$j=1$ 再令 $e\to\infty$。这给出所有斜率的锐性，并且证明未使用非构造性的全权重有限归约。
