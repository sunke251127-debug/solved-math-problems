# 八组长度三模式的带权严格界与首个反例

令 $A=10$ 或 $01$，$P=001,011,100,110$ 之一。数所有长度 $n\ge1$、末位为 1 的二进制串，允许重叠，每命中一次 $P$ 乘以 $z\in[0,1]$。记
$$
b_k=\sum_{N_A(w)+N_P(w)=k} z^{N_P(w)},\qquad
G_k=(k+1)\left(1-\frac{b_{k-1}b_{k+1}}{b_k^2}\right).
$$
这里 $0^0=1$。以下结论均已从字面计数形式化。一般长度的解析结果见[四方向定理](pattern-families.md)。本文给出长度三情形的另一条证明，允许首个双格的权重连续变化，不需要有限多项式证书。

## 1. 结果

| 类型 | 基础 | 额外 | 路径长度 $r$ | 二项式下标 $s$ | 首边权 $c$ | $\inf G_k$，$k\ge1$ |
|---|---|---|---:|---:|---:|---|
| I | 10 | 001 或 011 | $k+2$ | $k$ | 1 | $1-z(2-z)/(2+z)^2$ |
| II | 01 | 100 或 110 | $k+1$ | $k$ | 1 | $1-2z(2-z)/(2+z)^2$ |
| III | 01 | 001 或 011 | $k$ | $k$ | $z$ | $1-z$ |
| IV | 10 | 100 或 110 | $k$ | $k+1$ | $z$ | $\frac23(1-2z)$ |

给路径的单格权 1，双格权 $z$，只有覆盖最左两点的双格权为 $c$。每块砖记一个 $x$。总权多项式和质量满足
$$
Q_0=1,\quad Q_1=x,\quad Q_2=x^2+cx,\quad
Q_{r+2}=x(Q_{r+1}+zQ_r)\quad(r\ge1),\qquad C_r=Q_r(1).
$$
令 $A_r(i)=[x^i]Q_r$ 和 $\Delta_r=C_r^2-C_{r-1}C_{r+1}$。有
$$
\Delta_1=-c,\qquad \Delta_r=(-z)^{r-2}D\quad(r\ge2),\qquad D=c^2+c-z.
$$
对 $k\ge1$ 且 $b_k>0$，
$$
\widehat G_k=\frac{s+1}{k+1}G_k>1+\frac{s\Delta_r}{C_r^2}=:\gamma_k,\qquad
G_k>g_k:=\frac{k+1}{s+1}\gamma_k.
$$
两个右端都是相应的固定列极限。对任意正整数 $K$，只保留 $k\ge K$ 的正支撑位置，则
$$
\inf G_k=\min(g_K,g_{K+1}),\qquad
\inf\widehat G_k=\min(\gamma_K,\gamma_{K+1}).
$$
有限串长从不取等。固定一个给出较小值的列，令 $n\to\infty$ 即趋于下确界。极限与截断归约沿用[原有证明](../Lean/Patterns/WeightedFamily.lean)。新证明补齐区间 $0\le z\le1$ 内的实权重上的有限严格界。

[有限长度的加强界](switches-finite.md)在 $r\ge9$ 时将次数缩放的下界提高 $(s-4)/(n-\lceil r/2\rceil-s+1)$，并给出 IV 型的五个首次换列长度。

还可精确判定哪一列决定下确界。[四个临界值和极小序列](switches.md)包括有理权重的唯一性、并列时的交替和零权重下随长度增长的列。

## 2. 哪一行首先不再对数凹？

所有类型在 $k\ge2,\ b_k>0$ 处严格对数凹。表中前三行的常数非负。IV 型从第二列截断时的两个候选也都严格为正，分别为
$$
\frac34\left(1+\frac{3z^2}{(1+z)^2}\right),
\qquad
\frac45\left(1-\frac{4z^3}{(1+2z)^2}\right).
$$
所以唯一可能的反例在 IV 型第一列，且需 $z>1/2$。这里
$$
b_0=n,\qquad b_1=\binom{n-1}2,\qquad b_2=\binom{n-2}3+z\binom{n-1}3.
$$
$n\le3$ 时 $b_2=0$。$n\ge4$ 时
$$
b_1^2-b_0b_2=4\binom n4(z_n-z),\qquad
z_n=\frac12+\frac{3(n^2-2n-1)}{n(n-1)(n-3)}.
$$
这还给出**首个严格反例的精确取整**。设 $1/2<z\le1$，置
$$
t(z)=2+\frac3{z-1/2},\qquad j=\lfloor t(z)\rfloor+1,\qquad
N(z)=\begin{cases}j,&z>z_j,\\j+1,&z\le z_j.\end{cases}
$$
因为
$$
n-1<t(z_n)=n-\frac2{n^2-2n-1}<n,
$$
$z_n$ 严格递减至 $1/2$。所有 $n<j$ 均满足 $z<z_n$（在 $n\ge4$ 的定义域内），所有 $n>j$ 均有 $z>z_n$。故只需在 $j$ 处比较一次。**整行包括补零尾部恰在 $n\ge N(z)$ 时违反普通对数凹性**。若 $z=z_j$，第 $j$ 行取等，第 $j+1$ 行才反向。

- $z=1$ 时，$n=8,9$ 的行列式分别是 $1,-35$，首个反例为 $9$。
- $z=67/72$ 时，$n=9$ 取等，首个反例为 $10$。
- $z=501/1000$ 时，首个反例为 $3003$。
- $z=1/2$ 时，IV 型的下确界为零，所有有限正位置仍严格对数凹。

## 3. 更一般的路径不等式

令 $0\le z\le c\le1$，置
$$
E(r,s)=\sum_i A_r(i)\binom{n-i}s.
$$
组合意义下 $n-i<s$ 时取零。对上表各行 $b_k=E(r,s)$，由[字面计数归约](../Lean/Patterns/WeightedBridge.lean)和 $Q_r$ 递推可得。Lean 在 $s=0$ 时以自然数截断减法计算上标，故[计数等式](../Lean/Patterns/PathWords.lean)在该边界附加 $r\le n$。比较正中心时其左邻总满足此条件。对 $s\ge1$，正支撑恰为 $n\ge s+m$，其中 $z>0$ 时 $m=\lceil r/2\rceil$，$z=0$ 时 $m=r$，但 $c>0,r\ge2$ 时改为 $r-1$。

以下允许 $r,s\ge1,\ r\le s+2,\ s\le r+1$，并假设 $c=z$ 或 $s+1\le r$。只要 $E(r,s)>0$，
$$
\boxed{\frac{s+1}{s}\frac{E(r-1,s-1)E(r+1,s+1)}{E(r,s)^2}
       <\frac{C_{r-1}C_{r+1}}{C_r^2}.}\tag{1}
$$

### 从对角线到同一个测试序列

右邻为零时直接成立。以下令 $m=\lceil r/2\rceil,\ L=n-m,\ e=L-s$。右邻为正蕴含 $e\ge1$ 和 $n\ge r$。记 $f_i=\binom{n-i}s$，$X_j=\sum_i A_j(i) f_i$，$X=X_r,\ C=C_r$。

普通路径系数 $p_r(i)=\binom i{r-i}z^{r-i}$ 在可行范围外取零。按首块拆分，
$A_{r+2}(i+1)=p_{r+1}(i)+c\,p_r(i)$。
普通路径矩阵的二阶子式非负。这由二项式比值和相同的权重总次数得到，$z=0$ 直接成立。按上式展开可知相邻两行 $A_r,A_{r+1}$ 的二阶子式也非负。与二项式测试相乘后，$E$ 的相邻二阶子式非正。

为控制同一行的三个下标，写 $r=2h+p$，$p\in\{0,1\}$，并令 $u_j=A_r(m+j)/\binom L j$（$0\le j\le h$）。对 $z>0$，
$$
\frac{u_{j+1}}{u_j}=
\frac{h+p+j}{2(2j+2p+1)}\,
\frac{h-j}{L-j}\,
\frac{\ell_{j+1}}{\ell_j}\,\frac1z,\qquad
\ell_j=(h+p+j)z+(c-z)(h-j).
$$
每个因子均不增。$z=0$ 时最多有相邻两项。补零后 $u$ 对数凹。$E(r,L-q)/\binom Lq=\sum_j\binom qj u_j$ 也对数凹。可对 $u$ 反复施行 $v_i\mapsto v_i+v_{i+1}$，每步保持二阶比值不等式，首项在相邻步间的比值因而不增。将这个 Newton 界与前述两个子式相乘，得
$$
\frac{s+1}{s}\frac{E(r-1,s-1)E(r+1,s+1)}{X^2}
\le\frac{e}{e+1}\frac{X_{r-1}X_{r+1}}{X^2}.\tag{2}
$$

### 带权 Cassini 估计

设 $T_r(f)=X_r^2-X_{r-1}X_{r+1}$，$Sf(i)=f_{i+1}$。对每个非负、不增且对数凹的测试序列（正支撑为区间），
$$
T_r(f)\ge z^2 T_{r-2}(Sf)\qquad(r\ge4).
$$
事实上两边之差正是 $X_r(f)X_{r-1}(Sf)-X_{r-1}(f)X_r(Sf)$。由 $A$ 的二阶子式和 $f_i f_{j+1}\le f_{i+1}f_j$（$i\le j$）可得。$r=2$ 的初值去掉 $f_2^2-f_1 f_3$，$r=3$ 去掉上述相邻行子式、$zc(f_2^2-f_1 f_3)$ 和 $z(c-z)f_2(f_1-f_2)$，均只减去非负项。归纳得到
$$
\begin{aligned}
T_{2h+2}(f)&\ge z^{2h}\big[c^2 f_{h+1}^2+(c-z) f_{h+1}f_{h+2}\big],\\
T_{2h+3}(f)&\ge -z^{2h+1}D f_{h+1}f_{h+2}.
\end{aligned}
$$

偶数 $r=2h+2$ 时写 $a=f_m,b=f_{m+1},W=A_r(m)=cz^h$。有 $DW\le c^2 C$，因为 $W\le c$ 且 $C\ge1+c$。从 $X\le Cb+W(a-b)$ 得
$DX\le C(c^2a+(c-z)b)$。再用 $X\le Ca$，得到 $C^2T_r(f)\ge\Delta_r X^2$。与 (2) 合并即为严格的 (1)。

### 奇数行只用前两项与并集界

设 $r=2h+3,\ m=h+2$。仍记 $a=f_m,b=f_{m+1}$，并置
$$
d=z^{2h+1}D,\qquad u=A_r(m)=z^h((h+1)c+z),\qquad
v=A_r(m+1)\ge\binom{h+3}3 z^h.
$$
我们只需两个与 $n$ 无关的不等式
$$
u^2\ge s d,\qquad Cuv\ge s(h+1)d(C-u).\tag{3}
$$
令 $B=(h+2)^2-1$。恒等式
$$
((h+1)c+z)^2-BzD
=((h+1)c-(h+2)z)^2+Bzc(1-c)
$$
给出 $u^2\ge Bd$。若 $c=z$，直接有 $u^2\ge (h+2)^2d$，所以两种允许的 $s$ 范围均有第一式。又 $d\le z^{2h}$，因为 $zD\le z(2-z)\le1$。$h\ge1$ 时 $\binom{h+3}3\ge(h+1)^2\ge2(h+1)$。若 $s\le 2h+2$，用 $u\ge2\sqrt d$ 及 $v\ge(h+1)^2\sqrt d$。若 $c=z,\ s\le2h+4$，用 $u\ge(h+2)\sqrt d$ 及 $v\ge2(h+1)\sqrt d$。两者均给出 $uv\ge s(h+1)d$。$h=0$ 时 $C=u+1,v=1$，用第一式即可。

保留最左两项得 $X\ge ua+vb$。$f_{m+j}/a$ 是从 $L$ 个位置均匀选 $s$ 个，避开指定 $j$ 个位置的概率。由并集界 $a-f_{m+j}\le j(a-b)$。所有 $j\le h+1$，故
$$
Ca-X\le(C-u)(h+1)(a-b).
$$
二项式递推给出 $e(a-b)=sb$ 与 $e f_{m-1}\le(e+s)a$。据 (3)，
$$
ed(Ca-X)(Ca+X)\le2sbd(C-u)(h+1)Ca
\le 2C^2uvab\le C^2(X^2-sda^2).
$$
因此 $edC^2 f_{m-1}a\le (C^2+ed)X^2$。由奇数行的 Cassini 估计，
$$
eC^2 X_{r-1}X_{r+1}\le (eC^2+C^2+ed)X^2
<(e+1)(C^2+d)X^2
$$
当 $d>0$ 成立。若 $d=0$，直接用 $T_r(f)\ge0$ 和 (2) 中的严格因子。因 $C^2+d=C_{r-1}C_{r+1}$，即得 (1)。

最后 $r=1$ 时 $s\le2$，$X=f_1$，$X_0=f_0$，$X_2=f_2+cf_1$。用 $f_0 f_2\le f_1^2$ 及 $f_0/f_1=1+s/(e+1)$，有
$e X_0 X_2/X^2\le e(1+c)+ecs/(e+1)<(e+1)(1+c)$，这里 $cs\le1+c$。这就覆盖了所有边界。

## 4. 复核入口

| 步骤 | 代码 |
|---|---|
| 路径系数、二阶子式和 Cassini 估计 | [PathWeights](../Lean/Patterns/PathWeights.lean)、[PathCassini](../Lean/Patterns/PathCassini.lean) |
| Newton 界与 (2) | [PathRatio](../Lean/Patterns/PathRatio.lean)、[PathNewton](../Lean/Patterns/PathNewton.lean)、[PathDiagonal](../Lean/Patterns/PathDiagonal.lean) |
| 奇数行、偶数行及 (1) | [PathOddWeights](../Lean/Patterns/PathOddWeights.lean)、[PathOdd](../Lean/Patterns/PathOdd.lean)、[PathEven](../Lean/Patterns/PathEven.lean)、[PathBound](../Lean/Patterns/PathBound.lean) |
| 支撑、严格界和下确界 | [PathSupport](../Lean/Patterns/PathSupport.lean)、[WeightedThreeAll](../Lean/Patterns/WeightedThreeAll.lean) |
| 普通对数凹性与首个反例 | [WeightedThreePhase](../Lean/Patterns/WeightedThreePhase.lean)、[首列分解](../Lean/Patterns/WeightedThreeFirst.lean)、[取整](../Lean/Patterns/WeightedThreeThreshold.lean)、[整行判别](../Lean/Patterns/WeightedThreeRows.lean) |
| 独立测试 | [Lean 测试](../Lean/WeightedThreeAllTest.lean)、[逐串与路径枚举](verify_weighted_three.py) |
