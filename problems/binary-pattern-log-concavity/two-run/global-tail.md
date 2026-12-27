# 大权重下的统一尾部估计

[全权重极值定理](global-activity.md) · [计数模型](pattern-families.md) · [三位临界证明](hermite.md) · [整数交叉检验](verify_global_activity.py)

这里补上权重没有上界时的紧性。记
$R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$，$G=(k+1)(1-R)$。始终在 $b_{n,k}>0$ 时讨论。沿用[四个方向](envelope.md)，按 I、II、III、IV 顺序，参数 $(\epsilon,\rho,d)$ 依次是 $(1,1,0),(1,0,0),(0,0,0),(0,0,1)$。

## 1. 结论

对任意 $z\to\infty$、任意合法的串长、方向及分数，

$$
 \begin{array}{cl}
 p\ge2,\quad p+k\to\infty
   &\displaystyle\Longrightarrow\quad \limsup\frac{-G}{z}\le0,\\[3pt]
 p=1,\quad k\to\infty
   &\displaystyle\Longrightarrow\quad \limsup\frac{-G}{z}\le\frac23 .
 \end{array}
 \tag{1}
$$

第二个常数精确。对每个固定的奇数 $j$，在 $p=1$、方向 IV 取 $k=j$，写 $s=j+1$，$n=(j+1)/2+s+2$，则

$$
 \lim_{z\to\infty}\frac{-G_{n,j}}z
   =\frac23\left(1+\frac2{s+1}\right)>\frac23.
 \tag{2}
$$

让 $j$ 再增大并对角选取 $z$ 就能逼近 $2/3$。因此固定任何得分截断后，存在一个有限位置，严格胜过这一整类逃向无穷的参数。$p\ge2$ 的情形可用首个保留奇数列的负斜率，见[全权重定理](global-activity.md)。

[Lean 的对角序列](../Lean/Patterns/ThreeBitSharp.lean)对每个截断都构造 $z,k\to\infty$ 和 $-G/z>2/3$、$-G/z\to2/3$。这一构造说明无法降低常数。对三位模式，[统一的有限界](dimer-sign.zh-CN.md#score)和[不限制得分的上确界](../Lean/ThreeBit.zh-CN.md#cap)已写入 Lean。

**与形式化证明的接口。** 本页 (1) 在 $k\to\infty$ 时给出 [`Recovery.Estimate`](../Lean/Patterns/RecoveryTransfer.lean) 所需的上界。保留的起点 $P=1$ 时，按实际 $p=1$ 和 $p\ge2$ 分成两个子序列，统一取上界 $2/3$。由 [Lean 的传递步骤](../Lean/Patterns/ExcessUnbounded.lean)，实际只需保留 $p\ge2$ 的估计为输入。[有界得分的充分必要条件](../Lean/Recovery.zh-CN.md#rule)独立于本页。

[固定中心的大权重斜率](fixed-rate.zh-CN.md)对先固定中心再取极限的问题给出最优常数。对 $p\ge2$，这一极限严格小于 $4/(k+2)$。这里的 (1) 还要求控制权重与得分同时变化的序列。

**四至六位的短证明。** [行列式的二元生成函数](small-pattern-sign.zh-CN.md#kernel)给出 $2\le p\le4$ 上的有限界 $-G/z<4/(k+1)$，对每个 $z>0$ 成立。因此第一行的高分部分若用这条路线，只需在 $p\ge5$ 另证统一估计。下面保留对所有 $p\ge2$ 适用的论证。

下面的组合估计是第一行的关键。隐常数不依赖 $p,k,n,z$。对 $p\ge2$、$k$ 充分大、$z>0$，

$$
 \boxed{\quad R\ll k^{1/2}+z/k^2.\quad} \tag{3}
$$

对每个固定 $k\ge1$，$p\to\infty$ 时另有 $R\ll_k 1+z/p^2$。这两个估计不要求正权重有界，也不要求分数远离支撑边缘。

## 2. 有界部件计数

先设 $p\ge2$，$\ell=p-2$，$S(x)=1+\cdots+x^{p-1}$。记

$$
 D_{s,q}(X)=[x^X]\, (1-x)^{-s-1} S(x)^q,\qquad
 W(r,i)=\binom{r-i}{i}.
$$

这里 $s,q\ge0$，$X<0$ 时置零。将计数按有无边界块 $h\in\{0,\dots,\epsilon\}$ 及双格数 $i$ 展开，得

$$
 b_{n,k}=\sum_{h,i} B_{h,i}(k),\qquad
 B_{h,i}(k)= z^i W(r,i) D_{s,q}(X),
 \tag{4}
$$

$$
 r=k+\rho-h,\quad s=k+d,\quad q=r-2i,\quad
 X=n-2k-\rho-d-\epsilon+h-\ell i .
$$

只用 $i\ge0,\ q\ge0$ 的项。式 (4) 来自[单格、双格的生成函数](density-shape.md)，也可展开 $(1-x^p)^q$ 与[移位二项式](envelope-effective.md) (3) 核对。

有两个基本估计。对 $X\ge0$，

$$
 1+\frac{s}{X+1}\ \le\
 \frac{D_{s,q}(X+1)}{D_{s,q}(X)}
 \ \le\ 1+\frac{s+q}{X+1}.
 \tag{5}
$$

左边固定 $q$ 个有界部件，把无界部件的二项式逐项比较。右边从每个总和为 $X+1$ 的向量减一个单位，选中一个部件的重数为其当前值。总重数是 $(X+1)D(X+1)$。反向加一个单位，不计上限时每个起点的总重数为 $X+s+1+q$，有上限只会更小。

以下 $k$ 充分大，$k-1\le s\le k+1,\ 0\le q\le k+3$。在相同 $X$ 上多加一个无界部件会使系数乘上与 $1+X/k$ 同阶的因子，多加一个有界部件则乘上与 $\min(p,1+X/k)$ 同阶的因子。确实，(5) 给出的几何级数上界为 $1+X/s$，另有项数上界。下界只取部件值 $0\le b\le X/(10k)$，并遵守部件上限。由 (5) 的右边，从 $X$ 减去这 $b$ 个单位后系数至少是原来的固定正比例。

写

$$
 A(X)=\left(\frac{X+1}{k+X}\right)^2
        (1+X/k)\min(p,1+X/k).
$$

$A$ 递增且 $A(X)/(X+1)^2$ 非增，后一条由分段约分得到。由 (5) 和加部件比较，移去一个单格或添加一个单格分别有

$$
 \frac{B_{h,i}(k-1)}{B_{h,i}(k)}
   \ll \frac{q}{k A(X)}\qquad(q\ge1,\ X\ge0),
 \quad
 \frac{B_{h,i}(k+1)}{B_{h,i}(k)}
   \ll \frac{k A(X)}{q+1}\qquad(q\ge0,\ X\ge2).
 \tag{6}
$$

这里两项中的 $D$ 比值分别至多为常数乘 $1/A(X),A(X)$，而二项式比值恰为 $q/(r-i),(r+1-i)/(q+1)$。下文分离使用这些因子。

## 3. 比较相邻列的每一对项

左项取 $B_{a,i}(k-1)$，右项取 $B_{b,j}(k+1)$，且乘积非零。**按中心列 $k$ 的记号**，用 $r,q,X$ 表示 $(a,i)$ 的三个量，用 $r',q',Y$ 表示 $(b,j)$ 的对应量。于是

$$
 q\ge1,\quad q'\ge-1,\quad X\ge-2,\quad Y\ge2,
 \quad q'-q=2(i-j)+a-b,\qquad Y-X=(i-j)\ell+b-a .
 \tag{7}
$$

每对项将与两个中心列项之积比较。下标只平移固定的有限种向量，因此求和时每种平移的贡献至多是同一常数乘 $b_{n,k}^2$。无需乘上可能的双格数。

### 3.1 左项双格较少，$i\le j$

此时 $X\ge Y-1\ge1$。若 $q<8(q'+2)$ 且 $q'\ge0$，(6) 直接给出常数界，因为 $A(Y)/A(X)\le4$。若 $q'=-1,\ q<8$，右项改与中心 $(b,j-1)$ 比。这使其权重比为 $z$，二项式比为 $1/j$，其 $D$ 比值为

$$
 D_{s+1,0}(Y-2)/D_{s,1}(Y+\ell)\ll A(Y)
$$

（分子至多为 $D_{s+1,2}(Y-2)$，分母至少为 $D_{s,1}(Y)$）。因 $j\asymp k$，再乘左项的 (6) 得 $O(z/k^2)$。

余下 $q\ge8(q'+2)$。**先在原来的两列中**把 $(i,j)$ 换为 $(i+1,j-1)$。令 $D_0=j-i$，则 $D_0\ge3,\ q\le4(D_0-1)$。旧二项式乘积除以新乘积为

$$
 \frac{(r-1-i)(i+1)(q'+3)(q'+2)}
      {(q-1)(q-2)(r'+2-j)j}\ll\frac{(q'+2)^2}{q^2}.
$$

旧的 $D$ 乘积除以新的为
$$
 \frac{D_{s-1,q-1}(L+\ell)}{D_{s-1,q-3}(L)}
 \bigg/
 \frac{D_{s+1,q'+3}(H+\ell)}{D_{s+1,q'+1}(H)},
 \qquad L=X+2-\ell,\quad H=Y-2.
$$

这里 $L\ge H,\ L\ge(D_0-1)\ell$。每个分式都可把多出的两部件展开成 $p^2$ 项，位移是 $w=\ell-c-d'$，$0\le c,d'<p$。对 $w\ge0$，由 (5)，上方同一项除以下方对应项至多为

$$
 \prod_{t=1}^w\frac{1+(s-1+q-3)/(L+t)}{1+(s+1)/(H+t)}
 \le \exp(qw/(L+1))\le e^4 .
$$

上方负位移项各自至多 1，而下方非负位移有 $p(p-1)/2\ge p^2/4$ 项且各自至少为 1。因此整个比值有绝对常数上界。新指标已满足 (6)，其中心单格数是 $q-2,q'+2$，两个中心余量为 $X-\ell,Y+\ell$，后者至多比前者多 1。应用 (6) 再乘回二项式比，得到常数界。

### 3.2 左项双格较多，$i>j$

此时 $q'>q$。若 $X\ge0$ 且 $Y+1\le k^{1/4}(X+1)$，(6) 直接给出 $O(k^{1/2})$。以下讨论其余情形，称为余量失衡。由 (7) 知 $\ell\ge1$ 且

$$
 Y\ll k\ell,\qquad X+\ell\ll k^{3/4}\ell .
 \tag{8}
$$

当 $X<0$ 时这两式直接成立。否则 $X+1<k^{-1/4}(Y+1)$，代入 (7) 即得。

**第一种比较，去掉左边一个双格。** 与中心的 $(a,i-1),(b,j)$ 比，权重多一个 $z$，二项式乘积之比为

$$
 \frac{q(q+1)(q+2)}{i(r-i)(r-i+1)}\frac{r'+1-j}{q'+1}\ll k .
 \tag{9}
$$

右边 $D$ 比至多为 $O(A(Y))=O(\ell^2)$。左边 $D$ 比为

$$
 \frac{D_{s-1,q-1}(X+2)}{D_{s,q+2}(X+\ell)}.
 \tag{10}
$$

若 $\ell\ge32$，在分母多出的三个有界部件和一个无界部件中，各只取 $0,\dots,\lfloor\ell/16\rfloor$。于是分母至少为固定正数乘 $\ell^4D_{s-1,q-1}(X+\lfloor3\ell/4\rfloor)$。从 $X+2$ 增至这个余量，(5)、(8) 给出的增长倍数至少为

$$
 (1+c k^{1/4}/\ell)^{\ell/2}\ge(1+c k^{1/4}/32)^{16}\gg k^4
$$

其中 $c>0$ 为绝对常数。最后一步用了 $(1+x/t)^t$ 对 $t>0$ 递增。结合 (9) 得到 $O(z/k^3)$。

**第二种比较，移动固定数目的双格。** 以下 $1\le\ell<32$。令 $c=\lceil2/\ell\rceil$，即 $c=1$ 或 $2$。有 $i-j\ge c$。唯一需核实的是 $\ell=1$，若 $i-j=1$ 则 $Y-X\le2$，所以 $X\ge0,\ Y+1\le3(X+1)$，与余量失衡矛盾。

若 $Y\ge c\ell$，与中心 $(a,i-c),(b,j+c)$ 比。权重相同。记 $A_0=q-1,\ B_0=q'+1,\ t=2c+1$。中心的单格数为 $A_0+t,B_0-t$。因 $B_0-A_0\ge t$，两者非负。二项式乘积比为

$$
 \frac{(A_0+i)!(B_0+j)!}{(A_0+i+c+1)!(B_0+j-c-1)!}
 \frac{(i-c)!(j+c)!}{i!j!}
 \frac{(A_0+t)!(B_0-t)!}{A_0!B_0!}\ll1 .
$$

后两个比值各至多 1，第一个只移动至多三个因子，各因子与 $k$ 同阶。对于 $D$，右项可先去掉多出的 $t$ 个有界部件与一个无界部件，因 $p\le33,\ Y=O(k)$，至多损失一个固定倍数。左边中心项可把多出的部件都取零。故 $D$ 比值至多为常数乘

$$
 \frac{D_{s,B_0-t}(Y-2)}{D_{s,B_0-t}(Y-c\ell)}
 \bigg/
 \frac{D_{s-1,A_0}(X+c\ell)}{D_{s-1,A_0}(X+2)} .
$$

两处增量都是 $c\ell-2\le29$，且 $Y-c\ell\ge X-1$。由 (5) 逐步相比，每步的比有常数上界。这给出所需估计。

最后若 $Y<c\ell$，则 $\ell\ge3$，$Y$ 有界且 $-2\le X\le0$。回到第一种比较。式 (10) 为 $O(k^{2-\ell})$，因为余量为固定非负整数 $w$ 时，$D$ 夹在 $\binom{s+w}{w}$ 和 $\binom{s+q+w}{w}$ 之间。此处 $A(Y)=O(k^{-2})$，故总比至多为 $O(zk^{1-\ell})=O(z/k^2)$。这就完成了 (3)。

## 4. 从组合估计到第一条尾界

固定 $k$ 而 $p\to\infty$ 时，$s,q$ 有界，对非负余量一致有

$$
 D_{s,q}(X)\asymp_k (X+1)^s\min(p,X+1)^q.
$$

上界只需用每个有界部件的最大选择数，下界可令每个有界部件至多为 $X/(2q)$，$q=0$ 时直接计算。按 (7) 比较。

* $i\le j,\ q'\ge0$ 时中心的两个原指标都可用，由 $Y\le X+1$ 得常数界。
* $i\le j,\ q'=-1$ 时 $i<j$，$X\ge Y+\ell-1$。右项改与 $(b,j-1)$ 比，所得 $D$ 比为 $O_k((Y+1)/p)$，左项与 $(a,i)$ 比为 $O_k(1/((X+1)p))$。故总比为 $O_k(z/p^2)$。
* $i>j$ 时采用 (9)、(10)。$X+\ell+1\asymp_k Y+1\asymp_k X+p$。由部件估计，(10) 至多是 $O_k(1/((X+p)p^3))$，右边 $D$ 比为 $O_k((Y+1)p)$，故总比仍是 $O_k(z/p^2)$。

这证明 $R\ll_k 1+z/p^2$。对 $k\to\infty$ 可取子列。若 $z\log^2 k/k^2\to\infty$，直接代入 (3)，得到 $(k+1)R/z\to0$。若这个比有界而 $p\to\infty$，由[全支撑鞍点估计](envelope-saddle.md) (1) 得 $G>0$。若 $p\ge2$ 固定，[单长度临界定理](activity.md)在目标 0、截断 $k$ 时给出某个 $c_p>0$，$z\le c_p k^2/\log^2 k$ 时 $G>0$。其余 $z$ 由 (3) 得 $(k+1)R/z\ll_p \log^2 k/\sqrt k+1/k\to0$。合并即为 (1) 的第一行。

<a name="hermite-rate"></a>
## 5. 三位模式的有界余量

设 $p=1$，沿用[三位临界证明](hermite.md)的变量

$$
 r=k+\epsilon+\rho,\qquad s=k+d,\qquad m=2n-r-2s .
$$

右邻列存在时 $m\ge3$。可以始终假设这一点，否则 $G=k+1$。固定 $m$，令 $\alpha=\sqrt{k/(4z)}$。若 $\alpha\to\infty$，由该页 (3) 的最高次项给出 $R$ 的极限小于 1。其余可取子列 $\alpha\to a\ge0$。

令 $E_i=[t^i]\exp(a t+t^2)$，$B_i=E_i$ 或 $E_{i-1}+2aE_i$，分别对应 $\epsilon=0,1$。对 $a>0$，

$$
 \lim\frac{-G}z=4a^2\frac{B_{m-3}B_{m+3}-B_m^2}{B_m^2}.
 \tag{11}
$$

右边按右极限取值时，(11) 对 $a=0$ 也成立。确实，三位证明的精确多项式 $F_h(\alpha,1/k;m)$ 除以 $(2\alpha)^\epsilon$ 后仍为多项式，最低次幂由 $m-3h-\epsilon$ 的奇偶性决定，为 0 或 1，该幂的系数在 $1/k=0$ 时严格正。因而 (11) 右侧相应的两变量表达式约去公因子后在 $(0,0)$ 连续。

由[三步 Hermite 比较](hermite.md)第 2 节，$B_m^2-B_{m-3}B_{m+3}$ 的非常数项系数全非负。常数项可能为负的条件是 $m=2h+1+\epsilon,\ h\ge1$，此时为 $-1/((h-1)!(h+2)!)$。且 $B_m\ge a/h!$。所以 (11) 的上界为

$$
 \frac{4h}{(h+1)(h+2)}\le\frac23.
$$

这里用了 $(h-1)(h-2)\ge0$。当 $\epsilon=0,\ h=1,2$，令 $a\downarrow0$ 可在极限中取等。对于 (2)，直接取 $j=2i+1,\ s=j+1$。三列中最高次项的系数按顺序为
$\binom{n-i}{s-1},(i+1)\binom{n-i-1}{s},\binom{n-i-1}{s+1}$。令 $w=n-i-1-s$，则归一化的负斜率为
$4w(1+w/(s+1))/((w+1)(w+2))$。取 $w=2$ 即得 (2)。

**式 (11) 在两类方向上的锐界。** 保留边界修正的一次项可以得到更小的常数。设 $m=2h+1+\epsilon$，$h\ge1$。上面用于分母的估计可加强为

$$
 B_m\ge\frac{a}{h!}\left(1+\frac{2\epsilon}{h+1}\right).
$$

归一化损失严格小于下列右极限。严格性来自 $B_m/a$ 的正二次项。

$$
\lim_{a\downarrow0}4a^2\frac{B_{m-3}B_{m+3}-B_m^2}{B_m^2}
=\begin{cases}
4h/((h+1)(h+2)),&\epsilon=0,\\
4h(h+1)/((h+2)(h+3)^2),&\epsilon=1.
\end{cases}
$$

在方向 III、IV，上确界为 $2/3$，只对应 $m=3,5$，其余指标至多 $3/5$。在方向 I、II，上确界是 $40/147$，只对应 $m=10$，其余指标至多 $15/56$。上述结论只涉及 (11) 的极限函数。[Lean 推导](../Lean/HermiteRate.zh-CN.md#proof)还给出指标可变时[趋于上确界的充要条件](../Lean/Patterns/HermiteRateSequences.lean)。

**回到原始串计数。** 更强地，固定边界标志和任意余量上界 $M$，记上面对应的锐常数为 $C$。每个 $b>C$ 都有一个[统一的得分下界](../Lean/Patterns/ExcessCut.lean)，对所有 $z>0$ 和 $m\le M$ 保证 $-G/z<b$。这里得分下界可以依赖 $M,b$。当 $k\to\infty$，损失趋于 $C$ [当且仅当](../Lean/Patterns/ExcessBounded.lean) $k/z\to0$ 且余量最终只取对应的最优值。其充分性由 (11) 在零点的连续延拓得到。对必要性，取违背任一条件的子列，固定余量后再令 $\alpha$ 收敛于非负实数或趋于无穷。以上严格比较排除所有不符合条件的极限。同样的子列论证给出统一上界。[有限串的精确归一化](../Lean/Excess.zh-CN.md#proof)将 $r-\epsilon$ 写作 $r$，负余量截到零，此时右邻列仍为零。取 $z=k^2$ 的[正支撑构造](../Lean/Patterns/ExcessSharp.lean)说明各界均锐。

## 6. 三位模式的增长余量

**有限计数的直接证明。** [逐系数比较](dimer-sign.zh-CN.md#limit)给出更强的不等式。若 $m\ge3$，则在所有 $z>0$ 下

$$
 -G/z < 4/(k+1)+8/(m+4).
$$

因此 $k,m$ 同时趋于无穷时，上极限至多为零。[Lean 的统一上界](../Lean/Patterns/DimerSignHigh.lean)给出 (1) 第二行。[次优余量的界](dimer-sign.zh-CN.md#score)配合第 5 节的计算，得到[两类方向逼近各自锐界的充要条件](../Lean/Patterns/DimerSignOptimal.lean)。下文保留另一种证明，其中 (12) 直接控制比值 $R$。

当 $m\to\infty,\ z/k$ 有界时，[三位临界证明第 4 节](hermite.md)已给出 $G>0$。现在设 $z/k\to\infty$。我们证明

$$
 R\ll 1+\frac{z}{k^2}\left(1+\frac{k}{m}\right).
 \tag{12}
$$

这就给出 $(k+1)R/z\to0$。

记 $v_0=\lfloor m/2\rfloor,\ \delta=m-2v_0,\ w=v_0/(s+v_0),\ u=k\sqrt w/(2\sqrt z),\ b=k/z$。由[路径展开](weighted-three.md)，有

$$
 b_{n,k}=
 \sum_{\substack{0\le j\le\min(m,r)\\j\equiv m\pmod2}}
 z^{(r-j)/2}\binom{(r+j)/2}{j}
 \binom{s+(m-j)/2}{(m-j)/2}
 \left(\frac{2j+(r-j)/z}{r+j}\right)^\epsilon.
$$

$j$ 是单格数。记
$S_\delta(u,b)=\sum_{j\ge0,\ j\equiv\delta\bmod2} u^j(j+b)^\epsilon/j!$。则

$$
 b_{n,k}\asymp z^{r/2}
 \binom{s+v_0}{v_0}\, w^{-\delta/2}k^{-\epsilon}S_\delta(u,b).
 \tag{13}
$$

说明双边常数的统一性。令 $L=\min(k,m)$，则 $u^2=O(Lk/z)=o(L)$。单格的二项式系数除以 $(k/2)^j/j!$ 后，是 $j$ 个因子的乘积，算术平均为 $(r+1)/k=1+O(1/k)$，故乘积有常数上界。对 $j\le\sqrt L$ 各因子至少为 $1-O(1/\sqrt k)$，故乘积也有正常数下界。另一个二项式除以 $\binom{s+v_0}{v_0}$ 后，是 $(j-\delta)/2$ 个比值 $(v_0-a)/(s+v_0-a)$ 的乘积，每个至多为 $w$。对 $j\le\sqrt L$，各比值除以 $w$ 后至少为 $1-O(1/\sqrt L)$，乘积也有正常数下界。括号内的边界因子与 $(j+b)/k$ 同阶，$j=0$ 时恰为 $1/z$。而 $S_\delta$ 在 $j\ge\sqrt L-3$ 后相邻同奇偶项之比为 $O(u^2/L)=o(1)$，截到 $\sqrt L$ 已保留一个固定比例。这证明了 (13)。

对 $k\pm1$ 可在 (13) 中仍用同一 $u,b$ 来比较，因其相对变化为 $O(1/L)$，截到 $\sqrt L$ 后影响有界。写 $v_\pm=\lfloor(m\mp3)/2\rfloor$，则 $v_-+v_+-2v_0=2\delta-1$。相邻两个二项式与中心平方之比和 $w^{1-2\delta}$ 同阶。事实上只移动有界个因子，增加一单位 $v_0$ 乘以与 $1/w$ 同阶的数，增减 $s$ 的因子在两侧互消至常数倍。三列的 $w^{-\delta/2}$ 正好补偿这一幂。$z$ 的幂严格消去。

$\epsilon=0$ 时两个级数就是 $\cosh u,\sinh u$。$\epsilon=1$ 时它们分别是 $u\sinh u+b\cosh u$ 和 $u\cosh u+b\sinh u$。两种情形的任一相邻比值均不超过 $\coth u\le1+1/u$。代入 (13) 得 $R\ll1+u^{-2}$，即 (12)。至此 (1) 全部得证。

本页第 2 至 4 节和第 6 节使用组合与解析证明。第 5 节调用的非常数项系数性质有独立的 [Lean 证明](../Lean/Patterns/HermiteProduct.lean)及[边界版本](../Lean/Patterns/HermiteMixed.lean)。[有限整数检验](verify_global_activity.py)另行检查移位、部件计数、奇偶常数和各项比较。
