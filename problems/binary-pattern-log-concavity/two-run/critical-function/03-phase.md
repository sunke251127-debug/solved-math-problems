# 两个截断同时充分大时，四方向在整条权重轴上的最优值

2026-12-20 · [原始计数](03-window-full.md) · [何时符合固定列公式](03-return.md) · [最优位置转换](03-phase-cross.md) · [切换次序](03-phase-length.md) · [独立复核](03-phase-checks.md)

这是解析研究稿。全篇的“充分大”指存在绝对常数 $P_0,K_0$，对 $P\ge P_0,\ K\ge K_0$ 一致成立。$P,K$ 与权重之间均不限定相对增长速度。这里不给 $P_0,K_0$ 的数值，不能据此把某一小参数样例称为全局验证。未作 Lean 形式化或优先权认定。

## 1　问题和定理

对末位为 1 的二进制串，数两种允许重叠的模式出现次数之和。四个方向采用[统一记号](03-window-full.md)，额外模式是长 $p+2$ 的两个非空游程，出现 $a$ 次的串权重为 $z^a$，$z\ge0$。用 $b_{n,k}$ 表示长 $n$、得分 $k$ 的串总权重。令
$$
 G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),\qquad
 \Gamma_{P,K}(z)=\inf_{p\ge P,\ k\ge K,\ n,\ \text{四方向}}G_{n,k}
$$
只取正中心。令 $j$ 为不低于 $K$ 的首个奇数，$m=j+1,\ L=\log(4m)$。用 $C_0=1,\ C_1=P,\ C_{i+2}=PC_{i+1}+z C_i$，记
$$
 D=\min\left\{\frac{K+1}{K+2},\ \frac m{m+1}
                     \left(1-\frac{m z^j}{C_j^2}\right)\right\}.
$$
这是全部固定列极限的下确界。用以下两族有限串，分支只在表中出现的权重上求值。
$$
 I(z)=\min_{p\ge P,\ (n-1)/p\le4(K+1)} G^{\rm I}_{n,K},
 \qquad
 B(z)=\min_{n>4Pj}G^{\rm IV}_{n,j}\big|_{p=P}.
$$
两者均以 $10$ 为基本模式。方向 I 的额外模式是 $0^\alpha1^\beta$，方向 IV 是 $1^\alpha0^\beta$。$\alpha,\beta\ge1$，$\alpha+\beta=p+2$。位置的唯一性允许这些等价拆分。

**定理。** 取[两段定理](03-return.md)的三个权重 $U,V,W$。$U$ 是最早的有限接触，$V$ 是内部最小值 $F$ 第二次等于 $D$ 的根。$j\le P$ 时 $W=\infty$，否则它是[首个保留奇列的一阶根](04-critical.md)。

当 $V\le W$，有
$$
 \boxed{\quad
 \Gamma_{P,K}(z)=
 \begin{cases}
 D,&0\le z\le U,\\
 I(z),&U\le z\le V,\\
 D,&V\le z\le W,\\
 B(z),&W<z<\infty .
 \end{cases}\quad}                                                 \tag{1}
$$
在 $U,V$ 处有且仅有方向 I 有限取等；在其余 $D$ 区域无有限取等，包括 $V<W$ 时的有限 $W$。若 $V=W$，中间的 $D$ 只出现于一个点。若 $W=\infty$，最后一行为空。若 $W<\infty$，从其右侧有无穷次相邻串长切换，唯一聚点为 $W$。

当 $V>W$，有一个唯一权重 $S\in(U,V)$，且
$$
 \boxed{\quad
 \Gamma_{P,K}(z)=
 \begin{cases}
 D,&0\le z\le U,\\
 I(z),&U\le z\le S,\\
 B(z),&S\le z<\infty .
 \end{cases}\quad}                                                 \tag{2}
$$
在 $S$ 上两类有限串并列，均严格低于 $D$。方向 IV 内部只有有限次串长切换。此时 $S$ 和 $W$ 的相对顺序另需比较，不能把一阶根当成有限串的转换点。

以上各分支只允许所列的方向和分数，没有别的有限最优族。最初的 $D$ 区域内，决定参考值的列极限也可能从第一项换成第二项。这里讨论的是有限最优位置和列极限之间的转换。

## 2　如何找最优整数

* 在 $I$ 分支，$p$ 至多两个相邻候选，每个模式的 $n$ 也至多两个相邻候选。若 $\Lambda=z/P^2$ 有界，取 $p=P$。若 $\Lambda\to\infty$，则 $p\sim\max(P,\log^2(\Lambda)/4)$、$n\sim4pK/\log\Lambda$。精确的连续根和取整见[内部分支](03-phase-density.md)。
* 在 $B$ 分支，$p=P$，$n$ 只需取[实极小点](03-phase-length.md)两侧的整数。随 $z$ 增长，最优整数**逐个下降**，不会跳过中间的长度。每对相邻者最多一次交接。最后一个长度约为 $P^2m^2/(6(j-P))$。精确的最后一个整数由[最终分类](03-last.md)给出。
* 式 (2) 中写 $\Delta=-d_j(P,V/P^2)>0$，$d_j$ 为[长串一阶项](03-return-long.md)。则
$$
 1-\frac SV\sim\frac{12\Delta^2}{P^2 L^2},\qquad
 n_{\rm start}\sim\frac{P^2mL}{12\Delta},\qquad
 \#\{\text{方向 IV 内相邻切换}\}\sim\frac{P^3m}{6\Delta}.
$$
即使 $\Delta$ 任意接近零也适用。见[直接交接的证明](03-phase-cross.md)。

## 3　证明的合并与边界

1. [首段](03-effective.md)和[两段定理](03-return.md)确定何时等于 $D$，并排除其余区间上的等式。[原全权重定理](../global-activity.md)保证严格低于 $D$ 时有有限最优位置。
2. 先分成 $u=(n-\epsilon)/p\le4r$ 与 $u>4r$。在 $U\le z\le V$ 上，[内部最小值](03-phase-density.md)给出 $F=I$。在 $z>V$ 时有 $F>D$，见[返回判别](03-return-middle.md)。
3. 对长串，[两阶展开](03-phase-series.md)保留不同方向造成的 $1/m^2$ 影响。[行与模式比较](03-phase-long.md)利用这个精度和整数间距，排除方向 IV、$p=P,k=j$ 以外的一切长串赢家。[实根与整数次序](03-phase-length.md)给出长度规则。
4. [交接证明](03-phase-cross.md)给出仅有的两种分支顺序和 (2) 的切换次数，从而 (1)、(2) 在整条非负轴上成立。

**与项目旧稿的关系。** [原非负最优值分类](../envelope-phases.md)固定 $P$、令 $K$ 充分大，研究 $\Gamma\ge0$ 的区域。[原全轴定理](../global-activity.md)对每一对固定截断给出有限候选集和至多一个无穷切换聚点。本页的范围是 $P,K$ 同时充分大，新增工作是把全轴候选直接压到两个明确的方向与列，给出它们的交接、整数次序和计数，并覆盖最优值为负的部分。若只问 $\Gamma=D$ 而非实际的最优值，[任意 $P$ 版本](03-return-fixed.md)允许从 $P=1$ 开始。
