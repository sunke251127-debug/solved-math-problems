# 禁止额外模式时的四方向定理

固定长度 $n\ge1$，只看以 1 结尾的二进制串。基础模式为 $10$ 或 $01$，额外模式为 $0^a1^b$ 或 $1^a0^b$，其中 $a,b\ge1$ 且 $p=a+b-2\ge1$。在[加权计数](pattern-families.md)中取 $z=0$，即删去命中过额外模式的串。$b_k$ 是留下的串中有 $k$ 次基础命中的数量。

## 1. 全部串长的结论

沿用四方向的记号，令 $t=N+1$。

| 方向 | 基础 | 额外 | $r$ | $s$ | $t$ | $\epsilon$ | $b_k>0$ |
|---|---|---|---:|---:|---:|---:|---|
| I | $10$ | 上升 | $k+1$ | $k$ | $n$ | 1 | $2k+1\le n$ |
| II | $01$ | 下降 | $k$ | $k$ | $n$ | 1 | $2k\le n$ |
| III | $01$ | 上升 | $k$ | $k$ | $n+1$ | 0 | $2k\le n$ |
| IV | $10$ | 下降 | $k$ | $k+1$ | $n+1$ | 0 | $2k+1\le n$ |

设 $C_0=1,\ C_j=(p+\epsilon)p^{j-1}$（$j\ge1$），$Q=C_{r-1}C_{r+1}/C_r^2$。对每个 $k\ge1$ 且 $b_k>0$ 的位置，$t>s$ 且
$$
\boxed{\quad
 \frac{b_{k-1}b_{k+1}}{b_k^2}
 \le\frac{s}{s+1}\,Q\,\frac{t-s-1}{t-s}.
 \quad} \tag{1}
$$
这比单用固定列极限多了最后一个有限长度因子。只有 II 型的第 1 列需要非平凡的 $Q=p/(p+1)$，其余位置 $Q=1$。

写 $G^{\rm deg}=(s+1)(1-b_{k-1}b_{k+1}/b_k^2)$。由 (1)，
$$
 G^{\rm deg}\ge 1+s(1-Q)+\frac{sQ}{t-s}>1+s(1-Q)\ge1.
$$
右侧的 $1+s(1-Q)$ 正是该列固定后令串长趋向无穷的极限。若用原放大倍数 $k+1$，则把整式乘上 $(k+1)/(s+1)$。因此所有方向的有限行都严格对数凹，且能给出任意截断 $K\ge1$ 的精确常数。

| 放大倍数 | I、II、III | IV |
|---|---:|---:|
| $s+1$ | $1$ | $1$ |
| $k+1$ | $1$ | $(K+1)/(K+2)$ |

这些下确界均不在有限位置取到。II 型 $K=1$ 时用第 2 列逼近，其他情况都可以固定第 $K$ 列。表中优化固定方向与额外模式，允许所有串长及所有有支撑的 $k\ge K$。任意多种同方向的长度与分割点共用该常数。

## 2. 将原始计数化为有序拆分

令
$$
 L=\frac{x}{1-x},\qquad U=x+\cdots+x^p,\qquad
 M=UL,\qquad Y=M+\epsilon L .
$$
正下标 $i$ 的四组系数依次是 $1$、$\mathbf1_{i\le p}$、$\min(i-1,p)$ 和 $\min(i-1,p)+\epsilon$。设 $W_0=1,\ W_j=U^j+\epsilon U^{j-1}$（$j\ge1$）。从[字面串到二项式行](../Lean/Patterns/WeightedBridge.lean)的等式，在 $z=0$ 时变为
$$
 b_k=[x^t]\,W_rL^{s+1}.
$$
事实上 $[x^t]x^i L^{s+1}=\binom{t-1-i}{s}$，上标不足时取零。$W_r$ 的最小指数在 $r=0$ 时是 0，在 $r>0$ 时是 $r-\epsilon$。乘上 $L^{s+1}$ 后，从首个正系数起每一项都为正。这给出支撑表。

若 $r\ge2$，令 $H=W_{r-1}L^s=Y M^{r-2}L^{s+1-r}$。因为 $r\le s+1$，它是恰好 $s$ 个因子的乘积。三列为 $H,MH,M^2H$ 在 $t$ 处的系数。$Y,L,M$ 的系数都对数凹且正支撑连续。又 $Y\preceq M,\ L\preceq M$，即对 $i\le j$ 有 $Y_jM_i\le Y_iM_j$，$L$ 同理。用[异质权重的有限界](compositions.md)式 (9) 就得 (1)。

若 $r=1$，三列为 $L^s,YL^s,MYL^s$ 的系数。先用 $L\preceq Y$ 将同一定理应用于 $L^s,YL^s,Y^2L^s$。再逐项用
$$
 (p+\epsilon)M_i\le pY_i
$$
得到所需系数 $Q$。这解释了为什么不能把第一列的边界项丢掉。以上卷积证明允许任意实数 $\epsilon\ge0$，四种字面串只用 0 和 1。全程没有使用有限参数分区证书。

<a name="joint-runs"></a>

### 2.1 既有联合游程公式怎样给出四个边界

[Inoue 与 Aki（2005），命题 2.2、2.3 及式 (2.7)–(2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=5)可以直接给出计数所需的自由边界。先解释为什么能把分割点移到一端。

对上升方向，将每个正的零游程与其后的正的一游程配成一块，允许开头另有一段 1。对下降方向，先留出可空的开头零游程和必有的最后一游程，把其余的正一游程与紧跟的正零游程配对。每个被禁止的出现对应一块，两段长度分别至少为 $a,b$。坏块的长度生成函数为 $x^{a+b}/(1-x)^2$，与分割点无关。基础转移数由块数与边界是否为空决定。因此上升方向可取 $(p+1,1)$，下降方向可取 $(1,p+1)$。前者限制所有零游程长度至多为 $p$，后者只限制非开头的零游程。

将 0 当作成功，取公平试验。对原文 Type II 的两个阈值 $1,p+1$ 分别赋标记 $u,0$，将原文长度变量取 $2x$ 消去概率因子。于是式 (2.7) 的单段级数是 $1+uU$，式 (2.8) 的全部串级数是
$$
 \Phi(x,u)=\frac{1+uU}{1-x(1+uU)}.
$$
首尾都是 1 的串或为单字 1，或在任意内串两端各接一个 1。因此其级数为
$$
 T=x+x^2\Phi=\frac{L}{1-uM}.
$$
最后在开头接上可空的零游程。若基础为 $01$，非空的开头零游程也得一分。若基础为 $10$，它不得分。四个按基础分数标记的级数依次是
$$
 (1+U)T,\qquad (1+uL)T,\qquad (1+uU)T,\qquad (1+L)T.
$$
用 $1+L=L/x$ 提取 $[u^k]$ 即得第 2 节的四行。方向 III 在 $k=0$ 时直接取 $L$，与移位写法 $L/x$ 仅差常数项，而 $n\ge1$。

这一步给出计数。有限修正另由[异质估计的 Efron 推导](compositions.md#efron)与上面的系数比较得到。尤其 II 型第 1 列用 $M_i/Y_i\le p/(p+1)$，在 $i\ge p+1$ 取等。固定 $k$ 时，$W_r(1)=C_r$，故 $b_k\sim C_r n^s/s!$。相邻列的极限比值正好为 $sQ/(s+1)$，说明首列修正也不能缩小。这里的四种方向与原文的四种游程计数规则是两套编号。

## 3. 证明范围及复验

| 内容 | Lean 入口 |
|---|---|
| 两个基本权重及次序 | [AvoidKernels](../Lean/Patterns/AvoidKernels.lean) |
| 行递推、不同边界 | [AvoidSeries](../Lean/Patterns/AvoidSeries.lean)、[AvoidTracks](../Lean/Patterns/AvoidTracks.lean) |
| 任意非负边界的行列式界 | [AvoidBound](../Lean/Patterns/AvoidBound.lean) |
| 字面串与有限余量 | [AvoidBridge](../Lean/Patterns/AvoidBridge.lean) |
| 所有串长的截断下确界、最优性和化简 | [AvoidOptimal](../Lean/Patterns/AvoidOptimal.lean)、[AvoidFormula](../Lean/Patterns/AvoidFormula.lean) |
| 精确支撑、严格对数凹性 | [AvoidSupport](../Lean/Patterns/AvoidSupport.lean)、[AvoidLiteral](../Lean/Patterns/AvoidLiteral.lean) |

[独立 Lean 测试](../Lean/AvoidTest.lean)覆盖全部方向。[整数和有理数检查](verify_avoidance.py)枚举 220,968 个字面串与模式的配对，检查 56,880 个正中项和 2,070 个边界实例。一般正权重下的[原有逐列界](weighted-kernel.md)另有证明。本页只对 $z=0$ 证明式 (1) 的有限因子。
