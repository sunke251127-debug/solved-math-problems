# 模式长度和权重都未知时的最佳统一常数

在[四方向模型](pattern-families.md)中固定方向。串的末位为 1，允许连续模式重叠，基础与额外命中各计一分，额外命中再乘权重 $z$。额外模式由两段构成，长度为 $p+2$。允许所有拆分和
$$
 P\le p\le Q,\qquad l\le z\le u,\qquad
 1\le P\le Q,\quad 0\le l\le u\le1 .
$$
$P,Q,p$ 为整数。给定 $K\ge1$，求对所有这些模型、所有串长、所有正支撑位置 $k\ge K$ 成立的最大严格下界。

## 1. 一至两个参数点

对固定的 $(p,z)$，把 $K,K+1$ 两列极限的较小值记为 $B(p,z)$。其公式见下节。以下规则同时适用于原缩放和次数缩放。

* 通常取 $w=u$。若 $P=1$ 且满足下表中的条件，改取 $w=\min(u,\max(l,2/3))$。
* 先算 $B(P,w)$。只有在 **IV、原缩放、$K$ 偶数** 三项同时满足时，还要算 $B(Q,l)$ 并取较小值。
* 当 $l=0$ 时，可以完全取消模式长度上限。第二个值若有需要，取 $B(P,0)$ 即可。$l>0$ 且取消上限的 IV 型见[无上限的长度定理](open-length.md)，此时可出现所有逼近序列的模式长度都必须增长的情形。

| 方向 | 基础与额外模式 | $P=1$ 时需把 $2/3$ 截到权重区间的条件 | 任意 $p\ge1$、任意权重，$K=1$ | 任意 $p\ge2$、任意权重，$K=1$ |
|---|---|---|---|---|
| I | $10,0^a1^b$ | $K=1$ | $7/8$ | $47/49$ |
| II | $01,1^a0^b$ | $K=1,2$ | $3/4$ | $45/49$ |
| III | $01,0^a1^b$ | 无 | $0$ | $3/4$ |
| IV | $10,1^a0^b$ | 无 | $-2/3$ | $1/3$ |

最后两列取原缩放，且 $a+b=p+2,\ a,b\ge1$。例如 I 的长度三、单位权重给出 $8/9$。允许任意权重时，最坏权重 $2/3$ 把常数降到 $7/8$。即使允许任意更长的两段模式，这个值也不会再降低。

IV 必须允许第二个点胜出。取 $1\le p\le3$，固定 $z=1/4$，原缩放且 $K=2$。第一点给出 $7/9$，第二点给出更小的 $1029/1369$。若权重区间改成 $[0,1]$，两点分别为 $4/9$ 和 $3/4$，此时第一点胜出。

**证明范围。** 这个参数归约及其最优性已由 Lean 验证。对不限串长的严格下界，再用既有的[有限长度定理](weighted-kernel.md)，其中包含整数证书。Lean 从字面计数完整覆盖[额外长度三](weighted-three.md)、[额外长度四](weighted-four.md)、[零权重](avoidance.md)、[第一列](first-score.md)以及[长串范围](long-walk.md)。一般较长模式的其余有限位置仍用解析证明和证书。

## 2. 两条递推与固定模型

用表中的 $r,s,\epsilon$ 及
$$
 C_0=1,\quad C_1=p+\epsilon,\qquad C_{j+2}=p C_{j+1}+z C_j.
$$

| 方向 | $r$ | $s$ | $\epsilon$ |
|---|---:|---:|---:|
| I | $k+1$ | $k$ | 1 |
| II | $k$ | $k$ | 1 |
| III | $k$ | $k$ | 0 |
| IV | $k$ | $k+1$ | 0 |

写 $T=k+1$（原缩放）或 $T=s+1$（次数缩放）。令
$$
 g_k(p,z)=\frac{T}{s+1}\left(1+s\,\frac{(-z)^{r-1}[\epsilon(p+\epsilon)-z]}{C_r^2}\right),\qquad
 B(p,z)=\min(g_K,g_{K+1}).
$$
[固定列极限](../Lean/Patterns/WeightedFamily.lean)给出 $g_k$。[截断定理](../Lean/Patterns/WeightedCutoff.lean)给出 $B=\min_{k\ge K}g_k$。只要在参数区间找出 $B$ 的最小值，再用每个有限位置严格超过自身列极限即可。最小值所在的参数、固定列和任意一种长度拆分都可用来逼近下确界。

## 3. 两个非负量的单调性

分别考察 $\epsilon=0$ 和 $\epsilon=1$ 的量
$$
 U_j=\frac{z^j}{C_j^2},\qquad V_j=\frac{z^{j-1}(p+1-z)}{C_j^2}\quad(j\ge1).
$$
以下比较都允许权重零。

**模式长度。** 固定 $z$。$C_j$ 随 $p$ 非减，故 $U_j$ 非增。若 $1\le p\le q$，对 $j\ge2$ 还有 $q C_j(p)\le p C_j(q)$。在 $j=2,3$ 时右减左依次为
$$
 (q-p)(pq-z),\qquad (q-p)\big[pq(p+q)+\epsilon(pq-z)\big].
$$
归纳用二阶递推。再用 $p(q+1-z)\le q(p+1-z)$，得 $V_j$ 对 $j\ge2$ 随 $p$ 非增。见 [WindowLength](../Lean/Patterns/WindowLength.lean)。

**权重。** 固定 $p$，取 $0\le x\le y\le1$。同时归纳
$$
 C_j(y)C_{j+1}(x)\le C_j(x)C_{j+1}(y),\qquad
 x C_j(x) C_{j+1}(y)\le y C_j(y) C_{j+1}(x).
$$
下一轮第一式约掉 $p$ 项即本轮第二式。下一轮第二式的 $xy$ 项用本轮第一式，$p$ 项用 $x\le y$。于是 $D_j=z C_j/C_{j+2}$ 随 $z$ 非减，且
$$
 U_{j+2}=D_j^2 U_j,\qquad V_{j+2}=D_j^2 V_j .
$$
取 $U_0=1$。因 $U_1$ 非减，所有 $U_j$ 都非减。见 [WindowRatio](../Lean/Patterns/WindowRatio.lean)。

对 $V_j$ 只需偶数 $j$。比较 $V_2(y)-V_2(x)$ 时，清分母后的差为
$$
 (y-x)(p+1)\big[p^2(p+1)(p+1-x-y)-(2p+1)xy\big].
$$
$p\ge2$ 时中括号为正。$p=1$ 时中括号为 $4-2x-2y-3xy$，从而极大值在 $2/3$。此时 $V_4=z^3(2-z)/(2+5z+z^2)^2$ 却在 $[0,1]$ 上递增。直接求导，其分子除去正分母及 $z^2$ 后为 $12+2z-12z^2$，在区间内为正。[WindowBase](../Lean/Patterns/WindowBase.lean)用双变量非负系数恒等式验证同一结论。[WindowWeight](../Lean/Patterns/WindowWeight.lean)再用 $D_j$ 的比较传到所有偶数。

## 4. 为什么只需这些点

I、II 中 $T=s+1$，$g_k=1+(-1)^{r-1} k V_r$。在 $K,K+1$ 中取 $r$ 偶数的那列即得最小值。因此取最小的 $p$，再按第 3 节选使 $V_r$ 最大的权重。只有 $P=1,r=2$ 需要区间内点。

III、IV 中 $g_k=\sigma_k(1+(-1)^k s U_k)$，其中 $\sigma_k=T/(s+1)$ 非减。奇数列在 $(P,u)$ 取最小，偶数列在 $(Q,l)$ 取最小。若 $K$ 为奇数，第一列至多为 $\sigma_K$，第二列至少为 $\sigma_{K+1}$。若 $\sigma_k=1$ 恒成立，同样只须保留奇数列。剩下的正是 IV 原缩放、偶数 $K$，且 $l=0$ 时偶数列在权重零处的极限与长度无关。

[WindowBox](../Lean/Patterns/WindowBox.lean)定义区间。参数的[极值比较](../Lean/Patterns/WindowExtrema.lean)、[分解式](../Lean/Patterns/WindowFormula.lean)、[奇偶选择](../Lean/Patterns/WindowChoice.lean)给出[区间最小值](../Lean/Patterns/WindowMinimum.lean)和[无上限情形](../Lean/Patterns/WindowOpen.lean)。[WindowWords](../Lean/Patterns/WindowWords.lean)证明存在一组固定字面模式和一列使所有更大常数失败。把串长再限制为任意 $n\ge N_0$ 时，已形式化区域的下确界不变。[WindowAll](../Lean/Patterns/WindowAll.lean)和[独立 Lean 测试](../Lean/WindowTest.lean)包含表中实例。

[独立交叉检验](verify_window.py)用铺砖展开计算三个固定列首项，再直接取比值。在含 $2/3$ 的有理网格上，逐点扫描 $K$ 到 19 的所有列，核对 120,960 个不同设置。两点规则中第一点胜出 624 次，第二点胜出 6,620 次，平局 316 次。这些有限检验只用于检错。
