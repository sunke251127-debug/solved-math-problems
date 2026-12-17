# 第一列的全长度锐界

沿用[四方向的记号](long-walk.md)。每个二进制串末位为 1，按起点计重叠，总分为两个连续模式命中次数之和，权重为 $z^{\text{额外命中次数}}$。令 $p$ 为额外模式长度减二，$0\le z\le1$。这里让 $p\ge1$，对串长没有额外假设。

**定理。** 取 $k=1$，$b_1>0$。原缩放的 $G_{n,1}=2(1-b_0 b_2/b_1^2)$ 严格大于下表的值。固定模式和权重时，该值等于所有合法串长的下确界。

| 方向 | 基础模式 | 额外模式 | 第一列下确界 |
|---|---|---|---|
| I | $10$ | $0^a1^b$ | $1-z(p+1-z)/(p^2+p+z)^2$ |
| II | $01$ | $1^a0^b$ | $1+(p+1-z)/(p+1)^2$ |
| III | $01$ | $0^a1^b$ | $1-z/p^2$ |
| IV | $10$ | $1^a0^b$ | $\frac23(1-2z/p^2)$ |

其中 $a,b\ge1,\ a+b=p+2$。次数缩放只需将 IV 的值和间隙同时乘 $3/2$。II 的第二列极限更低，故第一列与截断 $K=1$ 的结论有区别。

**同时改变模式和权重。** 若 $p\ge2$，四种方向均满足
$$
 6 b_0 b_2 < 5 b_1^2,\qquad \inf_{p\ge2,\ \text{方向},\ a,b,z,n}G_{n,1}=\frac13.
$$
表中 I 的减项至多 $1/(p^2(p+1))$，II 的增项为正，III 至少为 $3/4$，IV 至少为 $1/3$。取 $10,1100$，$z=1$，让 $n$ 趋于无穷即达极限。若允许 $p=1$，[首个反例阈值](weighted-three.md)仍给出全部严格反转。必须是 IV、$p=1$、$z>1/2$ 且 $n\ge\mathrm{firstViolation}(z)$，包括补零位置在内。

## 有限长度证明

$p=1$ 用[路径证明](weighted-three.md)。以下取 $p\ge2$，用 $r,s,N,\epsilon$ 表示[对应各方向的下标](long-walk.md)，并令 $C_0=1,C_1=p+\epsilon,C_{j+2}=pC_{j+1}+zC_j$。需证
$$
 D=s C_{r-1} C_{r+1} b_1^2-(s+1) C_r^2 b_0 b_2>0. \tag{1}
$$
对 $B_j(i)=\binom{N-ip}j$ 采用越界为零的约定。按双格数及容斥合并，固定次数 $t$ 时，前四个铺砖下标分别为
$$
\begin{aligned}
 A_0(t)&=B_t(0),\\
 A_1(t)&=B_{t+1}(0)-B_{t+1}(1),\\
 A_2(t)&=B_{t+2}(0)-2B_{t+2}(1)+B_{t+2}(2)+zB_t(1),\\
 A_3(t)&=B_{t+3}(0)-3B_{t+3}(1)+3B_{t+3}(2)-B_{t+3}(3)
              +2z(B_{t+1}(1)-B_{t+1}(2)).
\end{aligned}
$$
取 $A_{-1}=0$。对 $h=-1,0,1$，有 $b_{1+h}=A_{r+h}(s+h)+\epsilon A_{r+h-1}(s+h)$。[FirstLayers](../Lean/Patterns/FirstLayers.lean)证明从字面计数到这四项的等式，[FirstWords](../Lean/Patterns/FirstWords.lean)把它们代入 (1)。

I 中 $N\ge2$，分为 $N\le p$、$p+1$、$p+2\le N\le2p$、$2p+1$、$2p+2\le N\le3p$、$N\ge3p$。其余三类各用四段，前面三段相同，最后一段从 $2p$ 开始。后三类的 $N$ 下限依次为 $1,2,3$。各区间允许端点重合。[FirstCover](../Lean/Patterns/FirstCover.lean)给出全部非负变量代换。

例如 I 第三段令 $x=N-p-2,\ y=2p-N$，则 $p=x+y+2,\ N=2x+y+4$。从 $D$ 减去 $y^5(1-z^2)/60$ 后，关于 $x,y,z$ 的系数非负，常数项为正。I 的第一段取 $x=N-2$ 并减去 $(x^3/6+x^4/3+2x^5/15+x^6/60)(1-z^2)$，第二段取 $x=p-2$ 并减去 $x^5(1-z^2)/60$。其余各段无需扣除。以上减项均非负。[FirstSigns](../Lean/Patterns/FirstSigns.lean)直接在 Lean 中展开并证明这 18 个正号，不依赖外部差分计算。

[FirstBound](../Lean/Patterns/FirstBound.lean)证明两种缩放的严格界和下确界，最优性用字面串的固定列极限。[FirstClass](../Lean/Patterns/FirstClass.lean)证明跨模型的 $1/3$ 以及反转的充要条件。[FirstOriginal](../Lean/Patterns/FirstOriginal.lean)将原方向单位权重的后续比较限制在 $k\ge2$。[FourOriginal](../Lean/Patterns/FourOriginal.lean)进一步处理 $p=2$。[全长证明](uniform.md)完成其余情况。[独立 Lean 测试](../Lean/FirstTest.lean)覆盖了 $47/49,7/8,1/3$。[枚举测试](verify_first.py)从逐字匹配核对 14,256 个加权计数，另检验 3,912 组边界参数。
