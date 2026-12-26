# 哪些权重可以在有限串上取等？

[English](Contacts.md) · [模型和符号](Axis.zh-CN.md#model) · [最短反例与最优中心](Joint.zh-CN.md) · [全轴论文第 3 节](../two-run/critical-function/25-axis.md) · [复算](#check)

**所有有限取等权重都是代数数。** 这条结论适用于任意正整数 $P,K$、四个方向、全部串长和拆分。它只要求某个有限中心与参照相等。即使另有中心给出更小的值，结论也成立。

取 $p=a+b-2\ge P$，$k\ge K$。一个中心 $c$ 指定两种模式、串长 $n$ 和得分 $k$。令 $j$ 为不小于 $K$ 的首个奇数，$D$ 为两项参照，$\Gamma$ 为全体正中心间隙的下确界。记
$$
T_c=\{z\ge0:b_{n,k}(z)>0,\ G_c(z)=D(z)\},\qquad E=\{z\ge0:\Gamma(z)=D(z)\}.
$$

<a name="bounds"></a>
## 次数、长度和取等次数

设 $\delta=1$ 当基本模式为 $10$ 且额外模式为 $0^a1^b$，其他情形 $\delta=0$。写 $r=k+\delta$。下列结论均已从原始计数在 Lean 中证明。

| 结论 | 定理 |
|---|---|
| $z\in T_c$ 必有 $z>1$ 且为代数数 | [`Patterns.Weighted.Joint.contact.above_one`](Patterns/ContactFinite.lean) · [`Patterns.Weighted.Joint.contact.algebraic`](Patterns/ContactFinite.lean) |
| $\#T_c\le2r+j\le3(k+1)$ | [`Patterns.Weighted.Joint.contact_count`](Patterns/ContactCount.lean) · [`Patterns.Weighted.Joint.contact_bound`](Patterns/ContactCount.lean) |
| $z\in T_c$ 的最小多项式次数至多 $r+j$。若 $p\ge2$，该次数严格小于 $n$ | [`Patterns.Weighted.Joint.contact.degree`](Patterns/ContactMinimal.lean) · [`Patterns.Weighted.Joint.contact.length_degree`](Patterns/ContactMinimal.lean) |
| 只限制 $n\le N$，所有 $T_c$ 的并仍有限。所有长度的并至多可数 | [`Patterns.Weighted.Joint.bounded_finite`](Patterns/ContactFinite.lean) · [`Patterns.Weighted.Joint.contacts_countable`](Patterns/ContactFinite.lean) |
| 若 $z\in E$ 是超越数，则每个有限中心都严格高于参照，且没有有限最优中心 | [`Patterns.Weighted.Joint.transcendental_strict`](Patterns/ContactFinite.lean) · [`Patterns.Weighted.Joint.transcendental_unattained`](Patterns/ContactFinite.lean) |

例如在方向 IV、$k=5,\ K=4$，每个固定中心至多给出 15 个取等权重。这个界允许没有取等，也不限制把串长放开后的并集大小。

### 为什么交叉相乘不会恒等为零？

1. [`Patterns.Weighted.Joint.row_degree`](Patterns/ContactDegree.lean)用每次额外命中内部的转折证明，计数多项式的次数至多 $\lfloor(k+\delta)/2\rfloor$。因末位是 1，上升转折至多比下降转折多一次。间隙分子和分母的次数都至多 $r$。
2. 常数支如果能在取等处成为参照，在权重 1 处也必是参照。[单位区间严格性](Axis.zh-CN.md)排除两个函数恒等。与奇数支比较时，若 $k\ge j$，改用截断 $j$ 在权重 1 处检验即可。
3. 剩下 $k=j-1$。若 $\delta=0$，奇数支与其常数项相差一个非零常数乘 $z^j/C_j(z/P^2)^2$。因 $C_j(0)=1$，恒等要求一个次数小于 $j$ 的非零多项式被 $z^j$ 整除，见[`Patterns.Weighted.Joint.Law.odd_distinct`](Patterns/ContactPolynomial.lean)。若 $\delta=1$，[`Patterns.Weighted.Joint.shifted_strict`](Patterns/ContactOdd.lean)在权重 1 直接比较奇数支。
4. 因此每个可能取等的分支都对应一个非零多项式。两支的次数上界分别为 $r$ 和 $r+j$。见[`Patterns.Weighted.Joint.contact.roots`](Patterns/ContactFinite.lean)。

<a name="boundary"></a>
## 边界附近需要多大的反例？

设 $t>0$ 且 $t\in E$。若在任意近处都能找到反例满足 $p,k\le B$，则 $t$ 是代数数。它要么是一阶根，要么同一范围内有有限中心在此取等。串长无上界，也无需检出附近所有失效权重。[`Patterns.Weighted.Joint.recurrent_boundary`](Patterns/ContactNearby.lean)给出这一较弱前提下的结论。

反过来，若 $t$ 是超越数，给定任何 $B$，在足够小的邻域内，上述范围的所有正中心、所有串长都严格高于参照。邻域可以随 $B$ 改变。见[`Patterns.Weighted.Joint.transcendental_rectangle`](Patterns/ContactNearby.lean)。

<a name="arithmetic"></a>
## 最优值的算术性质

若 $z\in E$ 或有有限中心达到下确界，则 $\Gamma(z)\in\mathbb Q(z)$。特别地，代数权重给出代数最优值，有理权重给出有理最优值。仅在这个权重给定[有限列覆盖](Joint.zh-CN.md#switch)也足以保证该前提。见[`Patterns.Weighted.Joint.Decided.in_field`](Patterns/ContactField.lean)、[`Patterns.Weighted.Joint.Decided.algebraic`](Patterns/ContactField.lean)和[`Patterns.Weighted.Joint.Decided.rational`](Patterns/ContactField.lean)。

在正的超越数权重处，若两个有限中心并列最优，则它们的间隙在整条正半轴上恒等。见[`Patterns.Weighted.Joint.optimizer.same_law`](Patterns/ContactField.lean)。这不要求两个中心的模式或串长相同。

<a name="location"></a>
## 双区间归约中的有限接触

本节限定 $2\le P\le24$，使用[接触与恢复两组假设](Axis.zh-CN.md#reduction)。若 $t\in E$ 且一个 $p<55$ 的中心取等，则 $p\le24$ 且倾斜参数小于 6。除参照可能的唯一换支点外，它在右侧严格下穿，$t$ 同时是初段和整个有效集的最大值。见[`Patterns.Weighted.Joint.contact.location`](Patterns/ContactLocation.lean)。

正的一阶根 $W$ [不会是换支点](Patterns/ContactSmooth.lean)。若根有效，再假设每个取等的 $p\ge55$ 中心各自在紧右侧通过比较。此时最短反例稳定当且仅当有 $p\le24$ 的有限取等。若另有右侧有限列覆盖，则最优值不能用有限组有理函数表示，当且仅当根有效且无这样的短模式取等。见[`Patterns.Weighted.Joint.short_criterion`](Patterns/ContactSwitch.lean)和[`Patterns.Weighted.Joint.short_switch`](Patterns/ContactSwitch.lean)。这些局部输入的全参数验证仍用[论文中的分析与证书](../two-run/critical-function/25-axis.md)。

<a name="check"></a>
## 复算

在本目录执行。[测试文件](ContactTest.lean)分别列出无条件和有条件的应用。依赖安装及完整核验见 [Lean 项目说明](README.md)。

```sh
lake build
lake env lean ContactTest.lean
python3 check_axioms.py
```
