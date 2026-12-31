# 多人拒绝下的调剂费用与集合对极值

[返回仓库](../../README.zh-CN.md) · [English](README.md) · [形式化入口](formal/Audit.lean) · [有限证书](checks/README.md)

一位导师增加一个名额之后，如何在学生可以拒绝、已确认调剂不能撤回的情形下作决定？正式邀请一经接受就执行。提前问意愿要付一次费用。拒绝者至多 $r$ 人，名单事先固定，各人答复一致。要求任一允许情形总改善至少为 $T$。下文的“双目标”另要求没人拒绝时达到全局最优。取最坏值之前先在每个实例中优化确定性策略。

## 最接近课程问题的证明

| 固定什么 | 能得到什么 | 证明 |
|---|---|---|
| 增容前的有效分配，至多一人拒绝 | 图的无环性、路与调剂的互相转换、必问集合、最少总人数与最小同时等待人数 | [中文补证](proofs/assignment.zh-CN.md) |
| 拒绝上限 $r$ 和可行的正整数保底 $T$ | 边问边执行，或执行前允许不限批次，最坏最优费用均为 $r(T-1)$。两人拒绝且费用分母为正时，单批相对边问边执行的最坏比值为 $T-1$，这里 $T\ge2$ | [证明](proofs/probes.pdf) · [底稿](proofs/probes.tex) |
| 至多两人拒绝，双目标，严格志愿 | 单批精确最坏值为 $\max\{2(T-1),\lfloor(5T-9)/2\rfloor\}$。一般有向无环图改为减七 | [证明](proofs/onebatch.pdf) · [底稿](proofs/onebatch.tex) |
| 拒绝上限 $r$ 和最优的事前逐人费用 $b$ | 对任意批数给出精确递推。只有一批时为 $\sum_{j=1}^{r}\binom bj$。同一组严格志愿可以同时取到所有批数的界 | [证明](proofs/rounds.pdf) · [底稿](proofs/rounds.tex) |
| 只保底三，令 $r$ 增长 | 一批的最坏费用为 $(1/2+o(1))r^2$，两批在 $2r$ 和 $3r$ 之间。另有一个 97 人合成实例，$r=13$ 时最优名单为 53 人与 15 人 | [证明](proofs/hamming.pdf) · [底稿](proofs/hamming.tex) · [实例](examples/先读案例.md) |
| 固定更高的保底 | $T\ge5$ 时一批至少可能要 $r^{3-o(1)}$ 人，$T\ge8$ 时至少可能要 $r^{4-o(1)}$ 人。这里只证明下界 | [证明](proofs/ports.pdf) · [底稿](proofs/ports.tex) |

## 与多人失效相连的组合问题

**最小阻断名单。** 每个可行方案由一组必须配合的人组成。令 $t$ 为阻断所有方案至少要拒绝的人数，$K$ 为研究的拒绝预算。一个人属于某个大小不超过 $K$ 的包含极小阻断集，当且仅当在允许的名单内，改变他的答复有时会改变“全部方案被阻断”的真假。只要收集所有这样的人，就能做这个布尔判断。即使能判断可行性，也未必知道应该先向谁发出不可撤回的邀请。

当每个方案至多依赖三人时，这些人员的最大可能并集大小 $M_3(K,t)$ 满足下式。相对误差对 $1\le t\le K$ 一致，最大值在整数上取。

$$
 M_3(K,t)=(1+O(K^{-1/3}))
  \max_{1\le m\le K-t+1}tm\left(K+2-\frac{t+1}2-m\right).
$$

若 $K-t=o(t)$，首项为 $(K-t+1)t^2/2$。当 $t/K$ 趋向区间 $(0,1)$ 中的数时，首项系数在 $2/3$ 处换公式。单一构造不能给出每组有限参数的等号。$K=3,t=2$ 就能得到十人，单一核心最多九人。参看[完整证明](proofs/hitsets.pdf)及[源文件](proofs/hitsets.tex)。第二节对图情形给出另外一份证明。第六节推广到嵌套的子空间，并给出多个嵌套参与人数下限下的统一渐近公式。该节不固定最小阻断人数。

**普通相交集合对。** 小侧大小为 $k\ge2$，大侧大小为 $B$。文稿给出 $B\ge128k^2$ 时的地集精确公式与唯一性，另一条显式条件在 $k=3$ 时只要求 $B\ge219$。这两个数是充分条件。对几乎达到 Bollobás 上界的系统，给出相对缺额的线性估计，不带独立加项。[地集与稳定性证明](proofs/setpairs.pdf) · [源文件](proofs/setpairs.tex) · [小侧为二的有限分类资料](checks/certificates)

**购买问题。** 购买才有贡献的模型与正式邀请免费的调剂有不同的费用。[层叠覆盖与两次失败](proofs/laminar.pdf)给出两批的界和有限结构的精确算法。[成功路径与一般单调条件](proofs/positive.pdf)讨论必须买齐完整成功证书时的费用。另见[层叠底稿](proofs/laminar.tex)、[路径底稿](proofs/positive.tex)和[允许失败仍有贡献的证明](proofs/rounds.pdf)。

## 机器证明覆盖到哪一步

| 入口 | 核对范围 | 需要另读书面证明的部分 |
|---|---|---|
| [Audit](formal/Audit.lean)、[Sharp](formal/Sharp.lean)、[Front](formal/Front.lean) | 抽象询问游戏中的上界、下界、合并命题及事前策略 | 真实名额如何转成图，现实可接受性 |
| [SuffixUpper](formal/SuffixUpper.lean)、[RectTree](formal/RectTree.lean) | 后缀任务、树、矩形递推和相关极值 | 对应的具体志愿实现，未列入审计的化简 |
| [PairExact](formal/PairExact.lean)、[PairStability](formal/PairStability.lean) | 第一版有限计数所用的充分大门槛及线性稳定性 | 改进到二次门槛的加权证明、更小系数、等号结构与有限分类 |
| [BatchLimit](formal/BatchLimit.lean)、[CubeGame](formal/CubeGame.lean)、[PortScale](formal/PortScale.lean) | 两批估计、立方体计数、乘积及规模推导等 | 完整图到志愿表的构造及有限案例的枚举证书 |
| [HitDual](formal/HitDual.lean)、[HitGap](formal/HitGap.lean) | 小击中集与第一侧并集的等价、临界支撑集外的排列重数界 | 有固定子空间的加权不等式、分组压缩后的统一渐近式 |

## 优先权与引用

- [Tuza 1985](https://doi.org/10.1016/0095-8956(85)90043-7) 已给出经典构造和单侧并集的对称性。[Bai 的公开项目](https://github.com/Gtorens/tuza-set-pair-lean/tree/a18b8cc2a4fca632410e3b5d38baa046d12ca637)已包含小侧为二的全部数值和固定小侧时充分大的精确结论。本文沿用其一步换元。不能把这些已有结论写成新发现。线性误差可对照 [Bai 的问题 10.4](https://doi.org/10.5281/zenodo.25522003)。
- [Damaschke 与 Molokov](https://doi.org/10.1016/j.jda.2009.01.003) 已给出无约束情形的下界构造，并询问接近最小阻断人数时的预算差。加权不等式要同 [Scott 与 Wilmer](https://doi.org/10.1112/jlms.12484)、[Yue 等](https://arxiv.org/abs/2408.05630)及 [Wu 等](https://arxiv.org/abs/2603.02698) 比较。
- [Yoo 的覆盖预印本](https://doi.org/10.5281/zenodo.24983454) 已有失败历史计数、适应性差距和层叠构造。引用数值时须说明具体费用、是否只考虑保底及允许几批。

这里的文稿使用人工智能辅助整理和核验，均待同行评阅。公开源文件提供可检查的版本记录，不代表期刊审稿结论。公开志愿数据的回放只作为反事实分析，仓库中的学生案例为人工构造。
