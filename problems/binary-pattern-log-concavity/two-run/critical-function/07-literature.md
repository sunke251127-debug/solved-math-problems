# 双区间猜想的文献核查与直接推论

2026-12-21（北京时间，UTC 2026-12-20） · [四方向模型](03-window-full.md) · [原项目文献核对](../PRIOR_ART.md) · [三串独立复算](07-audit.md) · [本页核验记录](verification/two_audit_prior.txt)

## 1　核查的问题与结论

本页称下式为双区间猜想（Two-Interval Conjecture）。对每一对固定的正整数 $P,K$，
$$
 \mathcal E(P,K)=\{z\ge0:\Gamma_{P,K}(z)=D(P,z,K)\}
$$
至多由两个闭区间组成，允许退化为一点或向右无界。模式 $p+2\ge P+2$、分数 $k\ge K$、四方向及全部正支撑串长均参与下确界。相邻计数仍取原行的 $k-1,k+1$，即使 $k=K$ 也如此。这里变化的 $z$ 是每次额外模式命中的乘法权重。

**在下列实际核查的公开资料中，未找到同时具有这些量词、参照函数和二分支上界的外部定理。** 已有文献覆盖了源问题的计数、普通对数凹、若干带参数的强化、固定右端距离的比值峰位和常用的实根判定方法。以下区分原文命题、可直接推得的内容、本项目原有结论和本次局部计算。检索结果不能确认优先权。

**本轮的归属界限。** [大模式的八列全轴证明](07-window.md)和[固定截断的连续行排除](07-finite.md)是本轮新增的具体比较。[有限例外推论](07-finite.md)在后者与项目已有的大截断定理之上只需合并两个量词。单中心过零、有限族穿越、紧性与实代数消元用的是通用方法。[Lean](../../Lean/Patterns/TwoIntervals.lean)验证条件推论。没有将这些方法本身或形式化通过认作新颖性的证据。以下第 4 节保留本轮开始前的证明边界。

## 2　源问题与带权版本

| 公开来源及可定位的结果 | 已覆盖的内容 | 与本题的关系 |
|---|---|---|
| Elizalde、Rivera Jr.、Zhuang（2026），[正式发表版](https://link.springer.com/article/10.1007/s00026-026-00805-1)定理 3.5、3.8，引理 3.6、3.9，猜想 4.6 | 两类回避排列的大下降数转为末位为 1 的二进制串中 $10,011$ 的总次数。猜想 4.6 问长度三的一个或两个禁模式下的普通对数凹性 | 对应方向 I、$p=1,z=1$ 的特例。原文的猜想编号不能用来指称双区间猜想 |
| xzwwwwww/math，[固定版本](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex#L83-L158)定理 1.1、命题 2.1 | 正支撑、支撑内部严格对数凹、游程和。证明区分首位为 1 和首位为 0 | 可以在合并两类之前恢复每个额外命中的权重，见下文。主定理用单位权重 |
| FlareZ123/sniper，Agent 14 [开头定理及第 1–4 节](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)，Agent 4 [Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) | 前者给出单位权重下的严格性。后者给出固定列的首项 $F_{k+3}n^k/k!$ 和 Cassini 计算，这里 $F_i$ 为 Fibonacci 数 | 代入相邻比可直接得这一方向的列极限 $1+(-1)^k k/F_{k+3}^2$。有限位置和四方向下确界另需比较 |
| Schubr，[第 2 版，2026-12-17](https://research.luminaryoddities.org/LO-2026-0468/v/2)，[命题 2.1、式 (3.1)、定理 3.1](https://research.luminaryoddities.org/LO-2026-0468/v/2/files/ERZ_Big_Descent_Log_Concavity_ed2.pdf#page=4)，[推论 7.1](https://research.luminaryoddities.org/LO-2026-0468/v/2/files/ERZ_Big_Descent_Log_Concavity_ed2.pdf#page=11) | 对一个参数细分给出 $0\le z\le1$ 的对数凹性及正参数下的严格性。证明控制 Turán 差的系数 | 该细分对首位为 1 的串多乘一次 $z$，见下文的精确关系 |
| Zeng，[定理 1、推论 2–3](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex#L81-L116) | 固定其他事件后，至多四个自由位置的条件 Schur 正性和逐系数对数凹。另有分隔成小块的条件 | 权重给自由事件位置，本题对每个额外命中赋权，且没有这些条件固定 |
| 8BitsOneByte，[相邻比值定理 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex#L62-L120)及[间隔比值首个定理](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex#L13-L29) | 固定右端距离 $a=\lfloor(2n-2)/3\rfloor-k$，沿同余类考察长度变化下的比值峰位。后者允许步长 $j$ 及并列极大值 | 后者的加权差分含长度因子，计数仍是 $z=1$。这些峰位不直接控制权重轴上的连通分支 |

### 一个容易混淆的参数

令 $m$ 是零游程数，$g$ 是 $011$ 的命中数。在原问题 $10,011$ 中，若首位为 1，$g=k-m$，若首位为 0，$g=k+1-m$。因而从 xzwwwwww 的命题 2.1 或 Schubr 的命题 2.1 的两部分直接得到
$$
 b^{\mathrm I}_{n,k}(z)=\sum_{m\ge0}\binom{n-m-1}{k}
 \left[\binom m{k-m}z^{k-m}+\binom m{k+1-m}z^{k+1-m}\right].
$$
非法二项式对应的整项省去。Schubr 式 (3.1) 合并两部分后采用 $r=k+1-m$，统一乘 $z^r$，记其多项式为 $F_k(z)$。首位为 1 的串去掉首位后，剩下的串以 $01$ 为基本模式计分，$011$ 次数不变。因此对于 $n\ge2$、$p=1$，
$$
 F_k(z)=b^{\mathrm I}_{n,k}(z)+(z-1)b^{\mathrm{III}}_{n-1,k}(z).
$$
取 $n=4$。前三列分别是 $(2,3+2z,z)$ 和 $(1+z,1+4z,z^2)$，在 $z=1/2$ 时相邻比分别为 $1/16$ 和 $1/24$。两族在单位权重重合，但相邻比不能通过统一消去一个公因子来识别。这段为本次按原式给出的短推导。[脚本](two_audit_prior.py)对 $2\le n\le12$ 逐字核对了 902 个系数位置。

## 3　方法层面可引用的结论

- Inoue 与 Aki（2005）[命题 2.2、2.3](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)给出指定长度成功游程数的联合概率母函数递推和双生成函数。两类游程的分拆及按长度取系数属于已有方法。
- Johnson、Kontoyiannis 与 Madiman（2008 年预印本 v1）[式 (32)、引理 4.3](https://arxiv.org/pdf/0805.4112v1#page=18)给出相关反对角线二项式比较。项目中的[带权 Cassini 换算](../PRIOR_ART.md#binary)已列明可用范围。该比较用于卷积，单独使用时没有给出本题各列与 $D$ 的接触次序。
- Zhang（2022 年预印本 v2）[定理 1.2](https://arxiv.org/pdf/2203.12008v2#page=2)在级数系数下界和前几阶导数增长条件下控制固定幂次的相邻系数。本题的相邻分数同时改变了铺砖指标及计数中的幂次。
- Sheng、Li、Jackson（2026）[第 2.1 节定理 1 及随后的区间变换](https://drops.dagstuhl.de/storage/00lipics/lipics-vol382-itp2026/html/LIPIcs.ITP.2026.32/LIPIcs.ITP.2026.32.html)叙述经典 Descartes 符号法则和分式线性变换。[本次三串核验](07-audit.md)使用该标准方法，需另外验证的是具体多项式的系数符号和交点的有理包围。
- Basu [综述第 2.1 节定理 2.1](https://arxiv.org/pdf/1409.1534#page=5)给出实闭域量词消去的依据。有限张有理比较表在一维可按实根分段。无界整数参数的消去还须另证，所得有限并也没有自动的二分支上界。

## 4　本项目已有结论与一个直接推论

以下以本轮前的项目版本 4d1c336 为界。下表陈述项目稿中的证明范围，未在这次查新中重新运行其所有大规模计算。

| 现有稿件 | 可用于单个固定 $P,K$ 的结论 |
|---|---|
| [全参数首端点](03-window-full.md) | 对每个 $P$，$\bigcap_{K\ge1}\mathcal E(P,K)=[0,Z(P)]$。交集右侧的反例可随 $z$ 改变截断 |
| [单个截断](03-single.md)及[恢复后排除](03-recovery.md) | $P\ge381289$ 时，$K\le87$ 全轴成立，$88\le K\le115$ 失效集恰为一个有界开区间。$K\ge116$ 的该份首段证明止于 $200P^2$ |
| [任意起点全轴定理第 1 节](03-return-fixed.md)及[返回判据](03-return.md) | 存在与 $P$ 无关的 $K_0$，对所有 $K\ge K_0$ 证明至多两个闭区间。文中没有给出 $K_0$ 数值 |
| [最终分类定理 1](03-last.md) | $j$ 为不小于 $K$ 的首个奇数。$j\le P$ 且避开文中的六个例外，恰对应最终包含一条安全射线。不能仅凭最终形状确定中间分支数 |
| [全轴算法第 1、5 节](03-all-axis.md)和[切换数定理](03-all-cells.md) | 固定参数的安全集为有限个实代数闭区间的并。最优串长的无穷次切换与安全集的分支数分别计数，后者仍有限 |

**长串触发的 62 个固定截断。** 对 $P\in\{1,2,3,4\}\cup\{8,\ldots,34\}$，设 $j$ 是[首翻奇列](04-critical.md)的最优列。对 $K=j-1,j$ 都有
$$
 \mathcal E(P,K)=[0,Z(P)] .
$$
这是已有全参数定理和[全轴算法第 5 节](03-all-axis.md)的直接推论。也可用以下小型检查把两个截断的参照分支写明。

在 $t=z/P^2=j^2/5$ 处，用 [04-critical.md 第 1 节](04-critical.md) 的 $d_j$ 和奇列极限 $O_j$，逐个检查
$$
 d_j>97/100,\qquad O_j<-8/100.
$$
[程序](two_audit_prior.py)用 $C_i(t)=\sum_g\binom{i-g}{g}t^g$ 及其 Euler 导数计算。另给出每个 $P$ 的一个[有理检查点](verification/two_audit_prior.txt)，该点 $d_j<0$ 而 $d_{j-2},d_{j+2}>0$。由奇列根的单峰次序（先降后升），这确定了 $j$。无正根的邻列忽略。对这些 $P$，已有全参数定理给出 $Z(P)$ 就是 $d_j=0$ 对应的原权重。由于 $d_j$ 和 $O_j$ 随权重严格递减，越过 $Z(P)$ 后 $O_j<0$，在两个截断都取到 $D=O_j$。方向 IV、$p=P,k=j$ 的一阶修正为负，充分长串严格低于 $D$。另一侧由全参数定理得到安全性。故这 62 组可从原结论读出，无需将它们列为独立的新定理。

本次另有[八列各三个串长的整数核验](07-audit.md)，逐个确定了与参照的 48 个交点和 16 个相邻串长的切换点。局部多项式的两次变号不能直接推广到全部候选的交集。即使每个候选只排除一个开区间，不同开区间也可能互不相交。

## 5　检索记录和限制

查阅正式发表页、arXiv 预印本、研究档案中的公开版本和 GitHub 指定提交的源码，并从[既有核对表](../review.zh-CN.md)回查相关原文。常规网页与学术全文检索的代表性检索式如下，保留英文关键词以便重查。

~~~text
"Two-Interval Conjecture" "binary" log-concavity weight large descents
"binary-pattern-log-concavity" "critical-function" Ronova 381289
"big descents" log-concavity "011" 10 patterns binary permutations
"Elizalde" "4.6" "log-concavity" "big descent" binary 10 011 permutation conjecture 2026
"weighted big descents" "binary" patterns "log-concavity" cutoffs
"two-run" "log-concavity" weighted patterns critical activity binary words
log concavity pattern avoiding permutations big descents binary words 10 011
weighted counts pattern occurrences adjacent ratio ending binary strings log concavity two runs
"Descartes" "Möbius transformation" polynomial roots interval variation theorem real isolation Descartes method Bernstein
二进制 模式 10 011 权重 对数凹 双区间 猜想 大下降 Ronova
~~~

仅凭题名、相同变量名或摘要不能判定覆盖范围。Schubr 的[第 1 版](https://research.luminaryoddities.org/LO-2026-0468/v/1/files/ERZ_Big_Descent_Log_Concavity.pdf#page=4)（2026-12-08）也有同一式 (3.1) 及[推论 7.1](https://research.luminaryoddities.org/LO-2026-0468/v/1/files/ERZ_Big_Descent_Log_Concavity.pdf#page=10)，两版均按公开 PDF 核对。8BitsOneByte 的 [big-descent-edges 旧稿](https://github.com/8BitsOneByte/big-descent-edges/blob/f4c3d33399c3b5e0eb32c67e703be2cf13f8ef90/big-descent-edges.tex)本次未取得全文。公开仓库稿件按具体提交陈述其主张，未逐条审定证明或复现所有外部计算。网络索引可能遗漏近期、改题、未公开或无法检索的研究。本次核查没有覆盖全部付费数据库，也没有进行独立同行评审或新增 Lean 形式化。

~~~sh
python -B -E -S -X utf8 two_audit_prior.py
python -B -E -S -X utf8 two_audit.py
~~~
