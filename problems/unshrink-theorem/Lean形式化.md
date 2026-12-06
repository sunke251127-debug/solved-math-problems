# Unshrink 定理的 Lean 形式化

本项目使用 Lean 4.28.0 和 mathlib v4.28.0。两个主定理分别从整数分组和原论文的逐轮点火规则刻画阈值。以下名称均在命名空间 `Nine` 中。[主定理文件](Lean/Nine.lean)

| 定理 | 含义 |
| --- | --- |
| `partition_nine` | 九个按给定顺序排列的目标均至少为 78、总和为 $m^2$ 时，前 $m$ 个正奇数可以按指定组和分配。 |
| `threshold_iff` | 将统一下界写成自然数 $L$，上述对所有九元组的保证成立，当且仅当 $78\le L$。 |
| `legal_rounds_iff` | 对每条路径均至少有 78 个顶点的九路径森林，能在至多 $m$ 轮合法点火中烧完，当且仅当 $\lceil\sqrt{N}\rceil\le m$，其中 $N$ 为总顶点数。 |
| `unshrink_theorem`（亦见 `legal_threshold_iff`） | 对所有满足统一下界 $L$ 的九路径森林，都能在 $\lceil\sqrt N\rceil$ 轮内烧完，当且仅当 $78\le L$。 |

## 奇数怎样恰好用一次

`Partition ws ts` 要求存在一列组，使所有组拼接后的列表是 `ws` 的置换，且按组求和所得列表等于 `ts`。置换保留每个元素的重数，组和相等保留目标原来的顺序。`odds m` 按降序列出 $2m-1,2m-3,\ldots,1$。[定义](Lean/Nine/Basic.lean)

对 $m$ 的归纳逐次从一个足够大的目标扣除最大奇数。剩余的有界情形排序后切成三个三元组，Lean 证明这样的九元组一定出现在枚举中。另一个定理证明，五个 77 和四个 114 在 $m=29$ 时至少需要 31 项，因而 77 不足以作为统一下界。[归约与还原顺序](Lean/Nine/Reduction.lean) · [枚举完备性](Lean/Nine/Enumeration.lean) · [77 的反例](Lean/Nine/Sharpness.lean)

## 169,770 行证书怎样进入定理

每行的两个十六进制整数指定三个奇数袋。Lean 证明三个袋的并恰好使用全部奇数。在单个袋内，可达表的每个置位都对应把奇数实际分到三个组的一种方法。第三个目标由总和确定。三个袋各自给出的见证可以拼成原九元组的见证。[袋内分配与拼合](Lean/Nine/Packets.lean) · [查询表与健全性](Lean/Nine/Rows.lean)

对固定的前两个三元组，检查器收集能同时实现它们的证书行，再对这些行可实现的第三个三元组做位集合并。`covered_by_row` 从通过的包含关系中给出同一行见证。`checkLayer_sound` 证明，对于**任意输入字符串**，只要该层检查返回真，本层的每个合法九元组都可分组。文件解析、缓存和生成证书的 C++ 搜索都无需被假定为正确。[位集覆盖引理](Lean/Nine/MaskCover.lean) · [整层检查的正确性](Lean/Nine/Coverage.lean)

十个层文件通过 `include_str` 读入上一级题目目录中的原始 `cover-27.txt` 至 `cover-36.txt`，分别用 `native_decide` 执行 Lean 检查器。换用外部文件时请让 Lake 重新构建这些层。原始十层的候选数和证书摘要收录在求解记录中。[十层 Lean 定理](Lean/Nine/Layers/) · [候选数与证书清单](求解记录.md)

## 与图燃烧规则的对应

每个顶点由路径序号及路径内坐标确定。Lean 先证明平方阶森林中的奇数分组给出距离球覆盖，再用每个球的容量上界证明反向蕴含。对于非平方的总阶数，把第一条路径延长到平方总阶后，将新增部分的中心投影回端点。[距离球定义](Lean/Nine/PathModel.lean) · [分组、投影与上界](Lean/Nine/PathCover.lean) · [容量下界与平方阶逆向证明](Lean/Nine/PathCapacity.lean)

`LegalTrace` 从空的燃烧状态开始。每轮的新火源必须是合法且尚未燃烧的顶点，上一轮已燃的点同时向相邻点传播一步。Lean 证明距离球覆盖能产生合法点火序列，允许提前烧完，也证明合法序列满足相应的球覆盖界。因此最终定理直接作用于这个逐轮过程。[各轮中心与剩余半径](Lean/Nine/Rounds.lean) · [合法点火与覆盖的双向证明](Lean/Nine/LegalFire.lean) · [原论文第 1 节](https://arxiv.org/html/2312.10914v3)

## 构建和公理审计

保留本题目录结构，在 `Lean` 子目录运行下列命令。首次配置 mathlib 时可先运行 `lake exe cache get`。

~~~text
lake build
lake env lean Audit.lean
~~~

2026 年 12 月 7 日，本机完整构建通过（951 个构建任务），上述审计命令以退出码 0 完成。审计报告中，`not_partition_77` 的依赖为 `propext`、`Quot.sound`；`checkLayer_sound` 的依赖再加 `Classical.choice`。项目 Lean 源码经检查没有 `sorry`、`admit` 或自定义公理声明。

审计分别列出有限归约、检查器健全性、77 的反例以及最终定理依赖的公理，并验证空证书在 $m=27$ 层会被拒绝。十层计算采用 Lean 自带的 `native_decide`，因此最终定理的信任范围包含 Lean 编译器。公理输出中，`Lean.ofReduceBool` 和 `Lean.trustCompiler` 对应此处的原生计算，另外三项是 `propext`、`Classical.choice` 和 `Quot.sound`。可独立使用另一套 C++ 程序逐个重放同一批证书。[审计入口](Lean/Audit.lean) · [独立 C++ 检查器](verify_cover.cpp)
