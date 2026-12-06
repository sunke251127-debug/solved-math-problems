# Unshrink 定理 · 九条路径的精确燃烧阈值

**Unshrink 定理。** 设路径森林由九条互不相交的路径组成，共有 $N$ 个顶点。如果每条路径至少有 78 个顶点，那么在每轮只能在尚未燃烧的顶点点火的规则下，烧完整个森林所需的最少轮数为 $\lceil\sqrt N\rceil$。统一下界 78 最优。用 Tan 与 Teh 的记号，这给出 $L_9=78$。[中文证明](求解记录.md) · [English statement and proof](proof.en.md) · [Tan–Teh 原论文](https://doi.org/10.46298/dmtcs.12709)

当 $N=m^2$ 时，定理有一个等价的整数表述。给定任意九个均至少为 78 的整数，总和为 $m^2$，可以把前 $m$ 个正奇数分成九组，使组和依次等于这九个目标。取五个 77 和四个 114 则得到 $29^2$ 的反例。每组 77 至少用三项，每组 114 至少用四项，合计需要 31 项，手里只有 29 项。[Lean 主定理 `Nine.unshrink_theorem` 与整数分组定理](Lean/Nine.lean)

## 证明与复核材料

将最大奇数从足够大的目标中扣除，把全称命题归约到 $27\le m\le36$。这十层共含 1,167,813,363 个非降九元组。169,770 行证书分别指定奇数集合的三袋分法，一行可以覆盖多个九元组。独立 C++ 检查器逐个核对覆盖，Lean 检查器通过位集一次核对整批目标，并给出其正确性的证明。[中文证书说明及逐层数据](求解记录.md) · [全部证书的 SHA-256](SHA256SUMS)

| 材料 | 用途 |
| --- | --- |
| [Lean 形式化说明](Lean形式化.md) · [公理审计](Lean/Audit.lean) | 从整数分组到逐轮合法点火，列出有限计算的信任依赖 |
| [独立检查器](verify_cover.cpp) · [分组程序](partition.py) | 重放十份证书，或给定九个目标求一份具体分组 |
| [证书生成器](triple_cover.cpp) · [单例搜索](base_layers.cpp) | 从头生成三袋证书，搜索单个九元组的分组 |
| [前缀归约](lift_prefix.cpp) · [后缀归约](suffix_reduction.py) | 研究阶段用于减少直接搜索的两种方法 |
| [初期端点枚举](early_endpoints.py) | 逐例重做 $m=27,36$ 的端点检查，并独立计算中间八层的候选总数 |
| [英文证明 PDF](unshrink-theorem.pdf) | 可下载、打印的定理陈述、完整证明和复算指南 |

## 复算

从本题目录运行以下命令。C++ 检查器需要 C++17 编译器，分组程序只用 Python 3 标准库。

~~~sh
g++ -O3 -std=c++17 verify_cover.cpp -o verify_cover
./verify_cover
python partition.py 196 79 150 96 248 117 145 130 208
~~~

Lean 项目固定使用 Lean 4.28.0 和 mathlib v4.28.0。十层证书使用 `native_decide` 计算，公理审计会列出 `Lean.ofReduceBool` 和 `Lean.trustCompiler`。[形式化细节](Lean形式化.md)

~~~sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

本题的证明推导、代码和形式化工作在 OpenAI Codex 辅助下完成。
