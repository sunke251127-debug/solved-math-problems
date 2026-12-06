# Solved Math Problems · 数学问题与证明

这里按题目收录我的数学研究成果。每个问题放在 `problems/` 下的独立目录，保留命题、证明、原始文献和复核所需的源码。

| 问题 | 结论 | 验证 |
| --- | --- | --- |
| [二进制串中 10 与 011 的总出现次数](problems/binary-pattern-log-concavity/) | 对每个长度，计数序列在正支撑内部严格对数凹 | [Lean 主定理](problems/binary-pattern-log-concavity/Lean/Patterns.lean) · [Python 整数复核](problems/binary-pattern-log-concavity/verify.py) |

**For readers of English.** The first entry proves strict log-concavity for the total number of occurrences of the factors `10` and `011` in binary words ending in `1`. Each entry is self-contained and includes the material needed to reproduce its checks. [English proof](problems/binary-pattern-log-concavity/proof.en.md)

引用时请注明题目和对应的版本标签或提交号，以便读者复现同一版本。仓库的引用元数据见 [CITATION.cff](CITATION.cff)。
