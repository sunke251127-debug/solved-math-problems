# 最优六角系统的三方端分组

本目录接续[六角系统中的最大独立集强迫数](../README.md)第 93 至 100 节。此前用有限底图解释的任意长度构造，在这里给出 Lean 证明。强迫数固定为 $k$，考察所有面积等于 $H(k)$ 的图。

* 如果给出完整单侧格数分布，三方端的读数分组至多有两种。可能发生歧义的阶数为 $38$ 或 $46+4j$，其中 $j$ 为非负整数。第 42 阶总是唯一。
* 如果只保留互补读数相减后的正差额，至少两种分组的阶数为 $30+4j$，至少三种的阶数为 $46+4j$，四种不可能。
* 对 $k\ge3$ 记不同分组和不同差额表的总数为 $P(k),R(k)$。从任何这样的起点开始，$P$ 和 $R$ 的最小拟周期分别为 16 和 240。差值 $P-R$ 的次数降为三，最小拟周期仍为 240。

## 阅读顺序

1. [从格点恢复单侧读数](../notes/68-从格子恢复单侧格数和有符号区域树.md)和[差额的定义](../notes/86-互补读数的差额与三方端.md)。
2. [怎样把一张有限底图沿几个方向延长任意次](notes/107-从有限底图到任意长度的几何拼接.md)。主要定理为 [Plan.finish](formal/RadialRun.lean)、[Base.evaluate](formal/RadialGarden.lean)、[portion_step](formal/RadialPulse.lean)。
3. [怎样得到实图计数与所有整数线性组合的周期和次数](notes/108-实图计数与所有整数线性组合的精确周期.md)。[RadialSwap](formal/RadialSwap.lean) 给出完整分布歧义的充要条件。[RadialPeriod](formal/RadialPeriod.lean) 的 `all_steps` 给出精确的差分判据。
4. [子树大小多重集的两项对数渐近式](notes/109-子树大小多重集的两项对数渐近式.md)和[完整歧义表的增长](notes/110-具有分组歧义的完整分布有多少张.md)。这两节给出数学证明与局部计算证书。对数渐近式尚未全部形式化。任意深度的双侧分支构造见第 114 节。
5. [五棵树的形式化归约和首次歧义的完整分类](notes/111-五棵树的形式化归约和首次歧义的完整分类.md)。见 [GroveEnd](formal/GroveEnd.lean)、[GroveSmall](formal/GroveSmall.lean)、[GroveNine](formal/GroveNine.lean)。Lean 从真实最优系统推出五棵树的表示，证明强迫数 38 时恰有两张歧义表，并给出九射线族的上下界。
6. [从三出口拼接到四个阶数的逐表分类](notes/112-从三出口拼接到四个阶数的逐表分类.md)。强迫数 46、50、54、58 时，有歧义的完整单侧格数表分别恰有 6、6、28、17 张。三出口的任意深度拼接见 [TwigGrow](formal/TwigGrow.lean)。两套 13 出口底图还给出强迫数 [62 和 66 的新下界](formal/BoughBounds.lean)。
7. [共同的 79 格局部构型](notes/113-所有歧义实现的七十九格共同构型.md)。所有分组歧义表的每个实现都有一个内在的 24 格中心，见[坐标图](kernel.svg)。[RosetteCensus](formal/RosetteCensus.lean) 证明标准形的唯一性和只准平移旋转时计数翻倍。
8. [固定差额后恢复完整读数](notes/114-固定差额时完整读数的最短测量.md)。对分组有歧义的表，给出所有预选方案的充要条件以及[自适应最少测量数](formal/GaugeTree.lean)。[CombPair](formal/CombPair.lean) 在五条臂上同时实现深度不受限、侧链长度随深度增加的分叉。

[各阶数值与显式多项式](../notes/100-全部三方端分组与差额表的最小拟周期.md)有独立的 [Python 实现](../code/triple_totals.py)。从仓库根目录执行

~~~sh
cd problems/hexagonal-forcing
python3 -S code/triple_totals.py 38 --list
python3 -S code/triple_totals.py 1000000000002
~~~

## 复核

[GitHub Actions](../../../.github/workflows/hexagonal-radial.yml) 在 Linux 上采用与上级项目相同的 Lean 4.28.0 和 mathlib 版本。从仓库根目录执行

~~~sh
cd problems/hexagonal-forcing/formal
python3 -S ../radial/lean_radial.py
python3 -S ../radial/lean_fans.py
python3 -S ../radial/comb.py
python3 -S ../radial/groves.py
python3 -S ../radial/lean_twigs.py
python3 -S ../radial/lean_yard.py
python3 -S ../radial/lean_courts.py
python3 -S ../radial/garden.py --full
python3 -S ../radial/courts.py --full
python3 -S ../radial/rosette.py
python3 -S ../radial/lean_comb.py
python3 -S ../radial/verify.py --plan
bash bootstrap.sh
python3 -S ../radial/verify.py --lean "$(lean --print-prefix)/bin/lean" --workers 2
~~~

[lean_radial.py](lean_radial.py) 重建并逐一比较 233 个生成文件，[lean_fans.py](lean_fans.py) 另核对 24 个文件。分叉构造的三个程序另核对 95 个文件。[rosette.py](rosette.py) 重算中心片与图示，[lean_comb.py](lean_comb.py) 核对分叉所用的 4 个文件。所有生成器默认只读。`--write` 会重写相应文件。[comb.py](comb.py) 核对局部几何、分叉和十张完整实例。[groves.py](groves.py) 不依赖 Lean 的多重集编码，独立计算森林上界。[garden.py](garden.py) 和 [courts.py](courts.py) 重算 360 组坐标的强迫数和单侧格数表。[verify.py](verify.py) 的 `--plan` 只检查清单和依赖。实际验证在空临时目录中从源码编译 577 个新模块和 1,190 个项目依赖，审计 1,723 个定理的公理依赖，用 `leanchecker --fresh` 回放。公理白名单只含 `propext`、`Classical.choice` 和 `Quot.sound`。只有完整工作流通过，才算完成远程验证。
