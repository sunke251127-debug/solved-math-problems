# 711 对小参数的全轴结果与复算入口

2026-12-21 · [问题与定义](07-overview.md) · [全部已列端点](verification/two_inventory.txt) · [查询程序](two_inventory.py) · [长串一次项](04-critical.md)

[后续定理](15-axis.md)把 $P=1$ 的单区间结论扩展至全部 $K$，此处只统计下表内逐项列出的参数。

## 1　分类

记 $j=K+\mathbf1_{2\mid K}$，$W_j(P)$ 是方向 IV、实际 $p=P,\ k=j$ 的长串一次项在原权重上的正根，其存在条件为 $j>P$。下表每格给出相应的 $K$。所有结论都取四方向、任意 $p\ge P,\ k\ge K$ 和任意正支撑串长。横线表示本表没有列入这一类的参数。

| $P$ | 全轴成立 | 成立集 $[0,W_j(P)]$ | 首段由有限串触发，此后一直失效 | 依据 |
|---:|---|---|---|---|
| 1 | 1 | 2 至 9 | 10 至 351 | [36 至 351](07-search-tip.md) · [长串和有限串](07-search.md) · [全轴](07-search-transport.md) |
| 2 | 1 | 2 至 21 | — | [长串](07-search.md) · [全轴](07-search-growth.md) |
| 3 | 1 至 3 | 4 至 15 | — | [长串](07-search.md) · [全轴之一](07-search-third.md) · [其余两对](07-search-inner.md) |
| 4 | 1 至 3 | 4 至 19 | — | [长串](07-search-more.md) · [全轴](07-search-inner.md) · [其余两对](07-search-five.md) |
| 5 | 1 至 3 | 23，25 至 27 | 4 至 22，24 | [较低截断](07-search-more.md) · [交替](07-search-bridge.md) · [首边合并](07-search-five.md) |
| 6 | 1 至 3 | 9 至 27 | 4 至 8 | [短串](07-search-more.md) · [较高截断](07-search-bridge.md) · [全轴](07-search-six.md) |
| 7 | 1 至 3，5，7 | 8 至 27 | 4，6 | [第 4 列](07-search-more.md) · [第 6 列](07-search-seven.md) · [后段](07-search-bridge.md) · [全轴](07-search-band.md) |
| 8 | — | 8 至 33 | — | [低段](07-search-seven.md) · [中段](07-search-mid.md) |
| 9，10 | — | 10 至 33 | — | [低段](07-search-seven.md) · [中段](07-search-mid.md) |
| 11 | — | 12 至 33 | — | [低段](07-search-seven.md) · [中段](07-search-mid.md) |
| 12，13 | — | 14 至 33 | — | [低段](07-search-seven.md) · [中段](07-search-mid.md) · [补齐](07-search-fill.md) |
| 14 | — | 14 至 33 | — | [补齐](07-search-fill.md) |
| 15 | — | 16 至 33 | — | [补齐](07-search-fill.md) |
| 16 | — | 18 至 33 | — | [补齐](07-search-fill.md) |
| 17 | — | 20 至 33 | — | [补齐](07-search-fill.md) |
| 18 | — | 22 至 33 | — | [补齐](07-search-fill.md) |
| 19 | — | 28 至 33 | — | [补齐](07-search-fill.md) |

**合计。** 19 对全轴成立，323 对由长串根终止，另有 369 对成立集恰为 $[0,B]$，$B$ 是指定有限中心与 $O_j(P,z)$ 取等的唯一正根。在 692 对有界成立区间中，长串用方向 IV，有限中心在 $P=1$ 的 342 对用方向 IV，在 $P=5,6,7$ 的 27 对用方向 III。端点均属于成立集。表内包括此前由四次式给出的 $(1,2),(1,3)$，不把表长作为新定理的数量。$K\le15,\ j>P$ 的全部 112 对均已覆盖。

$P\le7$ 且 $j\le P$ 的 25 对全部列入，其中 19 对全轴成立，其余六对均由有限中心终止。此处用到[首边合并与中间移位](07-search-five.md)，其余区间见表中各行。

**几个容易混淆的例子。**

* $P=5$ 时，$K=22,23,24,25$ 对应的端点来源依次是短串、长串、短串、长串。这里变的是整数截断，每个截断的权重成立集都只有一段。
* $P=7,\ K=6$ 时 $j=P$，没有长串根，仍有有限中心使公式从某点起一直失效。方向 III、得分 6、长度 16 的根在 $31656.392277482$ 与 $31656.392277483$ 之间。相邻的 $K=7$ 到 31657 仍安全，见[低分数定理](07-search-low.md)。因此只检查奇列参考值不足以合并相邻两个截断。
* 在 $j>P$ 时，奇偶两个截断会从某个权重起共用参考值。[共同参考值的最优比例](07-search-flat.md)是 $A_{47}(1)/W_{47}(1)=0.181363106911272\ldots$。这个结论本身不判定安全性。

## 2　为什么有限程序能给出全轴结论

每个证明都分别处理权重、串长、实际得分和模式参数的无界部分。根上方要证明始终有严格违例，根下方和根上要同时比较所有中心。这两步不可相互替代。

* 对长串根，先用一次项判号，再对全部充分长的串把相邻行的差写成关于整数串长的多项式。向前差分给出半轴证书。有限中心的根用权重多项式的系数符号和有理隔离区间确定。
* 对较高实际列，使用[无标记行的递推](07-search-more.md)、[单格对的凸性](07-search-mid.md)、[平滑证书](07-search-bridge.md)及[长度差分](07-search-fill.md)排除。低列的模式参数无上限时使用[三角分片](07-search-low.md)。
* 对全轴成立的例子还需控制无界权重。固定总得分后，按额外命中次数 $i$ 展开 $b(z)=\sum_i b_i z^i$。有 $b_i/\binom ri$ 和 $(\lfloor r/2\rfloor-i)!\,b_i$ 的对数凹性，见[正向](07-search-ulc.md)和[反向](07-search-score.md)证明。它们使相邻得分两列的乘积能通过[移位求和](07-search-transport.md)、[长度比](07-search-growth.md)和[向内移位](07-search-inner.md)控制。
* 对一般 $P,K$，当 $z/P^2\ge(10^5(j+2))^3$，或 $P\ge6$ 且 $z/P^2\ge(10^5(j+2))^2$，保留全部有限最优位置只需考察 $p-1<8P\sqrt{j+2},\ k+1<17(j+2)$。这是[高权重时的参数归约](07-search-score.md)。它没有给任意截断的完整区间分类。

## 3　查表与独立复算

~~~sh
python -B -E -S -X utf8 two_inventory.py 5 24
python -B -E -S -X utf8 two_inventory.py
python -B -E -S -X utf8 verify.py two-small
python -B -E -S -X utf8 verify.py --processes 2 --flint-dir PATH two-small-grid two-small-edge
~~~

前两条使用标准库。输出依次是 $P,K$、触发方向或类型、得分、串长、原权重下端和上端。有限根的两个有理数相距 $10^{-9}$。全轴成立标为 ray，长串根标为 long。未列入表的参数会报出提示。

第三条复算纯 Python 部分，包括对[原始模式自动机](two_search_check.py)与[记录](verification/two_search_check.txt)的核对，以及已列每个有限端点的双向符号。最后一条重做较重的符号证书，PATH 为包含 flint 包的目录，可用 python-flint 0.9.0。若已安装在正常的 Python 环境中，省略该选项和 PATH 即可。多进程的不同运行时间不作为证据。查表器本身只复核区间、计数和触发信息，全称结论还依赖各链接中的无界估计与程序。
