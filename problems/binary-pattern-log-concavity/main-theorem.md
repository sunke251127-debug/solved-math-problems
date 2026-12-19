# Ronova 定理 · 任意截断的最优统一常数

**摘要。** 普通严格对数凹性已有证明。固定列渐近式与 Cassini 恒等式给出候选常数。本文证明每个正奇数列在每个有限串长上的严格下界，结合偶数列估计，得到任意截断的下确界和全部逼近序列。[形式化](Lean/Patterns/CutoffExtremizers.lean)从字面二进制串出发。[贡献与来源](../../CONTRIBUTIONS.zh-CN.md#fibonacci)

设 $b_{n,k}$ 是长度为 $n\ge1$、以 1 结尾、连续模式 10 与 011 合计恰好出现 $k$ 次的二进制串数。允许重叠。令 $d_n=\lfloor(2n-2)/3\rfloor$，正支撑为 $0\le k\le d_n$。对 $1\le k\le d_n$，记

$$
\Delta_{n,k}=b_{n,k}^2-b_{n,k-1}b_{n,k+1},\qquad
G_{n,k}=(k+1)\frac{\Delta_{n,k}}{b_{n,k}^2}.
$$

**Ronova 截断定理。** 任取正整数 $r$，设 $j$ 是不小于 $r$ 的最小奇数，$F_0=0,F_1=1$，$F_{m+2}=F_{m+1}+F_m$。对所有 $n\ge1$ 和 $r\le k\le d_n$，都有

$$
G_{n,k}> C_r,\qquad
\boxed{\displaystyle C_r=1-\frac{j}{F_{j+3}^{\,2}}.}
$$

固定 $k=j$ 令 $n\to\infty$，即有 $G_{n,j}\to C_r$。因此 $C_r$ 是全体这些参数的下确界，也是使严格不等式处处成立的最大常数。合法参数序列逼近该下确界，当且仅当最终固定 $k=j$ 且 $n\to\infty$。在正支撑右端点 $k=d_n\ge1$ 有 $G_{n,k}=k+1$。

| 截断起点 $r$ | 逼近下确界的列 $j$ | 最佳统一常数 $C_r$ |
| --- | --- | --- |
| $1$ | $1$ | $1-1/F_4^2=8/9$ |
| $2,3$ | $3$ | $1-3/F_6^2=61/64$ |
| $4,5$ | $5$ | $1-5/F_8^2=436/441$ |

固定列的极限可由先行稿的 Fibonacci 首项公式直接计算。下面证明全体有限参数的严格下界。v0.3.4 给出了任意截断的解析证明。当前 Lean 工程已从二进制串计数证明该严格下界、首个奇数列的极限和全体合法参数上的下确界。[先行稿的固定列公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Lean 截断定理](Lean/Patterns/CutoffOptimal.lean)

<a id="all-cutoffs"></a>

## 任意截断的证明

**奇数列的有限长度下界。** 固定正奇数 $k$。右端点由 $G_{n,k}=k+1$ 处理。以下设 $k<d_n$，记
$h=(k+3)/2$，$e=n-h-k\ge1$，$F=F_{k+3}$，$A=k(h-1)$。
令 $a_h=\binom{e+k}{k}$，$L=b_{n,k}/a_h$，$R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$。带权 Cassini 不等式与牛顿不等式给出

$$
R\le \frac{k}{k+1}\left(\frac{e}{e+1}+
        \frac{e(e+k+1)}{(e+1)^2 L^2}\right).
$$

要使 $G_{n,k}>1-k/F^2$，只需括号内的量严格小于 $1+1/F^2$。为此证明

$$
L^2\ \ge\ \frac{F^2(e+k)}{e+F^2}
\ >\ \frac{F^2 e(e+k+1)}{(e+1)(e+1+F^2)}.
\tag{1}
$$

第二个不等号严格，因为 $(e+1)(e+k)-e(e+k+1)=k>0$，且 $e+1+F^2>e+F^2$。下面只需证第一个不等号。[游程和、带权 Cassini 与牛顿估计](求解记录.md) · [合并两项估计的推导](proof.en.md#combining-the-odd-index-estimates)

铺满长为 $k+2=2h-1$ 的板，每块的长度为 1 或 2。记使用 $h+i$ 块的铺法数为 $w_i=\binom{h+i}{h-1-i}$，其中 $0\le i\le h-1$。按最后一块的长度递推可得 $\sum_i w_i=F_{k+3}=F$。前两项分别为 $w_0=h$ 和 $w_1=B=\binom{h+1}{3}$。游程公式给出

$$
L=\sum_{i=0}^{h-1} w_i
    \frac{\binom{e+k-i}{k}}{\binom{e+k}{k}}
\ \ge\ h+B\frac{e}{e+k}.
\tag{2}
$$

1. **当 $e\le k$ 时，** $L^2\ge h^2\ge2k\ge e+k$，这里 $h^2-2k=(h-2)^2+2$。而 (1) 的中间量至多为 $e+k$。
2. **当 $k\le e\le3A$ 时，** (2) 给出 $L\ge h+B/2$。要证 $B\ge2k-2=4h-8$，可在 $h=2,3$ 时直接核对，此后 $h$ 每增加 1，$B$ 增加 $\binom{h+1}{2}\ge6$。所以 $L\ge(3k+1)/2$。又因 $(3k+1)^2-4(k+3A)=(3k-1)(k-1)\ge0$，得 $L^2\ge k+3A\ge e+k$。
3. **当 $e\ge3A$ 时，** 从 $e+k$ 个位置中等概率选取 $k$ 个，(2) 中的比值是避开 $i$ 个指定位置的概率。每个指定位置被选中的概率为 $k/(e+k)$。并集界给出比值至少为 $1-ik/(e+k)$。于是 $L\ge F(1-A/(e+k))\ge F(1-A/e)>0$，平方得 $L^2\ge F^2(1-2A/e)$。由 $F_4=3$ 及 $F_{k+4}-F_{k+3}=F_{k+2}\ge2$，有 $F\ge2k+1$。又 $(2k+1)^2-(6A+3k)=(k-1)^2$，故 $2A\le F^2/3-k$。结合 $2A\le2e/3$，可得
   $2A(e+F^2)\le (F^2/3-k)e+2eF^2/3=(F^2-k)e$。
   移项便有 $1-2A/e\ge(e+k)/(e+F^2)$，证毕。

**从逐列下界到最优统一常数。** 对奇数列记 $c_k=1-k/F_{k+3}^2$。由 $F_{k+5}\ge2F_{k+3}$ 以及 $k+2<4k$，得 $c_{k+2}>c_k$。正偶数列已知有 $G_{n,k}>1$。因此在 $k\ge r$ 中，列 $j$ 处处严格超过 $c_j$，其余奇数列严格超过更强的下界 $c_{j+2}>c_j$，偶数列也与 $c_j$ 保持正距离。

对固定的 $k$，先行稿给出 $b_{n,k}\sim F_{k+3}n^k/k!$。代入 $G_{n,k}$ 后，由 Fibonacci 数的 Cassini 恒等式得
$\lim_{n\to\infty}G_{n,k}=1+(-1)^k k/F_{k+3}^2$。
取 $k=j$ 即得极限 $c_j$。由于每个有限长度的值严格大于 $c_j$，且其余列有统一正距离，逼近该值只能最终固定 $k=j$ 并让 $n\to\infty$。[固定列的首项与 Cassini 计算](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

## 与已有工作的关系

2026 年 10 月 14 日的 [xzwwwwww/math 公开稿](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)已在定理 1.1 证明支撑内部普通严格对数凹，命题 2.1、推论 2.2 给出游程公式与支撑。引理 3.1、命题 5.1、6.1 的证明还提供带权比较和偶数列加强界所需的材料。[逐式对照](two-run/PRIOR_ART.md#binary)给出换元和保留 Newton 因子的步骤。命题 7.1 的两层补偿用于普通严格性。要对全部奇数列匹配各自的极限，还须控制上文的 $L^2$。

[Schubr（2026），定理 1.1、3.1 及推论 7.1](https://research.luminaryoddities.org/big-descent-log-concavity-pattern-avoiding-permutations/v/1)也给出普通严格性。其参数还标记首位是否为 1，见[带权换算](two-run/PRIOR_ART.md#schubr)。固定到右端的距离后再对串长取极值，是[另一组比值问题](two-run/PRIOR_ART.md#rays)。

**带权 Cassini 引理的来源。** Johnson、Kontoyiannis、Madiman 在 2008 年预印本式 (32) 和引理 4.3 的证明中，给出同一二项系数在每条反对角线上的单次变号性质。将它与斐波那契多项式的 Cassini 恒等式及权重的对数凹性结合，即得本文所用的带权界。此处的贡献是用它控制本题的计数。[2008 年原文，式 (32) 与引理 4.3](https://arxiv.org/pdf/0805.4112v1#page=19)

Elizalde、Rivera Jr. 与 Zhuang 在 2024 年预印本的定理 3.5 给出生成函数，引理 3.6 建立与二进制串的双射。提取生成函数中统计变量的零次、一次和二次项，即得下节的三个显式系数，因而能推出统一常数至多为 $8/9$。Xiaojian Zeng 在 2026 年 9 月研究相同模式的出现位置，固定其余事件指示量后得到至多四个自由位置的条件对数凹性，其中两个自由位置的不等式有锐因子 $2$。[2024 年原稿，定理 3.5 与引理 3.6](https://arxiv.org/html/2408.15111v1#S3.SS3) · [Zeng 的条件不等式](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex)

2026 年 12 月 1 日，FlareZ123/sniper 给出了相同的游程求和式、正支撑及其内部的严格对数凹性。该稿也使用辅助行的牛顿不等式和相邻行之比的比较。本文的铺砖附证在其分解中保留牛顿因子，并另估奇数下标的余项，重得 $8/9$ 与 $61/64$ 的全长度锐界。正文使用带权 Cassini 引理证明同一结论。[先行证明，第 1 至 4 节](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [本文的铺砖附证](tiling-proof.md)

由同项目另一稿的式 (9) 和端点公式，还可推出对所有充分大的 $n$，整行都满足 $G_{n,k}>8/9$。具体地，当 $k$ 和 $d_n-k$ 同时趋于无穷时，式 (9) 给出 $\liminf G_{n,k}\ge1$。对固定 $k\ge2$，端点公式给出的极限严格大于 $8/9$。对固定的右端点距离，$G_{n,k}$ 趋于无穷。余下的 $k=1$ 由下节的显式算式处理。这是本文根据先行估计作出的推论，原稿未给出可供逐一核验的起始长度。[一致渐近式，第 3 节式 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md) · [两端的系数公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md)

<details>
<summary>如何从在先估计推出充分大长度的界</summary>

固定左端下标 $k$ 时，先行稿给出 $b_{n,k}$ 的首项系数 $F_{k+3}/k!$，其中 $F_0=0,F_1=1$。代入并用 Fibonacci 数的 Cassini 恒等式，得 $G_{n,k}\to 1+(-1)^k k/F_{k+3}^2$。对 $k\ge2$ 有 $F_{k+3}>3\sqrt{k}$，可从 $F_5=5$ 及相邻项至少增长 $3/2$ 倍归纳得到。故这些列的极限严格超过 $8/9$。固定右端距离和 $n$ 的模 3 余数时，置 $\delta=2n-3k-2$。在内部，邻项乘积与中心项平方之比趋于 $(\delta!)^2/[(\delta-3)!(\delta+3)!]<1$，而 $k\to\infty$，故 $G_{n,k}\to\infty$。右端点本身有 $G_{n,k}=k+1$。[端点公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md)

在两端距离同时发散时，式 (9) 的主项为 $(a_1+3)^2/(k a_2)$，其相对误差趋于零，且主项趋于零。因此 $G_{n,k}=(1+o(1))(a_1+3)^2/a_2$。为检查常数，按原稿记鞍点为 $0<r<1$，置 $u=2r^2/(1-r^2)$ 和 $v=r/\sqrt{4+r^2}$。此时 $a_1=u+v$，$a_2=u^2+2u+v(1-v^2)$，故 $(a_1+3)^2-a_2=2uv+4u+(v+3)^2-v+v^3>0$。这给出 $\liminf G_{n,k}\ge1$。若无穷多个长度有反例，其下标必有子列落入固定左端距离、固定右端距离或两端距离同时发散这三种情况之一。再结合下文 $k=1$ 的精确式，即可排除这三种可能。[一致渐近式 (2)、(8)、(9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

对 $k\ge2$ 可将同一论证中的阈值换为 $61/64$。固定偶数列的极限大于 1。固定奇数 $k\ge5$ 时，$k/F_{k+3}^2\le5/F_8^2=5/441<3/64$（相邻 Fibonacci 数比至少为 $3/2$）。两端距离同时发散及固定右端距离的论证照用。唯一需要判断逼近方向的是 $k=3$。下文从先行二项公式展开得到的正五次项说明，它最终从上方逼近 $61/64$。由此也能从先行结果推出所有充分大长度的加强界。[第三列的精确展开](#tail-bound)

</details>

[v0.2.0](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.2.0) 记录本项目早期的 $8/9$ 证明。截至 2026 年 12 月 19 日，在已核查的公开资料中尚未发现同时处理所有正奇数列和全部合法有限串长的同等严格下界。见[检索范围及限制](two-run/review.zh-CN.md#scope)。

**固定列与统一证明。** 沿用 FlareZ123 的前向差分方法，把普通差式换成本定理的锐界多项式，[本次整数证书](two-run/review.zh-CN.md#r9)可逐列覆盖 $k=1,3,\ldots,149$ 的所有串长。该检验由本次复核完成。前文的统一估计不依赖这个有限列检验。由奇列估计、偶列界与列极限的分离即得[任意截断下确界及全部逼近序列](../../CONTRIBUTIONS.zh-CN.md#cutoff)。

## 为什么 $8/9$ 不能再大

固定 $k=1$。把 $0,1,2$ 分别代入游程计数公式，当 $n\ge4$ 时，有

$$
b_{n,0}=2,\qquad b_{n,1}=3n-7,\qquad 2b_{n,2}=5n^2-35n+62.
$$

因此

$$
2\,\frac{\Delta_{n,1}}{b_{n,1}^{\,2}}
=\frac{8n^2-14n-26}{(3n-7)^2}
\longrightarrow \frac89 .
$$

给定任何 $C>8/9$，可以具体选取整数 $t>70/(9C-8)$ 并令 $n=t+5$。上式与 $8/9$ 之差是

$$
\frac{210t+424}{9(3t+8)^2}<\frac{70}{9(3t+8)}<C-\frac89 .
$$

所以在这个长度上，相对差的两倍严格小于 $C$。这也给出了 Lean 最优性定理所用的反例。

## 为什么 $8/9$ 对所有下标成立

游程计数给出正支撑。右端点由 $b_{n,k+1}=0$ 直接得到。以下取 $1\le k<d_n$，置 $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$、$h=\lceil(k+2)/2\rceil$ 和 $e=n-h-k\ge1$。目标是 $R<(9k+1)/(9(k+1))$。二阶子式、牛顿不等式和带权 Cassini 不等式的推导见中文证明第 II 至 V 节。[游程公式与基础不等式](求解记录.md)

若 $k$ 为偶数，已有估计直接给出

$$
R\le\frac{k}{k+1}\,\frac e{e+1}<\frac{k}{k+1}.
$$

若 $k$ 为奇数，写 $k=2h-3$。令 $a_m=\binom{n-m}{k}$，$U=b_{n,k}$，$L=U/a_h$。游程和中 $m=h,h+1$ 的两项系数分别是 $h$ 和 $B=\binom{h+1}{3}$。又 $a_{h+1}/a_h=e/(e+k)$，故

$$
q=\frac e{e+k},\qquad L\ge h+Bq.
$$

我们先证明 $L^2\ge 9k/(9-8q)$。对 $h\ge2$ 有 $B\ge 2h-3$，因为 $h=2$ 时两边相等，而 $h$ 每增加 1，左边增加 $\binom{h+1}{2}\ge3$。在 $q=0,1$ 两端比较两个一次式，得到 $h+Bq\ge(h-1)(1+2q)$。再用 $(h-1)^2-k=(h-2)^2$ 以及

$$
(1+2q)^2(9-8q)=9+4q(1-q)(8q+7)\ge9
$$

即得所需估计。由于 $9-8q=(e+9k)/(e+k)$，它给出

$$
L^2\ge\frac{9k(e+k)}{e+9k}>
\frac{9ke(e+k+1)}{(e+1)(e+1+9k)}.
$$

最后的严格不等式用到了 $(e+1)(e+k)>e(e+k+1)$ 和 $e+1+9k>e+9k$。将 $a_{h-1}/a_h=(e+k+1)/(e+1)$ 代入带权 Cassini 估计，再乘以牛顿估计，便有

$$
R\le\frac{k}{k+1}\left(\frac{e}{e+1}+
 \frac{e(e+k+1)}{(e+1)^2 L^2}\right)
<\frac{k}{k+1}\left(1+\frac1{9k}\right)
=\frac{9k+1}{9(k+1)}.
$$

这证明了 $C=8/9$ 时的严格下界，所有更小的 $C$ 也随之成立。结合 $k=1$ 的极限，就得到定理的充要条件。

<a id="tail-bound"></a>

## 排除首个正下标后的锐界

以下只需考虑 $2\le k\le d_n$。在支撑右端有 $G_{n,k}=k+1$。正偶数下标满足上文已经证明的 $G_{n,k}>1$。剩下的奇数下标分成 $k=3$ 和 $k\ge5$。

**第三列的有限长度与极限。** 写 $n=t+6$。下标 $k=3$ 有正计数恰好对应 $t\ge0$。简记 $b_j=b_{n,j}$。从游程和提取第 2、3、4 列，得到

$$
2b_2=5t^2+25t+32,\qquad 3b_3=(t+1)(4t^2+11t+9),\qquad
24b_4=t(13t^3+2t^2+11t-2).
$$

于是 $G_{n,3}-61/64=(195b_3^2-256b_2b_4)/(64b_3^2)$。其分子乘以 3 等于

$$
2440t^5+16689t^4+38416t^3+38718t^2+24424t+5265.
$$

该式对所有 $t\ge0$ 严格为正，而且次数为 5，分母的次数为 6。因此 $G_{n,3}$ 从上方趋于 $61/64$。同一极限已可由先行稿中固定 $k$ 时的首项系数 $F_{k+3}/k!$ 推出。固定 $k$ 的极限为 $1+(-1)^k k/F_{k+3}^2$，代入 $k=3$ 和 $F_6=8$ 即得 $1-3/64=61/64$。[FlareZ123/sniper 的端点公式](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**所有奇数 $k\ge5$。** 沿用上节记号，$k=2h-3$，$h\ge4$，$e=n-h-k\ge1$，$B=\binom{h+1}{3}$。游程和的前两项给出 $L\ge W/(e+k)$，其中 $W=h(e+k)+Be$。当 $h=4$ 时 $B=2h+2=10$，此后 $B$ 的每次增量为 $\binom{h+1}{2}\ge10$，故总有 $B\ge2h+2$。比较 $e$ 和 $k$ 的系数，得 $2W\ge(h+1)(5e+k)$。又有 $(h+1)^2-4k=(h-3)^2+4>0$。利用恒等式

$$
(5e+k)^2(e+25k)-25(e+k)^3=560e^2k+176ek^2\ge0,
$$

即得

$$
L^2\ge\frac{25k(e+k)}{e+25k}
>\frac{25ke(e+k+1)}{(e+1)(e+1+25k)}.
$$

最后一步用 $(e+1)(e+k)> e(e+k+1)$。代入上节的邻项乘积估计，得 $R<(25k+1)/(25(k+1))$，故 $G_{n,k}>24/25>61/64$。当 $k\ge2$ 时，除第三列外，其余下标全部与 $61/64$ 保持统一的正距离。因此，若一列合法参数的差趋于 $61/64$，其下标最终一定为 $k=3$，而串长趋于无穷。结合第三列的极限，实数 $C$ 对全部 $n$ 和 $2\le k\le d_n$ 满足 $G_{n,k}>C$，当且仅当 $C\le61/64$。

## 对排列问题的推论

排列中满足 $\pi_i-\pi_{i+1}\ge2$ 的位置 $i$ 称为大下降。[Elizalde、Rivera Jr. 与 Zhuang 的引理 3.6 及 3.9](https://arxiv.org/pdf/2408.15111v2#page=22)把同时回避 $\{123,132\}$ 或 $\{132,213\}$ 的两类排列按大下降数计数的结果分别等同于 $b_{n,k}$。反向互补使相邻降幅在镜像位置保持不变，把第一组模式变为 $\{123,213\}$。三类分布的最优统一界均为直接推论。[原论文，第 3.3、3.4 和 4.2 节](https://doi.org/10.1007/s00026-026-00805-1)

## Lean 形式化

| Lean 定理 | 数学陈述 |
| --- | --- |
| [`wordCount_cutoff_bound`](Lean/Patterns/CutoffOptimal.lean) | 所有 $r\le k\le d_n$ 上的有限长度严格界 $G_{n,k}>C_r$ |
| [`wordCount_fixedColumn_leading`](Lean/Patterns/CutoffLimit.lean) | 对任意固定 $k$，有 $b_{n,k}/n^k\to F_{k+3}/k!$ |
| [`wordCount_cutoff_tendsto`](Lean/Patterns/CutoffOptimal.lean) | 固定首个奇数列 $j$，有 $G_{n,j}\to C_r$ |
| [`wordCount_cutoff_sInf`](Lean/Patterns/CutoffOptimal.lean) | 所有合法参数的缩放差在实数中的下确界等于 $C_r$ |
| [`wordCount_cutoff_extremizing_sequence`](Lean/Patterns/CutoffExtremizers.lean) | 合法参数序列逼近 $C_r$ 当且仅当最终固定在列 $j$ 且串长趋于无穷 |
| [`Patterns.ronova_theorem`](Lean/Patterns/Optimal.lean) | 对所有合法 $n,k$ 都成立的实常数 $C$ 恰为 $C\le8/9$ |
| [`wordCount_optimal_bound`](Lean/Patterns/OptimalBound.lean) | 整数形式 $9(k+1)b_{n,k-1}b_{n,k+1}<(9k+1)b_{n,k}^2$ |
| [`wordCount_even_gap`](Lean/Patterns/OptimalBound.lean) | 正偶数下标（含支撑右端点）满足 $(k+1)b_{n,k-1}b_{n,k+1}<k b_{n,k}^2$ |
| [`wordCount_larger_constant_fails`](Lean/Patterns/SharpWitness.lean) | 给定任一实数 $C>8/9$，存在满足条件的长度 $n$，使下界在 $k=1$ 时失效 |
| [`wordCount_tail_bound`](Lean/Patterns/OptimalBound.lean) | 对 $2\le k\le d_n$，有 $64(k+1)b_{n,k-1}b_{n,k+1}<(64k+3)b_{n,k}^2$ |
| [`wordCount_tail_larger_constant_fails`](Lean/Patterns/ThirdColumn.lean) | 任意 $C>61/64$ 在某个有限长度的第三列失效 |
| [`wordCount_tail_uniform_constant_iff`](Lean/Patterns/Optimal.lean) | 在 $2\le k\le d_n$ 上统一成立的严格下界恰为 $C\le61/64$ |

## 研究说明

**命名与研究过程。** Ronova 是项目自定名称。数学推导、证明撰写、程序、形式化与文献对照均有 OpenAI Codex 参与。作者说明，最初提交 $8/9$ 和 $61/64$ 时依据的是 AI 报告的 Lean 检查结果。当前公理审计的对象是所链接的 Lean 命题，不能据此推断发表优先权或稿件经过独立人工审查。
