# 文献核对与贡献边界

[逐项贡献表](../../../CONTRIBUTIONS.zh-CN.md) · [English register](../../../CONTRIBUTIONS.md) · [数学命题与 Lean 范围](../RESULTS.md) · [检索范围与限制](#scope) · [早期分题笔记](#history)

**2026 年 12 月 19 日更新（北京时间）。** [第二轮](../../../CONTRIBUTIONS.zh-CN.md#section-review)只复核原表带 E 的 48 条记录。23 条保留核心判断，25 条把已有步骤、方法推广或内部推论拆开说明。另 29 条保留 12 月 18 日的核查日期。第 20 项的增量归入第 19 项，截断结论本身列为 B、D。各条命题及 Lean 覆盖范围以贡献表为准。早期记录按研究时间保留。E 只表示在已核查的公开资料中尚未发现同等结论。F 标出证据不足的部分。二者都不能证明优先权。数学命题、证明方法和形式化分别评价。Ronova 是本项目自定名称。

[逐组证据（中文）](review.zh-CN.md) · [English](review.md) · [224 条检索式](review-queries.tsv) · [独立核算](verify_review.py)

| 先行工作或短推导已经达到的范围 | 需要另行证明的范围 |
|---|---|
| 第 3 列二阶展开和隐函数定理可给出一列尾部连续换长 | [四次根处的全长充分性](review.zh-CN.md#r1)、[从 283 起全局排除及全权重归约](review.zh-CN.md#r2) |
| Yu 的凸序可处理一侧完整等比，特定奇偶子列可连续用两次 | [任意两个截断同时消去](review.zh-CN.md#r3)、[比较所有后续列及逼近速度](review.zh-CN.md#r15) |
| 验证谱条件后，Kabluchko、Marynych、Sulzbach 的定理给中间列展开 | [单位权重下只检验指定一行的整除关系](review.zh-CN.md#r4) |
| 普通对数凹端点的逐系数余量可直接按二阶子式展开 | [内部参数插值、自动严格性及局部两行损失分配](review.zh-CN.md#r5) |
| 旧稿的前向差分法换用锐界多项式，本次验证了前 75 个正奇数列 | [同时处理全部正奇数列和所有短行](review.zh-CN.md#r9) |

<a name="binary"></a>

## 原二进制问题中可从旧结果得到什么

1. **计数和普通严格性。** [Elizalde、Rivera Jr.、Zhuang（2024 年预印本，2026 年刊出），定理 3.5、引理 3.6](https://arxiv.org/pdf/2408.15111v2#page=21)给出生成函数与大下降的二进制编码。[定理 3.8、引理 3.9](https://arxiv.org/pdf/2408.15111v2#page=23)给出第二个编码。反向互补保持大下降总数，并将模式 $132$ 换成 $213$、保持 $123$ 不变。因此计数和间隙结论直接转到同时回避 $\{123,132\}$、$\{132,213\}$ 或 $\{123,213\}$ 的三类排列。[xzwwwwww/math，2026 年 10 月 14 日的版本](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)未署个人姓名，定理 1.1 明确包含支撑内部严格性，命题 2.1、推论 2.2 给出游程和及支撑。将其求和指标 $r$ 换为 $i-1$，两因子变成 $\binom i{k+2-i}\binom{n-i}k$，就是本项目的计数式。[FlareZ123/sniper，Agent 14，2026 年 12 月 1 日，§§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)和 [Schubr（2026），定理 1.1](https://research.luminaryoddities.org/big-descent-log-concavity-pattern-avoiding-permutations/v/1)也证明了普通严格性。[Zeng（2026），定理 1 及 §4](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex)固定其余事件，双自由位置的锐因子 2 属于条件计数。这些命题应分开引用。
2. **带权 Cassini。** 令 $P_r(x)=\sum_i\binom i{r-i}x^i$。[Johnson、Kontoyiannis、Madiman（2008），式 (32) 与引理 4.3 的证明](https://arxiv.org/pdf/0805.4112v1#page=18)在跳跃 1、2 各取概率 $1/2$ 时给出所需的反对角线变号机制。见[直接换算](../proof.en.md#a-weighted-cassini-inequality-for-h)。另一路径是上引 xzwwwwww/math 的引理 3.1 和命题 6.1 的证明。其 $Q_k=P_{k+2}/x$。在 $i+j=L>r$ 上取 $k=r-2$、$R=L-2$ 并把两指标各减一。其对称差列向中心变为非负，总和为零。对任意非负、区间支撑、对数凹的 $a$，权 $a_i a_j$ 同样向中心不减，故各条这样的加权和均非负。$L=r$ 留下 $(-1)^r a_{\lfloor r/2\rfloor}a_{\lceil r/2\rceil}$。对 $r=1,2$，扣除此项后的差依次是 $a_1^2-a_0a_2$ 与 $a_2^2-a_1a_3$。这是从已有证明得到的一般权重写法。原稿命题 6.1 本身代入的是特定二项权重。
3. **正偶数列。** xzwwwwww/math 命题 5.1 的证明构造了次数 $2k$ 的齐次实稳定二元式 $K_R$，并证其系数满足 $h_{k+1}\ge h_{k-1}$。对它保留 Newton 的二项归一化因子，得 $h_k^2\ge((k+1)/k)^2h_{k-1}h_{k+1}$，故 $h_{k-1}\le k h_k/(k+1)$。在 $R>k$ 的各层再用命题 6.1。若 $k$ 为偶数，$R=k$ 层只有正的中心方项，故 $G_{n,k}>1$。支撑最右端按 $G=k+1$ 单独处理。这个加强是很短的推论。若 $k$ 为奇数，最低层相反有负项。命题 7.1 估计两层的合计以证明普通严格性，直接乘一个 Newton 因子不能消掉该项。
4. **候选值与方向。** [FlareZ123/sniper，Agent 4（2026），Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)已给出 $b_{n,k}\sim F_{k+3}n^k/k!$ 和 Cassini 计算。因此 $g_k=\lim_n G_{n,k}=1+(-1)^k k/F_{k+3}^2$。$8/9,61/64,436/441$ 都是直接代入所得的上限。由 [同项目的一致估计 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)并结合两端和固定小列的误差还可推出前两项对充分长行的界，见[分区推导](../main-theorem.md)。[本项目的奇数列证明](../main-theorem.md#all-cutoffs)控制每个有限长度，连同上面的偶数估计才给出统一锐界。$k/F_{k+3}^2$ 在正奇数上严格下降，故除最小保留奇数 $j$ 外有统一正距离。该列每个有限值严格超过 $g_j$，所以逼近恰好要求最终 $k=j$ 且 $n\to\infty$。分类是严格界和极限的推论。[原始字串起点的 Lean 证明](../Lean/Patterns/CutoffExtremizers.lean)可单独评价。

<a name="rays"></a>

### 右端距离与截断是不同变量

[8BitsOneByte，2026，*Sharp adjacent ratios*，定理 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)固定 $a=d_n-k$，再以 $r=2n-2-3k=3a+e$ 分同余类，比较 $b_{n,k-1}b_{n,k+1}/b_{n,k}^2$ 随串长的峰位。[同一账号，2026，*Weighted concavity and the location of spaced big-descent ratios*，首个定理](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)处理步长 $j$ 的 $b_{n,k-j}b_{n,k+j}/b_{n,k}^2$，允许两个相邻最大点。后者的[参考表](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shaperefs.tex)还列出本项目 12 月 8 日的提交。这里按实际命题比较，不能用它反向证明本项目优先。固定 $k$ 求极限、固定 $n$ 选最小列、固定右端距离选比值峰位，以及跨模式求 $\inf G$ 有不同的变量和缩放。

**全文限制。** 早期笔记引用的 `8BitsOneByte/big-descent-edges` 及文件 `big-descent-edges.tex`（`f4c3d33399c3b5e0eb32c67e703be2cf13f8ef90`）在本次公开访问中返回 404。未取得该版本全文，保留标识以便追溯。不能以另两篇稿件代替它作覆盖判断，不能据此判定它从未存在。

<a name="critical"></a>

## 从第三列复算四次式及其逻辑方向

只用 $10$ 与 $100$（或 $110$）这一组。由[字面计数的三个多项式](envelope-steps.md#3-一个根决定全部整数)，令 $A_r(z)=\sum_i\binom{r-i}i z^i$。对固定 $z\ge0,\ r=2,3,4$，展开 $\binom{n-r+i}{r+1}$ 的前两项可得
$$
 b_{n,r}=\frac{n^{r+1}}{(r+1)!}
 \left[A_r+\frac{r+1}{n}\left(zA'_r-\frac{3r}{2}A_r\right)+O_z(n^{-2})\right].
$$
用 $A_2=1+z,A_3=1+2z,A_4=1+3z+z^2$ 代入三项比值得
$$
 G_{n,3}-g_3=
 -\frac{16(4z^4-10z^3-30z^2-16z-3)}
 {5(1+2z)^3 n}+O_z(n^{-2}).
$$
分子中的四次式恰有一次符号变化，在 $z=0$ 处取负值，趋向正无穷，故有唯一正根 $\zeta$。这只证明对 $z>\zeta$ 该列最终从下方逼近。在 $P=1,K=2,3$ 时该列极限是两项中的较小值，因而否定普遍成立的两项公式。根处一阶项为零。单列展开未控制其余方向、长度和移动列。[插入估计](endpoint-insertion.md)、[全参数分离与整数证书](envelope-endpoint.md)以及[临界列精确比较](envelope-steps.md)共同给出相反方向。Lean 的覆盖范围见[索引](../RESULTS.md#joint)。

还要区分[给定代数权重的有效算法](envelope-effective.md)、[整个非负权重轴共用的有限模式及分数表](global-activity.md)、[无穷次切换的实例](envelope-steps.md)和[充分大串长的分类](envelope-eventual.md)。第二项容许一列需要无界串长，聚点**至多**一个。第三项才证明某些截断确有聚点。第四项固定最短长度与截断后还对变化的列和模式长度作一致控制。实量词消去与一般大幂估计各自都没有直接给出这些量词。

<a name="conv"></a>

## 卷积的归属按命题强度区分

[逐式推导](convolution-prior.md)列出以下四组代换。数列均要求非负且正支撑无空档。

- **一个幂与两个幂。** Feihu Liu 的 [v1，2026 年 10 月 5 日，第 49 页](https://arxiv.org/pdf/2610.06338v1#page=49)、[v2，第 48 页](https://arxiv.org/pdf/2610.06338v2#page=48)及 [v3，11 月 12 日，附录 A，第 48–51 页](https://arxiv.org/pdf/2610.06338v3#page=48)均有引理 A.1。它已证明[定理 1](power-convolution.md)的充分性，允许指定容量大于实际次数。双指数充分性可由原证明在两个坐标上分别用 $\alpha,\beta$ 得到。移位点质量、前三项等号行取极限和反转给出必要性。反例很短，其价值在于封闭参数范围。局部初等证明与 Lean 充要条件另计。
- **标量与标记。** [Brändén 与 Huh（2020），例 2.26、推论 2.32](https://arxiv.org/pdf/1902.03719v8#page=22)、[定理 3.2](https://arxiv.org/pdf/1902.03719v8#page=27)和[命题 3.25](https://arxiv.org/pdf/1902.03719v8#page=39)分别给出二元刻画、乘积、算子和归一化系数幂。实偏移及非增函数的双端标量结论需再验符号的 Hessian，见[推导第 3 节](convolution-prior.md#3-a-scalar-lorentzian-proof-with-real-shifts)。对正实数代入成立不能保证逐系数非负。双端逐系数版本甚至会给出 $(X-1)^2$ 的负一次项。
- **整数偏移。** [Wang 与 Yeh（2007），命题 2.4(iii)、定理 2.5](https://arxiv.org/pdf/math/0504164v7#page=6)、[推论 3.4、注 3.6](https://arxiv.org/pdf/math/0504164v7#page=10)的三角阵取 $\binom{n+s+t}{i+s}$，可直接得 $c=1$、$s,t$ 为非负整数的单端逐系数界。双端 $c=d=1$ 且四个偏移均为非负整数的标量界可由[定理 3.10](https://arxiv.org/pdf/math/0504164v7#page=12)推出。实偏移的单端 $c=1$ 用边界补偿即可处理。$0<c<1$ 的逐系数插值与弱输入下的严格性另有步骤。式 (2a) 在证明逐层非负后保留中心层即可得到。
- **局部余量和应用。** [双行式 (4)](local-convolution.md)平均两个相邻总分的实际拆分。仅凭上一条标量界无法恢复这两个分布。本次[三行算子核对](local-comparison.md)在两端分配输入缺口，另验仅支持三行的符号，并用初等拆分独立复核。下方的 $1-\mathbb E_m P$ 可加强成 $1/\mathbb E_m[(1-P)^{-1}]$。这是对原证明重新选权的推论。另见 [Johnson（2017），定义 1.2 及引理 5.1 后的猜想](https://arxiv.org/pdf/1507.06268v3#page=10)的[全支撑应用](johnson.md)。它也直接来自 [Efron（1965）的离散单调性，Saumard 与 Wellner（2014）定理 6.1 及注 6.2](https://arxiv.org/pdf/1404.5886#page=27)。对于全正输入，条件均值中取 $r_a(i)/c-i+r_b(j)/d-j$ 就够了。这里不就该猜想的文献优先权或其他支撑约定作判断。

<a name="references"></a>

## Yu 的问题、局部化与 Bessel 阈值

[Yu（2010），式 (2.9)](https://arxiv.org/pdf/1010.2043#page=8)问何时 $f\le_{\rm lc} F,\ g\le_{\rm lc}G$ 能推出 $f*g\le_{\rm lc}F*G$。其定理 2 含同一成功概率的二项参考与 Poisson 情形。定理 11 将负二项分布放在比较的另一侧。对概率质量函数，下面的相对对数凹均含区间支撑条件，正常数归一化不影响比较。本文没有给出一般四个分布的全部条件。

[Marsiglietti 与 Melbourne（2023 年 v4），命题 2.9](https://arxiv.org/pdf/2004.12005v4#page=5)、[定理 3.1 和推论 3.2](https://arxiv.org/pdf/2004.12005v4#page=9)已给出区间等比乘数的化简。推论讨论同一参考。不同正参考时固定第二输入，取四个非负函数为 $g_{k-1-i},g_{k+1-i},r g_{k-i},g_{k-i}$，越界取零，两个指数都取 1。应用定理 3.1，再交换两输入应用一次，就把 $h_{k-1}h_{k+1}\le r h_k^2$ 化成两个区间上的等比乘数检验。共同公比约掉后仍有两个区间端点对要选。

[本项目的判别](tilts.md)在**两向相邻比离散凸且包括零端点**时去掉这两对端点。这个区别可直接检验。取 $F=G=(1,1,1)$、$k=2$，全区间检验比值为 $t(1+t)^2/(1+t+t^2)^2\le4/9$，令 $x=t+1/t\ge2$ 即见。改用第一输入为第 1 项的点质量、第二输入不变，比值为 1。故一般区间化简本身不足以去截断。单参数检验对给定 $H$ 可逐列使用，$H=F*G$ 才对应 Yu 的上述问题。[无限参考](bessel.md)还要延长比值并保留任意指定前缀。

补充的[单侧凸序证明](review.zh-CN.md#r3)分别控制两邻项和可能出现的端点项。严格对数凹参考 $F=G=(1,6/5,1)$ 仍可使完整等比检验不足。截断二项式行则说明双向比值凸性未必保留。[转折计数的奇偶子列](review.zh-CN.md#r15)刚好允许两次单侧比较。

[离散 Bessel 参考](https://www.ism.ac.jp/editsec/aism/pdf/052_3_0438.pdf#page=1)见 Yuan 与 Kalbfleisch（2000）式 (1.1)。令 $V_j$ 和 $\beta_j$ 如[分类证明式 (2)](bessel.md)。当 $z\ne1$ 时，令 $x=(1+z)/(2(1-z))$，则 $p_j(x)=V_j(z)/(1-z)^j$ 满足
$$
p_0=1,\quad p_1=x,\quad p_{j+1}=x p_j-\beta_jp_{j-1}.
$$
这正是 [Krasikov（2004），式 (5)、定理 4 和式 (14)](https://arxiv.org/pdf/math/0401299#page=4)的首一对称递推。所有 $\beta_j>0$，且 $\beta_{j+1}\ge\beta_j$ 对所有 $j\ge1$ 成立恰好要求 $a\ge3/2$。其恒等式直接给出全区间等比检验的充分性，$z=1$ 时 $V_j=1$。当 $a<3/2$，$\beta_2-\beta_1<0$，故 $z$ 充分接近但不等于 1 时 $T_2<0$。仓库还给出显式 $z=6/(2a+3)$。Krasikov 的定理本身未处理区间截断、两个不同参考的匹配或任意乘数。将去截断定理、条件均值必要性和这些经典估计合并，才得到 $a=b\ge3/2,\ t=s$ 及 Poisson 边界的分类。

<a name="correction"></a>

### 更正记录（2026 年 12 月 18 日）

原文献说明中以首一 Jacobi 多项式表示 $V_j$ 时漏写了 $2^{-j}$。设 $\widehat P_j$ 为参数 $(a-1,a-1)$ 的首一 Jacobi 多项式，正确式为
$$
V_j(z)=\left(\frac{1-z}{2}\right)^j
\widehat P_j\!\left(\frac{1+z}{1-z}\right).
$$
例如 $j=1$ 时旧式给出 $1+z$，实际是 $(1+z)/2$。用 [DLMF 18.5.8](https://dlmf.nist.gov/18.5.E8) 的二项展开，代入该自变量后两种因子为 $1/(1-z)$ 与 $z/(1-z)$。系数乘积与 $B_i(a,1)B_{j-i}(a,1)$ 相差只依赖 $j,a$ 的正因子。首一化并令 $z\to1$，由 $V_j(1)=1$ 确定倍数。也可直接核对 $p_j(x)=2^{-j}\widehat P_j(2x)$ 的[三项递推](https://dlmf.nist.gov/18.9#i)。[有理数复算](verify_prior_art.py)包含 $a=1/2,3/2$。错误只在旧文献对照的归一化说明中，原分类证明及 Lean 递推均从系数定义导出，无须改动。

<a name="parts"></a>

## 补查到的同期结果与有序拆分的变量换算

[OpenAI Codex（署名），Zhongjia Xie（提交），2026 年 12 月 17 日，Project Diderot v1](https://projectdiderot.com/papers/e64818b4-d0d4-4ce1-9f20-d4c0f17a3222)，*Log-concavity of normalized convolution powers and extensions of independent sets*，[定理 1.1，式 (1.1)–(1.3)，第 1–2 页](https://open-author-production.up.railway.app/files/f5322dd4-0170-4b27-854a-2f129a163747.pdf#page=1)与本项目的[段数和总长比较](compositions.md)有相同的数学部分。已读论文原文，包括第 7 页的署名与核验说明。该文为公开稿。仓库的[原始提交](https://github.com/sunke251127-debug/solved-math-problems/commit/681871e74cee84eee67815f51969dd75c2267aea)也标为 12 月 17 日（北京时间）。提交时间、平台登记和公开可见时间可能不同，不能据此给出优先权或创作独立性的判断。这里用 A 标记已有公开同等陈述，另注同期。

- 取 $w_i=m_{i+1}$，有 $H(k,m)=A_k(k+m)=E(k,m)$。在对方的 (1.2) 中取 $k=s+u,\ m=n+v-s-u,\ p=u,\ q=u-v$，恰为本项目式 (1) 的 $v\le u$ 方向。式 (1.3) 等价于式 (6) 的相邻情形，两条坐标方向的对数凹性再加相邻比较，就可沿路径相乘得到矩形式 (7)。
- 对方允许从零开始的有限正支撑，并明确说明无限正支撑可在所需次数之后截断。若本项目中最短正长度大于 1，固定有限范围，用向左每步乘 $\varepsilon$ 的等比尾补齐起始零项。只要 $1/\varepsilon$ 至少为原来第一个正比值，补齐后仍对数凹。取 $\varepsilon\downarrow0$ 得弱不等式。单点支撑可直接计算或同样逼近，零行平凡。
- 对最短长度 $d+1$ 的式 (3)，每段先减 $d$。取 $w_i=m_{d+1+i}$，剩余总量是 $n-(d+1)s$，沿比较方向每步减少 $d+1$。对方的 $m+q<t$ 要求正是全部可见权重成等比数列。正中项取等时两端必正，故可用其正端点判别。
- 由此，段数方向的充分性及相应等号不宜单列为独有结论。仓库还给出越界 $v>u$ 的统一反例、全体尾序列的反向判别、异质因子式 (9) 和从次序到等号的 Lean 证明。前两项的短推理与异质乘积的扩展应分别评价。对方的路径幂、圈幂与耦合应用不属于本仓库的结果。固定段数时 $f^{*s}$ 对形状 $s$ 的负二项参考的比较用同一 $f$，没有证明任意不同的两个相对对数凹输入都成立。

<a name="four-comparisons"></a>

## 异质拆分、禁止命中、铺砖和低列展开

以下按可推出的命题分别判断。既有工具能推出某个步骤时，指出代换。只排除某条证明路径的反例不能证明原创性。

1. **[异质拆分](../../../CONTRIBUTIONS.zh-CN.md#heterogeneous)。** 对 $m,g_1,\ldots,g_s$ 给出的独立段长，合并第零段与另一段的权重比之和坐标逐个非增。给定总长 $t$ 时，其均值为 $(t-s)H(t)/B(t)$。[离散 Efron 单调性](https://arxiv.org/pdf/1404.5886#page=27)再加一对坐标交换，即得[式 (9)，含零项处理与倒转次序的反例](compositions.md#efron)。这一推导只用 Efron（1965）和有限求和，不需要判断同期稿与本项目的先后。
2. **[禁止命中](../../../CONTRIBUTIONS.zh-CN.md#avoidance)。** [Inoue 与 Aki 的式 (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=5)以两个阈值生成游程统计。[移分割点、补首尾](avoidance.md#joint-runs)得到四种边界，有限因子来自第 36 项。II 型首列需要单独的 $p/(p+1)$。给定这些前提，严格性、锐性及截断常数都是短推论。两项均保留原有 Lean 证明，新增的文献推导只作解析证明。
3. **[铺砖](../../../CONTRIBUTIONS.zh-CN.md#tiles)。** [Gross 等的定理 2.3、2.4、2.8](https://arxiv.org/pdf/1407.6325#page=7)提供同步序列的加权和、卷积与交换因子的规则。$p=2$ 可逐因子应用。$p\ge3$ 时[指定因子的一条同步小行列式为负](铺砖计数的对数凹性.md#synchronization)。合并后的三格、四格不等式与斜率、插入余量分别有整数证书。前十列是一般行定理的特例，单列的是证书方法。
4. **[阶乘失效数](../../../CONTRIBUTIONS.zh-CN.md#edge-laws)。** [原二进制串的式 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)估计未加权的对数曲率。阶乘化后要再减 $\log(1+1/k)$。在 $k$ 与 $\log n$ 同阶时，原式给出的误差尺度 $k^{-2}$ 大于临界处要分辨的 $1/n$。[De Angelis 的命题 1](https://vdeangel.xula.edu/Publications/asy.pdf#page=6)提供统一的积分余项。[复参数缩放及相邻差分](edge-expansion.md#saddle-comparison)能从中得到所需精度，第二项的影响用精确系数保留。具体根的导数、多模式的显式符号判据以及与全长单次变号结合得到的临界长度是这里另行比较的内容。由几何增长反演得到对数计数的步骤很短。

截至本次核查，在可核对的资料中尚未发现与第 3、4 项所标具体增量同等的结论。[无法取得的旧稿](#rays)仍是限制。补查没有给出任何命题或证明的优先权认定。

<a name="scope"></a>

## 查新范围和可复核性

第二轮以[合并 PR #8 后的版本](https://github.com/sunke251127-debug/solved-math-problems/tree/032f95fa57a3d55d0fc14cdac2d12e95c270fd0d)为基准。逐项保留[检索渠道与空结果](review-queries.tsv)，另列 [Liu–Xiao 的预览限制、未取得的历史提交及 Schubr 第 1 版源码复核](review.zh-CN.md#scope)。检索次数不能当作论文数。

12 月 18 日第一轮的核对对象为当时的[基准提交](https://github.com/sunke251127-debug/solved-math-problems/tree/b249e7215a96ddbba74c2b3b65938176d73f3f90)、项目历史稿件、公开论文的正文与版本、GitHub 公开证明源码和预印本平台。按命题检索并换元，检查支撑、归一化、标量或逐系数、严格或非严格、先固定列还是允许列移动、充分大还是全部有限、可否随权重选择不同的候选。检索时也查了反向次序、端点、实偏移、共同或不同参考、同分布或异质输入。

| 问题 | 补查的英文关键词或可复核特征 |
|---|---|
| 模式与统一极值 | big descents, overlapping binary patterns, threshold runs, consecutive occurrences, weighted Cassini, relative/ultra log-concavity, adjacent and spaced ratios, $8/9$, $61/64$, $4.413436023838113$, $26,77,329,1690,9339$ |
| 变长和多模式 | capped runs, nested patterns, joint run counts, symbol periodicity, local limits, adjacent coefficients, variable pattern length, switch points, finite minimizers |
| 独立计分与临界值 | binomial convolution of Fibonacci and Lucas sequences, odd/even sections, saddle point, coefficient ratios, convolution powers, heterogeneous summands, variance comparison |
| 一般卷积 | LC-positivity, shifted Pascal, Lorentzian symbols, factorial powers, discrete localization, Bessel reference, log-affine multipliers, conditional monotonicity, discrete curvature, Bakry–Émery |
| 有序拆分 | weighted compositions, normalized convolution powers, weak compositions, generalized Pascal triangles, number of parts, renewal counts, likelihood ratio order, Efron conditional monotonicity, negative binomial |
| 禁止命中、铺砖与低列 | joint run distributions, initial run, bounded runs, synchronized log-concave sequences, ratio-dominance, partial synchronicity, small-index coefficients of large powers, uniform saddle-point expansion, factorial log-concavity |

上列主要文献以正文编号为准。早期笔记另有背景链接。对只读到摘要、出版信息或局部页的材料，只用来定位背景，特别是 Hwang 的局部大偏差论文及 Johnson、Marijuán、Pisonero 的两篇谱论文，不以未核对的部分作排除依据。E 的判断只涉及表中窄命题，未查全的交叉方向列 F。公开检索会遗漏其他语言、异名、未索引版本、闭源和未公开的稿件。没有依据将下文视为系统综述、穷尽性检索、同行评议或对各外部证明的形式化核验。

<a name="history"></a>

## 分题笔记与早期检索记录

下列记录按原有主题保留。关于单指数、双指数、整数偏移、Bessel 和段数方向的更新见[卷积对照](#conv)、[参考族](#references)和[同期拆分稿](#parts)。对于无法重新取得的文件，仅保留历史标识。

第一部分核对日期为 2026 年 12 月 12 日，第二个模式限定为 $0^a1^b$，$a,b\ge1$。文末另列多模式研究的参考依据和适用范围。

## 核对的是哪条命题

令 $p=a+b-2$，$C_{-1}=1,\ C_0=p+1,\ C_{k+1}=pC_k+C_{k-1}$。在固定末位为 1 的串上，令 $b_{n,k}$ 记录两种模式 $10$ 与 $0^a1^b$ 合计出现 $k$ 次的串数。核心问题是对每个有限长度和全部内点证明

$$
C_k^2(k+1)b_{n,k-1}b_{n,k+1}
< k C_{k-1}C_{k+1}b_{n,k}^2.
$$

这等价于 $k!b_{n,k}/C_k$ 严格对数凹，也就是相对于参考序列 $C_k/k!$ 的严格对数凹。结合 $C_k^2-C_{k-1}C_{k+1}=(-1)^kp$，可得到[逐列界与任意截断公式](任意长度的最优常数.md)。普通对数凹和固定列极限分别缺少归一化因子和对所有有限长度的方向控制。

## 计数有明确先例

[Inoue 与 Aki（2005），命题 2.2、2.3 及式 (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=5) 给出了多种阈值游程计数的联合生成函数。下面说明如何接到本题。

取 $m=a+b\ge3$。按[块长计数](计数模型.md)先把第二个模式换成 $0^{m-1}1$。对全部长为 $N$ 的二进制串，令 $P_N(u,v)$ 为按零游程总数和长度至少 $m-1$ 的零游程数标记的计数多项式。把 0 当作成功，在公平模型下对 Type II 取阈值 $1,m-1$，将概率生成函数乘 $2^N$ 即得 $P_N$。

对本题长为 $n\ge2$ 的串，删除末位 1。原串的第二个模式次数等于余串的长零游程数。若首位为 1，则每个零游程都贡献一次 $10$；若首位为 0，则少一次。于是，另用 $w$ 标记首位为 1 的事件，联合计数多项式为

$$
wP_{n-2}(u,v)+u^{-1}\big(P_{n-1}(u,v)-P_{n-2}(u,v)\big).
$$

取 $w=1,\ u=v=t$ 即得所需分布。$n=1$ 单独给出常数 1。这一归约说明计数本身已在已有游程理论的覆盖范围内。

[Bassino、Clément 与 Nicodème，第 4.3 节](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=10) 的多模式簇方法也能处理重叠计数。两个模式各自都没有非空真前后缀重合，彼此在两个方向各有一位重合。末位条件仍需处理。[Amdeberhan、Chen、Moll 与 Sagan](https://arxiv.org/abs/1306.6511) 给出广义 Fibonacci 多项式的 Euler–Cassini 恒等式。这里不主张通用游程计数、铺砖递推或 Cassini 恒等式的优先权。

## 三位特例及相关工作

- [Elizalde、Rivera Jr. 与 Zhuang，定理 3.5、引理 3.6](https://arxiv.org/html/2408.15111v1#S3.SS3) 给出 $10,011$ 与排列大下降数的联系及生成函数。
- [Zeng 的手稿](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex) 研究固定部分事件条件下的局部不等式。该条件与整行归一化不同。
- FlareZ123/sniper 已有三位情形的[全长普通严格对数凹](https://github.com/FlareZ123/sniper/blob/733c4cc7a00182540f02c6fa315406fce43f4a97/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)与[固定列渐近式](https://github.com/FlareZ123/sniper/blob/733c4cc7a00182540f02c6fa315406fce43f4a97/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)。其[游程与实根分析](https://github.com/FlareZ123/sniper/blob/733c4cc7a00182540f02c6fa315406fce43f4a97/problems/erz-big-descents/im-results/run-real-rooted-agent14.md)中一般参数的单模式结果与同时统计 $10$ 的模型需区分。
- 早期端点稿的公开链接现已无法读取。历史标识、可取得的两个后续版本及其实际问题见[右端距离对照](#rays)。
- 本仓库[此前的 Lean 证明](https://github.com/sunke251127-debug/solved-math-problems/blob/5068492e5faf16bf42d5312f96e1bd723774c376/problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean)已给出三位情形任意截断的下确界。这次还从原带权估计推出并[形式化偶数列的严格极限界](../Lean/Patterns/EvenLimitBound.lean)。

<a name="schubr"></a>

## 带参数的三位模型怎样对照

[Scott Schubr，2026 年 12 月 8 日版本](https://research.luminaryoddities.org/big-descent-log-concavity-pattern-avoiding-permutations/v/1)也证明了回避 $123,132$ 的排列大下降数的普通严格对数凹性，并证明了一个关于 $z\in[0,1]$ 的推广。按其[论文源码](https://research.luminaryoddities.org/LO-2026-0468/v/1/files/ERZ_Big_Descent_Log_Concavity_package.zip)中定义 $F_k$ 的二项式和，写
$$
 F_{n,k}(z)=\sum_r\binom{k+2-r}r\binom{n-k-2+r}{k}z^r .
$$
负上标对应项取零。这里的 $r$ 还包含一个首位条件。用本仓库[四方向模型](density.md)中 $p=1$、额外模式 $011$ 的计数，对 $n\ge2$ 有
$$
 F_{n,k}(z)=b^{\rm I}_{n,k}(z)+(z-1)b^{\rm III}_{n-1,k}(z)
 =\sum_{\substack{w_n=1\\N_{10}(w)+N_{011}(w)=k}}
 z^{N_{011}(w)+\mathbf 1_{\{w_1=1\}}}.
$$

第一式可由生成函数核实。取 $T_0=1,\ T_1=x,\ T_{i+2}=xT_{i+1}+zx T_i$。三项 $F_{n,k},b^{\rm I}_{n,k},b^{\rm III}_{n-1,k}$ 按串长求和后，去掉公共因子 $x^k/(1-x)^{k+1}$，依次剩 $T_{k+2},x(T_{k+1}+T_k),xT_k$。这里把第一项按二项式展开，其余用[两根展开前的递推](density-shape.md)。$k=0,n\ge2$ 也可直接核对，$F_{n,0}=1+z$，$b^{\rm I}_{n,0}=2$。第二式是因为首末位都为 1 时 $N_{10}=N_{01}$，删去首位 1 保留 $01,011$ 的计数。于是 Schubr 的 $z=1$ 确实覆盖原题的普通严格对数凹性，带权时还多一个首位因子。[小串核对](verify_envelope.py)逐串验证这个换算。

## 检索范围与结论

核对了公开论文、预印本和 GitHub 证明稿。检索词涉及 consecutive binary patterns、joint run counts、runs of length at least、relative log-concavity、ultra log-concavity、big descents、Fibonacci/Cassini，以及具体模式和常数。按游程、连续因子、归一化和截断公式分别比对。[子序列模式](https://arxiv.org/abs/2306.07870)允许跳位，不能直接替换这里的连续因子。

在核对的资料中，尚未找到覆盖全部 $m\ge4$ 和所有有限支撑位置的上述归一化严格不等式或等价结果。值得单独报告的是这个有限长度估计及其推出的统一截断常数。固定列的极限可以从已有计数工具推导，单独给出它不足以确定下确界。检索无法排除异名表述、尚未索引的论文、未公开手稿或更一般定理的推论。


## 多模式扩展的补充核对

2026 年 12 月 16 日补查。除上述检索外，还检查了同时命中、截短游程、矩阵的符号周期、局部极限、相邻系数比、大幂系数及阶乘加权对数凹性等文献。这里区分可直接使用的通用工具和本目录中需要独立证明的计数不等式。

| 方向 | 已有依据 | 本目录中进一步论证的内容 |
|---|---|---|
| 多种计数与自动机 | 上述联合游程和簇方法。[Kiefer 的加权自动机讲义](https://arxiv.org/pdf/2009.01217#page=4)讨论有限维等价判据 | [特定方向的替换分类](equivalence.md)、[按游程数的有限检验](run-criterion.md)和[固定列最优值](fixed-column.md) |
| 归一化与列比较 | 广义 Fibonacci 的 Cassini 恒等式。[Gurvits 对 Liggett 卷积定理的证明](https://arxiv.org/pdf/0804.1181#page=1)涉及归一化对数凹性 | [四方向和连续权重下全长的有限不等式](weighted-kernel.md)、[单次变号](weighted-transition.md)和截断常数 |
| 相邻系数与多极点 | [De Angelis](https://vdeangel.xula.edu/Publications/asy.pdf) 研究解析函数大幂系数、渐近展开和正性 | [保留次项的系数比估计](edge-expansion.md)、[嵌套三模式的有限最小值](triple-sharp.md)、[截断取整](triple-cutoffs.md)、[临界密度](triple-phase.md)和[任意长度链的最终严格性](chains.md)、[四至八个模式](chains-finite.md)和[任意长嵌套链的全长分类](chains-uniform.md) |
| 矩阵周期与极限 | [Bertoni 等（2006），定理 10](https://lonati.di.unimi.it/lavori/tocs05.pdf#page=10)给出符号周期与谱半径的关系，[定理 15 的 T2，式 (19)](https://lonati.di.unimi.it/lavori/tocs05.pdf#page=19)在本原有理级数的幂模型中已出现依余数类而变的因子。主项近似不足以在相邻三项相消后直接判断符号。。[Goldwurm 与 Vignati](https://arxiv.org/abs/2306.07877) 研究本原有理模型的主特征值和大偏差 | [倾斜后所有余数类的振幅与相邻比值](bulk-laws.md)，以及单位权重下只用一个有限行的整除判据 |

**截短游程。** 在 [Inoue 与 Aki 的联合游程分布](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=5)中，取 Type II 和全部阈值 $1,\ldots,q$，各变量都设为同一个得分变量。这样每段长度 $\ell$ 的零游程给出 $\min(\ell,q)$ 分，直接覆盖全长分类的模型 III。由超对数凹性推出 Poisson 集中界也是已有定理，见 [Aravinda、Marsiglietti 与 Melbourne](https://arxiv.org/pdf/2104.05054)。按截短游程、各阈值的联合计数和相对于 Poisson 的对数凹性补查时，尚未找到对这些分布给出 $q=1$ 或 $q\ge4$ 全长分类及四种端点下锐截断值的证明。

本次查阅的材料中没有找到同时给出上述具体模型的锐常数、任意截断取等位置和权重分界的现成证明。对于一般矩阵的判据，已有工作已经涵盖周期和局部极限方法，单行整除检验还要使用二进制后缀矩阵在单位权重下的秩。上述核对无法确认全球首次发现。各文的数学结论依赖文内证明和核验代码，不依赖检索结论。

## 独立和的卷积与总分截断

普通对数凹列的卷积和相对于 Poisson 的超对数凹列的卷积都是经典结论，见 [Saumard 与 Wellner 定理 4.1](https://arxiv.org/pdf/1404.5886#page=21)。它们对应无偏移的 $c=0,1$。[Wang 与 Yeh 命题 2.4、定理 2.5](https://arxiv.org/pdf/math/0504164#page=6)的双重 LC 正性给出了用对称区间和逐系数比较证明保持性的框架。[卷积证明](convolution.md)在此基础上处理 $0\le c\le1$ 的全部中间值与可相加的实偏移。主要步骤是构造具有两个坐标单调性的递推数组，并保留两个边界补偿项。

同均值下相对对数凹推出凸序，可参见 [Marsiglietti 与 Melbourne 定理 2.3 及其中对 Whitt 的引述](https://arxiv.org/pdf/2205.08293#page=5)。[总分分析](sums.md)将它用于单串与固定列极限的比较，另行证明方差损失下界、不同长度和条数下的统一傅里叶估计、同组均值的严格改进以及最优条数的取整规则。

另以 double LC-positivity、convolution closure、relative log-concavity、interpolation、Poisson、generalized Pascal triangles、binary pattern sums 和相邻系数渐近等词组交叉检索。所查资料中未找到含上述连续常数及实偏移的同一逐系数不等式，也未找到允许任意条数和长度的这些总分最优值。此处只记录已核对的来源和独立推导，不作首创断言。

## 双端卷积、局部余量与二项式幂

对容量 $M$ 的有限行除以 $\binom Mi$ 后对数凹，这一性质在卷积下封闭，容量相加。它是 Liggett 的有限阶超对数凹定理，见 [Gurvits 定理 1.1](https://arxiv.org/pdf/0804.1181#page=1) 的混合体积证明。对于给定参考测度，[Marsiglietti 与 Melbourne 推论 3.2](https://arxiv.org/pdf/2004.12005#page=10)已把卷积封闭性化成对数仿射分布的检验。[高维超对数凹性的卷积定理 E.9](https://arxiv.org/pdf/2609.23994#page=83)也提供了相关背景。这些已有结果及局部化思路不列为这里的贡献。

本仓库[局部不等式](local-convolution.md)在固定总分处分别使用上下相邻两行的实际拆分概率，给出平方余量及分量达到满分时的边界项。[双端定理](power-convolution.md)允许两端分别使用非增的距离函数，并证明两个阶乘幂的完整参数范围。两个指数相等时给出任意实数幂的二项式归一化判据。该证明对标量卷积成立。双端加强式在一般情形不能逐系数成立。

本段早期检索未纳入 Liu 引理 A.1，修订判断见[幂次与标量结论的对照](#conv)。当时交叉使用了 finite order ultra log-concavity、Liggett convolution、fractional binomial powers、relative log-concavity、power weights、COM-binomial、local curvature、discrete localization 和 harmonic mean 等词。在已核对的资料中没有找到上述同一双行余量公式或同一双指数分类。这项检索不能排除其他名称下的等价结果。

## 条数上限和不等长的极值

[限制条数的分析](sums-budget.md)使用同均值下的方差比较、凹上界、傅里叶反演和解析隐函数定理。这些一般方法不作为新发现。固定长度比时，二项卷积计算仍可沿用已有的特征根表示。这里另证允许每个长度独立变化后，I、III 的最优组合只须比较等长与一条较长，给出转折的平方根项及常数项，并算出固定条数时的最优比例和三阶系数。

当允许 $10$ 配下降模式时，[IV 的条数分类](sums-budget-iv.md)还需在平均分很高时比较指数小的差距。特别是[两条串的例外](sums-budget-pair.md)，长度比和两个权重共同决定三个指数底数，选择异权可使最小底数上界严格优于任何同权选择。

补查了 Fibonacci binomial convolution、Turán inequalities for products、relative log-concavity、exponential tilting、coefficient ratios 和带有个数限制的方差优化。未在已核对的材料中找到同一条数限制下的精确降维与转折公式。这项检索不排除其他表述下的等价结论。

## 两条等长串与奇偶分界

[Fibonacci 型二项卷积的语法构造，Liang、Yang 与 Zhang](https://www.mdpi.com/2227-7390/14/20/3690)讨论二项卷积和多因子推广。[Adegoke 的预印本](https://arxiv.org/abs/2507.04179)讨论二项卷积与二项变换的关系，并应用到 Fibonacci 数等数列。固定列首项出现二项卷积、两个特征根的幂展开，以及利用二项式定理求卷积，都属于已有方法。对于单位权重的两条串，固定列极限的分子可由这些基础恒等式计算。

本目录[另行证明](sums-critical.md)相邻三项行列式的符号、临界条件 $4z>3p^2$ 在二进制串模型中的作用、各奇数列的临界权重，以及第 7、9 列在所有有限长度上的转折。[固定组合](sums-fixed.md)将各符号项按指数绝对值合并，并用有限长度的方差损失确定唯一转折。[条数不限时的最优性](sums-even.md)还要证明，接近最优且低于 1 的组合在同均值替换后至多保留两个大分量。此步不能直接由二项卷积的闭式得到。

补查涉及 Fibonacci-type binomial convolution、Turán inequalities、Lucas numbers、ultra log-concavity、binary words、连续模式组合和具体转折长度。已核对的材料中未见这些有限长度转折或任意条数下的同一优化结论。此判断仅限上面列出的检索范围。

## 固定行的最小列和临界权重

[Flajolet 与 Sedgewick 的《Analytic Combinatorics》第八章](https://sedgewick.io/books/analytic-combinatorics/)介绍鞍点法。[Hwang 的局部大偏差定理](https://doi.org/10.1214/aoap/1027961038)处理组合分布的局部渐近。[固定列的既有工作](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)已给出了原 Fibonacci 行的左端渐近。鞍点展开、用几何级数证明无理旋转的均匀分布、判别式消元和不可约性检验本身都是通用方法。

本目录[固定行的选列问题](row-profile.md)要求在分数随长度增长时比较局部比值。为此[一致估计](row-saddle.md)在两个端点分别保留指数小的交替项和固定右边距的首项。由同一个有理函数的导数得到四个方向共用的 14 次临界权重，并在[有限阈值的二阶项](row-critical.md)保留到最近整数的距离。这一步影响可出现反向上升的全部间隔。另有 [IV 型五个小截断](switches-finite.md)的首次换列和单调阈值，所比较的是指定的两列。

原模型的[永久换列长度](fibonacci-rows.md)还需要相邻列之差的二阶系数。取整时用二次无理数离整数的显式下界控制省略项。为排除临时换列，[短行证明](fibonacci-middle.md)另用两个根的留数和与同一半径下的四个积分。[Gauss 求积公式](https://dlmf.nist.gov/3.5#v)及误差理论是标准工具。补查了首项组合 `26, 77, 329, 1690, 9339` 及其与 Fibonacci、对数凹性和模式计数的联系，未在所查材料中找到这一整数公式。

检索覆盖原问题及二进制模式重叠计数、triangular arrays、局部比值、加权对数凹、saddle point、近似临界数值和已知排列编码。在核对的材料中没有找到相同的选列规则和临界公式。检索不能排除其他命名或等价表述下的先行结果。

## 额外模式的长度随串长变化

[Subsequence frequency in binary words](https://arxiv.org/abs/2306.07870)也按出现次数分组，涉及支撑缺口、单峰和对数凹。该文计数子序列，允许跳过位置。本目录只计连续命中，还固定末位和基础模式。按模式长度分类前必须区分这两种计数。

[大幂系数的经典鞍点展开](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603)是[一致估计](length-saddle.md)采用的方法背景。这里底函数随长度变化，还需控制低分端的指数小交替项和相邻比值的差分。补查了不同长度二进制模式、游程、连续模式计数的局部对数凹性和高次幂分布的移动极值。所查材料没有给出同一[长度 27 分界](length-profile.md)或[双参数三候选定理](length-growing.md)。这项核对不构成首创性证明。

## 同时改变额外模式长度与命中权重

[Elizalde、Rivera 与 Zhuang](https://link.springer.com/article/10.1007/s00026-026-00805-1)已经给出原 $10,011$ 统计与大下降的关系。把模式长度和权重一起作为自由参数，再问全体单串共有的最优常数，引出了[参数区间](parameter-window.md)上的一至两点规则。$p=1$ 的低分情形必须考虑内部权重 $2/3$。

[无长度上限的 IV 型](open-length.md)进一步在每个固定串长中选择额外模式。第 3 节用的 [Prékopa 边缘化定理](https://arxiv.org/pdf/1404.5886#page=13)是已知工具。这里用它控制同阶增长时的极限比值，再比较离散长度引起的两项损失。结论包括三条临界线、最坏长度的幂次、整数换长点及最近整数法的误判次数。原统计的固定列渐近本身不包含这个优化问题。

补查了大下降的二进制串编码、连续模式计数、游程分布、Fibonacci 多项式的 Turán 型比值和变动模式长度的极值问题。核对的材料中未见相同参数规则和长度增长公式。这个判断只限已检索材料，不构成优先权证明。

## 加权有序拆分的二维不等式

[按段数计数](compositions.md)采用的模型有直接先例。[Heim 与 Neuhauser 的论文](https://publications.rwth-aachen.de/record/1011737/files/1011737.pdf?version=1#page=5)用有序拆分表示算术函数多项式的系数。在其假设下取 $h=1$，递推直接给出 $[x^n]\left(\sum m_i x^i\right)^s$。他们也研究超对数凹性，参见[第 4 节](https://publications.rwth-aachen.de/record/1011737/files/1011737.pdf?version=1#page=8)。本文把段数从 1 开始，以 $\binom{n-1}{s-1}$ 归一化，并让总长与段数同时变化。卷积保持普通对数凹性是经典结果，见 [Johnson 与 Goldschmidt](https://www.numdam.org/item/10.1051/ps%3A2006008.pdf#page=2)。

另有一个概率解释。若 $f_j=m_{j+1}$ 是对数凹概率质量函数，则 $E(s,e)=f^{*s}(e)/\binom{s+e-1}{e}$。固定 $s$ 时的长度比较表示 $f^{*s}$ 相对于形状参数 $s$ 的负二项分布对数凹。任一固定成功概率给出相同的比较，几何因子在两侧抵消。[Yu (2010) 的式 (2.9)](https://arxiv.org/pdf/1010.2043#page=8)询问哪些条件能保持相对对数凹次序。这里得到几何参考分布和同一对数凹律的卷积幂所对应的情形。该文定理 11 把负二项分布放在比较的另一侧。这里没有解决任意两对分布的问题。

补查的关键词包括加权有序拆分、普通偏 Bell 多项式、更新次数、卷积幂的相对对数凹性和算术函数多项式。早期检索未识别矩形比较及局部等号的同期结果。现已按[定理 1.1 的换元](#parts)修订。此记录区分已有模型和待进一步核实的贡献，不主张绝对优先权。

## 相对对数凹的卷积判别

[单参数判别](tilts.md)处理任意正的有限参考 $F,G,H$。问题来自 [Yu (2010) 式 (2.9)](https://arxiv.org/pdf/1010.2043#page=8)，其中输出参考取 $F*G$。对固定参考，普通对数凹和二项参考下的卷积封闭已有经典结果。等比权重上的极值化简也有直接来源。[Marsiglietti 与 Melbourne 的定理 3.1](https://arxiv.org/pdf/2004.12005#page=9)给出四函数方法，[推论 3.2](https://arxiv.org/pdf/2004.12005#page=10)应用于同一参考下的卷积。对两个输入分别使用该方法就可比较不同参考。等比乘数的正支撑允许是任意子区间，合并共同公比并不会消除这两个区间的选择。

这里进一步证明，在两向相邻比凸性下，逐列最佳界只需用两个**完整区间**和一个正实参数检验。证明利用最大点两侧不同的端点变化，并控制解除严格凸性时整条正半轴上的误差。另由保持性推出条件均值线性和相反次数的卷积幂相等。线性回归到生成函数的换算是标准代数步骤。Lean 自行证明从取极值到解除截断的各步。检索同时涵盖 relative log-concavity、convolution、localization、log-affine sequences、convex adjacent ratios 和 conditional means。已核对资料中没有找到同一去截断定理。这里不声称绝对优先，也未把凸性假设说成必要条件。

## 无限延拓与离散 Bessel 参考

[分类定理](bessel.md)采用 $B_i(a,t)=t^i/(i!(a)_i)$。归一后的分布见 [Yuan 与 Kalbfleisch (2000)](https://www.ism.ac.jp/editsec/aism/52/438.html)。在 $z\ne1$ 时，按[归一化更正](#correction)，文中的 $V_j(z)$ 可写成 $((1-z)/2)^j$ 乘以在 $(1+z)/(1-z)$ 处取值的首一 Jacobi 多项式，参数均为 $a-1$。这一点可与 [NIST DLMF 18.5.8](https://dlmf.nist.gov/18.5.E8) 的二项和及[经典递推](https://dlmf.nist.gov/18.9#i)对照。单调递推系数与 Turán 不等式的联系见 [Krasikov 的推论 1](https://arxiv.org/pdf/1101.3204#page=9)及[对称情形的说明](https://arxiv.org/pdf/1101.3204#page=11)。非严格单调和临界常系数也已由 [Krasikov（2004）定理 4、式 (14)](https://arxiv.org/pdf/math/0401299#page=4)覆盖。Poisson 边界是已知的超对数凹卷积封闭，参见 [Yu 的定理 2](https://arxiv.org/pdf/1010.2043#page=4)。

补查词包括 discrete Bessel distribution、relative log-concavity、quadratic death rates、convolution closure、Jacobi、Gegenbauer、Turán 和 shifted factorials。需要区分权重对应的全区间等比检验与所有相对对数凹输入的保持性。已核对的资料没有给出同一有限延拓论证和双参考分类。本文的主张限于写明的参考和卷积命题，不把分布名称、正交多项式递推或传统 Turán 方法列作原创结果。

## 两条独立串分别统计一个转移

[两串定理](parity.md)的基本行是二项式系数的奇部或偶部。这两种行以及它们的卷积具有实根性，可以从经典 Pólya 频率序列理论推出。具体地，分别在二项式系数的 Toeplitz 矩阵中取行 $2i+u$ 和列 $2j$，所有子式仍非负，再对生成多项式取乘积。有限非负序列的实根刻画见 [Brändén 综述，定理 1.3 之后](https://arxiv.org/pdf/1410.6601#page=4)。因此普通对数凹以及由实根性得到的 Newton 界都有经典依据。单串计数、等比参数的奇偶分解也有直接的二项式解释。

大截断出现的方程 $y\tanh(y/2)=2$ 在其他问题里已知。例如 [Reeb 与 Wolf，注 9](https://arxiv.org/pdf/1304.0036#page=8) 的方程取维数 2，再令 $r=(1+e^y)^{-1}$ 就得到它。本文使用的是这一根在两条串的最坏长度比及最优常数一阶项中的具体系数。

另查了 even/odd binomial coefficients、independent binary words、crossings、number of runs、convolution、ultra log-concavity、Turán 和 parity sections。已核对资料中未见同时给出对两个自由串长的逐列精确上确界、任意总分截断的严格递增性、所有逼近序列的充要条件及其大截断系数的同一结论。这个范围的核对不能证明绝对首创。

## 四位额外模式的复根与系数比较

复根谱满足 Newton 不等式的条件已有专门研究。Johnson、Marijuán 与 Pisonero 研究了 [Newton 谱](https://doi.org/10.1016/j.laa.2009.01.019)，还讨论了[添加实数或共轭对及平移的影响](https://doi.org/10.1016/j.laa.2010.06.009)。将一个二次因子按三阶归一化，可视为给相应的两个参数再添一个零。不同阶超对数凹列在卷积下的封闭性也有既有来源，见[卷积文献对照](convolution.md)。

[本题的四位证明](weighted-four.md)用递推式和根的实部总和控制每一对共轭根，由此得到整行的具体阶数 $N-2r+\lfloor3(r+\epsilon)/2\rfloor$。再由三个同时保持的系数序关系和前三项平均值控制有限长度的 Cassini 修正。查了二进制串中 $10,0011$ 的重叠计数、带权游程、Pell 递推、共轭根与有限阶 Newton 不等式。在核对的来源中未见同一组 12 个模式、全部实权重、任意截断和两种缩放的严格有限界及其精确最优值。这个判断局限于已查资料。

## 长度与分数的二阶子式

二阶全正性与似然比序的关系见 [Dümbgen 与 Mösching](https://arxiv.org/abs/2209.07868)。对非负矩阵逐行除以行和不改变二阶子式的符号。[Chen、Liang 与 Wang](https://arxiv.org/abs/1601.05637) 给出了 Riordan 阵列全正性的充分条件。普通 Fibonacci 多项式的零点早有显式公式，可参见 [Wang 与 He 的文献回顾](https://www.fq.math.ca/Papers1/42-4/quartwang04_2004.pdf#page=1)。本题路径多项式满足 $x^j Q_j(x^{-2})=F_{j+1}(x)$，这里用该文 $F_n(x)$ 的记号。

[本题的结论](dimer.md)比较逐项除以 $\binom{2(n+1-\epsilon)-d-1}{k}^{\alpha}$ 之后的四个字面计数矩阵。这种归一化同时依赖行与列。证明给出每对列和每个长度尾部的临界指数、等号支撑条件、临界比值上确界，以及一族三阶反例的权重阈值。另有全体正列的严格插入余量。检索了连续模式、阈值游程、长度与命中数的似然比序、Riordan 阵列、二项式归一化和铺砖多项式等相关工作，未在已核对的来源中找到这组结论。标准次序、路径分解和计数工具各有先例，检索结果不能单独确立优先权。

## 四方向的全长形式化

[四方向的加权结论](weighted-kernel.md)已有本项目的分段解析证明及独立整数证书。[全长证明](uniform.md)进一步把任意模式长度的逐列严格不等式与精确下确界接到字面串定义。具体推导以长度方向的二阶子式控制带权 Cassini 差，再用两个单块延迟的对称平均控制短串。最后只在三个最短延迟上检查 4,379 个整系数一元多项式，由 Lean 内核计算每个多项式在整个区间上的下界。原有 Bernstein 表和浮点计算都不进入形式化证明。

另外，跨四个方向、模式长度下限 $P+2$ 和权重上限 $u$ 的共同常数 $\frac23(1-2u/P^2)$、固定模型达到该下确界的条件以及取等与反转的分类，由逐列最优性与第一列公式直接推出。这里区分原项目已有的数学结论、新的证明步骤及其推论。上述文献对照只涉及已核对的来源，形式化本身无法确定优先权。

## 嵌套模式的正权重与四模式相切

[Holst 与 Konstantopoulos](https://arxiv.org/abs/1407.6831) 给出游程统计量联合分布的一般递推。代表链的计分和额外命中权重可用游程长度与游程数表示。一般游程分解和相邻系数的鞍点估计都有先例。极限分布使用标准的 [Weyl 判据](https://terrytao.wordpress.com/wp-content/uploads/2009/01/whatsnew.pdf#page=29)，素数取值的提升使用 [Hensel 引理](https://math.mit.edu/classes/18.785/2018fa/LectureNotes9.pdf#page=5)。

本项目的[三模式分析](triple-phase.md)给出 $0<z\le1$ 的低列阈值。[原链长证明](chains.md)给出 $q\ge4,\ 0<z\le1$ 的最终严格性。[正权重分类](weighted-caps.md)补齐任意固定 $z>0$，并区分充分大的分数和充分长的整行。[四模式的推导](cap-window.md)给出内部相切、有限修正、整数波动与唯一最坏长度。这里的 $\sqrt n$ 来自二次极小值与严格负的一级修正。判定这个符号需要边界振幅。另用同一临界权重的负实共轭排除平局。

补查了成功游程联合分布、截短游程、连续重叠模式、阶乘加权对数凹性、相邻系数与临界权重。已核对的文献中未见这一组具体分界和临界结论。检索覆盖有限，其他表述下是否已有等价推论仍值得核实。

## 双模式的任意正权重

[Elizalde、Rivera 与 Zhuang 的定理 3.5 和引理 3.6](https://link.springer.com/article/10.1007/s00026-026-00805-1)包含原始两模式及其生成函数。[Amdeberhan、Chen、Moll 与 Sagan 第 4 节](https://users.math.msu.edu/users/bsagan/Papers/Old/GfpAoc.pdf#page=14)讨论广义 Fibonacci 多项式的 Euler–Cassini 恒等式。二阶递推的质量行列式呈几何交替有经典依据。这里也不将“初值选成特征向量时第二特征根消失”列为新的递推理论。

[这次扩展](positive-pairs.md)考察额外命中权重超过 1 后，哪些固定列给出最小极限，以及何时每一充分长的行普通严格对数凹。具体步骤包括奇偶两支不同的质量增长估计、四列上限与确需第四列的例子、方向相关的一次和三次阈值，以及临界处的有限长度修正。在长度为三的额外模式上，还证明了质量行列式消失时的全长严格性。这里用到的有限行行列式不等式还含有二项式测试函数。

以重叠模式联合分布、广义 Fibonacci 递推、带权游程和对数凹性为线索补查，核对到的工作未直接给出上述整组结论。这一检索不能排除别的计分方式或递推记号下已有等价命题。

## 长度 16 的分界与有限最小点

[Flajolet 与 Sedgewick 的大幂法](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603)是鞍点展开的标准出处。[Zhang（2022）](https://link.springer.com/article/10.1007/s40993-022-00370-5)研究幂级数的大幂中相邻系数的对数凹性。本仓库[有限最小点的分类](density.md)固定系数次数、改变幂次，比较四种边界振幅下的缩放间隙。这里单独论证的部分是哪个额外长度允许内点低于 1、临界权重的全长度排序，以及取整后何时仍由首个保留分数决定。大幂法、二次特征根和生成函数的一般原理均为已有工具。检索没有提供对这些具体阈值的独立优先权证明。

## 指定间隙之后允许的最大权重

[Johnson、Kontoyiannis 与 Madiman](https://arxiv.org/abs/0912.0581)讨论复合 Poisson 分布的对数凹性。跳跃取 1、2 时，概率正比于 $\exp(at+t^2)$ 的系数。普通相邻项的条件是 $a^2\ge2$。本仓库[三位模式的临界权重](hermite.md)用步长 3 的行列式，还比较带线性边界因子的系数，两个危险余量分别为 7、20。

对[任意固定额外长度](activity.md)，给定目标和分数截断后同时约束所有串长。增长权重使两个特征根的模比趋于 1，故需控制带相反奇偶符号的一项。[两根积分](activity-saddle.md)由此求临界权重和首次取等位置。上述大幂估计和复合 Poisson 分布提供了工具和比较对象。现有检索未能确认有工作直接证明这里的全部阈值，也不足以断言这些结论具有发表优先权。

## 跨方向和跨模式长度的联合极值

2026 年 12 月 17 日补查。原始对应关系见 [Elizalde、Rivera Jr. 与 Zhuang 的第 3 节](https://link.springer.com/article/10.1007/s00026-026-00805-1)，另见[上面的 Schubr 参数对照](#schubr)。[Zhang 的大幂系数研究](https://arxiv.org/abs/2203.12008)讨论同一幂次下相邻次数的系数。本项目在相同次数 $n$ 下比较相邻幂次，模式长度与权重也可变。

本仓库已有[固定一个模式时的两列定理](uniform.md)和[只考虑方向 IV 的偶数截断定理](open-length.md)，三个小截断及其切换点在后一页已经出现。[联合极值](envelope-exact.md)的新增部分是任意非负权重下把四个方向的固定列极限归约到同一对候选，并在 $0\le z\le1$ 得出跨长度的全长最优界。[连续长度证明](envelope-shape.md)对每个正目标证明最低点唯一及相邻整数的切换次序。[有限串证明](envelope-finite.md)把模式长度、权重、分数和目标间隙同时变化的情形归约到两个有限分支和一个列极限约束。

本次对照了排列大下降数、连续二进制模式、带权游程、对数凹性与大幂系数等资料。所核对的来源中没有找到直接给出上述联合极值分类的结果。这个检索范围不足以证明发表优先权。

[任意截断的严格对数凹判据](envelope-low.md)用到[已有的铺砖分解与斜率次序](dimer.md)，将斜率中的 $1/2$ 放宽到 $1/4$，同时逐项控制斜率大小。两种条件在卷积下合并后，给出一个可与 Cassini 余项比较的显式余量。该论证和四格、六格组合的整数证书支持 $0\le z\le9/2$ 上的判据。路径分解、Newton 不等式与二项式基底的前向差分是通用工具。

[任意截断的有限归约](envelope-effective.md)使用实闭域的有效量词消去，见 [Basu 的综述第 2.1 节](https://arxiv.org/pdf/1409.1534#page=5)。关键是先给出可计算的大列截断，再用分片二项多项式排除无界的额外长度，最后只留一个整数变量。实量词消去本身不能把所有整数串长一次性消去。[紧区间上的无穷次切换](envelope-steps.md)说明最优值函数甚至可以不是半代数函数。
