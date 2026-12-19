# 候选成果与先行方法的逐组对照

[English](review.md) · [精确命题、分类及 Lean 范围](../../../CONTRIBUTIONS.zh-CN.md#section-review) · [核查范围与复算](#scope) · [检索式](review-queries.tsv)

**2026 年 12 月 19 日。** 本页给出[被核查版本](https://github.com/sunke251127-debug/solved-math-problems/tree/032f95fa57a3d55d0fc14cdac2d12e95c270fd0d)中 48 条记录的复核依据。编号链接到完整假设及证明。建议先看[四次根处的充分性](#r1)、[全局与单列切换](#r2)、[单侧与双侧去截断](#r3)和[单行判据与渐近展开](#r4)。

以下计算用于说明先行方法可以推到哪里，不另行主张这些推导的优先权或 Lean 验证。各组采用对应证明的记号。串问题统计末位为 1 的二进制串中可重叠的命中。每次额外命中的权重为 $z$，得分为 $k$，$b_{n,k}$ 为长度 $n$ 的相应权重和。对正支撑中心记 $G=(k+1)(1-b_{n,k-1}b_{n,k+1}/b_{n,k}^2)$。截断保留中心 $k\ge K$ 及原来的两个邻项。方向、偏移与最短模式长度见[贡献表](../../../CONTRIBUTIONS.zh-CN.md)。

<a name="r1"></a>

## 1. 跨长度统一极值

相关记录 [03](../../../CONTRIBUTIONS.zh-CN.md#endpoint) · [01](../../../CONTRIBUTIONS.zh-CN.md#limits) · [04](../../../CONTRIBUTIONS.zh-CN.md#low)

[Elizalde–Rivera Jr.–Zhuang 引理 3.6](https://arxiv.org/pdf/2408.15111v2#page=21)把特定排列类转成 10 与 011 的出现次数。[Inoue–Aki（2005）命题 2.2、2.3](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)提供按游程长度分类的生成函数。[Zhang（2022）定理 1.2](https://arxiv.org/pdf/2203.12008#page=2)控制固定幂次、相邻次数的系数，本题涉及相邻分数、相邻递推指标以及变化的权重。[Foundation-0 的有序拆分与双射研究记录](https://github.com/Foundation-0/math0/blob/094890e00ebb1d9e36f5997515c9a84f2126ab74/studies/erz26-big-descent-composition-bijection/README.md)写出了同一原题的二项式和，文档只报告普通对数凹的有限验证。[kpcpark 的原仓库说明](https://github.com/kpcpark/big-descents-real-rooted/blob/bfe4cde4e7b32bea00632372f8ba068dd31efd44/README.md)主要涉及猜想 4.4 和其他回避类，该仓库对本类列出七阶非实根例，并把对数凹问题单列为未处理。[另一个项目的 Schur 正性结果说明](https://github.com/1337isnot1337/solved-conjectures/blob/9d67d41e9e3e54498f6e611d092bc4e3291a7856/results/erz-big-descent-schur/README.md)针对的是猜想 4.9。核查到的这些陈述均未给出本组的全参数比较。

**把必要性算到下一项。** 为确定先行计数公式到底能给多少信息，本次直接取 IV 型 $10,100$、第 3 列。在 $n\ge7$ 时令 $C_{a,b}=\binom{n-a}b$，则

$$
b_2=C_{2,3}+z C_{1,3},\quad
b_3=C_{3,4}+2z C_{2,4},\quad
b_4=C_{4,5}+3z C_{3,5}+z^2 C_{2,5}.
$$

令 $t=1/n$，把该列极限记为 $g_3(z)$。在 $t=0$ 附近展开 $4(1-b_2b_4/b_3^2)=g_3(z)+A(z)t+B(z)t^2+O(t^3)$，直接相除得

$$
\begin{aligned}
g_3(z)&=\frac45\left(1-\frac{4z^3}{(1+2z)^2}\right),\\
A(z)&=\frac{-16(4z^4-10z^3-30z^2-16z-3)}{5(2z+1)^3},\\
B(z)&=\frac{-16(16z^5-132z^4-344z^3-329z^2-122z-19)}{5(2z+1)^4}.
\end{aligned}
$$

分子四次式只有一次正负号变化，在 $22/5$ 和 $9/2$ 处异号，故有唯一的正单根 $\zeta$。在根处 $A=0,A'<0,B>0$，最后一个符号由 $16\zeta<132$ 即得。故这一列在根处对充分长串从上方逼近，在根右边对充分长串从下方逼近。即使算到这一阶，仍未控制所有有限串和其他模式。

在联合极值问题中，$z>\zeta$ 时负修正项推翻 $P=1,K\in\{2,3\}$ 的两项公式。反方向需要[全参数证明](envelope-endpoint.md)。[精确核算](verify_review.py)把展开式乘回分母平方。清去 $(1+2z)^4$ 后三个系数恒等式关于权重的次数至多为 7，逐个比较 11 个不同整数点即可。

<a name="r2"></a>

## 2. 无界串长

相关记录 [08](../../../CONTRIBUTIONS.zh-CN.md#global) · [09](../../../CONTRIBUTIONS.zh-CN.md#accumulation) · [05](../../../CONTRIBUTIONS.zh-CN.md#switches) · [07](../../../CONTRIBUTIONS.zh-CN.md#effective) · [06](../../../CONTRIBUTIONS.zh-CN.md#subsets)

[8BitsOneByte 的相邻比值定理 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)与[同作者的间隔比值首定理](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)固定的是离支撑右端的距离 $d_n-k$，再改变长度或列间距，研究未缩放比值。前者计算峰位，后者允许相邻平局。这里例外列固定 $k=3$，变化的是每次额外命中的权重，且取四族全局极值。两者无法直接代换。[Basu §2.1 定理 2.1](https://arxiv.org/pdf/1409.1534#page=5)能处理实代数比较，未替代对整数串长的归约。`8BitsOneByte/big-descent-edges` 旧稿按原提交再次请求仍为 404，不能据另两篇排除其内容。

**无限次切换中可由局部展开得到多少。** 用上一节的解析函数 $H(t,z)$ 表示第 3 列。对 $s=t/(1+t)$，把相邻串长的差除以 $t-s$，所得函数在零点可去奇异，展开为 $A(z)+2B(z)t+O(t^2)$。隐函数定理给出平局点

$$
z(t)=\zeta-\frac{2B(\zeta)}{A'(\zeta)}t+O(t^2).
$$

由于 $z'(0)>0$，$z(1/n)$ 对大 $n$ 严格递减至 $\zeta$。相邻差商对 $z$ 的偏导在该邻域严格为负，故在相邻两个平局点之间，沿该列的大串长尾部先减后增。于是每个充分大的整数都依次成为尾部唯一最优串长。要升级成项目的结论，仍须证明每个其他模式、列和较早串长均无法抢先，且把起点落实到 283。附带的整数程序只验了 $z=9/2$ 时 283 严格优于 282 与 284。全范围依赖原证明。

[单列比较](envelope-steps.md)与[全局分离](envelope-separation.md)各有作用。[全权重共用表](global-activity.md)是存在性结论，只允许至多一个聚点，不能据此断言每个截断都有无穷次切换。

<a name="r3"></a>

## 3. 相对对数凹

相关记录 [30](../../../CONTRIBUTIONS.zh-CN.md#tilts) · [33](../../../CONTRIBUTIONS.zh-CN.md#bessel)

[Yu（2010）式 (2.9)](https://arxiv.org/pdf/1010.2043#page=8)讨论哪些参考分布对能使相对对数凹序在卷积下保持。[Marsiglietti–Melbourne](https://arxiv.org/pdf/2004.12005v4#page=9)的定理 3.1 可对两侧各用一次，但化简后仍含两个任意整数区间，见推论 3.2 后的实际截断。[Krasikov（2004）定理 4 和式 (14)](https://arxiv.org/pdf/math/0401299#page=4)适用于转换后的同参考等比检验。对任意相对对数凹输入作分类，还要处理两侧截断及不同参数的匹配。

**单侧情形是凸序的推论。** 由 [Yu（2010）定理 12](https://arxiv.org/pdf/1010.2043#page=9) 可以直接处理一侧为全区间等比乘数、另一侧为任意对数凹乘数的情形。以下推导由本次复核给出，原文定理本身讲的是凸序。

设 $F_i,G_j$ 分别在 $0,\ldots,m$ 和 $0,\ldots,n$ 为正，$m,n\ge1$，$1\le k<m+n$。设 $G$ 的正反比值列（含自然零端点）离散凸。把公共等比因子消去后可写 $g=G,\ f_i=F_i a_i$，其中 $a$ 对数凹且正支撑为区间。令 $h=f*G$，$P_j(t)=\sum_i F_i t^iG_{j-i}$。若 $h_k>0$，则

$$
\frac{h_{k-1}h_{k+1}}{h_k^2}
\ \le\ \sup_{t>0}\frac{P_{k-1}(t)P_{k+1}(t)}{P_k(t)^2}.
$$

先令 $a$ 全正。若有零端点，从正支撑两端向外接公比趋零的几何尾部即可逼近，取足够小的公比可保持对数凹。令 $I=[l,r]\cap\mathbb Z$，$l=\max(0,k-n),r=\min(m,k)$。取

$$
\mu_i=\frac{f_iG_{k-i}}{h_k},\qquad
\nu_i=\frac{F_it^i G_{k-i}}{P_k(t)}\qquad (i\in I).
$$

选择 $t>0$ 使两者均值相等。因为 $\nu$ 的均值关于 $\log t$ 的导数等于正方差，且两端极限为 $l,r$，这样的 $t$ 存在。比值 $w_i=\mu_i/\nu_i=(P_k(t)/h_k)a_it^{-i}$ 对数凹。由 Yu 定理 12，每个凸函数在 $\mu$ 下的平均不超过在 $\nu$ 下的平均。特别地，对两个端点的指示函数 $\max(0,l+1-i),\max(0,i-r+1)$ 应用此结论，得 $w_l,w_r\le1$。又 $\sum\nu_iw_i=1$。若 $w$ 非常数，区间内部必有一项大于 1。若恒为 1，因 $r>l$ 有至少两个相等项。两种情况下，由对数凹性，按同一公式向外延伸的 $w_{l-1},w_{r+1}$ 在存在时也至多为 1。

写 $p_j=G_{j-1}/G_j,\ s_j=G_{j+1}/G_j$，越界补零。直接换指标，

$$
\begin{aligned}
h_{k-1}/h_k&=\mathbb E_\mu p_{k-i}+\mathbf1_{\{k>n\}} f_{l-1}G_n/h_k,\\
h_{k+1}/h_k&=\mathbb E_\mu s_{k-i}+\mathbf1_{\{k<m\}} f_{r+1}G_0/h_k .
\end{aligned}
$$

两个期望可用 $\nu$ 替代而不减，两个额外项与对应参考项之比分别是 $w_{l-1},w_{r+1}$。故两式分别至多为 $P_{k-1}(t)/P_k(t)$ 与 $P_{k+1}(t)/P_k(t)$，相乘即证。

**为什么这还不能直接迭代。** 对 $G_j=\binom6j$，含自然零端点的两列比值都凸。若把支撑截为 $2,\ldots,6$，反向比值开头变成 $0,3/4,4/3$，二阶差 $-1/6$。第二个乘数任意截断后，刚才的期望比较可能失去前提。仓库第 30 项解决的双侧问题仍强于这个单侧推论。

**严格对数凹仍不足以去截断。** 两个有限参考都取 $F=(1,6/5,1)$，它严格对数凹。考察 $k=2$，设 $c=36/25$，$y=t+1/t\ge2$。全区间等比输入给出的比值为

$$
\frac{P_1(t)P_3(t)}{P_2(t)^2}=\frac{c(y+2)}{(y+c)^2}\le\frac{4c}{(2+c)^2}=\frac{900}{1849}.
$$

导数符号由 $c-y-4<0$ 决定。将第一输入换成集中于 1 的点质量，第二输入取原参考，三项为 $1,6/5,1$，比值 $25/36$ 更大。原参考正向比值含零端点时的二阶差为 $6/5-2(5/6)=-7/15$。这个例子说明严格对数凹本身仍不足以去截断。它是对仓库已有常数行反例的加强检验，不证明双向凸性必要，也不证明优先权。

对[双 Bessel 参考](bessel.md)，共同参考的门槛可从 $\beta_2-\beta_1=(2a-3)/(4(2a+1)(2a+3))$ 看出。Krasikov 恒等式和后续系数差控制等比检验。匹配条件由分数 2、3 的条件均值恒等式给出。转到任意相对对数凹输入仍需[双侧判别](tilts.md)和有限前缀的延拓。[精确核算](verify_review.py)还在 1,296 组有理数情形上分别检验了两个邻项。这里的另一条推导没有另行声称通过 Lean。

<a name="r4"></a>

## 4. 任意有限模式集

相关记录 [68](../../../CONTRIBUTIONS.zh-CN.md#bulk)

[Bertoni、Choffrut、Goldwurm、Lonati（2006）定理 10、15](https://lonati.di.unimi.it/lavori/tocs05.pdf#page=10)在其二字母有理模型中给出符号周期与余数类主项。任意整数边分数要重做相位检验。更直接的工具是 [Kabluchko、Marynych、Sulzbach（2016，2017 修订）定理 2.1](https://arxiv.org/pdf/1606.03920v3#page=9)，它允许确定性数组，并对紧倾斜区间给出任意固定阶的展开。另核查了 [Dolgopyat–Hafouta（2022 预印本）式 (4)](https://arxiv.org/pdf/2203.15907#page=4) 和 [Hafouta–Pathirana–Williams（2026）假设 2.1](https://arxiv.org/pdf/2611.20233#page=2)。当记忆长度 $L\ge2$ 时，两个不同后缀的状态可以有完全不相交的下一步支撑，因而原状态链不满足这两处的一步统一下界。分块重写需要另证。

**为什么已有展开足够。** 这是本次按原文假设 A1–A4 补的推导。沿用仓库第 68 项的转移矩阵 $T(t)$、首尾向量和周期 $d$。令 $f(\theta)=\log\lambda(e^\theta)$，$\lambda$ 是正的主特征值。取 $L_n(k)=b_{n,k}$、$w_n=n$、$\varphi=f$。在非退化的内部紧区间，倾斜参数也落在紧区间，$V=f''>0$。

1. 有限支撑给出 A1。简单主特征值附近的解析谱投影给出 $e^{-nf(\theta)}B_n(e^\theta)$ 以指数速度收敛到正的解析振幅。实紧区间可取足够窄的复邻域，因而有 A2、A3。
2. 主弧以外需要 A4，不能只凭实轴正性。对每个非平凡 $d$ 次单位根 $\omega$，其附近主项系数除去非零公共因子后是 $\sum_q\omega^q A_q(e^\theta)$。若各 $A_q$ 在正轴恒等，这个和在小复邻域也恒为零。余谱指数衰减。其余闭弧由谱半径的严格间隔控制。这验证了 A4。仅在 $t=1$ 处相等不足以这样做。
3. 取 $\alpha=k/n=f'(\theta)$，定理 2.1 式 (13) 的标准化位置为零。取展开到四阶。式 (16) 和 (17) 的奇次多项式在零点消失，得

$$
\log b_{n,k}=nH(\alpha)-\tfrac12\log n+M(\alpha)+c(\alpha)/n+O_J(n^{-2}),
\quad H=f(\theta)-\alpha\theta.
$$

光滑系数在略放大的内部紧区间上一致。相邻三列作二阶差分，$H''=-1/V$，所以 $\log(b_{n,k-1}b_{n,k+1}/b_{n,k}^2)=-1/(nV)+O_J(n^{-2})$。由此 $G=\alpha/V+O_J(n^{-1})$，中心计数也最终为正。再取六阶即可多保留一项。
4. 若某余数类永远缺失，支撑条件已失败。否则在不平衡的倾斜点，将每一余数类压到步长一。固定 $n\bmod d$ 和 $b=k\bmod d$，沿此子序列仍以原长度 $n$ 为增长尺度。取 $L_n(m)=b_{n,dm+b}$。其拉普拉斯变换是 $e^{-\beta b/d}d^{-1}\sum_{\omega^d=1}\omega^{-b}B_n(\omega e^{\beta/d})$。用 $\varphi(\beta)=f(\beta/d)$，主振幅为 $e^{-\beta b/d}A_q(e^{\beta/d})/d$，其中 $q=b-a(n-L)\bmod d$，$a$ 为基准自环分数，$L$ 为记忆长度。非零频率除以 $d$ 再平移后都不遇到主相位。取 $\beta=d\theta$，压缩后的指标与鞍点中心相差 $O(1)$，标准化位置趋于零。定理的零阶式即可给出相邻比极限 $A_{q-1}A_{q+1}/A_q^2$。不全相等时，循环序列 $\log A_q$ 的二阶差分有正项，故存在反转。

这条路线仍需建立模型的周期表示和振幅条件，未见原文直接陈述本模型的判别。单行整除还用到单位权重下 $T(1)^L$ 的秩一性质及结式的次数界，以上极限定理没有给出这一步。

在[单行判据](bulk-laws.md)中，$N=2^L$，$E$ 是一步最大得分，$I$ 是初始最大得分。取单位权重、$d>1$，所需检验为

$$
D=N((N-1)E+I),\qquad n_*=L+L(D+1),\qquad
(1+\cdots+t^{d-1})^{D+1}\mid B_{n_*}(t).
$$

判据决定内部条件，不给出直至任一支撑边缘的一致性。

<a name="r5"></a>

## 5. 卷积不等式

相关记录 [26](../../../CONTRIBUTIONS.zh-CN.md#local) · [25](../../../CONTRIBUTIONS.zh-CN.md#marked)

[Wang–Yeh（2007）](https://arxiv.org/pdf/math/0504164v7#page=6)的命题 2.4(iii)、定理 2.5、推论 3.4 及注 3.6 已包含带标记的整数偏移端点。[Brändén–Huh 定理 3.2](https://arxiv.org/pdf/1902.03719v8#page=27)提供算子准则。另核对到 [Liu–Xiao（2026）《Preservation of log-concavity on linear transformations》](https://doi.org/10.1016/j.disc.2026.115083)，仅获得出版社预览，不能排除全文中的更强结论。

**端点余量的直接核验。** 令 $A_i=a_iX^i$，用下三角 Toeplitz 矩阵 $T(A)_{ij}=A_{i-j}$ 和 $T(b)$。乘积为 $T(H)$。取行 $n,n+1$、列 $0,1$，按中间列对 $p<q$ 展开二阶行列式。每项是两个非负二阶子式的乘积乘以单项式，因区间支撑的对数凹性保证二阶子式非负。仅保留 $q=p+1,\ 0\le p\le n$ 就得到

$$
H_n^2-H_{n-1}H_{n+1}
\succeq\sum_{p=0}^n X^{2(n-p)}(a_{n-p}^2-a_{n-p-1}a_{n-p+1})(b_p^2-b_{p-1}b_{p+1}).
$$

这里 $\succeq$ 表示逐系数比较。这恰好是 $c=0$ 的式 (2a)，上述证明没有产生 $0<c<1$ 所要求的额外系数。

实偏移、严格性及完整乘积余量见[逐系数不等式](convolution.md)。在[局部比较](local-comparison.md)中，应用算子定理还需要构造两个三行符号。得到调和平均界后，由均值不等式即可推出[双行定理](local-convolution.md)的算术平均界。

<a name="r6"></a>

## 6. 所有充分长的行

相关记录 [10](../../../CONTRIBUTIONS.zh-CN.md#eventual) · [11](../../../CONTRIBUTIONS.zh-CN.md#five)

[FlareZ123 的固定模型一致渐近稿（2026-12-01）](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)式 (9) 已证明原来无权模型中对列号一致的最终普通严格性。[De Angelis（2003）定理 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)可用于固定解析大幂。[Goldwurm–Vignati 定理 2–3](https://arxiv.org/pdf/2306.07877#page=10)给固定本原模型的大偏差率。这三条结果都要另处理这里的变长模式、权重区间端点和精确整数选择。

取首个奇数列 $j\ge K$，令极限候选为零即得方程 $A_j(t)^2=(j+1)t^j$。[端点分类](envelope-eventual.md)处理临界取等。[逐行极小值](eventual-minimum.md)和[目标检验](eventual-targets.md)另处理取整与平局。

<a name="r7"></a>

## 7. 四种方向

相关记录 [38](../../../CONTRIBUTIONS.zh-CN.md#pairs) · [42](../../../CONTRIBUTIONS.zh-CN.md#column-switch) · [41](../../../CONTRIBUTIONS.zh-CN.md#short-pairs) · [50](../../../CONTRIBUTIONS.zh-CN.md#tiles)

[Inoue–Aki（2005）命题 2.2、2.3](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)给出游程枚举，[FlareZ123 的铺砖法 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)处理一个无权特例。[Gross 等（2015）定理 2.3、2.4、2.8](https://arxiv.org/pdf/1407.6325#page=9)可以把已证的局部同步性传给带公共因子的和。再核对较弱的 [Hu、Wang、Zhao、Zhao（2017）定理 3.3、3.5、3.6](https://files.ele-math.com/articles/mia-20-06.pdf#page=7)，定义 2.4 只控制两个交叉项之和，定理 3.6 传递的是同一个卷积因子。它没有直接给出两处不同替换所需的每条有向不等式。

对 $p\ge3,c>0$，原始因子的有向行列式 $-c\binom p3$ 为负，排除了对这些因子直接使用定理 2.8。[合并后的证明](铺砖计数的对数凹性.md#synchronization)另给比较。方向 IV 且 $p=1$ 时，由 $b_0=n$、$b_1=\binom{n-1}2$、$b_2=\binom{n-2}3+z\binom{n-1}3$ 可读出首列障碍。[统一定理](pattern-families.md)仍需控制所有其他列。

<a name="r8"></a>

## 8. 嵌套模式链

相关记录 [58](../../../CONTRIBUTIONS.zh-CN.md#chains) · [57](../../../CONTRIBUTIONS.zh-CN.md#triple)

换成“每个零游程只计前 $q$ 个零”或 $X_0=N_0-N_{0^{q+1}}$ 再找。[Inoue–Aki（2005）命题 2.2、2.3](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)和 [Holst–Konstantopoulos（2014）定理 3](https://arxiv.org/pdf/1407.6831#page=10)允许计算游程函数的分布。[Johnson–Kontoyiannis–Madiman（2011）定理 5.4、5.5](https://arxiv.org/pdf/0912.0581#page=19)讨论给定复合分布下普通对数凹性的充分条件，不能直接当作相互制约的截顶游程逐行阶乘比较。

[精确核算](verify_review.py)按后缀状态直接计数重叠出现，算至 $n=120$。四个方向 I–IV 各取一个代表，三模式的次数缩放最小值依次为 $500025/528529,5299/5808,222/275,92/143$，都在第 2 列，串长依次为 $29,14,12,14$。链长 $4,5,8$ 的同一检验也都严格。样本不能推出[三模式全局排除](triple-sharp.md)或[长链全长严格性](chains.md)。

<a name="r9"></a>

## 9. Fibonacci 截断

相关记录 [19](../../../CONTRIBUTIONS.zh-CN.md#fibonacci) · [20](../../../CONTRIBUTIONS.zh-CN.md#cutoff)

[xzwwwwww（2026）定理 1.1、命题 5.1、6.1、7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)、[FlareZ123 的铺砖法 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)、[Schubr 的 2026-12-08 稿定理 1.1](https://research.luminaryoddities.org/LO-2026-0468/v/1)给出普通严格性。[FlareZ123 的 Lower edge（2026-12-01）](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)已有固定列首项、Cassini 计算和有限差分证书方法。[Zeng 的条件计数范围](https://github.com/ArtificialZeng/AI-Has-Taste/blob/ff1f8cbf2c19cdcc8f8f53630181478bb9acd125/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/problem.md)限制自由事件位置，取消条件相加时还要处理交叉项。[8BitsOneByte 的相邻比值定理 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)及[同作者的间隔比值首定理](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)改变比值或方向，不能替代这里的相邻列比较。

**检验一，统一保留 Newton 因子会丢失什么。** 在 $n\ge k+3$、$R>k$ 时用 xzwwwwww 的[逐层比较](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex#L336-L474)。其中 $2k$ 次齐次部分的系数 $h_i$ 满足 $h_{k+1}\ge h_{k-1}$。对这个实稳定齐次式使用 Newton 不等式得

$$
\begin{aligned}
h_k^2&\ge\left(\frac{k+1}{k}\right)^2 h_{k-1}h_{k+1},\\
\sum_r c_r U_r&=h_{k-1}\le\frac{k}{k+1}h_k
=\frac{k}{k+1}\sum_r c_r W_r
\le\frac{k}{k+1}\sum_r a_r W_r.
\end{aligned}
$$

最后一步是原文的集中性估计。奇数 $k=2m+1$ 时最低层只给邻项乘积贡献 $A_0=\binom{n-m-1}{k-1}\binom{n-m-2}{k+1}$。求和只得到

$$
b_{n,k-1}b_{n,k+1}\le \frac{k}{k+1}b_{n,k}^2+A_0 .
$$

例如 $n=7,k=3$ 时三项为 $31,16,1$，$A_0=\binom52\binom44=10$，该估计只给 $G\ge27/32$，且 $27/32<61/64$。这说明这一简化丢掉了信息，并未否定精细使用旧证明的其他办法。

**检验二，有限多列的独立证书。** 改用 [FlareZ123 的 Lower edge（2026-12-01）](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) 的二项和与前向差分思想，令 $F=F_{k+3}$，$n_0=k+1+\lfloor(k+4)/2\rfloor$。对每个正奇数 $k$ 考察

$$
Q_k(n)=k(F^2+1)b_{n,k}^2-(k+1)F^2b_{n,k-1}b_{n,k+1}.
$$

目标等价于 $Q_k(n)>0$。从 $n_0$ 起二项和给出次数至多 $2k$ 的多项式。令 $u=n-n_0$，则 $Q_k(n)=\sum_{i=0}^{2k}\Delta^i Q_k(n_0)\binom ui$。对 $k=1,3,\ldots,149$，本次用整数计算得到全部 11,250 个 $i<2k$ 的系数严格为正，$i=2k$ 的 75 个均为零。$u\ge0$ 时常数项已严格为正，更短的合法位置是右端点。这证明所列 75 列对所有串长成立。旧稿检查的是普通差式，锐界多项式的检查是本轮改做的，不能归给原作者，也不能由有限列外推无穷列。

复算[整数证书](verify_review.py)用到

$$
b_{n,s}=\sum_{r=\lceil(s+2)/2\rceil}^{s+2}\binom r{s+2-r}\binom{n-r}s
\qquad(s=k-1,k,k+1).
$$

这里 $n_0\ge k+3$，所以此范围内各项都由其关于 $n$ 的多项式给出。奇数 $k$ 时 $d_n\ge k+1$ 当且仅当 $n\ge n_0$，因而没有遗漏内部中心。前向差分使用 $2k+1$ 个函数值，程序还在公式使用范围内对照了至长度 50 的字面计数。[统一证明](../tiling-proof.md)处理所有奇数列，再由列间分离推出[下确界及逼近序列](../main-theorem.md)。

<a name="r10"></a>

## 10. 只截断总分

相关记录 [70](../../../CONTRIBUTIONS.zh-CN.md#sums) · [71](../../../CONTRIBUTIONS.zh-CN.md#mixed-sums) · [72](../../../CONTRIBUTIONS.zh-CN.md#even-sums)

[Adegoke（2025）定理 2.1](https://arxiv.org/pdf/2507.04179#page=8)提供二项卷积运算。[Flajolet–Sedgewick（2009）定理 VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=605)与 [De Angelis（2003）定理 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)覆盖指定大幂。又查到 [Bender–Richmond（1999）定理 2.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v6i1r8/pdf/#page=4) 允许多种函数的大幂乘积，但要求各重数占比有正下界并且鞍点留在紧集，式 (4) 给的是 $o(1)$ 误差。直接比较三个相邻项需控制 $1/k$ 量级，优化还须允许占比趋零。

共用倾斜点时，记 $\mu_i,V_i$ 为独立分量的正均值与方差，有

$$
\frac{\sum_i V_i}{\sum_i\mu_i}
=\sum_i\frac{\mu_i}{\sum_j\mu_j}\frac{V_i}{\mu_i}.
$$

得分恒零的分量可删去。此恒等式无法单独完成[对条数与串长的全局优化](sums.md)，也不能区分[方向 II 的大奇数列情形](sums-even.md)。Fibonacci 情形算得 $\gamma_*=0.97277777728454\ldots$ 及 $b_*=-0.01340374631669\ldots$。常数另见[数值核算](verify_sums.py)。

<a name="r11"></a>

## 11. 大截断极值

相关记录 [13](../../../CONTRIBUTIONS.zh-CN.md#phases) · [47](../../../CONTRIBUTIONS.zh-CN.md#density) · [48](../../../CONTRIBUTIONS.zh-CN.md#activity) · [12](../../../CONTRIBUTIONS.zh-CN.md#density-envelope) · [46](../../../CONTRIBUTIONS.zh-CN.md#wide) · [49](../../../CONTRIBUTIONS.zh-CN.md#hermite)

[Flajolet–Sedgewick（2009）定理 VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=605)和 [De Angelis（2003）定理 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)说明固定参数、内部鞍点的局部展开。临界参数随截断增长、并在所有长度间竞争时，还需要一致误差与边界比较。[Johnson–Kontoyiannis–Madiman（2011）定理 5.4、5.5](https://arxiv.org/pdf/0912.0581#page=19) 可应用于步长 1 的 Hermite 系数。

**为什么相邻对数凹不足以认定步长三的来源。** $E_j=[t^j]\exp(at+t^2)$ 归一化后是跳 1、2 的复合 Poisson 分布。[Johnson–Kontoyiannis–Madiman（2011）定理 5.4、5.5](https://arxiv.org/pdf/0912.0581#page=19) 给出 $a^2\ge2$ 的充分性，$E_1^2\ge E_0E_2$ 也强制这个条件。按相邻比相乘，步长 3 的充分性在此范围成立。修正列 $E_{j-1}+2aE_j$ 还可先与 $(2a,1)$ 卷积。独立重算两个临界方程的正根分别约为 $0.4971138902319274$ 和 $0.3814013263413587$，均远小于 $\sqrt2$。这说明相邻项路线给不了目标门槛，根的唯一性和全指标排除另见仓库证明。

[有理数复算](verify_review.py)对两个触点方程分别在 $10^{-16}$ 宽的区间两端检验异号。见[步长三证明](hermite.md)、[密度比较](density.md)及[大截断判据](envelope-phases.md)。长度 16 处一个例子无法单独证明其最小性。最低临界权重出现在长度 57。

<a name="r12"></a>

## 12. 加权嵌套链

相关记录 [61](../../../CONTRIBUTIONS.zh-CN.md#caps) · [62](../../../CONTRIBUTIONS.zh-CN.md#cap-window)

[Inoue–Aki（2005）命题 2.2、2.3](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)、[Holst–Konstantopoulos（2014）定理 3](https://arxiv.org/pdf/1407.6831#page=10)给出游程统计，[De Angelis（2003）定理 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)给出局部展开，[Tao《Poincaré’s Legacies》定理 1.4.1（Weyl 判据）](https://terrytao.wordpress.com/wp-content/uploads/2009/01/whatsnew.pdf#page=29)解释取整后的分布。核查时分别比较主项、端点及取整。

**独立核对三角分布这一步。** 已知边界为 $an+c\pm d\sqrt n+o(1)$，其中 $a$ 无理、$d>0$。任取非零整向量 $(u,v)$，两相位的整组合去常数后是 $(u+v)an+(v-u)d\sqrt n$。若 $u+v\ne0$，线性部分的指数和有界，分部求和给 $O(\sqrt X)$。否则平方根系数非零，积分近似的误差由导数绝对值积分控制为 $O(\sqrt X)$，主积分换元 $s=\sqrt x$ 后同阶。故两端小数部分联合均匀。端点扰动只改变零密度的行，中心化计数趋于两个独立均匀变量之差。这条推导与仓库第 5 节相符，单个方向并不需要四个半宽的线性无关。

[临界窗口证明](cap-window.md)仍要把端点控制到所需精度，并验证联合分布所需的算术条件。

<a name="r13"></a>

## 13. 逐行最小列

相关记录 [51](../../../CONTRIBUTIONS.zh-CN.md#fib-rows) · [53](../../../CONTRIBUTIONS.zh-CN.md#length27) · [52](../../../CONTRIBUTIONS.zh-CN.md#row-critical) · [55](../../../CONTRIBUTIONS.zh-CN.md#open) · [54](../../../CONTRIBUTIONS.zh-CN.md#finite-iv)

再取 [8BitsOneByte 的相邻比值定理 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)、[同作者的间隔比值首定理](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex) 原文核对。它们改变 $n$，固定 $d_n-k$。本组固定串长后优化 $(k+1)(1-R_{n,k})$，横向比较包含变化因子 $k+1$。[Saumard–Wellner（2014）定理 3.3](https://arxiv.org/pdf/1404.5886#page=13) 的边缘化定理可用于连续环节。

[独立核算](verify_review.py)比较相邻两行 $N-1,N$ 的符号，[Fibonacci 情形](fibonacci-rows.md)取 $N=26,77,329,1690,9339$，[方向 IV](switches-finite.md)取 $N=9,18,62,2308,68$。这些计算不能排除别处还有切换。[长度 27 规则](length-profile.md)针对固定行的最小列。长度 16 的转折针对跨行优化。

<a name="r14"></a>

## 14. 阶乘归一化

相关记录 [43](../../../CONTRIBUTIONS.zh-CN.md#sign) · [66](../../../CONTRIBUTIONS.zh-CN.md#edge-laws)

[FlareZ123 的 Lower edge（2026-12-01）](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)、[xzwwwwww（2026）定理 1.1、命题 5.1、6.1、7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)给出原模型的计数与普通严格性。搜索还返回 [Omega Institute 的 Big Descents 分布定理](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/BigDescents/DistributionAssembly.html)，其定理 1.1 要求至少三个禁用排列，处理 ERZ 问题 4.2，不能套到这里的双禁用类。[De Angelis（2003）命题 1](https://vdeangel.xula.edu/Publications/asy.pdf#page=6)允许处理局部积分。该文定理 3 假设幂指数乘鞍点半径一致趋于无穷，不能单靠它覆盖固定小列。

原模式对在 $n\ge4$ 时由 $b_1^2-2b_0 b_2=-(n-3)(n-25)$ 可读出平局。[单次变号定理](sign-transition.md)在方向 I 单位权重下排除了其他平局。一旦一个奇偶类的首败长度满足 $L_k\asymp R^k$ 且 $R>1$，结合单次变号即得 $\log n/(2\log R)+O(1)$ 个失效位置。[带权首败公式](edge-laws.md)另给出更强的误差控制。

<a name="r15"></a>

## 15. 分量限制

相关记录 [74](../../../CONTRIBUTIONS.zh-CN.md#budget) · [75](../../../CONTRIBUTIONS.zh-CN.md#iv-budget) · [76](../../../CONTRIBUTIONS.zh-CN.md#fixed-sums) · [73](../../../CONTRIBUTIONS.zh-CN.md#two-ii) · [77](../../../CONTRIBUTIONS.zh-CN.md#parity)

[Bender–Richmond（1999）定理 2.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v6i1r8/pdf/#page=4)允许多个指定大幂，[Adegoke（2025）定理 2.1](https://arxiv.org/pdf/2507.04179#page=8)覆盖二项变换。[Brändén（2014）定理 1.3 及下文](https://arxiv.org/pdf/1410.6601#page=4)给出全正列与实根的关联。将二项式系数等距抽取时 Toeplitz 矩阵取相应子阵即可保留全正性。[Reeb–Wolf（2015）注 9](https://arxiv.org/pdf/1304.0036#page=8) 在维数 2 的方程可化为 $y\tanh(y/2)=2$，与长度比的一个极限方程相同。

**第 73 项的短推导。** 在 $p\ge1,0<z\le1$ 下令 $d-h=p,\ dh=z,\ d,h>0$。单串首项写成 $A d^k+B(-h)^k$，其中 $A=(1+d)/(d+h)>0,\ B=-(1-h)/(d+h)<0$。二项卷积为

$$
Q_k=A^2(2d)^k+2ABp^k+B^2(-2h)^k.
$$

两个指数项 $u x^k,v y^k$ 的交叉项为 $uv(xy)^{k-1}(x-y)^2$。在奇数 $k$ 上，$Q_{k-1}Q_{k+1}-Q_k^2$ 中来自 $2d,-2h$ 的交叉项为正，另两项为负。主导者取决于 $2h$ 与 $p$ 的大小。相等时 $A>2\lvert B\rvert$ 使负项占优。故充分大奇数列失去阶乘对数凹性恰在 $2h>p$，即 $4z>3p^2$。这是经典公式在此模型的一步应用，未查到直接写出本题参数结论的旧定理。

**第 77 项还可减少对项目内定理的依赖。** 本轮发现，第 3 组所证的单侧推论在一般截断下不能直接迭代，但对两条转移计数串恰好可以。记 $u,v\in\{0,1\}$，两输入为 $a_i=\binom n{2i+u}$ 和 $b_j=\binom m{2j+v}$。取参考 $F_i=1/(2i+u)!$、$H_j=1/(2j+v)!$。相对乘数为下降阶乘，正支撑上相邻比递减。

1. 保持第二条**实际二项式行**不变。令 $w=2j+v$，其反向比值为 $w(w-1)/((m-w+1)(m-w+2))$，正向比值为 $(m-w)(m-w-1)/((w+1)(w+2))$。二者均离散凸，包含两端的零。第一式的分子与分母倒数非负、非降且凸，乘积同样凸，第二式倒序后同理。这里用到 $\Delta(fg)_j=f_{j+1}\Delta g_j+g_j\Delta f_j$。所以可应用第 3 组的单侧证明，用 $F_it^i$ 的上确界替代第一行。
2. 固定 $t$。新的第一行有比值 $(2i+u)(2i+u-1)/t$ 和 $t/((2i+u+1)(2i+u+2))$，仍凸。再用同一推导，把第二行换成 $H_js^j$ 的上确界。只用到总分 $k-1,k,k+1$，无限参考保留到 $k+1$ 足够。证明只要求比值在中心拆分所到达的指标上凸，那里最大指标为 $k$，不用在人工尾端 $k+1$ 另设凸性。若保持不变的行是单点，另一行直接用乘数对数凹比较，再取倾斜极限。
3. 约去公共等比因子，令 $x=\sqrt{t/s}$。在相邻比中公因子 $x^{-u}$ 消去。由二项式展开，固定列的最坏相邻比即为

$$
\sup_{x>0}\frac{A_{k-1}(x)A_{k+1}(x)}{A_k(x)^2},
 \qquad A_j(x)=\frac{(1+x)^{2j+u+v}+(-1)^u(1-x)^{2j+u+v}}{2(2j+u+v)!}.
$$

反向逼近来自 $m\to\infty,\ n=\lfloor xm\rfloor$ 时对各固定列取最高次项。若要有限严格性，可先微增第一行第 $k+1$ 项（其支撑顶端不低于 $k$ 时），或在第一行顶端 $a<k$ 时微增第二行第 $k-1-a$ 项。两邻均正时相对乘数的严格对数凹允许这种小扰动，只增大一侧邻项。先替换被改动的那一行即可。邻项为零时直接严格。

这说明固定列从字面计数到单变量极值，可以用已知凸序工具加本次推导实现。继续证明最坏列总是第一个保留列，需要比较不同 $k$ 的最大值。此处的推导没有将 Yu 的定理说成已经陈述了本题的最终结论。

见[两条串的定理](sums-critical.md)与[转折计数定理](parity.md)。[精确核算](verify_review.py)对 $p=z=1$ 的两条等长 II 型串核对反转长度 $246127,178726$ 及其前一行，对应列号 $7,9$。奇偶子列部分对三种配对核对比值凸性和 $1\le n,m\le40$ 的 4,793 个正支撑首列。[条数上限问题](sums-budget.md)还须把连续混合还原为整数条串。

<a name="r16"></a>

## 16. 跨串长子式

相关记录 [45](../../../CONTRIBUTIONS.zh-CN.md#minors)

[Dümbgen–Mösching（2023）定理 13](https://arxiv.org/pdf/2209.07868#page=6)给出二阶全正性与似然比次序的对应。[Chen–Liang–Wang（2016）定理 2.1](https://arxiv.org/pdf/1601.05637#page=3)要求有合适的 Riordan 系数矩阵。新查的 [Du–Li（2025 预印本）定理 3.1、3.3](https://arxiv.org/pdf/2512.11419#page=6) 同样须验证相应产生矩阵。[Wang–He（2004）§1](https://www.fq.math.ca/Papers1/42-4/quartwang04_2004.pdf#page=1)给出 Fibonacci 型多项式背景。

**直接套 Riordan 定理的一处障碍。** 取 I 型、$\alpha=1,p\ge3$。首个非零位置是 $n=2k+1$，计数为 1。由 $W_{j+2}=UW_{j+1}+zx^p W_j,\ W_0=1,\ W_1=1+U$ 看最低次即可，因双格至少多用一个次数。归一化后各列的首个非零系数为 $1/\binom{4k+1}k$，前三个是 $1,1/5,1/36$。若列生成函数直接是 $g(x)f(x)^k$，这些首项系数必须等比。这个检验仅排除直接套用该表示，未排除缩放、嵌入或另一种网络证明。

由[临界指数证明](dimer.md)可读出其余指数的结论。对 $k<l$ 且 $\alpha<1$，将临界列比乘以递增因子 $(\binom{D_n}l/\binom{D_n}k)^{1-\alpha}$ 即可。$\alpha>1$ 时由首项可知列比趋零。[精确核算](verify_review.py)只检查单位权重下 $3\le p\le10$ 的指定三阶子式。

<a name="r17"></a>

## 17. 整组模式替换

相关记录 [64](../../../CONTRIBUTIONS.zh-CN.md#replacement)

[Kiefer（2020）命题 2.1、定理 2.3](https://arxiv.org/pdf/2009.01217#page=4)可直接推出固定字面自动机检验的长度。另查了 [Bassino–Clément–Nicodème 的多模式计数稿（2011 版）§5](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=18)，特别是允许模式互相包含的命题 5.16、定理 5.18 及式 (19)、(22)，比只读 §4.3 的约化情形更接近。其右扩展矩阵按模式数计阶，但矩阵条目本身含标记变量。矩阵的阶数不能直接当成按基础得分 $q$ 的递推阶数。

**从秩看压缩步骤。** 在该混合子族的游程表中，给定上一块 $s$、当前块 $t$。II 型只看当前块，其贡献记为 $y^{e(t)}$。其余 $L-1$ 项分别有前一块指示量 $l_i$ 和当前指示量 $r_i$。转移权为

$$
y^{e(t)}\prod_i (1+(y-1)l_i(s)r_i(t)).
$$

前一块条件为 $Y\ge a$ 或 $Y=v,\ X\ge a$。任意非空交要么为空集，要么仍是其中一个条件，因不同的 $v$ 不相容，同一方向取最严门槛即可。展开后关于 $s$ 的列空间落在 $1,l_1,\ldots,l_{L-1}$ 的张成空间。按门槛分成有限类并乘上当前块的概率，秩仍不超过 $L$。从常函数开始迭代，所有向量都留在这个至多 $L$ 维的不变子空间。再与目标的一阶等比式作差，可由特征多项式得到上述界。此处复核说明哪些条件在起作用，没有认定新证明的优先权。

本次还逐字枚举到 $n=17$，复核额外集合 $\{0111,01001,000101,001100\}$ 与单个 $100$ 的条件矩例子。在 $n=12,q=4$ 两边零额外命中的计数为 104 与 105，差多项式为 $(y-1)^3$，前两阶矩一致并不推出联合等价。

初始块可有不同分布，递推从第一次转移后的基础分 1 开始。差序列的维数至多为 $L+1$，故检验 $q=1,\ldots,L+1$ 即足够。[游程证明](run-criterion.md)还把界改进到实际可达的状态数加一。归约之前先做[结构检验](equivalence.md)。

<a name="scope"></a>

## 核查范围、限制与复算

[检索表](review-queries.tsv)记录 17 个主题的 224 次检索，其中网页 141 次、论文全文 34 次、GitHub 代码 42 次、仓库 7 次。这里统计检索次数，返回条目不保证相关。34 次未返回条目，1 次超时后改式再查。直接打开原文、文内查找和重读留存文本另计。索引范围、已下架或改名的版本及其他语言文献都可能造成遗漏。

- 再次访问 `8BitsOneByte/big-descent-edges` 的历史提交 `f4c3d33399c3b5e0eb32c67e703be2cf13f8ef90` 仍返回 404。见[另两份手稿](PRIOR_ART.md#rays)。
- [Liu–Xiao（2026）《Preservation of log-concavity on linear transformations》](https://doi.org/10.1016/j.disc.2026.115083) 仅取得预览。不能排除全文有更强结论。
- 本轮重读了 [Schubr 的 2026-12-08 稿定理 1.1](https://research.luminaryoddities.org/LO-2026-0468/v/1) 的 12 月 8 日源码。修订仓库时重新取得[第 1 版源码包](https://research.luminaryoddities.org/LO-2026-0468/v/1/files/ERZ_Big_Descent_Log_Concavity_package.zip)，其中 `main.tex` 统一换行后与留存文本一致。

在本目录用 Python 3.10 或更高版本执行 `python3 verify_review.py`。程序只用标准库，已纳入[扩展验证](check_extensions.py)。第 1、9 组的整数恒等式有明确次数界，其余样本核对例子和中间符号。浮点小数只作说明。复核没有逐行重新认证每份解析证明，也不构成优先权证明。
