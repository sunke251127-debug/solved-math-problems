# 六号起点的三个全轴成立截断

2026-12-21 · [低分数](07-search-low.md) · [七号起点](07-search-band.md) · [有理数与整数程序](two_search_six.py) · [记录](verification/two_search_six.txt)

## 1　结论

$$
       \boxed{\quad E(6,1)=E(6,2)=E(6,3)=[0,\infty).\quad}
$$
在起点 $P=6$，截断 $K=1,2,3$ 时，实际 $p\ge P,\ k\ge K$、四方向、全部正支撑有限中心均严格高于 $D(P,z,K)$。连同[短串与长串端点](07-search-more.md)及其[后续范围](07-search-bridge.md)，这就完成该起点 $1\le K\le27$ 的分类。

**参数归并。** $p\ge7$ 时由[七号起点](07-search-band.md)按原来的 $K$ 比较。$p=6,\ k\le98$ 时按[低分数定理](07-search-low.md)第 4 节原算法，把实际得分上限由 74 提高到 98，仅重算模式长度 6。程序共处理 392 组、79,772 个单独位置和 39,396 个尾部差分。实际 $k\ge3$ 统一使用 $D(6,z,3)$。因此以下只须证明
$$
       p=6,\quad k\ge99\quad\Longrightarrow\quad G>D(6,z,3).
$$

## 2　两个权重区间

取 $Z=6800$。权重至 2670 由[低分数定理二](07-search-low.md)严格覆盖。在 $2670\le z\le Z$ 使用[无标记行判据](07-search-more.md)第 2、3 节，取 $H=32$，$k_0=99$。

* 对 $1\le b<64$，检查 $L^{96}H_b$ 的对数凹行列式，逐点与尾部差分共 24,318 项，函数 **lc_short** 见[程序](two_search_more.py)。
* 对 $b\ge64$，二格数 $m=\lfloor b/2\rfloor\ge32$，按互补角每次提取 16 对，留到最后的块有 32 至 63 个二格。对每个所需大小检验平均参数不超过 $2Z$ 的普通块，由[二维下集证明](02-orders.md)覆盖所有非负实参数组合。程序调用[滚动算法](two_search_seven.py)的 **lc_block**。乘以额外的 $L$ 或单格 $LU$ 均保持对数凹。

于是[单格长度的凸性](07-search-mid.md)式 (1)、(2) 均可用。对 $r=k+\rho=2m-1$ 或 $2m$ 有 $m\ge50$，故
$$
 -G/z\le\frac4{36(2m+1)\delta_6^2}\le\frac{1600}{1244421}
        <-O_3(6,2670)/2670,\qquad \delta_6=1-\frac{3}{40}.
$$
这里已用 $M_m,L_m\ge1$。由 $-O_3(6,z)/z$ 递增，得到中间区间的结论。

对于 $z\ge Z$，下节建立全权重估计
$$
                  -G\le Az+B,\qquad A=3/250,\quad B=65.
$$
因 $AZ+B<-O_3(6,Z)$，同一单调性立即处理整个无界区间。最后用固定列极限逼近，得到第 1 节的等式。

## 3　高分数的全权重估计

取 $N=k+1\ge n_0=100,\ \ell=4$。统一用[向内移位证明](07-search-inner.md)式 (3) 的 $\alpha,\Theta$ 与同一求和法。正向乘积完全使用该文第 4 至 6 节，调用[原程序](two_search_inner.py)的 **small_direct**，只改 $n_0,A,B$。同下标乘积按原文处理。以下说明边缘和反向乘积。

两类支撑边缘及反向乘积 $d=1$ 只用 (3) 的第一项，因此可直接使用[七号起点](07-search-band.md)第 3、4 节，取其中 $p=6$。在 $q=-1,\ d\ge2$ 的边缘，把 $a_*+1$ 的上界改用
$$
             2+\lceil 2d/5\rceil\le 2+\lceil d/2\rceil\le d+1.
$$
其余计算不变。程序 **edges** 和 **reverse** 检查这些常数。

反向乘积 $d\ge2$ 时，仍用该文第 4 节的 $H_0,\ u,v,x,y,\ h,g,b,C$ 三个分支。令 $\xi=1/d$。按[向内移位证明](07-search-inner.md)第 3 节的 $\Theta$ 下界，改为检验
$$
 \frac{AH_0}{2(y+h)}
    \max\left(x,\frac{x(1-y-h)}{x+bh}\right)
      +Bxy(1-\xi)^2\max\left(4,\frac{2}{y+2h}\right)
       \ge\left(C+\frac{x+y}2\right)^2 .
$$
由于 $u-v\le2d$，可以取 $\xi\le\min(1/2,2h/(x-y))$。程序 **reverse** 采用有理矩形，$x-y$ 的区间下端非正时只取 $1/2$。这给出所需的全部分支。

## 4　复核

在本目录运行以下命令。使用 Python 3.14 和 python-flint 0.9.0。若依赖在其他位置，将路径换成对应的目录。

~~~powershell
python -B -E -S -X utf8 two_search_six.py --flint-dir "$env:TEMP\ronova-20261219-fastpoly"
~~~

可分别指定选项 **--part estimates**、**--part fixed**、**--part blocks**，依次重算第 3 节及权重分界、固定模式低分数及短行、所有普通块。仅第二段需要 python-flint。[记录](verification/two_search_six.txt)的两个分片比值均以百万分之一为单位向下截断。
