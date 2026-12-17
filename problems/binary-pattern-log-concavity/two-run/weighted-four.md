# 四位额外模式的带权严格界与全部最优截断

长度为 $n\ge1$ 的二进制串末位固定为 1。选基础模式 $10$ 或 $01$，再选一个四位两段模式。每次基础命中和每次额外命中都计一分，允许重叠。额外命中 $u$ 次的串权重为 $z^u$，其中 $0\le z\le1$ 且 $0^0=1$。写 $b_k$ 为第 $k$ 分的总权重。

上升的三个模式是 $0001,0011,0111$，下降的三个是 $1110,1100,1000$。同方向的分段位置不改变分布。下面的证明覆盖全部 12 组，包含禁止额外模式的端点 $z=0$。它给出[一般解析定理](pattern-families.md)在长度四的一条独立证明，整条推导在 Lean 4 中完成。

## 1. 结论

取 $C_0=1,\ C_1=2+\epsilon,\ C_{r+2}=2C_{r+1}+zC_r$。

| 型 | 基础、额外方向 | $r$ | $s$ | $N$ | $\epsilon$ | $K=1$，按 $k+1$ 缩放的最佳常数 |
|---|---|---:|---:|---:|---:|---|
| I | $10$ 上升 | $k+1$ | $k$ | $n-1$ | 1 | $1-z(3-z)/(6+z)^2$ |
| II | $01$ 下降 | $k$ | $k$ | $n-1$ | 1 | $1-2z(3-z)/(6+z)^2$ |
| III | $01$ 上升 | $k$ | $k$ | $n$ | 0 | $1-z/4$ |
| IV | $10$ 下降 | $k$ | $k+1$ | $n$ | 0 | $(2-z)/3$ |

**定理。** 对每个 $k\ge1$ 且 $b_k>0$ 的位置，
$$
 \boxed{(s+1) C_r^2 b_{k-1}b_{k+1} < s C_{r-1}C_{r+1} b_k^2.} \tag{1}
$$
等价地，按 $s! / C_r$ 归一化后严格对数凹。令
$$
 \gamma_k=1+s\frac{C_r^2-C_{r-1}C_{r+1}}{C_r^2},\qquad
 v_k=\frac{k+1}{s+1}\gamma_k.
$$
则 $G_k=(k+1)(1-b_{k-1}b_{k+1}/b_k^2)>v_k$。对任何正整数 $K$，
$$
 \inf_{n\ge1,\ k\ge K,\ b_k>0}G_k=\min(v_K,v_{K+1}).
$$
按 $s+1$ 缩放时将 $v$ 换成 $\gamma$。这两个下确界均不在有限位置取到。固定一条达到较小极限的列并使 $n\to\infty$ 即可逼近。

在同一权重下，表中第四行的常数严格小于前三行。因此跨方向、分段位置和权重的共同下确界为 $1/3$，只有 IV 型在 $z=1$ 时以此为本组最优值。结合[三位的精确判据](weighted-three.md)，三位或四位的 20 组在任意正列发生严格反转，当且仅当基础为 $10$，额外模式为 $100$ 或 $110$，$k=1,\ z>1/2$，且串长达到该文的首个反转长度。

**例子。** $10$ 和 $0011$ 取单位权重。令 $A_0=3,A_1=7,A_{k+2}=2A_{k+1}+A_k$。此时 $A_k=C_{k+1}$，最优值为 $1-2j/A_j^2$，其中 $j$ 是不小于 $K$ 的最小奇数。$K=1$ 给出 $47/49$，$K=2,3$ 都给出 $1675/1681$。

## 2. 同一个二项式矩阵

按[字面计数分解](../Lean/Patterns/WeightedBridge.lean)，置
$$
 Q_0=1,\quad Q_1=\epsilon+x+x^2,\quad
 Q_{r+2}=(x+x^2)Q_{r+1}+zx^2Q_r.
$$
记 $V_r(f)=\sum_i[x^i]Q_r\,f_i$，$M(r,s)=V_r(f)$，其中 $f_i=\binom{N-i}s$。于是 $C_r=Q_r(1)$，$b_k=M(r,s)$，相邻两项同时改变行列号。上标小于下标时取零，包括负上标和下标为零的情形。Lean 对零列单独检查了有效范围。

若右邻为零，(1) 直接成立。以下假设它为正。记
$$
 j=r-\epsilon,\quad e=N-j-s,\quad h=\lfloor j/2\rfloor+\epsilon,\quad
 t=e+h,\quad D=N-j=e+s .
$$
由右邻最小延迟和表中参数，$e\ge2,\ j\le s\le j+1,\ N\ge2r,\ t\le D$。写
$$
 B=M(r,s),\quad H=M(r-1,s)M(r+1,s),\quad C=C_r,\quad A=C_{r-1}C_{r+1}.
$$
我们分别证明
$$
 (s+1)(t+1)b_{k-1}b_{k+1}\le st H,\qquad
 t C^2 H < (t+1)A B^2. \tag{2}
$$
相乘消去公因子就得到 (1)，也可直接把第一式代入第二式，无需除以 $H$。

## 3. 复根给出的 Newton 阶数

令 $P_0(y)=(y-1)^\epsilon,\ P_1(y)=yP_0(y)+\epsilon,\ P_{r+2}=yP_{r+1}+zP_r$。这是次数 $r+\epsilon$ 的首一多项式，根的实部之和为 $\epsilon$。若 $\Re y<0$，则 $\Re(P_{i+1}(y)\overline{P_i(y)})<0$。首项直接计算，下一项是 $\Re y\,|P_{i+1}|^2$ 加上前一项的 $z$ 倍。因此所有根 $\lambda$ 都满足 $\Re\lambda\ge0$。

把 $Q_r$ 反向再平移，得到
$$
 \sum_{s\ge0}M(r,s)u^s
 =(1+u)^{N-2r}\prod_{\lambda}\bigl(1+(1-\lambda)(1+u)\bigr).
$$
对非负系数列，称其满足 $m$ 阶 Newton 不等式，如果除以 $\binom mi$ 后在 $0\le i\le m$ 上对数凹，且正支撑为区间。每个实根给出一个一阶因子。每对非实共轭根只需三阶。事实上令 $a=1-\Re\lambda\ge1/2,\ b=\Im\lambda,\ d=a^2+b^2$，其二次因子的系数依次为 $1+2a+d,\,2(a+d),\,d$。有
$$
 4(a+d)^2-3(1+2a+d)d
 =(a^2+a-b^2)^2+\bigl(4(a^2+a)-3\bigr)b^2\ge0.
$$
由[卷积下阶数相加](../Lean/Patterns/ConvPower.lean)，并允许把阶数增大，整行可取
$$
 m=N-2r+\lfloor 3(r+\epsilon)/2\rfloor=s+t.
$$
这里没有要求二次因子实根化。由此
$$
 (s+1)(t+1)M(r,s-1)M(r,s+1)\le st B^2. \tag{3}
$$

## 4. 原始延迟的序关系

对非负非零序列写 $P\preceq Q$ 表示每当 $i\le j$ 都有 $P_i Q_j\ge P_j Q_i$，也把多项式与系数列视为同一对象。该关系可传递，在一侧对同向比较作非负线性组合仍成立，前提是结果非零。

设 $P=Q_{l},Q=Q_{l+1},U=x(Q+zP),R=x(Q+U)=Q_{l+2}$。同时保持三条关系
$$
 P\preceq Q,\qquad Q\preceq U,\qquad xP\preceq zQ+xQ.
$$
初始取 $l=2$，将 $Q_0,Q_1,Q_2,Q_3$ 展开，逐对检查相邻系数。此前的 $Q_0\preceq Q_1\preceq Q_2$ 同样直接得到。[起始比较](../Lean/Patterns/FourSeed.lean)只按小的离散下标展开，$z$ 一直是实变量。

由 $Q\preceq U\preceq xQ$ 得 $Q\preceq xQ\preceq R\preceq x^2Q$，因此 $xQ\preceq zR+xR$。另一方面
$$
 R\preceq zxQ+x^2Q,\qquad R\preceq x^2U.
$$
第一条将 $R=(xQ+x^2Q)+zx^2P$ 拆开，前项用 $z\le1$，后项用第三条关系乘 $x$。第二条用 $Q\preceq U$。相加得到 $R\preceq x(R+zQ)$，归纳闭合。

对 $f_i=\binom{N-i}s$，随 $i$ 增大，升列比值 $\binom{N-i}{s+1}/\binom{N-i}s$ 递减。用交叉乘积处理零项，将 $Q_r\preceq Q_{r+1}$ 乘入并两两配对，就有
$$
 M(r,s)M(r+1,s+1)\le M(r,s+1)M(r+1,s).
$$
对左下标 $(r-1,s-1)$ 再用一次，与 (3) 合并并约去 $B^2$，即得 (2) 第一式。

## 5. 保留符号的 Cassini 比较

记 $f^{(a)}_i=f_{i+a}$。对这里的对数凹测试列，若 $a\le b$，同样的配对给出
$$
 T_l(a,b)=V_l(f^{(b)}) V_{l+1}(f^{(a)})-
 V_l(f^{(a)})V_{l+1}(f^{(b)})\ge0 .
$$
令 $\mathcal D_l(f)=V_{l+1}(f)^2-V_l(f)V_{l+2}(f)$，$S(f)=\epsilon V_1(f)-zf_2$。展开递推有
$$
 \mathcal D_{l+2}(f)-z^2\mathcal D_l(f^{(2)})
 = T_{l+2}(0,1)+T_{l+2}(0,2)+zT_{l+1}(1,2).
$$
首两项满足 $\mathcal D_0\ge f_0 S(f)$ 和 $\mathcal D_1\ge-z f_2 S(f)$。第一项的差为 $T_0(0,1)+T_0(0,2)$，第二项的差为 $T_1(0,1)+T_1(0,2)+z T_0(1,2)+z\epsilon T_0(0,2)$。

写 $Z=z^j$（$\epsilon=0$）或 $Z=(3-z)z^j$（$\epsilon=1$），$F=f_j$。常数测试给出精确式 $C^2-A=(-1)^j Z$。上述递推每次降两行，得到
$$
 \begin{array}{ll}
 j\text{ 为奇数} & B^2-H\ge-ZF^2,\\[2pt]
 j\text{ 为偶数} & C^2(B^2-H)\ge ZB^2.
 \end{array} \tag{4}
$$
奇数时用 $f_{j-1}f_{j+1}\le F^2$ 及 $f_{j+1}\le F$ 即可。偶数且 $\epsilon=0$ 时，原下界为 $ZF^2$，再用 $B\le CF$。

偶数且 $\epsilon=1$ 时，下界为 $z^j F S(f^{(j)})$。此时对任意递减测试列都有
$$
 3 V_{j+1}(f)\le C_{j+1}(f_j+f_{j+1}+f_{j+2}).
$$
$j=0$ 是等式，$j=1$ 时右减左为
$(3+z)(f_1-f_2)+(3-z)(f_2-f_3)+3(f_3-f_4)$。用递推分别代入平移一格和两格的测试列，利用三项和递减即得归纳步。又
$$
 (3-z)(f_j+f_{j+1}+f_{j+2})\le 3 S(f^{(j)}).
$$
故 $(3-z)B\le C S(f^{(j)})$，乘上 $B\le CF$ 即得 (4)。这一步只用了递减性，无需二项式系数的二阶差。由 (4) 的偶数式有 $C^2H\le A B^2$，已足以得到 (2) 第二式。

## 6. 奇数延迟的剩余比较

写 $q=f_{j+1}/F=e/D$，$L=B/F$。由 (4) 的奇数式及 $A=C^2+Z$，只需
$$
 t Z(C^2-L^2)\le C^2L^2. \tag{5}
$$
$Z>0$ 时右端另有未用的正项 $ZL^2$，$Z=0$ 时直接用 $B^2\ge H$。两种情形都得到严格的 (2)。证明 (5) 有两条充分条件。其一为 $tZ\le L^2$。其二为存在 $R$ 满足 $RZ\le L^2$ 且 $2t(C-L)\le RC$，因为 $C+L\le2C$。

**奇数 $j\ge3$。** 延迟 $j,j+1$ 的系数记作 $a_j,b'_j$，取自 $Q_{j+\epsilon}$。它们满足
$$
 a_{j+2}=a_{j+1}+za_j,\qquad
 b'_{j+2}=b'_{j+1}+a_{j+1}+zb'_j .
$$
两列都单调不减，隔两项至少增至原来的 $1+z$ 倍。$a_3=1+2z\ge3z$。普通边界 $b'_3=3+2z\ge5z$，特殊边界 $b'_3=4+5z+z^2\ge10z$。记 $m=5$ 或 $10$。因 $j(1+z)\ge(j+2)z$，
$$
 3L\ge 3(a_j+q b'_j)\ge j z^{(j-1)/2}(3+mq).
$$
平方并用 $3(3+5q)^2\ge(3+10q)^2$，统一为
$$
 27L^2\ge Zj^2(3+10q)^2. \tag{6}
$$

* $q\le4/5$ 时，$(3+10q)^2(1-q)\ge6(1+q)$。两边相减为 $3+45q+40q^2-100q^3\ge3+5q$。又 $2t(1-q)\le(j+1)(1+q)$，$27(j+1)\le12j^2$，代入 (6) 得 $tZ\le L^2$。
* $q\ge4/5$ 时，$j^2(3+10q)^2\ge121j^2\ge54s(j+2)$，故取 $R=2s(j+2)$。由 Pascal 恒等式，$f_i-f_{i+1}$ 随 $i$ 递减，因而
  $F-f_{j+a}\le a(F-f_{j+1})=asF/D$。最大的额外延迟 $2r-j\le j+2$。逐项相加得 $D(C-L)\le Cs(j+2)$，用 $t\le D$ 即可。

**首个奇数 $j=1$。** 此时 $s\le2$。普通边界 $C=2,L=1+q,t=e$，故
$$
 t Z(4-L^2)=ez(1-q)(3+q)\le 8q\le4(1+q)^2.
$$
特殊边界 $t=e+1$，四个系数为 $1,2+z,2,1$，总质量 $6+z$，额外延迟的一阶矩为 $9+z\le3C/2$。因此 $2t(C-L)\le3sC\le6C$。

* $2\le e\le3$ 时，$q\ge1/2$，$f_{j+2}/f_{j+1}=(e-1)/(D-1)\ge1/3$，前三项给出 $L\ge7/3+z/2$，从而 $L^2\ge4z(3-z)\ge tZ$。
* $e\ge4$ 时以上两比值分别至少为 $2/3,3/5$，故 $L\ge3+z/2$。由 $(3+z/2)^2-6z(3-z)=(3-5z/2)^2$ 可取 $R=6$。

至此 (2) 两式均已证明。[固定列极限和尾部最小值](../Lean/Patterns/WeightedFamily.lean)给出最优性。表中常数由前两列极限直接比较得到。

## 7. 复核入口

| 步骤 | Lean 文件 |
|---|---|
| 复根、共轭对与有限阶 Newton 界 | [根分解](../Lean/Patterns/FourRoots.lean)、[零点](../Lean/Patterns/FourRecurrence.lean)、[实部总和](../Lean/Patterns/FourTrace.lean)、[系数](../Lean/Patterns/FourRow.lean) |
| 延迟序关系与矩形比较 | [归纳步](../Lean/Patterns/FourStep.lean)、[起始行](../Lean/Patterns/FourSeed.lean)、[矩形](../Lean/Patterns/FourRectangle.lean) |
| Cassini 比较 | [两步递推](../Lean/Patterns/FourCassini.lean)、[奇数项](../Lean/Patterns/FourDet.lean)、[偶数项](../Lean/Patterns/FourWindow.lean) |
| 奇数延迟的估计 | [两项下界](../Lean/Patterns/FourGrowth.lean)、[损失](../Lean/Patterns/FourLoss.lean)、[分区](../Lean/Patterns/FourRegions.lean)、[第一项](../Lean/Patterns/FourFirstPay.lean) |
| 从字面计数到任意截断 | [合并](../Lean/Patterns/FourCompare.lean)、[字面计数](../Lean/Patterns/FourWords.lean)、[统一定理](../Lean/Patterns/FourFamily.lean)、[方向比较](../Lean/Patterns/FourClass.lean)、[原整数表述](../Lean/Patterns/FourOriginal.lean) |

[独立 Lean 测试](../Lean/FourTest.lean)检验两种缩放与具体有理常数。[整数验证](verify_four.py)枚举长度至 12 的 49,140 个串与模式组合。对每组再用末三位状态递推到长度 80，与单体、二聚体的显式放置数逐个比较总得分和额外命中数的联合分布，共 960 行。另在七个有理权重下检查 132,720 个正计数位置。Lean 证明不依赖这些数值检验。
