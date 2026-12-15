# 四至八个模式的嵌套链在每个长度上都严格

本文处理有限个链长，并证明全部链长共用的低列引理。另见[所有链长的完整分类](chains-uniform.md)。

## 1. 全长定理与覆盖范围

沿用[嵌套链](chains.md)的定义。取单位权重 $z=1$，末位固定为 1，所有命中累加。对四个方向、每种嵌套阈值和每个 $4\le q\le8$，有
$$
\boxed{\displaystyle
\widehat G=(s+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)>1
\quad(n\ge1,\ k\ge1,\ b_{n,k}>0).} \tag{1}
$$
这里 $s=k+e$，仅模型 IV 有 $e=1$。四个方向共 $4\sum_{q=4}^8 2^{q-1}=992$ 个集合。对任意正截断 $K$，在所有这些正支撑位置中只保留 $k\ge K$，则
$$
\boxed{\displaystyle \inf\widehat G=1,\qquad
\inf G=\frac{K+1}{K+1+e}.} \tag{2}
$$
两个下确界都不在有限串长取得。第一、三、四个模型可固定 $k=K$，第二个模型固定 $k=\max(K,2)$，令 $n\to\infty$。这是因为只有第二个模型第一列的 $\widehat G$ 极限为 $3/2$，其他正列的极限全是 1。

整个证明由显式分析估计和可重算的整数证书组成。第 3 节的有效低列界还对每个 $q\ge4$ 成立。

### 变量

令 $x$ 标记串长，$t$ 标记分数，另用 $y=xt$。置
$$
Q=1+y+\cdots+y^{q-1},\quad B=1+y+\cdots+y^q,\qquad
T=\frac1{1-(1+B)x+Qx^2},\quad
T_m=[x^m]T,\quad P_m=T_m-T_{m-1}.
$$
负下标记零。由[块分解](chains.md)通分即得 $b_{n,k}=[y^k]S_m$，其中

| 编号 | $m$ | $S_m$ | $j$ |
|---|---:|---|---:|
| I | $n-k-1$ | $P_m+(Q-y^{q-1})P_{m-1}+y^{q-1}T_{m-1}$ | 0 |
| II | $n-k-1$ | $P_m+yT_m$ | 1 |
| III | $n-k$ | $P_m$ | 0 |
| IV | $n-k-1$ | $T_m$ | 0 |

正支撑条件是 $m\ge0,\ 0\le k\le qm+j$，记 $\delta=qm+j-k$。相邻两列用 $(m+1,k-1),(m-1,k+1)$。

**覆盖次序。**

1. $m<256$ 逐个计算，$m\ge256$ 且 $k<304$ 或 $qm-k<192$ 用第 2 节。
2. 余下 $m\ge256,\ k\ge304,\ qm-k\ge192$。若 $k/m\le1/16$，有 $n\ge17k\ge16(s+1)$，用第 3 节。
3. 最后 $k/m>1/16$ 的区域用第 4 节。

## 2. 两端的多项式与短行

令
$$
\Delta=s b_{n,k}^2-(s+1)b_{n,k-1}b_{n,k+1}.
$$
验证 $\Delta>0$ 等价于 (1)。[chain_edges.py](triple/chain_edges.py) 首先直接计算 $0\le m<256,\ 1\le k\le qm+j$，共 3,918,080 个位置。

**低列。** 对固定 $k$，$[y^k]T_m$ 在 $m\ge0$ 上是关于 $m$ 至多 $k+1$ 次的多项式。将分母写为
$$
(1-x)^2-yQ x(1-x)-y^q x^2
$$
后按 $x/(1-x)$ 展开，第 $i$ 次的系数至少含 $y^i$，相应的 $x$ 系数为 $\binom{m+1}{i+1}$。取一步差分得到 $[y^k]P_m$ 至多 $k$ 次。代回表格，在 $m\ge2$ 时 $\Delta$ 至多 $2s$ 次。对各 $1\le k<304$，从 $m=256$ 开始求 $2s+1$ 项，验证 Newton 展开常数项正、其余非负。这给出整个整数半轴，共 1,851,330 个系数。

**高列。** 对 $\widetilde T_m(v)=v^{qm}T_m(1/v)$，
$$
\sum_m \widetilde T_m(v)x^m=
\frac1{1-(B(v)+v^q)x+v^{q+1}Q(v)x^2}.
$$
除 $1-x$ 外的每项，$x$ 次数都不超过 $v$ 次数。故 $[v^d]$ 的分母可取 $(1-x)^{d+1}$，分子次数至多 $d$，即 $[v^d]\widetilde T_m$ 在 $m\ge0$ 时至多 $d$ 次，见[三模式的同一论证](triple-sharp.md)。表中移位都不会增加相对最高次的剩余次数，所以固定 $\delta$ 时，$b_{n,k}$ 至多 $\delta$ 次，邻项次数至多 $\delta\pm(q+1)$。$\Delta$ 对 $m\ge3$ 至多 $2\delta+1$ 次。$\delta\le q$ 时右邻为零。对 $q+1\le\delta<192+j$，取 $k=qm+j-\delta$，从 $m=256$ 开始，以相同方法核验 741,890 个系数。

## 3. 对所有 $q\ge4$ 有效的低列界

**引理。** 在单位权重下，若 $q\ge4,\ s\ge64,\ n\ge16(s+1)$，则 $\widehat G>1$。

### 3.1 主极点和次极点

对 $|y|\le1/5$，记
$$
W=\sqrt{Q^2+4y^{q-2}},\quad H=(Q+W)/2,\quad H_-=-y^{q-2}/H,\quad
\lambda=1+yH,\quad\mu=1+yH_- .
$$
根式从 $W(0)=1$ 延拓。此处 $\lambda,\mu$ 视为 $y$ 的函数。写 $D=y\partial_y,\ h=D\log\lambda$。由特征根展开 $T_m=(\lambda^{m+1}-\mu^{m+1})/(yW)$，$P_m$ 的主项振幅为 $A_P=H/W$，$T_m$ 的振幅为 $A_T=\lambda/(yW)$。因而 $S_m$ 的主项为 $A_j(y)\lambda^m$，以下下标用模型编号。
$$
A_{\rm I}=A_P(1+(Q-y^{q-1})/\lambda)+y^{q-2}/W,\quad
A_{\rm II}=A_P+y A_T,\quad A_{\rm III}=A_P,\quad A_{\rm IV}=A_T.
$$
次项交换 $W$ 与 $-W$。

取 $a=n-k-m\in\{0,1\}$。换回原始变量，以 $t=y\lambda(y)$ 的反函数定义
$$
f(t)=\log\lambda(y),\qquad
A(t)=\frac{t^e A_j(y)}{\lambda(y)^a(1+h(y))}.
$$
这是关于长度取极点留数，因为在 $1-x\lambda(xt)$ 求导时产生因子 $1+h$。由 $\mu$ 和 $t=y\mu(y)$ 另定义 $g(t),A_-(t)$。$A(0)$ 依次为 $2,2,1,1$，$t^e$ 消去了模型 IV 的极点。于是
$$
b_{n,k}=[t^s]\left(A(t)e^{nf(t)}+A_-(t)e^{ng(t)}\right)\qquad(n>s+1). \tag{3}
$$
为核实余项的起点，在原始生成函数上先乘 $t^e$。通分后 $[t^i]$ 的分子、分母关于 $x$ 的次数分别至多 $i+3,i+2$。减去这两个简单分式后，剩余的分子、分母都已去掉两个线性因子，次数上限分别降为 $i+1,i$。具体地，在每个 $t$ 次数依次作除法，零次的除数为 $(1-x)^2$，其余各阶除数对 $x$ 至多二次，归纳即得。剩余分母在 $t=0$ 时为 1，因此展开后 $[t^s]$ 余项次数至多 $s+1$。这也适用于两邻列。

### 3.2 显式解析界

在 $|y|\le1/5$ 上有
$$
0.832\le|Q|\le1.25,\quad |DQ|\le0.3125,\quad
|W|>0.729,\quad |H|>0.78,\quad |H-Q|<0.052.
$$
事实上 $Q=(1-y^q)/(1-y)$，且 $W/Q$ 取正实部的平方根。由
$\Re\sqrt{1+z}\ge\sqrt{1-|z|}$（$|z|<1$）得
$2|H|\ge |Q|+\sqrt{|Q|^2-4|y|^{q-2}}$。用 $H=Q+y^{q-2}/H$ 进一步得到
$$
|DH|\le\frac{0.3125+0.08/0.78}{1-0.04/0.78^2}<0.445.
$$
故 $|\lambda-1|<0.261,\ |h|<0.48$，另有 $|\mu-1|<0.0104,\ |D\log\mu|<0.05$，后一式可直接对 $-y^{q-1}/H$ 求导。

在 $|t|\le R=7/50$ 时，Rouché 定理给出 $y\lambda(y)=t$ 在 $|y|<1/5$ 中唯一的根，$y\mu(y)=t$ 同理。两反函数解析，且
$$
|f|<0.31,\quad |g|<0.011,\quad |A_-|\le10,\quad
|\log(A/A(0))|<3.
$$
最后两个界可从振幅直接代入。具体地，$|W-1|\le0.354$，$|H/W-1|<0.072$，$|(H+\lambda)/2-1|<0.282$。对于模型 I，再用 $|Q-y^{q-1}-\lambda|<0.021$ 将 $A_{\rm I}/2$ 写成 $H/W$ 乘以距 1 小于 0.05 的因子。对于 IV，$t A_{\rm IV}/\lambda=\lambda/W$。各因子使用 $|\log(1+z)|\le-\log(1-|z|)$ 即得所需界。对次项直接用 $|H_-|<0.052$ 及上述下界即可。

### 3.3 比值的显式递推

用[低列展开第 2 节](edge-expansion.md)的记号，改写 $\xi=1/n$。本题 $f'(0)=1$，置
$$
a_i=[t^i]f'(t),\qquad b_i=[t^i]\frac{A'(t)}{A(t)},\qquad
E_j=j!\xi^j[t^j]A(t)\exp(f(t)/\xi),\qquad u_j=E_{j+1}/E_j .
$$
这里 $b_i$ 仅为对数导数系数。$a_0=1,a_1=-1,\ -2\le b_0\le-1,\ |b_1|\le3$。递推为
$$
u_j=1+b_0\xi+
\sum_{i=1}^j(a_i+b_i\xi)
\frac{(j)_i\xi^i}{u_{j-1}\cdots u_{j-i}} .
$$
设 $\eta=1/16,\ r=9/10,\ X=\eta/r$，并记 $p_i^\pm=\max(0,\pm a_i+|b_i|/1000)$。下列三个界由 [chain_low.py](triple/chain_low.py) 验证。
$$
\sum_{i\ge1}p_i^- X^i<0.09,\qquad
\sum_{i\ge2}i p_i^+ X^i(1/\eta+2/r)<0.89,\qquad
\sum_{i\ge1}i p_i^- X^i(1/\eta+2/r)<2. \tag{4}
$$
由 Lagrange 反演，$[t^{l-1}]\partial_t F(y(t))=[y^l]\left(D F\right)\lambda^{-l}$。只需算到 $l=40$，当 $q\ge43$ 时 $Q$ 与 $y^{q-2}$ 的截断全部固定。对 $i\ge40$，Cauchy 界给出 $p_i^\pm\le (i+1)/(3R^{i+1})$，故用首项和公比上界 $(42/40)X/R$ 即可求和。

断言对 $0\le j\le s$，$r<u_j\le1$，且 $j\ge1$ 时
$$
-2<(u_j-u_{j-1})/\xi<-0.1.
$$
初值显然。已有的比值下界和 (4) 第一式给出 $u_j>1-0.002-0.09>r$。两份递推式相减，第 $i$ 项除去 $(a_i+b_i\xi)\xi$ 后等于
$$
\frac{(j-1)_{i-1}\xi^{i-1}}{u_{j-1}\cdots u_{j-i}}
\left(i-(j-i)\frac{u_{j-1}-u_{j-i-1}}{u_{j-i-1}}\right),
$$
$i=j$ 时括号就取 $i$。归纳假设使括号落在 $[i,i(1+2\eta/r)]$。所以 (4) 后两式控制了负项的绝对值和与二次起的正项和。一次项至多 $-0.997$，得两个差分界及 $u_j<1$，归纳完成。

### 3.4 次极点不会改变符号

令 $V_j$ 为 $E_j$ 中以 $A_-,g$ 替换 $A,f$ 的结果。对 $j=s-1,s,s+1$，$\xi\le\xi_0=1/(16(s+1))$。在半径 $R$ 用 Cauchy 界，并逐项对 $\exp(g/\xi)$ 展开。由于 $g=O(t^{q-1})$，贡献到 $[t^j]$ 的每项只使用小于 $j$ 次的 $1/\xi$，所以可以先提出至少一次 $\xi/\xi_0$。由 $E_j\ge r^j$，
$$
\frac{|V_j|}{E_j}
\le\frac{\xi}{\xi_0}\frac{10 j!\xi_0^j}{(Rr)^j}\exp(0.011/\xi_0)
\le15(3/5)^j\,16(s+1)\xi<10^{-8}\xi .
$$
这里 $1/(16Rr)<1/2,\ \exp(0.176)<1.2$，最后一式只要检查 $s=64$。由上一步 $u_s/u_{s-1}\le1-0.1\xi$，故 $(E_{s-1}+V_{s-1})(E_{s+1}+V_{s+1})<(E_s+V_s)^2$。由 (3) 及阶乘因子还原得 (1)。$\square$

## 4. 中间区域的统一区间证书

### 4.1 可直接复用的积分公式

在正实数 $y$ 上定义 $h=D\log\lambda,\ v=Dh>0$，选 $h=k/m$，这里的斜率已在[嵌套链](chains.md)证明严格递增。令
$$
\tau=mv,\quad \sigma=1+h,\quad \Gamma=h\sigma^2/v.
$$
将[三模式锐界的积分证明](triple-sharp.md)第 4 节中用作 $1+h$ 的字母 $s$ 改为 $\sigma$。该证明的式 (3)、(4) 只依赖主项振幅、特征值的导数和两条圆弧上的界。为明确本页怎样应用，下面写出每一处参数变化。

取中心弧半角 $a$，在 $Y=ye^{i\theta},\ |\theta|\le a$ 上取
$$
|D^4\log\lambda(Y)|\le12Cv,\quad |D^3\log\lambda(Y)|\le6B_3 v,\quad
m_1=\frac{D A_j(y)}{A_j(y)},\quad
\left|\frac{D^2 A_j(Y)}{2A_j(y)}\right|\le m_2.
$$
设归一化后的次项和外弧被积函数的模均至多 $10\exp(-c\tau)$。按同一 Taylor 公式置
$$
\begin{aligned}
t_0&=v/(2\sigma),\qquad p_2=B_3v/\sigma,\qquad K=1+(t_0^2/2+p_2)a^2,\\
r_2&=t_0^2+2p_2+2t_0p_2 a+p_2^2 a^2,\quad
R_2=\frac{\sigma^2K^4}{12(1-\sigma^2K^2a^2/30)},\\
E&=m_1^2/2+m_2,\quad
F=r_2+2t_0|m_1|+|m_1|r_2 a+m_2K^2+(1+E a^2)R_2,\\
H_1&=|m_1+v/\sigma|+Fa,\quad b=1-Ca^2,\\
a_0&=\frac{15C}2+\frac{3F}{b^{5/2}}+\frac{105 B_3^2}{2b^{9/2}}+\frac{15H_1B_3}{b^{7/2}},
\qquad b_0=\frac{3C}{2b^{5/2}}+\frac{E}{b^{3/2}} .
\end{aligned}
$$
具体地，在该文第 4.2 节中将所有来自 $|\theta|\le1/2$ 的上界换为 $|\theta|\le a$。余弦双曲函数幂级数从四次起的相邻比上界变成 $\sigma^2 K^2 a^2/30$。高斯矩不变，二阶矩的截尾损失变为 $3\exp(-a^2\tau/4)$。因此若
$$
T_0\le\tau,\qquad cT_0\ge2,\qquad \sigma^2<4T_0,
$$
则取
$$
E_0=30\sqrt{T_0}\,\exp(-cT_0),\quad
E_1=4T_0 E_0+3\exp(-a^2 T_0/4),\quad
b_*=\frac{1-a_0/T_0-E_1}{1+b_0/T_0+E_0}.
$$
这些误差项随 $\tau\ge T_0$ 递减。只要 $b_*>0$，就有
$$
G\ge\Gamma b_*(1-\sigma^2/(4T_0)). \tag{5}
$$
这次程序直接验证 (5) 的右端严格大于 1，因而 $b_*>0$。由 $\widehat G\ge G$ 在右端为正时成立，得到所需结论。

### 4.2 两张区间表

用 $t=\min(y,1/y)$，本节的 $t$ 仅用于区间代换。正序表对应 $y\le1$，逆序表对应 $y\ge1$。下列记号取表中 $t$ 处的值
$$
A=Q(t),\quad B=B(t),\quad
(\rho,X,U)=\begin{cases}
(1,t,t^{q-2}),&y\le1,\\
(t^q,1,t^q),&y\ge1,
\end{cases}\quad
w=\sqrt{A^2+4U},\quad\Lambda=\rho+X(A+w)/2.
$$
$\Lambda$ 是对称矩阵
$$
\begin{pmatrix}B&t^{q/2}\\t^{q/2}&\rho\end{pmatrix}
$$
的最大特征值。原矩阵 $\left(\begin{smallmatrix} B(y)&y^{q-1}\\y&1\end{smallmatrix}\right)$ 的幂的左上角为 $P_m$。正点作对角相似变换，逆序表另乘 $t^q$，就得到这个对称矩阵。$B-\rho=XA$。

令 $v_0=v/t$，两表分别用 $u_0=h/t$ 或 $(q-h)/t$。把[根式微分](triple/radical.py)中的 $W^2$ 取成 $Q^2+4y^{q-2}$。$D^i\log\lambda$ 的分母为 $2^i W^{2i-1}(2\lambda)^i$，次数为 $(3q-2)i-(q-1)$。逆序时按此次数齐次化，再消去 $u_0,v_0$ 分子里的公因子 $t$。第 $i$ 次振幅导数的分母为 $2^{i+1}W^{2i+1}(2\lambda)^{b+i} y^e$，$b=1$ 只在模型 I 出现。逆序计算振幅比时，模型 II 的振幅还要共同乘 $t$。这样两张表都可以包含 $t=0$。

由 $m\ge256,\ k\ge304,\ qm-k\ge192$ 得 $\tau$ 的整数下界。程序取
$$
T_0=\left\lfloor\max\left(256\inf v,\ 304\inf(v/h),\
192\inf(v/(q-h))\right)\right\rfloor ,
$$
每个下确界可用更小的区间下端点代替，在消失处用 $v_0/u_0$。若整段 $h\le1/16$ 则直接用第 3 节。

### 4.3 中心弧、外弧和衰减率

写 $V_A=D_t^2\log A,\ V_P=D_t^2\log(w^2)$，$D_t=t\partial_t$。由指数分布的方差和 $\cos x\ge1-x^2/2$，
$$
|W(Y)|/W(y)\ge w_c=\sqrt{1-a^2V_P/2}.
$$
另取 $\xi=0.16$ 或 $0.30$，暂用
$$
|\lambda(Y)|/\lambda(y)\ge \lambda_c=1-va^2(1+\xi)/2.
$$
对根式导数分子各项取绝对值，在正点求值，分母用 $w_c,\lambda_c$，即得所需的 $C,B_3,m_2$。程序要求 $w_c>1/2,\lambda_c>0,\ Ca^2<\xi$。由实部 Taylor 公式，首次触及 $\lambda_c$ 时仍有
$|\lambda(Y)|/\lambda(y)\ge\exp[-v a^2(1+Ca^2)/2]>\lambda_c$，故上述暂用的界成立。

用 $A_c=A(1-a^2V_A/2)>0$ 作为 $Q$ 归一化后模的下界。程序验证 $A_c^2>4U$，因此根式与 $Q$ 的比取实部为正的分支。令
$$
D_0=A_c(1+\sqrt{1-4U/A_c^2}),\quad
c_1=\frac{(A+w)/2-2U/D_0}{\Lambda v_0}.
$$
由 $\mu(Y)=1-2Y^{q-1}/(Q(Y)+W(Y))$，有 $1-|\mu(Y)|/\lambda(y)\ge c_1v$。在逆序表还略去了一个因子 $1/t\ge1$。

对 $a\le|\theta|\le\pi$，求下界 $1-|B(Y)|/B(y)\ge t\omega$。当 $a\le|\theta|\le\pi/q$，将模平方展开并用 $\sqrt{1-2z}\le1-z$，可取
$$
\omega_1=\frac{\sum_{i=1}^q t^{i-1}(1+t^2+\cdots+t^{2(q-i)})(1-\cos(ia))}{B^2}.
$$
当 $|\theta|\ge\pi/q$，用几何级数的分子模至多 $1+t^{q+1}$，令 $g=1-\cos(3.14/q)$，得到
$$
\omega_2=\frac{g-2t^q/B^2}{(1-t)^2+2gt}.
$$
若 $qa\ge3.15$，则只用第二式，并改用 $g=1-\cos a$。两式均以八次 Taylor 多项式作为余弦的上界，故 $g$ 是下界。若 $qa$ 落在 $\pi$ 与 3.15 之间，取两式的较小值仍然有效，因为第二式已覆盖整段。再把 $\omega$ 截到不超过 $1/4$ 与 $A/(2B)$。

对称矩阵的左上角下降 $t\omega B$，记新最大特征值为 $\Lambda_d$。定义
$$
A_d=A-(t/X)\omega B,\qquad
c_2=\frac{\omega B}{2\Lambda v_0}
\left(1+\frac{A+A_d}{w+\sqrt{A_d^2+4U}}\right).
$$
由两特征值直接相减有 $1-\Lambda_d/\Lambda=c_2 v$。最后取 $c$ 为 $c_1,c_2,1/(4v)$ 的共同正下界。

**振幅常数。** 在外弧上，按路径取绝对值，$P_i$ 由未缩放的新特征值的 $i$ 次幂控制。$A_P\ge1/2$。对于 $T_i=\sum_{l=0}^iP_l$，几何和因子除以 $A_T$ 至多 $w/A_d\le2\sqrt2<3$，因为 $A_d\ge A/2,\ 4U\le A^2$。中心弧次项的 $P_i$ 振幅之比至多 $1+1/w_c\le3$，$T_i$ 的至多 $1/w_c\le2$。表中 $S_{m-d'}$ 对 $d'=-1,0,1$ 至多再移位一次，按正项加总并用 $cv\le1/4$，统一振幅常数可取 $3\exp(2cv)<10$。这给出第 4.1 节的两项假设。

### 4.4 检查结果

[chain_bulk.py](triple/chain_bulk.py) 从每张表的 32 个等分区间开始。只要能找到一组 $a,\xi$ 满足全部不等式就接受该段，否则平分后重新验证两半。若分割达到上限仍不成立，程序会报错。所有四则运算和平方根均在 $2^{-68}$ 网格上向外取整，指数函数用 $(1+x/4096)^{4096}\le e^x$ 取下界。

| $q$ | 短行位置 | 低列系数 | 高列系数 | 中间区域的区间数 |
|---:|---:|---:|---:|---:|
| 4 | 522496 | 370266 | 148490 | 199 |
| 5 | 653056 | 370266 | 148442 | 251 |
| 6 | 783616 | 370266 | 148386 | 269 |
| 7 | 914176 | 370266 | 148322 | 335 |
| 8 | 1044736 | 370266 | 148250 | 460 |

这完成了 (1) 和 (2) 的证明。$\square$

## 5. 复核

~~~sh
python3 triple/chain_low.py
python3 triple/chain_edges.py
python3 triple/chain_bulk.py
python3 triple/chain_checks.py
~~~

前三个程序构成证明的有限部分。第四个程序另以长度递推检查正序、逆序和端点移位，核对低列首项，并在 $\mathbb F_{1009}$ 上用截断 Taylor 级数检查根式的两条分支，共 5,001 个点。此证明没有在 Lean 中形式化。
