# 靠近低列的统一展开

[多模式定理](pattern-families.md)给出了每个有限位置的严格下界和固定列的极限。这里处理另一个问题。当 $k$ 可以随 $n$ 增长时，差值是从哪一侧接近极限的？本文的估计在一整段 $s\le\eta n$ 上一致有效，其中 $\eta>0$ 只依赖于固定的模式和权重。

应用见[多重命中的分界与单次命中的变号](edge-laws.md)。下文的复变量只用于控制余项。核心计算是相邻系数比的递推。

## 1. 适用条件与结论

记 $t$ 为总分的标记变量，$x$ 标记串长。允许整体乘 $t^e$，其中 $e=0$ 或 $1$。这样 $b_{n,k}=[x^n t^s]F(x,t)$，$s=k+e$。对于相邻列的比较，令

$$
\widehat G=(s+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),\qquad
\Psi_s(1/n)=\frac{\widehat G-1}{s}.
$$

**假设。** 在 $t=0$ 的邻域内，有分解

$$
F(x,t)=
\frac{A(t)}{1-x\exp f(t)}
+\frac{B(t)}{1-x\exp g(t)}
+\frac{P(x,t)}{R(x,t)} .\tag{1}
$$

这里 $A,B,f,g$ 及关于 $x$ 的多项式 $P,R$ 的系数在 $t=0$ 解析，均有实 Taylor 系数。要求
$$
R(x,0)=1,\quad f(0)=g(0)=0,\quad A(0)>0,\quad
d=f'(0)>0,\quad b=g'(0),\quad |b|<d .
$$
本页的 $b$ 是导数，区别于带下标的计数。记
$$
C_s=A(0)d^s+B(0)b^s,\qquad
\delta_s=\frac{C_s^2-C_{s-1}C_{s+1}}{C_s^2},\qquad
\kappa=-\frac{f''(0)}{d^2}.
$$

**定理 1。** 存在 $s_0\ge2,\eta>0$，使得对于 $s_0\le s\le\eta n$，三个相邻计数均正，且

$$
\boxed{\displaystyle
\frac{\widehat G-1}{s}=\delta_s+\frac{\alpha_s}{n}
+O\!\left(\frac{s+1}{n^2}\right),\qquad
\alpha_s=\kappa+O\!\left((s+1)^2(|b|/d)^s\right).} \tag{2}
$$

更准确地，左侧可以写成 $y=1/n$ 的有理函数 $\Psi_s(y)$，满足 $\Psi_s(0)=\delta_s,\ \Psi_s'(0)=\alpha_s$，且在 $0\le y\le\eta/s$ 上

$$
\Psi_s'(y)=\alpha_s+O((s+1)y),\qquad
\Psi_s(y)=\delta_s+\alpha_s y+\beta_s y^2+O((s+1)^2y^3),\qquad \beta_s=O(s+1).
\tag{3}
$$

若 $b=0$，则 (2) 对所有 $s\ge4$ 成立，$\delta_s=0,\ \alpha_s=\kappa$。若再有 $\kappa=0$，则对所有 $s\ge6$，

$$
\boxed{\displaystyle
\beta_s=-\frac{(\log A)''(0)}{d^2}
-\frac{(s-1)f'''(0)}{d^3}.} \tag{4}
$$

所有大 $O$ 常数均与 $n,s$ 无关。减小 $\eta$ 允许覆盖有限个固定列，只要所用的相邻 $C_j$ 都为正。

**推论。** 若 $\kappa>0$，则对充分大的 $s$，$\Psi_s$ 在上述小区间内严格递增。$\delta_s\ge0$ 时 $\widehat G>1$。若 $\delta_s<0$，则存在唯一的实临界长度 $n_s^*$，使得本区间内 $n<n_s^*$ 时 $\widehat G>1$，$n>n_s^*$ 时 $\widehat G<1$，并有

$$
n_s^*=-\frac{\alpha_s}{\delta_s}+\frac{\beta_s}{\alpha_s}
+O((s+1)^2|\delta_s|)
=\frac{\kappa}{|\delta_s|}+O((s+1)^2).\tag{5}
$$

这里实临界长度指有理函数在 $y=1/n_s^*$ 处为零。计数本身仍只定义在整数上。对 $\kappa<0$ 反转符号即可。右端系数可以由 (1) 的有限阶导数或[固定列多项式](fixed-column.md)精确计算。

事实上 $\delta_s=-A(0)B(0)(d-b)^2(db)^{s-1}/C_s^2$。当 $\delta_s\ne0$ 时，其绝对值与 $(|b|/d)^s$ 同阶。由 (3) 先增大 $s_0$、再减小 $\eta$，导数至少为 $\kappa/2$，故零点 $y_*$ 在 $0$ 与 $\eta/s$ 之间且 $y_*=O(|\delta_s|)$。将 $y_*=-\delta_s/\alpha_s+O((s+1)|\delta_s|^2)$ 代回 $0=\delta_s/y_*+\alpha_s+\beta_s y_*+O((s+1)^2 y_*^2)$ 得 (5)。

## 2. 相邻系数比的递推

由于 $R(x,0)=1$，展开 $1/R=\sum_{i\ge0}(1-R)^i$，取 $[t^j]$ 只需 $i\le j$。因此 $[t^j]P/R$ 是关于 $x$ 的次数至多为 $O(j+1)$ 的多项式。在 $s\le\eta n$、$\eta$ 充分小时，$s-1,s,s+1$ 三个下标上该余项的 $[x^n]$ 全为零。

定义
$$
E_j(y)=j!(y/d)^j[t^j] A(t)e^{f(t)/y},\qquad
V_j(y)=j!(y/d)^j[t^j] B(t)e^{g(t)/y}.
$$
两式均为 $y$ 的多项式，因为 $f(0)=g(0)=0$。$E_j(0)=A(0),\ V_j(0)=B(0)(b/d)^j$。令 $U_j=E_j+V_j$，则
$$
b_{n,k}=\frac{(dn)^s}{s!}U_s(1/n),\qquad
\Psi_s(y)=1-\frac{U_{s-1}(y)U_{s+1}(y)}{U_s(y)^2}. \tag{6}
$$

先只看第一项 $E_j$。令 $u_j=E_{j+1}/E_j$，并令
$$
a_i=\frac{[t^i] f'(t)}{d^{i+1}},\qquad
h_i=\frac{[t^i]\left(A'/A\right)(t)}{d^{i+1}}.
$$
有 $a_0=1,a_1=-\kappa$。对 $A(t)e^{f(t)/y}$ 求导、提取系数并除以 $E_j$，得到精确递推
$$
u_j=1+h_0 y+
\sum_{i=1}^j (a_i+h_i y)\frac{(j)_i y^i}{u_{j-1}\cdots u_{j-i}},\qquad
(j)_i=j(j-1)\cdots(j-i+1). \tag{7}
$$

**局部界。** 给定任意小的 $0<\varepsilon<1/2$，存在 $c>0,M>0$，使得在复圆盘 $|y|\le c/(s+2)$ 上，所有 $0\le j\le s$ 都满足
$$
|u_j-1|\le\varepsilon,\qquad |u_j-u_{j-1}|\le M|y|\quad(j\ge1).
\tag{8}
$$

以下给出常数选择的理由，避免将固定 $j$ 的展开直接用于增长的列号。由解析性可取 $K,H\ge1$，使 $|a_i+h_i y|\le K H^i$ 对 $|y|\le1$ 成立。设 $r=1-\varepsilon$。若先前的分母下界为 $r$，则 (7) 给出
$$
|u_j-1|\le |h_0|c+K\sum_{i\ge1}(Hc/r)^i.
$$
选 $c$ 充分小即归纳得到第一式，且每个 $E_j$ 均非零。

在相邻两个递推式相减时，下降阶乘之差为 $i(j-1)_{i-1}$。对 $i<j$，两个倒数乘积的差由逐因子替换至多为 $i M|y|r^{-i-1}$，这是用较小下标的第二式作归纳。$i=j$ 时旧项不存在，只需下降阶乘之差。于是
$$
|u_j-u_{j-1}|
\le |y|\frac{KH}{r}\sum_{i\ge1}i(Hc/r)^{i-1}
+M|y|\frac{K}{r}\sum_{i\ge1}i(Hc/r)^i.
$$
继续减小 $c$ 使第二个和连同 $K/r$ 至多为 $1/2$，再选 $M$ 至少为第一项系数的两倍，就得到第二式。

因此 $\Psi_s^+=1-u_s/u_{s-1}$ 满足 $|\Psi_s^+(y)|\le M|y|/r$，由 (7) 有 $(\Psi_s^+)'(0)=-a_1=\kappa$。若 $a_1=0$，则
$$
u_j=1+h_0y+\big(j h_1+j(j-1)a_2\big)y^2+O_j(y^3).
$$
故 $\Psi_s^+$ 的二阶系数为 $-h_1-2(s-1)a_2$，恰是 (4)。

## 3. 另一项的误差与一致性

先选 $|b|<\nu<d$，再将 $\varepsilon$ 选到 $\nu<dr$。减小 $c$，使 $|t|\le c/\nu$ 时 $|g(t)|\le\nu|t|$ 且 $B$ 有界。在 $|t|=j|y|/\nu$ 上用 Cauchy 系数估计，再用 Stirling 界，得
$$
|V_j(y)|\le C j!\left(\frac{\nu}{jd}\right)^j e^j
\le C'\sqrt j\,(\nu/d)^j,\qquad 1\le j\le s+1.
$$
$y=0$ 时由连续性成立。由 (8)，$|E_j(y)|\ge A(0)r^j$，故可取 $\nu/(dr)<q<1$，使 $|V_j/E_j|=O(q^j)$。于是 $s$ 足够大时，(6) 中的三个 $U_j$ 在该圆盘上均非零，且在实区间上为正，$\Psi_s-\Psi_s^+=O(q^s)$。

由 Cauchy 导数估计，在半径减半的圆盘上
$$
\left|\frac{\Psi_s(y)-\Psi_s(0)}{y}\right|
\le M/r+O((s+2)q^s)=O(1).
$$
对这个解析商的 Taylor 级数再用一次 Cauchy 估计，在半径再减半的圆盘上就得到 (2)、(3) 中全部一致余项和导数界。选 $\eta$ 充分小使 $0\le y\le\eta/s$ 始终在此圆盘内。若有限个小下标上 $C_{s-1},C_s,C_{s+1}$ 均正，连续性允许继续缩小 $\eta$ 覆盖它们。

最后，若 $b\ne0$，有
$$
V_j'(0)=d^{-j}\left(j B'(0)b^{j-1}+\binom j2 B(0)g''(0)b^{j-2}\right)
$$
以及对 $E_j'(0)$ 的对应公式。代入 (6) 即有 $\alpha_s-\kappa=O((s+1)^2(|b|/d)^s)$。若 $b=0$，则 $g(t)=O(t^2)$，$V_j$ 在 $y=0$ 至少消失 $\lceil j/2\rceil$ 阶。取 $j=s-1,s,s+1$，在 $s\ge4$ 时不影响一阶系数，在 $s\ge6$ 时不影响二阶系数。此时 $C_j=A(0)d^j$ 对每个 $j\ge1$ 为正。定理得证。$\square$

## 4. 怎样验证二项分解

一个方便的充分条件是 $F=N(x,t)/D(x,t)$，其中分子分母为关于 $x$ 的多项式，系数在 $t=0$ 解析，且 $D(x,0)=(1-x)^2$。若

$$
t^{-2}D(1-tv,t)
$$

在 $t=0$ 解析并在该处有关于 $v$ 的两个不同实根 $d,b$，满足 $d>|b|$，隐函数定理就给出 $v_+(t),v_-(t)$。根 $x_\pm=1-tv_\pm(t)$ 对应 $f=-\log x_+,\ g=-\log x_-$。将 $D$ 除以 $(1-x/x_+)(1-x/x_-)$，得到 $R(x,0)=1$ 的多项式 $R$。若 $N(1,0)=0$，则

$$
A(t)=-\frac{N(x_+,t)}{x_+ D_x(x_+,t)},\qquad
B(t)=-\frac{N(x_-,t)}{x_- D_x(x_-,t)}
$$

在零点均可去奇，因为分母有一阶零点，分子至少一阶。减去两个简单分式后给出 (1)，余项分子系数解析可由多项式除法直接得到。最后核对 $A(0)>0$ 即可。

这也是对任意有限模式集合可用的检验条件。两组模式中若包含 $10$ 或 $01$，且没有单色模式，则[零分图](fixed-column.md)恰有两个自环。将自动机各边权改为 $t^{i+j}z^j$，得到 $T(t)$，其 $\det(I-xT(t))$ 在 $t=0$ 即为 $(1-x)^2$。用固定终位的末向量计算分子，必要时整体乘 $t^e$。能否得到两个不同的根、主项正性以及 $\kappa$ 的符号，还需按具体模式检验。

大幂系数的渐近展开和对数凹性有既有文献，如 [De Angelis 对解析函数大幂的研究](https://vdeangel.xula.edu/Publications/asy.pdf)。本文使用 (7) 直接控制相邻比值的差，在同一个估计中保留第二个解析项的交替效应。
