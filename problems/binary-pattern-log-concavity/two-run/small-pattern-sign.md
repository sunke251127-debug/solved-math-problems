# A finite sign test for extra patterns of four to six bits

[中文](small-pattern-sign.zh-CN.md) · [Three bits](dimer-sign.md) · [High scores](global-tail.md) · [Exact checks](verify_small_sign.py) · [Arbitrarily many roots](many-roots.md)

<a name="result"></a>
## 1　Statement and scope

Let $2\le p\le4$, so the extra pattern has length $p+2$. Use the [four orientations](envelope.md) and the [original weights](global-tail.md). Any split into two positive run lengths is allowed. At word length $n\ge1$ and score $k\ge1$ write $b_i=b_{n,i}(z)$. Put

$$
 r=k+\rho,\quad \sigma=\epsilon+d-\rho,\quad
 \Delta(z)=b_k^2-b_{k-1}b_{k+1},\quad G=(k+1)\Delta/b_k^2 .
$$

| Orientation | I | II | III | IV |
|---|---|---|---|---|
| $(\epsilon,\rho,d)$ | $(1,1,0)$ | $(1,0,0)$ | $(0,0,0)$ | $(0,0,1)$ |

**Theorem.** We have $\deg\Delta\le r$ and, for every $0\le t<r$, the inequality $[z^t]\Delta\ge0$. If the center is supported, the constant term is strictly positive. At every positive weight on this support,

$$
 \boxed{\quad -G/z<4/(k+1).\quad} \tag{1}
$$

The determinant $\Delta$ has a positive root exactly when both conditions below hold.

$$
 r=2l+1,\qquad n\ge\sigma+(p+2)(l+1).
 \tag{2}
$$

In that case the root is unique and simple. The determinant is positive before the root and negative after it. From the root onwards the loss $-G/z$ increases strictly to an [explicit sharp bound](#top). Otherwise the determinant is strictly positive throughout. All statements about strict sign assume a supported center.

**The cutoff at six bits is exact.** [Three bits](dimer-sign.md) also satisfy the coefficient assertion. For every $p\ge5$ take orientation IV, $k=4$ and $n=p+6$. The center and right neighbor can only use zero dimers. The left neighbor allows one and the constant term on the right is positive. Thus $[z]\Delta<0$ even though $r=4$ is even. This rules out the extension of the coefficient assertion. The interval problem compares $G$ with a moving reference $D$ and requires a separate argument.

<a name="negative"></a>
**All positive odd degrees occur.** For any split and orientation with $p\ge5$, choose $m\ge0$ and $r\ge2m+3$. Set

$$
 n=k+d+r+(p-2)m+(p-3).
$$

The minimum length for $i$ dimers is $k+d+r+(p-2)i$, with an extra $\epsilon$ if $2i=r$. At the center, $m$ dimers leave $p-3$ steps. On the right they leave $p-5$. On the left, $m+1$ dimers leave one step before the possible boundary charge. All three entries are supported at those degrees and vanish above them. Thus

$$
 \deg\Delta=2m+1<r,\qquad
 [z^{2m+1}]\Delta=-[z^{m+1}]b_{k-1}\,[z^m]b_{k+1}<0.
$$

The maximum allowed degree $r$ may be even or odd. The example above uses $m=0$.

<a name="kernel"></a>
## 2　Summing over row indices

Put

$$
 C=\frac{x}{1-x},\quad L=x+\cdots+x^p,\quad
 a=CL,\quad b=x^p C^2,\quad c=\epsilon C,\qquad
 T=\frac{x^\sigma}{(1-x)^{1+d-\rho}} .
$$

Here the unsubscripted $b$ is the generating function of one dimer. Starting with $F_{-1}=0,F_0=1$, set $F_{j+1}=aF_j+zbF_{j-1}$ and write $H_j=F_j+cF_{j-1}$. The [monomer and dimer expansion](global-tail.md) gives

$$
 b_k=[x^n]T(x)H_r(x).
 \tag{3}
$$

Only $r$ changes for the two neighbors. A monomer starts at degree $2$ and a dimer at $p+2\ge4$. The earliest support in each summand can therefore be reached without dimers, and all subsequent lengths occur. In particular a supported center has $b_k(0)>0$. Each dimer uses two row steps, so each contributing degree at row $j$ is at most $\lfloor j/2\rfloor$. This gives the stated determinant degree.

Use two length variables $x,y$, indicated by subscripts $x,y$ on the functions. Mark the row by $u$ and set $v=zu$ before treating $u,v$ as independent variables. Put

$$
 X=v b_x,\quad Y=v b_y,\quad J=1-XY,\quad
 A=a_x+X a_y,\quad B=a_y+Y a_x,\quad
 P=(J^2-uAB)^{-1}.
$$

The generating function $U=\sum_{j\ge0}u^j H_j(x)H_j(y)$ satisfies

$$
 U=P\big[J(1+u c_xc_y)+u(c_xB+c_yA)\big].
 \tag{4}
$$

Indeed, start with $c=0$. The square series is $JP$ and the two series $\sum_{j\ge1}u^j F_j(x)F_{j-1}(y)$ and its transpose are $uAP,uBP$, respectively. Substitution into the three recurrences verifies all three expressions. Expanding $H_j$ gives (4).

Let $\mathcal D$ denote $U$ minus the average of $\sum_{j\ge1}u^jH_{j-1}(x)H_{j+1}(y)$ and its transpose. Then

$$
 \begin{aligned}
 \mathcal D
 &=\left(1-\frac{X+Y}2\right)U
   -\frac{u}{2J}\left((a_xA+a_yB)U+
    a_x(c_x+Xc_y)+a_y(c_y+Yc_x)\right)\\
 &=-\frac u2\,\frac{(A-B)^2}{J^2}U
   +\mathcal E,\qquad \deg_u\mathcal E\le1 .
 \end{aligned}
 \tag{5}
$$

The first line uses $H_1=a+c$ and the homogeneous recurrence thereafter. The last term has degree at most one in $u$. For the second line use $J(a_xA+a_yB)=A^2+B^2-(X+Y)AB$ and (4). Thus for $t\le r-2$, multiplying the first term on the second line by $T_xT_y$ and taking $[u^{r-t}v^t x^ny^n]$ gives exactly the desired coefficient.

<a name="slices"></a>
## 3　Products of symmetric coefficient sequences

Say a bivariate series belongs to $\mathcal S$ if every homogeneous part has nonnegative symmetric coefficients nondecreasing towards the center. Put $h_j=\sum_{i=0}^j x^i y^{j-i}$. Subtracting consecutive levels shows that each part is equivalently a nonnegative combination of $(xy)^i h_j$. The product of two $h$ polynomials retains this property. Thus $\mathcal S$ is closed under sums and products. A log-concave nonnegative sequence $f$ with no internal zeros gives such a product $f(x)f(y)$. In particular,

$$
 W\in\mathcal S\quad\Longrightarrow\quad
 [x^ny^n]\left(-\tfrac12(x-y)^2 W\right)
 =[x^{n-1}y^{n-1}]W-[x^ny^{n-2}]W\ge0 .
 \tag{6}
$$

It therefore suffices to check, coefficientwise in $u,v$, the series $U((A-B)/(x-y))^2$. Write $S=1+x+\cdots+x^{p-1}$ and $E=(1-x)^{-2}(1-y)^{-2}$. Direct expansion gives

$$
 \begin{aligned}
 (A-B)/(x-y)&=D_0+v D_1,\\
 D_0&=\sum_{i\ge1}\min(i,p)h_i,\quad D_1=x^2 y^2 E h_{p-1},\\
 AB&=a_xa_y+v x^4y^4 R+v^2 b_xb_y a_xa_y,\\
 R&=E(x^{p-2}S_y^2+y^{p-2}S_x^2),\\
 c_xB+c_yA&=\epsilon(xy K_0+v x^3 y^3 K_1),\\
 K_0&=\frac{L_x+L_y}{(1-x)(1-y)},\qquad
 K_1=E(x^{p-1} S_y+y^{p-1} S_x).
 \end{aligned}
 \tag{7}
$$

Here $D_1$ follows from $b_xa_y-b_ya_x=x^2y^2 E(x^p-y^p)$. Expand $P=\sum_{m\ge0}u^m(AB)^m/J^{2m+2}$. In the first term of (4) cancel one $J$. The remaining denominators supply only factors $b_x^j b_y^j$ and nonnegative constants. The coefficients of $a,b,C,T$ are log-concave with no internal zeros. The coefficient of $K_0$ at $(i,j)$ equals $\min(i,p)+\min(j,p)$. These paired factors all belong to $\mathcal S$.

**All exceptions.** After removing the homogeneous parts in the table, $R,K_1$ both belong to $\mathcal S$. We list the polynomials in order of degree and write $Q=x^2+y^2$.

| $p$ | $R$ | $K_1$ |
|---|---|---|
| $2$ | None | None |
| $3$ | None | $Q$ |
| $4$ | $Q$ | $x^3+y^3,\ 2(x^4+y^4)+3xyQ$ |

The table has a short finite check. For $R$ use $(a_0,q)=(p-2,2)$ and for $K_1$ use $(a_0,q)=(p-1,1)$. Put $f(i)=(i-a_0+1)_+$ and $g(i)=\sum_j [x^j]S^q\, (i-j+1)_+$. The coefficient is $f(i)g(j)+g(i)f(j)$. Compare $(i,j)$ with $(i+1,j-1)$ for $j\ge i+2$. Write $b_0=\max(a_0,q(p-1))$. When $i\ge b_0$, both functions are affine and one step towards the center gives an increase of $2p^q(j-i-1)$. For each remaining $i$ it is enough to check $i+2\le j\le b_0+2$. Indeed, starting at $j=b_0+1$ the increase is affine in $j$ with nonnegative slope. The table lists exactly the degrees where a decrease occurs.

For $p=3$ the product $Qh_i$ with $i\ge1$ belongs to $\mathcal S$. Hence the exception in $K_1$ disappears on multiplication by either $D_0$ or $D_1$. This proves the lower coefficient assertion for $p=2,3$.

<a name="six"></a>
## 4　Parity at six bits

Take $p=4$. The coefficients of $Q^m h_1$ repeat each entry in row $m$ of Pascal's triangle twice, so the product belongs to $\mathcal S$. Each $Q^m h_{2a-1}$ also belongs to $\mathcal S$ since $h_{2a-1}=h_1 h_{a-1}(x^2,y^2)$ and products in the squared variables preserve symmetry and unimodality. In particular $R^mD_1$ belongs to $\mathcal S$ by expanding $R=Q+(R-Q)$.

**The product $R^m D_0$.** The homogeneous component of $R$ immediately after $Q$ is $V=2h_1h_2$. Since $R-Q-V$ belongs to $\mathcal S$, we need only handle $(Q+V)^mD_0$. Terms containing $V$ already have the required property but we reserve some of them to compensate for decreases in $Q^mD_0$. Specifically, for $a,m\ge1$,

$$
 Q^m h_{2a} + m Q^{m-1}h_1h_2 h_{2a-1}\in\mathcal S.
 \tag{8}
$$

Put $y=1$, multiply by $1-x$, and check only through degree $m+a$. The first term can give a negative contribution at degree $2j+1$ where $j\ge a$. Its contribution there is $-\binom{m}{j-a}$. Write $N=m-1,\ i=j-a$, so $i+j\le N$. The second term contributes

$$
 m\left(2\left[\binom Nj-\binom Ni\right]
       +\binom N{j-1}-\binom N{i-1}\right)
 \ \ge\ m\left(\binom Ni-\binom N{i-1}\right)
 =(m-2i)\binom mi .
$$

Here $i\le j-1\le j\le N-i$ and $m-2i\ge a+1$, proving (8). Since $2\min(2a-1,4)\ge\min(2a,4)$, the terms containing exactly one $V$ cover all the second terms in (8), with each component used only once. This puts $R^mD_0$ in $\mathcal S$.

**The boundary.** Multiplying by $h_3$ makes both exceptional parts of $K_1$ symmetric unimodal. Hence $K_1D_1$ causes no difficulty. In the product of the boundary factor in (7) with $(D_0+vD_1)^2$ only the coefficient linear in $v$ remains. After removing the common $x^3y^3$ and multiplying by $R^m$, we get

$$
 R^m D_0 F,\qquad F=K_1 D_0+2K_0 E h_3 .
$$

Both exceptional parts of $K_1$ times any $h_i$ with $i\ge2$ are symmetric unimodal by direct summation. We therefore need only degrees four and five of $F$. Their coefficients are

$$
 (3,5,4,5,3),\qquad(12,27,33,33,27,12).
$$

Degree five already works. Write the fourth part as $F_4=h_1 B_3$, where $B_3$ has coefficients $(3,2,2,3)$. For $i\ge2$, the product $B_3 h_i$ belongs to $\mathcal S$, so $Q^j F_4 h_i$ does as well for every $j\ge0$. For $i=1$, use $F_4=3h_2(x^2,y^2)+5xy h_1(x^2,y^2)+x^2y^2$ and multiply each term by $Q^j h_1$. Expanding $R=Q+(R-Q)$ now puts $R^mD_0 F$ in $\mathcal S$. By (5) and (6) this covers all $t\le r-2$.

<a name="last"></a>
## 5　One degree below the top

Write $[f]=[x^n]f(x)$, $B_j=T b^j$ and $H=x^p C$. The last symbol $H$ has no row index. We use one elementary comparison. If $F$ has log-concave coefficients with no internal zeros and $a\le b$, $w\ge0$, then In (9), nonnegative shifts are applied to the same fixed coefficient index.

$$
 [Fx^b][Fx^{a+w}]\ge[Fx^a][Fx^{b+w}].
 \tag{9}
$$

The two indices on the left are closer. Here $a,b$ are nonnegative integer shifts. We sum only with nonnegative weights. Every exponent of $H$ exceeds every exponent of $L$.

**Odd row $r=2l+1$.** When $l=0$ omit all terms involving $B_{l-1}$. We have

$$
 \begin{aligned}
 [z^{2l}]\Delta
 =&\big((l+1)[B_l a]+\epsilon[B_l C]\big)^2\\
 &-[B_l]\left(\binom{l+2}2[B_l a^2]+\epsilon(l+1)[B_l a C]\right)\\
 &-[B_{l+1}]\left(\binom{l+1}2[B_{l-1}a^2]+\epsilon l[B_{l-1} a C]\right).
 \end{aligned}
$$

The two products on the second line are bounded by $[B_l a]^2$ and $[B_l a][B_l C]$ respectively, by (9). The same bounds apply on the third line. Indeed, with $F=B_{l-1} C^2$ it suffices to prove

$$
 [FHL]^2\ge[FH^2][FL^2],\qquad
 [FHL][FH]\ge[FH^2][FL].
$$

In the first inequality split the two large $H$ exponents and the two small $L$ exponents evenly between the factors. In the second one of the small exponents is zero. Both follow by summing (9). Now use $\binom{l+2}2+\binom{l+1}2=(l+1)^2$.

**Even row $r=2l$.** Put $F=B_{l-1}C$ and $V=[FH]$. Expansion gives

$$
 [z^{2l-1}]\Delta =
 V\big(l(l+1)[F C L^2]+2\epsilon l[F C L]\big)
 -[F(lL+\epsilon)][F C H((l+1)L+\epsilon)].
 \tag{10}
$$

For $\epsilon=0$, the inequality $[FH][F C L^2]\ge[FL][F C H L]$ follows by summing (9). Suppose $\epsilon=1$. Write $F=x^a/(1-x)^u$, where $u=2l-\rho$. Put $y=n-a-p-1$. For $y\le0$ the subtracted product in (10) vanishes. Now assume $y\ge1$ and put $t=y+p$. For $0\le i,j\le p$ write

$$
 Y_i=[F x^i],\quad Z_j=[F C H x^j],\quad
 X_j=[F C x^j],\quad g_v=\binom{u+v}u
$$

Use the same definition of $X_j$ through $j=2p$. Extend $g_v$ by zero at negative indices. Then $V=g_y$, $X_j=g_{t-j}$, $Y_i=u g_{t-i}/(t+1-i)$ and $Z_j=(y-j)_+ g_{y-j}/(u+1)$. Using $g_{t-i}g_{y-j}\le g_y g_{t-i-j}$ gives

$$
 Y_i Z_j\le \frac{u}{u+1}\frac{(y-j)_+}{t+1-i} V X_{i+j}.
 \tag{11}
$$

Multiply (10) by $(u+1)(t+1)$. With the indices in the order $(i,j)$, formula (11) gives bounds of the form $u w V X_{i+j}$ for the scaled products. We may use

$$
\begin{array}{c|cccc}
 (i,j)& i,j\ge1 & i\ge1,\ j=0 & i=0,\ j\ge1 & (0,0)\\
 \hline
 w & t & t & t-2 & t-p .
\end{array}
$$

For example $(t-p)(t+1)\le t(t+1-i)$ since $i\le p$. The pure term at $(i,j)$ leaves at least $u(t+1)V X_{i+j}$ because $l(l+1)\ge u$. The two mixed terms at each $i\ge1$ leave at least $2u^2 V X_i$, by

$$
 2l(u+1)(t+1)-lut-(l+1)u(t-2)-2u^2
  =(2l-u)(t+1)+u(4l+3-2u)\ge0.
$$

Only $(1,1)$ and the mixed terms at $i=1$ are needed to cover the missing corner. In fact $X_0\ge X_1\ge X_2$ and the two exact binomial steps give

$$
 (t-p)X_0\le (u+t)X_1-X_1
 =(u+t-1)X_2+uX_1\le (t+1)X_2+2uX_1 .
$$

Multiplication by $uV$ proves (10). This argument for the penultimate coefficient works for all $p\ge1$.

<a name="top"></a>
## 6　From coefficients back to weights

For strictness, first suppose $r\ge2$ and put $F=T(a+c)a^{r-2}$. The constant term is $[Fa]^2-[F][Fa^2]$. Since $a+c=C(L+\epsilon)$ has log-concave coefficients without internal zeros, (9) applies. For $r=1$ use $F=T$. The middle coefficient is $[F(a+c)]$ and the right one is $[F(a+c)a]$, giving the same comparison. At a supported center with $[Fa]>0$, let the first degree of $F$ be $q$. In both copies of $a$, choosing exponent $n-q\ge2$ gives a strict term in (9). If $r=1$ and $[Fa]=0$, the right coefficient vanishes and the constant term remains strictly positive. Here the use of log-concavity for products follows by convolution. The order-two minors of the product of the two lower triangular Toeplitz matrices are sums of products of nonnegative minors.

For even $r$ only the square can contribute at the top. For $r=2l+1$,

$$
 [z^r]\Delta=-[B_l][B_{l+1}],\qquad
 M=[z^l]b_k=(l+1)[B_l a]+\epsilon [B_l C].
$$

The leading term of the right neighbor occurs exactly under (2). In that case $[B_l]$ and $M$ are also positive. As $p\ge2$ and $a$ dominates $xC$ coefficientwise, (9) gives

$$
 [B_l][B_{l+1}]
 \le [B_l][B_l(xC)^2]\le [B_l xC]^2\le [B_l a]^2.
$$

It follows under (2) that

$$
 -\frac Gz <
 \frac{(k+1)[B_l][B_{l+1}]}{M^2}
 \le\frac{k+1}{(l+1)^2}\le\frac4{k+1}.
 \tag{12}
$$

The strict sign comes from the constant term of the determinant. The first fraction is the exact limit as $z\to\infty$. In the reciprocal of $z$ the polynomial $\Delta/z^r$ has negative constant term and nonnegative higher coefficients, at least one strictly positive. This gives a unique simple positive root. Past it, $-\Delta/z^r$ is nonnegative and strictly increasing while $(b_k/z^l)^2$ is positive and nonincreasing. This proves the claimed monotonicity.

**Consequence for high scores.** For $p=2,3,4$ the bound (1) is uniform over all positive weights, giving the first [tail bound](global-tail.md) as $k\to\infty$. Together with [three bits](dimer-sign.md#score), this leaves $p\ge5$ for the uniform problem. The counterexample for $p\ge5$ leaves open the use of other methods.

For each width the [sharp version](fixed-rate.md#full) replaces $4/(k+1)$ by $C_p/(k+2)$ and gives sequences approaching the constant.

### Lean coverage

[Word counts and the determinant](../Lean/Patterns/SmallSignLiteral.lean) · [All odd counterexamples](../Lean/Patterns/SmallSignFailure.lean) · [Ring identities behind (4) and (5)](../Lean/Patterns/SmallSignSeries.lean) · [Parity estimate in (8)](../Lean/Patterns/SmallSignParity.lean) · [Binomial form of (10) for $\epsilon=1$](../Lean/Patterns/SmallSignEven.lean) · [First and last signs](../Lean/Patterns/SmallSignHighest.lean) · [Positive roots](../Lean/Patterns/SmallSignRoot.lean)

The Lean files cover these steps. The generating series, the closure argument on symmetric slices and the full word-level sign theorem still require a formal connection. The [integer script](verify_small_sign.py) checks the algebra and independent word counts. Finite tests do not establish the general statement.
