# A sharper two-row comparison and its Lorentzian proof

[Local theorem, notation and elementary squares](local-convolution.md) · [Lorentzian references and symbol convention](convolution-prior.md) · [Contribution register](../../../CONTRIBUTIONS.md#local)

This note tests the scope of Brändén–Huh's operator theorem. Both proofs below are deductions made for this review. The first changes one choice in the local proof. The second needs a symbol supported on three consecutive totals and an allocation of the two input deficits. Neither argument assigns priority to the inequality.

## Statement and boundary cases

Use exactly the assumptions of [local (3)–(4)](local-convolution.md). In particular $c\ge0$, the two gauges satisfy the stated initial inequalities, the supports are intervals and $h_m h_{m+2}>0$. Write $L=m+2$, $F(x)=x/(x-c)$ and
$$
A=\sum_{i+j=m}\frac{a_i b_j}{1-P_{ij}},\qquad
B=\sum_{i+j=L}a_i b_j F(D(i)+E(j)).
$$
Sum only over positive products. Then
$$
\boxed{A B\le h_{m+1}^2.}\tag{H}
$$

At a lower split, if both successors exist, (3) gives $0\le u_i,v_j\le1$. Their parallel sum $P_{ij}$ is at most $1/2$, with value zero when both vanish. If $a_{i+1}=0$, then $b_{j+2}>0$ by interval support and $h_L>0$. Thus $P_{ij}=v_j<1$ by (3). The other terminal case is symmetric. This proves $A$ is well defined and positive. The gauge conditions give $D(i)+E(j)>c$ on the upper row. Cauchy–Schwarz gives
$$
\frac{h_m}{A}=\frac1{\mathbb E_m[(1-P_{IJ})^{-1}]}
\le 1-\mathbb E_m P_{IJ}.
$$
Hence (H) implies (4), strictly improving its right side if $P$ is nonconstant on the lower splits. For example take $m=1$, $a=(1,1)$, $b=(1,1,1/2)$, $D(i)=E(i)=i$, $c=0$, $v_0=1/2$, $v_1=1$, $u_0=u_1=0$ and all unused losses zero. The hypotheses hold and $P_{01}=0$, $P_{10}=1/2$, $h_1/A=2/3<3/4$.

## Proof by reweighting the lower row

Use the notation $U_i,V_l,Z_l$ of [§3](local-convolution.md). Replace $\lambda U_i$ in (6) and the lower prefix by
$$
\lambda U_i W_i,\qquad W_i=(1-P_{i,m-i})^{-1},\qquad
\lambda=h_{m+1}/A.
$$
Set $W_i=1$ on zero products. The two total masses still agree, and the lower support has not changed. More explicitly, the support intervals of $U,V$ have endpoints moving right by zero or one as the total increases. If $V_l=0$ the two prefixes through $l-1$ are both empty or both full. Thus the same choices of $p_l$ and the same zero-product cases work, including $p_0=0$, $p_{m+1}=1$.

On a positive lower cell $X+Y=\lambda U_i W_i$. The first line of (7) uses only this sum and the parallel-sum square. Its left side becomes
$$
\frac{(1-P_{i,m-i})(X+Y)^2}{U_i}=\lambda^2 U_i W_i .
$$
The right side in (7) and its regrouping by upper splits are unchanged. The three squares (8) therefore give $B\le\lambda^2 A$, proving (H).

## A three-row symbol

Here is an independent proof. For the relevant Brändén–Huh (2020) statements see [Theorem 2.25 and the following characterization, Example 2.26 and Corollary 2.32](https://arxiv.org/pdf/1902.03719v8#page=22) and [Theorem 3.2](https://arxiv.org/pdf/1902.03719v8#page=27).

Let $C_i,D'_j$ be positive on integer intervals inside $[0,M],[0,N]$ and zero elsewhere. Consider three nonempty totals $l-2,l-1,l$. Let $\delta_{ij}$ be $C_iD'_j$ on the first two totals, $C_iD'_j W_{ij}$ on the last and zero elsewhere. Each $W_{ij}\ge1$ is finite on the last support. Define
$$
Q_i=\frac{C_{i-2}C_i}{C_{i-1}^2},\qquad R_j=\frac{D'_{j-2}D'_j}{(D'_{j-1})^2}
$$
when the corresponding predecessor exists, allowing a missing second predecessor to give zero. At each supported top pair $(i,j)$ impose the following conditions.

* If both predecessors exist, require
$$
W_{ij}\begin{pmatrix}Q_i&1\\1&R_j\end{pmatrix}
\ \preceq\ \begin{pmatrix}1&1\\1&1\end{pmatrix}
\tag{S}
$$
in quadratic form order.
* With just one predecessor, use only the corresponding diagonal inequality. At least one predecessor exists since $l-2$ is supported.

Then the degree-preserving map $x^iy^j\mapsto\delta_{ij}\,i!j!\,w^{i+j}/(i+j)!$ on the box of degrees $(M,N)$ has Lorentzian symbol.

**Verification.** The normalized symbol coefficients at $(i+j,M-i,N-j)$ are $M!N!\,\delta_{ij}$. The support consists of all lattice points of a box on a hyperplane of constant coordinate sum, hence is M-convex by a unit exchange. Each nonzero order $M+N-2$ derivative is indexed by $(i+j-2,M-i,N-j)$, $0\le i\le M$, $0\le j\le N$. Its Hessian, up to a positive scalar, is
$$
\begin{pmatrix}
\delta_{ij}&\delta_{i-1,j}&\delta_{i,j-1}\\
\delta_{i-1,j}&\delta_{i-2,j}&\delta_{i-1,j-1}\\
\delta_{i,j-1}&\delta_{i-1,j-1}&\delta_{i,j-2}
\end{pmatrix}.
$$

If $i$ or $j$ is outside its positive interval, the quadratic form is zero or all its terms have one variable in common. For instance if $i$ is above its interval, every surviving entry involves the second variable. Such a form has at most one positive eigenvalue. Assume both indices are inside. If one is the first index of its interval, the row and column for that predecessor vanish. When $i+j=l$ the remaining determinant is nonpositive by the single diagonal condition. At the other totals either the first diagonal or the entire bottom block vanishes in this reduced matrix.

For both predecessors present, write $r=i+j$. At $r<l$ the bottom block vanishes. At $r=l$ a diagonal congruence making the first row all ones gives exactly (S) as the condition that the Schur complement be negative semidefinite. At $r=l+1$, write $X=W_{i-1,j},Y=W_{i,j-1}$. After dividing by $C_iD'_j$ and scaling the second and third coordinates by $C_i/C_{i-1}$ and $D'_j/D'_{j-1}$ the matrix is
$$
\begin{pmatrix}0&X&Y\\ X&Q_i&1\\ Y&1&R_j\end{pmatrix}.
$$
On the plane where the last coordinates are proportional to $(Y,-X)$ the form is nonpositive, since
$$
Q_iY^2+R_jX^2\le Y+X\le2XY
$$
by the diagonal conditions at the two top pairs. At $r=l+2$ only the bottom block can be nonzero. If either diagonal is zero its determinant is nonpositive. Otherwise the product of its scaled diagonals is
$$
(Q_iW_{i-2,j})(R_jW_{i,j-2})
=(Q_iW_{i,j-2})(R_jW_{i-2,j})\le1
$$
by the diagonal conditions at the two top pairs on the right. The scaled off-diagonal is $W_{i-1,j-1}\ge1$. Higher totals give zero. This checks all derivatives.

## Factoring the inputs

For (S), if $Q_i\le1-e$, $R_j\le1-f$ with $0\le e,f\le1$, it suffices that $1-1/W_{ij}$ be at most the parallel sum of $e,f$ (zero for $e=f=0$). Indeed the quadratic form test after division by $W_{ij}$ reduces to
$$
(1-1/W_{ij})(x+y)^2\le e x^2+f y^2 .
$$
When a predecessor is absent only the other diagonal condition remains.

Truncate both inputs at $L$ and let $M,N$ be their last positive indices. Only totals through $L$ are used. Factor
$$
a_i=C_i\widehat C_{M-i},\qquad b_j=D'_j\widehat D_{N-j}
$$
on the respective intervals, extending all factors by zero off their intervals (the hatted intervals are reflected). Choose positive starting values for $C$ on its first one or two sites and prescribe its ratios $Q_i$ where there is a supported triple ending at $i$. Use $Q_i=1-c/D(i)$ when $b_{L-i}>0$, and $Q_i=1$ elsewhere. This determines $C$ with all required entries positive. Define $\widehat C$ by the factorization. At every supported lower split $(i,j)$ with $a_{i+2}>0$, the ratio of the reflected factor ending at $M-i$ satisfies
$$
\widehat Q_{M-i}
=\frac{a_i a_{i+2}}{a_{i+1}^2 Q_{i+2}}\le 1-u_i
$$
by (3). Here $b_{L-(i+2)}=b_j>0$. When $a_{i+1}>0$ but $a_{i+2}=0$, the reflected ratio is zero and (3) gives $u_i\le1$. Construct $D',\widehat D$ symmetrically.

1. Apply the symbol lemma to $C,D'$ at $l=L$, with $W_{ij}=F(D(i)+E(j))$. When both predecessors exist take $e=c/D(i)$ and $f=c/E(j)$. These are in $[0,1]$ even if a second predecessor is missing. Their parallel sum is $c/(D(i)+E(j))$, including $c=0$. When just one predecessor exists, the nonnegativity of the other gauge gives the single diagonal bound.
2. Apply it to $\widehat C,\widehat D$ at $l=M+N-m$ with $W_{M-i,N-j}=1/(1-P_{ij})$ at each top pair. With both reflected predecessors use $e=u_i,f=v_j$. With one, the terminal convention defining $P$ gives precisely the required diagonal bound. In both applications the three totals are supported because the original support is an interval containing $m,L$.

The product of these two symbols is Lorentzian. Apply the associated operator in disjoint pairs of variables to
$$
\frac{(x_1+x_2)^M}{M!}\frac{(y_1+y_2)^N}{N!},
$$
using $x_1,y_1$ for the first map and $x_2,y_2$ for the second. The input is Lorentzian. The factorials in the two maps cancel the four monomial factorials, leaving at $w^n z^{M+N-n}$ the appropriate sum of products divided by $n!(M+N-n)!$. Thus the three normalized coefficients are $A,h_{m+1},B$ in that order. Brändén–Huh's operator theorem and bivariate criterion give (H).

The [exact checker](verify_prior_art.py) constructs both factors and tests the Hessian signatures independently from their entries. The original [Lean theorem](../Lean/Patterns/ConvLocal.lean) proves (4) with its arithmetic average. The auxiliary symbol argument is on paper.
