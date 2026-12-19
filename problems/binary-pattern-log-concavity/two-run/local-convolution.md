# A local convolution inequality with both adjacent rows

**Comparison and applications.** [Wang–Yeh, Theorem 3.10](https://arxiv.org/pdf/math/0504164v7#page=12) and the [Brändén–Huh operator theorem](https://arxiv.org/pdf/1902.03719v8#page=27) give tools for scalar comparisons. Substituting constants in a scalar bound loses the split averages in (4). A [separate calculation](local-comparison.md) gives a harmonic strengthening by reweighting the prefix identity, with a second proof using two three-row symbols. The strengthening is analytic. The [operator comparison](review.md#r5) depends on constructing the two three-row symbols and assigning the losses at terminal splits. Given the harmonic bound, (4) follows from the mean inequality. The original (4) and [two proofs of the full-support application to Johnson's question](johnson.md) have Lean proofs. [Scope of the comparison](../../../CONTRIBUTIONS.md#local)

The [coefficientwise theorem](convolution.md) transports the same lower bound through a convolution. Here the inputs may have **different bounds in every column**. The conclusion uses the distributions of the splits of the totals immediately below and above the tested column. It also gives a [two-sided theorem for finite rows and fractional binomial weights](power-convolution.md).

## 1. A form using only the upper row

Let $a,b$ be nonnegative sequences on $\mathbb N$ with interval support starting at zero, strictly log-concave at all positive interior indices. Write $h=a*b$. At supported indices define
$$
D_a(0)=0,\qquad D_a(1)=1,\qquad
D_a(l)=\frac{1}{1-a_{l-2}a_l/a_{l-1}^2}\quad(l\ge2),
$$
and similarly for $b$. At $k\ge1$ with $h_{k+1}>0$, draw $I,J$ with $I+J=k+1$ and probability $a_I b_J/h_{k+1}$. Then
$$
\boxed{\displaystyle
\frac{h_k^2}{h_{k-1}h_{k+1}}
\ \ge\ \mathbb E_{k+1}\frac{D_a(I)+D_b(J)}{D_a(I)+D_b(J)-1}.}
\tag{1}
$$

In particular, writing $D_h$ for the same quantity on the output,
$$
D_h(k+1)\le 1+\frac{1}{\mathbb E_{k+1}[1/(D_a(I)+D_b(J)-1)]}
\le\mathbb E_{k+1}[D_a(I)+D_b(J)].
\tag{2}
$$
The second inequality is arithmetic mean versus harmonic mean. Every denominator in (1) is positive. The index shift matters. For the gap $G_a(k)=(k+1)(1-a_{k-1}a_{k+1}/a_k^2)$ one has $D_a(k+1)=(k+1)/G_a(k)$.

For two Fibonacci words of lengths 400 and 400, using the exact input counts in (1) gives the following bounds, rounded here to seven decimals. All comparisons in the [checker](verify_local_convolution.py) are rational.

| Total $k$ | Bound on $G_h(k)$ from (1) | Actual $G_h(k)$ |
|---:|---:|---:|
| 1 | 0.9476989 | 0.9476989 |
| 2 | 0.9732443 | 0.9782509 |
| 3 | 0.9913598 | 0.9914495 |
| 4 | 0.9987632 | 1.0075527 |

The universal $8/9$ remains sharp when the lengths and the column can vary. At $k=1$, (1) is an identity for every pair of rows as above. At $k=4$ in this example it does not certify crossing 1.

## 2. The two-row inequality

Now allow arbitrary nonnegative interval supports, including shifts and singletons. Fix $m\ge0$, so the tested column is $k=m+1$. Use $c\ge0$ and two functions $D,E$ on the nonnegative integers such that
$$
D(0)\ge0,\qquad D(1)>0,\qquad D(1)\ge c,\qquad D(i)>c\quad(i\ge2)
$$
and likewise for $E$. No monotonicity is assumed. Put $F(x)=x/(x-c)$ for $x>c$. Let $u_i,v_j\ge0$ certify the following bounds whenever $i+j=m$ and $a_i b_j>0$.
$$
F(D(i+2))\,a_i a_{i+2}\le (1-u_i)a_{i+1}^2,\qquad
F(E(j+2))\,b_j b_{j+2}\le (1-v_j)b_{j+1}^2.
\tag{3}
$$

At such a split write
$$
P_{ij}=\begin{cases}
v_j & a_{i+1}=0,\\
u_i & b_{j+1}=0,\ a_{i+1}>0,\\
u_i v_j/(u_i+v_j) & a_{i+1}b_{j+1}>0,\ u_i+v_j>0,\\
0 & \text{otherwise}.
\end{cases}
$$
The quotient in the third line is the parallel sum. With a positive next total, at least one increment is possible. A terminal component forces the entire increment into the other component.

**Theorem.** If $h_m h_{m+2}>0$, then
$$
\boxed{\displaystyle
\frac{h_m h_{m+2}}{h_{m+1}^2}\,
\mathbb E_{m+2}F(D(I)+E(J))\le 1-\mathbb E_m P_{IJ}.}
\tag{4}
$$
At either total $r$, the split $(i,j)$ has probability $a_i b_j/h_r$ for $i+j=r$. The [Lean theorem](../Lean/Patterns/ConvLocal.lean) `Patterns.Conv.weighted_convolve` uses the sums before normalization and also covers empty rows. Equation (1) follows with $c=1$, $u=v=0$, $D=D_a$, $E=D_b$. Assign arbitrary admissible values beyond the support.

For the linear choice $D(i)=i+s$, $E(j)=j+t$, with $s,t\ge0$ and $0\le c\le1$, the upper expectation is constant. This gives
$$
1-\frac{m+2+s+t}{m+2+s+t-c}\frac{h_mh_{m+2}}{h_{m+1}^2}
\ \ge\ \mathbb E_m P_{IJ}.
\tag{5}
$$
One can use (4) even when $c>1$ if $1+s,1+t\ge c$. The coefficientwise theorem has a different remainder and allows weights on individual monomials. Neither proof relies on the other inequality.

## 3. Proof by splitting the middle row

Write $U_i=a_i b_{m-i}$, $V_l=a_l b_{m+1-l}$, $Z_l=a_l b_{m+2-l}$ and $\lambda=h_{m+1}/h_m$. Choose numbers $p_l$ satisfying
$$
p_0=0,\quad p_{m+1}=1,\qquad
p_{i+1}V_{i+1}+(1-p_i)V_i=\lambda U_i\quad(0\le i\le m).
\tag{6}
$$
They are obtained from the prefix sums
$$
p_l V_l=\lambda\sum_{i<l} U_i-\sum_{i<l}V_i .
$$
If $V_l=0$, either both prefixes are empty or both contain their entire rows, by the interval condition. The right side vanishes. In this case put $p_l=0$ if $a$ vanishes below $l$, and $p_l=1$ otherwise. In general $p_l=0$ whenever $a$ vanishes below $l$, and $p_l=1$ whenever $b$ vanishes below $m+1-l$. These requirements are compatible because $h_m>0$. See [the prefix construction](../Lean/Patterns/ConvSplit.lean). No sign estimate for $p_l$ is needed.

For $i+j=m$ with $U_i>0$, put $X=p_{i+1}V_{i+1}$ and $Y=(1-p_i)V_i$. The identity
$$
u_i X^2+v_jY^2-\frac{u_iv_j}{u_i+v_j}(X+Y)^2
=\frac{(u_i X-v_jY)^2}{u_i+v_j}
$$
applies for $u_i+v_j>0$. The zero case is immediate. If $a_{i+1}=0$, $X=0$ and one uses $v_j$ directly, and symmetrically for $b$. Hence
$$
\begin{aligned}
\lambda^2 U_i(1-P_{ij})
&\ge \frac{(1-u_i)X^2+(1-v_j)Y^2+2XY}{U_i}\\
&\ge F(D(i+2))p_{i+1}^2 Z_{i+2}
  +F(E(j+2))(1-p_i)^2 Z_i
  +2p_{i+1}(1-p_i)Z_{i+1}.
\end{aligned}\tag{7}
$$
The second inequality uses (3). If $U_i=0$ the last line vanishes. For example, when $a_i=0$ but a later $a$ is positive, $a$ vanishes through index $i$, so $p_{i+1}=0$. The other cases follow by the same support argument.

Sum (7) and regroup by $Z_l$. At the interior position $l+h=m+2$, $l,h\ge1$, put $x=D(l)$, $y=E(h)$, $z=p_{l-1}$, $w=1-p_l$. The combined coefficient is
$$
F(x)z^2+F(y)w^2+2(1-z)(1-w).
$$
Here $F(x)z^2$ is omitted when $l=1$, since $z=0$, and likewise for $h=1$. Put $A=z-(x-c)/(x+y-c)$ and $B=w-(y-c)/(x+y-c)$. Subtracting $F(x+y)$ from this coefficient leaves exactly
$$
\boxed{\displaystyle (A+B)^2+\frac{cA^2}{x-c}+\frac{cB^2}{y-c}.}
\tag{8}
$$
When $x=c$, one has $l=1$ and $A=0$, so omit the corresponding fraction. The other singular case is symmetric. At $l=0$, the coefficient is $F(E(m+2))\ge F(D(0)+E(m+2))$, and at $h=0$ the same argument applies. This proves (4) after division by $\lambda^2 h_m$. See [the scalar inequalities](../Lean/Patterns/ConvQuadratic.lean) and [the reindexing](../Lean/Patterns/ConvOuter.lean).

In (1) at $k=1$, the only interior split of the outer row is $(1,1)$. Both $A$ and $B$ vanish there, both endpoint comparisons are equalities, and all the occupied input inequalities are equalities. This proves the asserted first-column identity. In general the checks reconstruct the residual in (7) and all three squares in (8).

## 4. More than two independent scores

For the setting of (1), the same bound holds with $\sum_r D_{a^{(r)}}(I_r)$ in place of $D_a(I)+D_b(J)$ and split probabilities proportional to $\prod_r a^{(r)}_{I_r}$ at total $k+1$. To see this, first group the factors into a partial product and a last factor. Conditional on the partial total $l\ge2$, apply (2) to that product. For $t\ge0$, the function $x\mapsto x/(1+tx)$ is increasing and concave on the nonnegative half-line. Apply it to $x=1/(D(l)-1)$ with $t$ equal to the last factor's distance, using Jensen's inequality. This gives the required conditional lower bound for $1/(D(l)+t-1)$. At $l=0,1$ the sum of the individual distances is exactly $l$. Induction now proves the assertion. This last induction is an analytic corollary of the two-input Lean proof.
