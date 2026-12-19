# Which convolution statements follow from earlier work?

[Contribution register](../../../CONTRIBUTIONS.md#powers) · [中文分类](../../../CONTRIBUTIONS.zh-CN.md#powers) · [Two adjacent rows](local-comparison.md) · [Johnson's question](johnson.md)

This comparison uses the hypotheses of [the coefficientwise theorem](convolution.md), [the two-end theorem](power-convolution.md) and [the local theorem](local-convolution.md). All inputs are nonnegative with interval support, allowing a single point. An identically zero input is trivial. Write $h=a*b$, $H_n(X)=\sum_{i+j=n}a_i b_j X^i$ and $R_a(i)=a_{i-1}a_{i+1}/a_i^2$ at positive entries. Indices outside a row have weight zero.

| Question | What the comparison gives |
|---|---|
| One binomial exponent in $[0,1]$ | Explicit in Liu, Lemma A.1. |
| Two independent factorial exponents in $[0,1]$ | Use Liu's proof with different powers in the two factors of the symbol. |
| Necessity on all finite capacities | Separate short tests, including reversal for the second exponent. |
| One end, integer shifts, $c=1$ | Wang–Yeh gives the marked coefficientwise bound. The constant triangle handles $c=0$. |
| Two ends, integer shifts, $c=d=1$ | Wang–Yeh Theorem 3.10 gives the scalar bound. |
| Real shifts, two nonincreasing profiles | The scalar inequality follows by verifying a different Lorentzian symbol in §3. |
| Interior interpolation, strictness, remainders | Separate issues discussed in §4. A further three-row construction gives a [local comparison](local-comparison.md). |

## 1. Powers and capacities

Feihu Liu, *Ehrhart Properties under Operations on Lattice Polytopes*, [v1, 5 October 2026, p. 49](https://arxiv.org/pdf/2610.06338v1#page=49), [v2, 16 October, p. 48](https://arxiv.org/pdf/2610.06338v2#page=48) and [v3, 12 November, Appendix A, pp. 48–51](https://arxiv.org/pdf/2610.06338v3#page=48), already states the sufficient direction of [Theorem 1](power-convolution.md) in Lemma A.1. In v3 the definition is on p. 48 and the lemma is on p. 49. A polynomial of degree below its assigned order is allowed. Its product has the convolution coefficients and the orders add. Thus initial or final zeros do not give an extra case of substance.

Use the numbering of Petter Brändén and June Huh (2020), *Lorentzian polynomials*, [arXiv v8, pp. 22–24](https://arxiv.org/pdf/1902.03719v8#page=22). Example 2.26 characterizes bivariate Lorentzian forms by log-concavity after binomial normalization and no internal zeros. Corollary 2.32 gives products. [Theorem 3.2](https://arxiv.org/pdf/1902.03719v8#page=27) gives preservation by a homogeneous linear operator with Lorentzian symbol. [Proposition 3.25](https://arxiv.org/pdf/1902.03719v8#page=39) raises the **normalized** coefficients $\nu![w^\nu]H$ on the support to a power in $[0,1]$. At power zero it retains the support.

Here is the change to Liu's proof. Use $p_1=\alpha$, $p_2=\beta$. For a row of capacity $M$ put $\nu=(i,M-i)$ and form
$$
\sum_{i=0}^M a_i\,x^\nu\prod_{\ell=1}^2(\nu_\ell !)^{p_\ell-1}.
$$
Division by $\binom Mi$ multiplies the original entry by $(i!)^\alpha((M-i)!)^\beta/M!$. Form the corresponding polynomial for $b$ in separate variables $y$ of total degree $N$. With $K=\max(M,N)$ define the degree-preserving map on monomials with each exponent at most $K$ by
$$
x^\nu y^\mu\longmapsto w^{\nu+\mu}
\prod_{\ell=1}^2\binom{\nu_\ell+\mu_\ell}{\nu_\ell}^{p_\ell-1}.
$$
This gives exactly the analogous form for $h$ after cancellation. For each coordinate the symbol has the terms
$$
\binom Ka\binom Kb\binom{a+b}a^{p_\ell-1}
w^{a+b}u^{K-a}v^{K-b}\qquad(0\le a,b\le K).
$$
Each exponent triple identifies a unique pair. The normalized coefficient is $(K!)^2\binom{a+b}a^{p_\ell}$. The factor is therefore $(K!)^{2(1-p_\ell)}R_{p_\ell}((w+u)^K(w+v)^K)$ in the notation of Proposition 3.25. Each factor is Lorentzian, independently of the other exponent. Corollary 2.32 and Theorem 3.2 finish the proof, including the constant case. This is a small extension of an existing proof. Liu does not need the unequal-exponent statement.

The [necessity tests](power-convolution.md#4-必要性) are separate. At capacity $M\ge2$ use $(1,1,q_M,0,\ldots)$ where $q_M=2^{-\alpha}(1-1/M)^\beta$. A shift by the point mass at $1$ with $M=2$ forces $\alpha\ge0$. Squaring the row requires $1+2q_M\le4q_{2M}$ for all $M$, hence $\alpha\le1$ by the limit. If the limiting inequality fails, some finite $M$ already fails. Reversal exchanges the exponents. For $\alpha=\beta>1$ two capacity-one rows $(1,1)$ suffice. These elementary obstructions, the independent local proof and the Lean equivalences should be credited separately from Liu's sufficiency.

## 2. What the shifted Pascal triangle already gives

Use Yi Wang and Yeong-Nan Yeh (2007), *Log-concavity and LC-positivity*, [Proposition 2.4(iii) and Theorem 2.5](https://arxiv.org/pdf/math/0504164v7#page=6), [Corollaries 3.3–3.5 and Remark 3.6](https://arxiv.org/pdf/math/0504164v7#page=10). For $c=1$ and nonnegative integers $s,t$, (1) of the coefficientwise theorem means $x_i=(i+s)!a_i$ and $y_j=(j+t)!b_j$ are log-concave. The transformed row is
$$
\sum_i\binom{n+s+t}{i+s}x_i y_{n-i} X^i=(n+s+t)!\,H_n(X).
$$
Corollary 3.4 yields scalar log-concavity. The triangle is double LC-positive by Theorem 3.1 or Remark 3.6. Proposition 2.4(iii) preserves LC-positivity after both multipliers. Take its truncation index $0$ and divide out the factorials. This gives (2) **coefficientwise**. At $c=0$ all shifts drop out and the constant triangle gives the same conclusion. Theorem 2.5 alone is a scalar preservation statement.

For two ends with $c=d=1$ let $M,N$ be the capacities and let $s,t,u,v$ be nonnegative integers. Write $T=M+N+u+v$, and fix $1\le n<M+N$. In [Theorem 3.10, p. 12](https://arxiv.org/pdf/math/0504164v7#page=12) take all four scalar parameters equal to one, and use
$$
U_i=\binom{s+t}{s+i}\quad(i\in\mathbb Z),\qquad
V_i=\binom{T-n-1}{M+u-i}\quad(i\ge0),
$$
$$
x_i=(s+i)!(M+u-i)!\,a_i,\qquad y_j=(t+j)!(N+v-j)!\,b_j
$$
on the respective capacities, extending by zero. The four sequences are log-concave by Pascal's rows and the two-end input hypothesis. The operator $L(U)_i=U_i+U_{i-1}$ yields $(L^q U)_i=\binom{q+s+t}{s+i}$. In rows $q=n+1,n,n-1$, the factors $V_i$, $V_i+V_{i+1}$, $V_i+2V_{i+1}+V_{i+2}$ respectively equal $\binom{T-q}{M+u-i}$. Hence the three outputs are $(q+s+t)!(T-q)!\,h_q$. Their scalar log-concavity gives exactly the two-end bound at $n$. This application allows a different $V$ for each center. It makes no assertion about the signs of the coefficients after marking a summand.

## 3. A scalar Lorentzian proof with real shifts

Here the operator theorem applies once its symbol has been checked. The following verification is additional to the cited statements. It handles [equation (3)](power-convolution.md) with $s,t,u,v\ge0$ real and shared nonincreasing $f,g$ valued in $[0,1]$. Constants give (1)–(2) there. Use one construction for each end.

For the first coordinate define for $i\ge2$
$$
q_s(i)=1-\frac{f(i+s)}{i+s},\qquad
\phi_s(0)=\phi_s(1)=1,\qquad
\frac{\phi_s(i-2)\phi_s(i)}{\phi_s(i-1)^2}=\frac1{q_s(i)}.
$$
All these factors are positive. Make the same definitions for shifts $t,s+t$ and, using $g$, for the other coordinate with shifts $u,v,u+v$ (write $\psi$ for that family). The polynomial with coefficients
$$
a_i\frac{\phi_s(i)\psi_u(M-i)}{i!(M-i)!}
$$
at $x_1^i x_2^{M-i}$ is Lorentzian exactly under the assumed two-end inequality. The same holds for $b$. To get the corresponding polynomial for $h$, the coordinate map needed on the product is
$$
x^a y^b\longmapsto \frac{a!b!}{(a+b)!}\delta_{ab}\,w^{a+b},
\qquad \delta_{ab}=\frac{\phi_{s+t}(a+b)}{\phi_s(a)\phi_t(b)}.
$$
The letters $a,b$ in this display are exponents. With bound $K$ as in §1, the normalized symbol coefficients at $(a+b,K-a,K-b)$ equal $(K!)^2\delta_{ab}$. Its support agrees with that of $(w+u')^K(w+v')^K$, hence is M-convex. Degree zero is immediate.

By the characterization following [Brändén–Huh, Theorem 2.25](https://arxiv.org/pdf/1902.03719v8#page=22), check each derivative of order $2K-2$. Unless zero, the derivative has index $(a+b-2,K-a,K-b)$ for $0\le a,b\le K$, $a+b\ge2$. Up to the common positive factor the Hessian in $w,u',v'$ is
$$
\begin{pmatrix}
\delta_{ab}&\delta_{a-1,b}&\delta_{a,b-1}\\
\delta_{a-1,b}&\delta_{a-2,b}&\delta_{a-1,b-1}\\
\delta_{a,b-1}&\delta_{a-1,b-1}&\delta_{a,b-2}
\end{pmatrix}
$$
with negative indices zero. For $a,b\ge1$ scale by positive diagonal congruence to make the first row all ones. Write $q=q_{s+t}(a+b)$. The bottom block becomes
$$
\frac1q\begin{pmatrix}q_s(a)&1\\1&q_t(b)\end{pmatrix}
$$
where an unavailable diagonal at index $1$ is interpreted as zero. Put $x=a+s,\ y=b+t,\ c=f(x+y)$. Then $q_s(a)\le1-c/x$ and $q_t(b)\le1-c/y$, also for the zero diagonals. The Schur complement of the first entry, multiplied by $q$, is bounded above in quadratic form order by
$$
\frac{c}{x+y}\begin{pmatrix}-y/x&1\\1&-x/y\end{pmatrix}\preceq0.
$$
If $a=0$, only the $w,v'$ block is active, and $q_t(b)\le q_{s+t}(b)$ gives its nonpositive determinant. Interchange variables for $b=0$. This checks every Hessian. The product of the two coordinate symbols and Theorem 3.2 now prove the scalar assertion. For a lower-end condition only, put $g=0$. Infinite rows can be truncated at $n+1$ for each tested column $n$.

## 4. What remains to be proved separately

* Real $s,t$ in the **marked** one-end bound at $c=1$ need a boundary argument. In [§3 of the elementary proof](convolution.md) the equality profiles have constant $f_i,g_j$ in its notation. Thus $H_{n-1}F_n-H_nF_{n-1}=0$ directly. Substituting (7) leaves the two nonnegative boundary terms of (8), and the interval decomposition (9) applies for real shifts. The monotone array is unnecessary for this endpoint.
* For $0<c<1$ the marked result uses the positive first term of (8) and the translated interval argument. Positive evaluations for every $X>0$ cannot by themselves establish coefficientwise positivity. In the two-end case $a=b=(1,1)$ with both parameters one and shifts zero gives $H_1^2-4H_0H_2=(X-1)^2$, with negative linear coefficient.
* At $c=0$ the adjacent intermediate column pairs in Cauchy–Binet already give [the full product remainder (2a)](review.md#r5). This deduction uses the unscaled Toeplitz minors.
* For the general parameter, the quantitative (2a) follows by keeping the central term of (9) **after** establishing nonnegativity of the translated pieces. This also gives strictness for strictly bounded inputs. The strict evaluation for two nonsingleton inputs under weak bounds at $0<c<1$ needs the positive odd degrees. It does not claim that every coefficient is strictly positive.
* Equations (1) and (4) of the [local proof](local-convolution.md) depend on actual split laws. A single scalar parameter in §3 loses that information. The [three-row calculation](local-comparison.md) supplies the extra symbol verification and an independent elementary check. The algebraic square decompositions in (7)–(8) remain separate proof information.

The repository formalizes the elementary arguments as listed in [the coefficientwise guide](convolution-lean.md), [the local proof](local-convolution.md) and [the powers guide](power-convolution.md). No Lean proof of the general Lorentzian operator theorem is used here. The [exact tests](verify_prior_art.py) check sample transforms, normalized Hessians and boundaries.
