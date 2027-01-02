# A fixed center can have arbitrarily many positive roots

[中文](many-roots.zh-CN.md) · [Sign tests for short patterns](small-pattern-sign.md) · [Counting in four orientations](global-tail.md) · [Independent integer check](verify_many_roots.py)

<a name="result"></a>
## 1. Result

Consider binary words ending in 1 and count overlapping occurrences. A center fixes the base pattern, the extra pattern, the word length $n$ and the score $k$. The base is $10$ or $01$. The extra pattern consists of two nonempty runs of total length $p+2$, in either order independently of the base. Let $b_j=b_{n,j}(z)$ be the total weight of the words with $j$ occurrences of the two patterns combined. Each occurrence of the extra pattern contributes a factor $z$. Write

$$
 \Delta=b_k^2-b_{k-1}b_{k+1},\qquad
 G=(k+1)\Delta/b_k^2,\qquad
 F_\eta=(k+1-\eta)b_k^2-(k+1)b_{k-1}b_{k+1}.
$$

**Theorem.** For every positive integer $d_*$ there is a single choice of $p,k,n$ that works for all four orientations and every split into runs. The middle row $b_k$ is positive for $z\ge0$. The determinant $\Delta$ has degree exactly $d_*$ and has $d_*$ distinct positive real roots. Thus every root is simple, its coefficients strictly alternate in sign, and the set where ordinary log-concavity holds has $\lfloor d_*/2\rfloor+1$ connected components.

The construction works simultaneously over the constant levels $|\eta|\le(k+1)/N$. Each $F_\eta$ has degree $d_*$ with all roots positive and simple. In particular one can prescribe any bounded real interval and make every level in it intersect $G$ exactly $d_*$ times.

**Connection to the two-interval theorem.** Here we compare $G$ with a constant at a single center. The [two-interval theorem](critical-function/25-axis.md) takes the intersection over all admissible centers and uses a reference $D_K(z/P^2)$ that varies with the weight. The extra components here are consistent with that theorem.

<a name="four"></a>
## 2. A quartic that can be checked directly

Take the base $01$, the extra pattern $0^{9}1^{9}$ and $p=16,k=18,n=64$. The three rows have the following coefficients, with all higher entries zero.

| Score | $[z^0]$ | $[z^1]$ | $[z^2]$ |
|---|---:|---:|---:|
| 17 | 1620279811079752344 | 36077582618112 | 52080 |
| 18 | 1118769038951619464 | 8199450595080 | 120 |
| 19 | 601557728853596664 | 1254033620424 | 0 |

Substitution gives a quartic $\Delta$ with the following signs at five integers.

| $z$ | $0$ | $10^5$ | $10^6$ | $10^9$ | $10^{13}$ |
|---|---:|---:|---:|---:|---:|
| $\Delta$ | $+$ | $-$ | $+$ | $-$ | $+$ |

One root in each open interval accounts for the degree. Every other split into two nonempty runs gives the same table. The [check](verify_many_roots.py) counts one bit at a time using pattern prefixes, then compares the counts with the binomial formula and all nine entries above.

<a name="construction"></a>
## 3. Uniform construction

Write $d_*=2m+e$ with $e=0,1$ and put $a=m+1$. We choose large bounds for a short proof. Take any integers satisfying

$$
 \ell\ge1024a^2,\quad p=\ell+2,\qquad
 H=\begin{cases}\lfloor\ell/2\rfloor & e=0,\\ \ell-1 & e=1,\end{cases}
 \quad X=m\ell+H,\quad N=X+2,\quad k\ge1024N^3,\quad n=2k+X.
 \tag{1}
$$

In the order [I, II, III, IV](envelope.md) the parameters are
$(\epsilon,\rho,d)=(1,1,0),(1,0,0),(0,0,0),(0,0,1)$. Put $Y=X-\rho-d$, $x_i=Y-i\ell$ and $h=x_m$. Then

$$
 \ell/3\le h<\ell,\quad
 h\le\ell-3\ (e=0),\qquad h\in\{\ell-2,\ell-1\}\ (e=1).
$$

Write the weight as $z=(2k)^\ell\lambda/k$. Divide the left, middle and right rows by $(2k)^{Y+2},(2k)^Y,(2k)^{Y-2}$ respectively, calling the results $L,B,U$. The product ratio $LU/B^2$ is unchanged. For $0\le i\le m$ write

$$
 w_i=\frac{\lambda^i}{i!\,x_i!},\qquad
 A_i=\frac1{(x_i+1)(x_i+2)},\qquad C_i=x_i(x_i-1).
$$

**Three-row estimate.** For $\lambda\ge0$ the terms of index $i$ in the three rows lie between $1-\varepsilon$ and $1+\varepsilon$ times the respective quantities below, with $\varepsilon=1/(32N)$.

$$
               A_iw_i,\qquad w_i,\qquad C_iw_i.               \tag{2}
$$

If $e=1$ the left row has one further term with the same estimate relative to $w_{m+1}=\lambda^{m+1}/(m+1)!$. There are no other terms.

*Proof.* For the row offset $t=-1,0,1$ set $s=k+t+d$. By the [dimer expansion (4)](global-tail.md), the term for $i$ dimers and boundary index $b=0,\ldots,\epsilon$ before multiplication by $z^i$ is

$$
 \binom{r-i}{i}\,\left[v^j\right]\,(1-v)^{-s-1}(1+v+\cdots+v^{p-1})^q,
 \quad r=k+t+\rho-b,\quad q=r-2i,\quad
 j=x_i-2t+b-\epsilon.
 \tag{3}
$$

Negative slack or a negative monomer count gives zero. First take $b=\epsilon$ and write $j=x_i-2t$. For the listed terms (1) gives $q\ge0$ and $0\le j\le N$. The extra left term has $j=0$ or $1$, so $j!=1$. All higher indices have negative slack.

Restricting each of the $s+1+q$ parts to zero or one gives a lower bound. Removing all caps gives an upper bound. Thus the extracted coefficient lies between
$\binom{s+1+q}j$ and $\binom{s+q+j}j$. Divide the tiling count by $k^i/i!$ and each bound by $(2k)^j/j!$. Each product has at most $2N$ factors, each in $1\pm4N/k$, since $i,j\le N$, $|r-k|\le2$ and $|s+q-2k|\le2N+4$. Bernoulli's inequality and a geometric series give

$$
 1-8N^2/k\quad\le\text{product}\le\quad (1-8N^2/k)^{-1}
$$

If $\epsilon=1$ the other term has one less unit of slack, giving the same upper bound times $j/(2k)$, with zero contribution for $j=0$. By $k\ge1024N^3$ the total relative error is below $\varepsilon$. Inserting the weight and cancelling the row scales gives (2). This determines the three row degrees. Section 5 rules out cancellation at the top of an even-degree determinant.

<a name="separation"></a>
## 4. Separation of the weights where neighbors tie

Let $\lambda_i$ be the positive solution to $w_i=w_{i+1}$, so

$$
 \lambda_i=(i+1)\frac{x_{i+1}!}{x_i!}\quad(0\le i<m),
 \qquad \lambda_m=\frac{m+1}{h!}\quad(e=1).
$$

In the odd case the last solution serves only to control the extra left term. Any two consecutive solutions satisfy

$$
              \lambda_i/\lambda_{i-1}\ge N^{16}.             \tag{4}
$$

For $1\le i<m$ expand the factorial ratio into $\ell$ factors each at least $1+\ell/x_i\ge1+1/a$, with an additional factor $(i+1)/i$. For $i=m\ge1,e=1$ use $(h+\ell)!/(h!)^2\ge\binom{2h}h\ge2^h$. Thus both ratios are at least $(1+1/a)^{\ell-2}$. Put $b=\lfloor\ell/(32a)\rfloor\ge32a$. Inequality (4) follows from $(1+1/a)^a\ge2$, $\ell-2\ge16ab$ and
$2^b\ge(b+1)^3\ge32a^2(b+1)\ge N$. The first comparison of the exponential with the cubic follows by induction from $b=32$.

Take $\mu_0=0$ and $\mu_i=N^8\lambda_{i-1}$ for $1\le i\le m$. For $m\ge1$ we have

$$
 \mu_0<\lambda_0<\mu_1<\lambda_1<\cdots<\lambda_{m-1}<\mu_m .
$$

At $\mu_i$ keep only index $i$. At $\lambda_i$ for $i<m$ keep only indices $i,i+1$. Since $w_{j+1}/w_j=\lambda/\lambda_j$, each discarded reference weight is at most $N^{-8}$ times a retained weight, even for the possible extra left term. Substitute directly when $\lambda=0$. At most $N$ terms are discarded per row. The bounds $N^{-2}\le A_i\le1$ and $1\le C_i\le N^2$ give a relative tail of at most $N^{-5}$. Together with (2) this puts the ratio of each actual row to its retained reference sum in $1\pm\delta$ with $\delta=1/(16N)$.

<a name="signs"></a>
## 5. Alternating signs and the number of roots

At $\mu_i$,

$$
 \frac{LU}{B^2}\le\left(\frac{1+\delta}{1-\delta}\right)^2 A_i C_i
 \le (1+8\delta)(1-3/N)\le 1-2/N ,
$$

since $1-A_i C_i=(4x_i+2)/((x_i+1)(x_i+2))\ge3/N$.

At $\lambda_i$ for $i<m$ put $u=x_i/x_{i+1}\ge1+1/a$. The two reference weights coincide. From $A_i\ge(1-3/x_i)x_i^{-2}$ and $C_i=(1-1/x_i)x_i^2$ we get

$$
\begin{aligned}
 \frac{LU}{B^2}
 &\ge (1-4\delta)\frac{(A_i+A_{i+1})(C_i+C_{i+1})}{4}\\
 &\ge (1-4\delta)(1-12/\ell)\left(1+\frac{(u-u^{-1})^2}{4}\right)\\
 &\ge 1+\frac1{8a^2}\ \ge\ 1+2/N .
\end{aligned}
$$

In the last line $N\ge\ell/3$ and $\ell\ge1024a^2$ bound the product of the first two factors below by $1-13/\ell$ and the third factor below by $1+1/(4a^2)$. Thus for every $|\eta|\le(k+1)/N$, the polynomial $F_\eta$ is positive at $\mu_i$ and negative at $\lambda_i$ for $i<m$. This gives $2m$ distinct positive roots. If $e=1$, the extra left term gives $F_\eta$ a strictly negative coefficient in degree $2m+1$, forcing one last positive root. For $m=0$ use the positive sign at zero and the eventual negative sign directly. The row degrees give an upper bound of $2m+e$, leaving no room for multiplicities or other roots. Expanding the linear factors yields strict alternation of the coefficients. With the target degree and $\ell$ fixed, increasing $k$ covers any prescribed bounded interval of levels.

<a name="eight"></a>
## 6. A uniform quadratic example from length eight on

There is also a family with much smaller parameters. Put $p\ge6$, $\ell=p-2$, $k\ge11$, $r=k+\rho$, $T=2k+\rho+d$ and $n=T+\ell$. In each orientation and split, $\Delta$ is quadratic with two distinct positive roots. Here the chosen word length depends on the orientation.

Write $b_k=B+bz$, $b_{k-1}=L+cz$ and $b_{k+1}=U$. Formula (3) gives

$$
\begin{aligned}
 B&=\binom{T+\ell}{\ell}, & b&=r-1-\epsilon, & U&=\binom{T+\ell}{\ell-2},\\
 L&=\binom{T+\ell}{\ell+2}-b,\quad
 & c&=(r-2-\epsilon)\binom{T-2}2+\epsilon(T-3).
\end{aligned}
$$

The left constant has slack exactly $p$, so we subtract the $b$ choices of a capped part reaching $p$. All other slacks are below $p$. The constant term is positive by [strict comparison at zero](../Lean/Patterns/AxisWords.lean), and the quadratic coefficient is $b^2>0$. At $z=B/b$ it suffices to show $(Lb+cB)U>4B^2b$. Write $L_0=L+b$. Since $T\ge22,\ \ell\ge4,\ b\ge9$, the adjacent binomial ratios give

$$
\begin{aligned}
 \frac{L_0U}{B^2}
 &=\frac{T(T-1)}{(T+1)(T+2)}
       \frac{\ell(\ell-1)}{(\ell+1)(\ell+2)}\ge\frac{77}{230},\\
 \frac{cU}{Bb}
 &\ge\frac{b-1}{b}\frac{(T-2)(T-3)}{(T+1)(T+2)}
       \frac{\ell(\ell-1)}{2}\ge\frac{760}{207}.
\end{aligned}
$$

Also $L_0\ge\binom{T+4}6\ge100T\ge100b$. The middle step follows by induction from $T=22$, with each increment at least $\binom{26}5\ge100$. Therefore
$$
 \frac{(Lb+cB)U}{B^2b}
 \ge \frac{99}{100}\frac{77}{230}+\frac{760}{207}>4 .
$$
This proves the uniform result. As a separate check, take $\ell=4,11\le k\le15$. The minima of $(Lb+cB)U-4B^2b$ over the four orientations are respectively
$104922675,908069400,2972293665,7533922560,16685433479$.
The score cutoff is sharp. In orientation III at $p=6,k=10$ the discriminant is $-3069478800$. More explicitly,
$$
 324\Delta(z)=(162z-146556)^2+3069478800>0 .
$$
Already at $k=11$ we have

$$
              \Delta(z)=148681000-256750z+100z^2 ,
$$

with signs positive, negative, positive at $0,1024,2048$.

<a name="scope"></a>
## 7. Verification scope

The full construction above is a mathematical proof. The [integer script](verify_many_roots.py) checks the short certificates and verifies the sign changes for $1\le d_*\le12$, $k=400$, $\ell=4d_*$ in all four orientations. The general construction has yet to be fully formalized. This AI-assisted research draft has not undergone independent peer review.

**Lean draft for the quartic.** The [walk formula](../Lean/Patterns/ManyRootsWalk.lean) uses a single inclusion-exclusion correction since the slack is less than two widths. Integer reduction computes [all nine entries](../Lean/Patterns/ManyRootsTable.lean). For every split the [four-root theorem](../Lean/Patterns/ManyRootsQuartic.lean) gives the four open intervals and a factorization into the leading coefficient and four linear factors over the entire nonnegative axis. See the [example](../Lean/ManyRootsTest.lean).

**Lean draft for the quadratic family.** The [uniform estimate](../Lean/Patterns/ManyRootsMargin.lean) retains the contribution of the constant term. The [theorem for every orientation and split](../Lean/Patterns/ManyRootsTwo.lean) locates both positive roots and gives an exact factorization. The [score-ten example](../Lean/Patterns/ManyRootsTen.lean) establishes sharpness.
