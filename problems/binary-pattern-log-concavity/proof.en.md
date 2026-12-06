# Strict log-concavity for occurrences of 10 and 011 in binary words

Let $b_{n,k}$ count binary words of length $n$ ending in $1$ that contain a total of $k$ occurrences of $10$ and $011$. Each starting position is counted, including overlapping occurrences. For example, $1011$ contains one occurrence of each pattern.

**Theorem.** For every $n\ge 1$, the positive support of $b_{n,k}$ is the integer interval from $0$ to $d_n=\lfloor(2n-2)/3\rfloor$. For $1\le k<d_n$,

$$
b_{n,k-1}b_{n,k+1}<b_{n,k}^{\,2}.
$$

By Lemma 3.6 of Elizalde, Rivera Jr. and Zhuang, this proves the case of their Conjecture 4.6 represented by permutations avoiding both $123$ and $132$. Their bijection sends the number of big descents to the sum of the two word statistics above. The proof in Lean starts with the binary words themselves. [Original paper, §§3.3, 4.2](https://doi.org/10.1007/s00026-026-00805-1) · [Formal theorem](Lean/Patterns.lean)

## Counting the runs

Use the convention $\binom ab=0$ unless $0\le b\le a$ and $a,b$ are integers. Suppose the word has $q$ maximal runs of zeros. Each contributes one $10$ except when it is the initial run. A run of ones immediately following zeros contributes one $011$ exactly when its length is at least two.

If the word starts with $1$, choose $k-q$ of the $q$ runs of ones following zeros to have length at least two. Those chosen runs, the initial run of ones, and all $q$ runs of zeros can be lengthened. If the word starts with $0$, choose $k+1-q$ of the $q$ runs of ones, and lengthen only the chosen runs and the runs of zeros. In either case the minimum total length is $k+q+1$, and there are $k+1$ runs to which the remaining letters can be assigned. Stars and bars gives $\binom{n-q-1}{k}$ assignments for each choice. Adding the two binomial coefficients for the choice and writing $m=q+1$ yields

$$
b_{n,k}=\sum_{m=0}^{n}\binom m{k+2-m}\binom{n-m}k.
$$

A term is positive precisely when $\lceil(k+2)/2\rceil\le m\le\min(k+2,n-k)$. Such an integer exists precisely when $3k+2\le 2n$, which proves the support assertion.

## Two adjacent minors

Fix $n$ and write

$$
T(r,m)=\binom m{r-m},\qquad K(m,s)=\binom{n-m}s,\qquad
M(r,s)=\sum_{m=0}^{n}T(r,m)K(m,s).
$$

The target coefficients are $M(k+2,k)$. Every two-by-two minor of $M$ with adjacent rows and columns is nonpositive. Indeed, the support of row $r$ of $T$ is $[\lceil r/2\rceil,r]$ and both endpoints move right. On the overlap, $T(r+1,m)/T(r,m)=(2m-r)/(r+1-m)$ increases with $m$. Hence the minors of $T$ with adjacent rows and any two columns are nonnegative, including the cases involving zeros. In $K$ the adjacent-column ratio $K(m,s+1)/K(m,s)=(n-m-s)/(s+1)$ decreases with $m$ on the common support, and the support shrinks as $s$ increases. Its corresponding minors are nonpositive. Cauchy–Binet applied to $M=TK$ proves the assertion.

Take $1\le k<d_n$, $r=k+2$, $s=k$ and $U=M(r,s)>0$. Apply the minor inequality to the adjacent squares with opposite corners $(r-1,s-1),(r,s)$ and $(r,s),(r+1,s+1)$. Multiplication gives

$$
\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\le H V,\qquad
H=\frac{M(r-1,s)M(r+1,s)}{U^2},\qquad
V=\frac{M(r,s-1)M(r,s+1)}{U^2}.
$$

## The Newton bound for $V$

Since $k+1$ is in the support, $n\ge k+1+\lceil(k+3)/2\rceil$. Thus $r\le n$ and $D=n-\lceil r/2\rceil>s$. On setting $i=r-m$ we obtain

$$
\sum_{j\ge0}M(r,j)t^j=(1+t)^{n-r}F_r(1+t),\qquad
F_r(u)=\sum_{i=0}^{\lfloor r/2\rfloor}\binom{r-i}i u^i.
$$

The row polynomial has degree $D$ and only negative real roots. To see this, $F_0=F_1=1$ and $F_r=F_{r-1}+uF_{r-2}$. The recurrence gives

$$
F_r\!\left(-\frac1{4\cos^2\theta}\right)
=\frac{\sin((r+1)\theta)}{(2\cos\theta)^r\sin\theta}.
$$

Taking $\theta=j\pi/(r+1)$ for $1\le j\le\lfloor r/2\rfloor$ accounts for every root of $F_r$. Newton's inequalities applied to the row polynomial imply log-concavity of $M(r,j)/\binom Dj$. With $e=D-s$ this gives

$$
V\le\frac{se}{(s+1)(e+1)}<1.
$$

## A weighted Cassini inequality for $H$

**Lemma.** Let $(a_m)_{m\ge0}$ be a nonnegative log-concave sequence with interval support, and put $U_r=\sum_m T(r,m)a_m$. For $r\ge1$,

$$
U_r^2-U_{r-1}U_{r+1}\ \ge\
(-1)^r a_{\lfloor r/2\rfloor}a_{\lceil r/2\rceil}.
$$

**Proof.** Write $P_r(z)=\sum_m T(r,m)z^m$. The recurrence $P_{r+1}=z(P_r+P_{r-1})$, with $P_0=1$ and $P_1=z$, gives $P_r^2-P_{r-1}P_{r+1}=(-z)^r$ by induction. Group the weighted difference by $L=i+j$ and symmetrize the coefficient of $a_i a_j$ over the two orders. The new coefficient in the sum over ordered pairs is

$$
c_{ij}=T(r,i)T(r,j)
-\tfrac12\left(T(r-1,i)T(r+1,j)+T(r-1,j)T(r+1,i)\right).
$$

Only $r\le L\le 2r$ can contribute. At $L=r$ just one product survives before symmetrization, giving exactly the right-hand side of the lemma. For $L>r$ the polynomial identity gives $\sum_{i+j=L}c_{ij}=0$.

For such a fixed $L$, write $i=L/2-x$, $j=L/2+x$, $A=r-L/2$ and $X=L-r$. The product $T(r,i)T(r,j)$ is positive on the lattice points with $|x|\le\min(A,X/2)$. There, adjacent binomial ratios give

$$
\frac{2c_{ij}}{T(r,i)T(r,j)}=2-R(x)-R(-x),\qquad
R(x)=\frac{A+x}{A+1-x}\,\frac{X+2x}{X+1-2x}.
$$

Both factors are nonnegative increasing convex functions throughout this interval, with denominators at least one. Their product is convex. Thus the even convex function $R(x)+R(-x)$ is nondecreasing in $|x|$. Outside the interval $c_{ij}\le0$ directly. All positive coefficients therefore lie closer to the center than all negative coefficients. Log-concavity and interval support give $a_{i-1}a_{j+1}\le a_i a_j$ for $1\le i\le j$. The largest weights on this antidiagonal are consequently at its center. Weighting the zero-sum coefficients by $a_i a_j$ gives a nonnegative sum, since every positive coefficient receives at least as much weight as every negative coefficient. Summing over $L$ proves the lemma.

## Finishing the proof

Take $a_m=\binom{n-m}{s}$. Its support is $[0,n-s]$, and $a_{m+1}/a_m=(n-m-s)/(n-m)$ is nonincreasing on adjacent positive terms. The lemma applies with $U_r=U$. For even $r$ it gives $H\le1$, so $HV<1$.

For odd $r=2h-1$ we have $s=2h-3$ and $D=n-h$. The $m=h$ term gives $U\ge h a_h>0$. Since $a_{h-1}/a_h=(D+1)/(e+1)$, the lemma yields

$$
H\le 1+\frac{a_{h-1}a_h}{U^2}
\le 1+\frac{D+1}{h^2(e+1)}
< 1+\frac{D+1}{se}
=\frac{(s+1)(e+1)}{se}.
$$

The strict comparison uses $0<s=2h-3<h^2$ and $e>0$. Multiplication by the Newton bound gives $HV<1$ for odd $r$ as well. This proves the stated strict inequality on the interior of the support. The interval support gives ordinary log-concavity after adjoining zeros.

## Source of the permutation problem

Sergi Elizalde, Johnny Rivera Jr. and Yan Zhuang, “Counting Pattern-Avoiding Permutations by Big Descents,” *Annals of Combinatorics* **30** (2026), 1121–1158. Lemma 3.6 identifies the word statistic and Theorem 3.5 gives its bivariate generating function. [Published article](https://doi.org/10.1007/s00026-026-00805-1) · [Author preprint](https://arxiv.org/abs/2408.15111)
