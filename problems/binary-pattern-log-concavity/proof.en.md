# The Ronova theorem for 10 and 011 in binary words

Let $b_{n,k}$ count binary words of length $n$ ending in $1$ that contain a total of $k$ occurrences of $10$ and $011$. Each starting position is counted, including overlapping occurrences. For example, $1011$ contains one occurrence of each pattern. We extend each row by zeros beyond its support.

## Ronova theorem

For $n\ge1$, set $d_n=\lfloor(2n-2)/3\rfloor$. The coefficient $b_{n,k}$ is positive exactly for $0\le k\le d_n$. Write $\Delta_{n,k}=b_{n,k}^2-b_{n,k-1}b_{n,k+1}$ for $k\ge1$. For a real constant $C$, the strict bound

$$
\frac{\Delta_{n,k}}{b_{n,k}^2}>\frac{C}{k+1}
$$

holds for every $n\ge1$ and every $1\le k\le d_n$ **if and only if** $C\le8/9$. The largest admissible constant is therefore $8/9$. Already at $k=1$, the scaled gap $2\Delta_{n,1}/b_{n,1}^2$ tends to $8/9$ as $n$ grows. [Patterns.ronova_theorem](Lean/Patterns/Optimal.lean) · [Formal lower bound](Lean/Patterns/OptimalBound.lean) · [Formal sharpness witness](Lean/Patterns/SharpWitness.lean)

For $k\ge1$, the gap vanishes exactly when $k>d_n$. At the last positive index $k=d_n\ge1$, the relative gap equals $1$.

On 1 December 2026, FlareZ123/sniper gave the same support and proved strict log-concavity at every interior index. Its fixed-index asymptotics give $b_{n,0}\sim2$, $b_{n,1}\sim3n$ and $b_{n,2}\sim5n^2/2$, so $2\Delta_{n,1}/b_{n,1}^2\to8/9$. We prove the matching lower bound for every admissible $n,k$. [Earlier strict log-concavity proof](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [Fixed-index asymptotics](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

## Corollary for big descents

The numbers of permutations of length $n$ avoiding both $123$ and $132$, grouped by their number of big descents, form a log-concave sequence. This gives the corresponding case of Conjecture 4.6 of Elizalde, Rivera Jr. and Zhuang. Their Lemma 3.6 identifies each coefficient with $b_{n,k}$, so the quantitative gap and the equality classification above hold for these permutations as well. [Original paper, §§3.3, 4.2](https://doi.org/10.1007/s00026-026-00805-1)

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

Both factors are nonnegative increasing convex functions throughout this interval, with denominators at least one. Their product is convex. Thus the even convex function $R(x)+R(-x)$ is nondecreasing as $|x|$ grows. Outside the interval $c_{ij}\le0$ directly. All positive coefficients therefore lie closer to the center than all negative coefficients. Log-concavity and interval support give $a_{i-1}a_{j+1}\le a_i a_j$ for $1\le i\le j$. The largest weights on this antidiagonal are consequently at its center. Weighting the zero-sum coefficients by $a_i a_j$ gives a nonnegative sum, since every positive coefficient receives at least as much weight as every negative coefficient. Summing over $L$ proves the lemma.

## The uniform lower bound

Take $a_m=\binom{n-m}{s}$. Its support is $[0,n-s]$, and $a_{m+1}/a_m=(n-m-s)/(n-m)$ is nonincreasing on adjacent positive terms. The lemma applies with $U_r=U$. Write $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$, so $R\le HV$. For even $k$, $r=k+2$ is even and the lemma gives $H\le1$. The Newton bound yields $R\le\frac{k}{k+1}\frac{e}{e+1}<\frac{k}{k+1}$.

For odd $k=2h-3$, we have $h\ge2$, $r=2h-1$ and $D=n-h=e+k$. Put $L=U/a_h$, $B=\binom{h+1}{3}$ and $q=e/(e+k)$. The terms $m=h,h+1$ have respective tiling coefficients $h,B$. Since $a_{h+1}/a_h=q$, these two terms give $L\ge h+Bq$.

We first bound this last affine function of $q$. For $h\ge2$, one has $B\ge2h-3$. Indeed, equality holds at $h=2$, and increasing $h$ by one adds $\binom{h+1}{2}\ge3$ to $B$. Thus $h+Bq\ge(h-1)(1+2q)$ at $q=0,1$ and hence throughout $[0,1]$. Using $(h-1)^2-k=(h-2)^2$ and the identity

$$
(1+2q)^2(9-8q)=9+4q(1-q)(8q+7)\ge9,
$$

we obtain $L^2\ge9k/(9-8q)=9k(e+k)/(e+9k)$.

## Combining the odd-index estimates

The Cassini lemma gives $H\le1+(e+k+1)/(L^2(e+1))$ because $a_{h-1}/a_h=(e+k+1)/(e+1)$. Multiplication by the Newton bound yields

$$
R\le\frac{k}{k+1}\left(\frac{e}{e+1}
 +\frac{e(e+k+1)}{L^2(e+1)^2}\right).
$$

The expression in parentheses is strictly less than $1+1/(9k)$ precisely when

$$
L^2>\frac{9k\,e(e+k+1)}{(e+1)(e+1+9k)}.
$$

Our lower bound for $L^2$ implies this because $e(e+k+1)<(e+1)(e+k)$ and $e+9k<e+1+9k$. Hence $R<(9k+1)/(9(k+1))$. The even case satisfies the same inequality. Subtracting $R$ from one gives the claimed bound on the interior. At $k=d_n\ge1$, the right neighbor vanishes, so $\Delta_{n,k}/b_{n,k}^2=1$. For $k>d_n$, both $b_{n,k}$ and $b_{n,k+1}$ vanish.

## Why the constant cannot be increased

Set $k=1$. For $n\ge4$, the run formula gives $b_{n,0}=2$ and $b_{n,1}=2(n-2)+(n-3)=3n-7$. The terms $m=2,3,4$ give

$$
b_{n,2}=\binom{n-2}{2}+3\binom{n-3}{2}+\binom{n-4}{2}
=\frac{5n^2-35n+62}{2}.
$$

Consequently the scaled gap satisfies

$$
\frac{2\Delta_{n,1}}{b_{n,1}^2}
=\frac{8n^2-14n-26}{(3n-7)^2}\longrightarrow\frac89.
$$

For every $C>8/9$, some $n\ge4$ therefore satisfies $2\Delta_{n,1}/b_{n,1}^2<C$. This supplies a counterexample to the proposed uniform lower bound $C/(k+1)$ and proves optimality.

## Source of the permutation problem

Sergi Elizalde, Johnny Rivera Jr. and Yan Zhuang, “Counting Pattern-Avoiding Permutations by Big Descents,” *Annals of Combinatorics* **30** (2026), 1121–1158. Lemma 3.6 identifies the word statistic and Theorem 3.5 gives its bivariate generating function. [Published article](https://doi.org/10.1007/s00026-026-00805-1) · [Author preprint](https://arxiv.org/abs/2408.15111)
