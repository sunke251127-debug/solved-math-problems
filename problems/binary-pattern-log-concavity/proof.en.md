# Sharp log-concavity constants for every truncation of the binary pattern counts

**Abstract.** Earlier work establishes ordinary strict log-concavity, and the fixed-column asymptotic gives candidate constants by Cassini's identity. We prove a strict bound at every finite length in every positive odd column. Together with the even-column estimate this determines the infimum for every cutoff and all sequences approaching it. The [formalization](Lean/Patterns/CutoffExtremizers.lean) starts from literal binary words. [Contribution and sources](../../CONTRIBUTIONS.md#fibonacci)

Let $b_{n,k}$ count binary words of length $n$ ending in $1$ that contain a total of $k$ occurrences of $10$ and $011$. Each starting position is counted, including overlapping occurrences. For example, $1011$ contains one occurrence of each pattern. We extend each row by zeros beyond its support.

## Ronova theorem

For $n\ge1$, set $d_n=\lfloor(2n-2)/3\rfloor$. The coefficient $b_{n,k}$ is positive exactly for $0\le k\le d_n$. For $1\le k\le d_n$, define the scaled gap

$$
G_{n,k}=(k+1)\frac{\Delta_{n,k}}{b_{n,k}^2},
\qquad \Delta_{n,k}=b_{n,k}^2-b_{n,k-1}b_{n,k+1}.
$$

**Theorem.** Fix an integer $r\ge1$ and let $j$ be the smallest odd integer at least $r$. Write $F_0=0$, $F_1=1$ and $F_{m+2}=F_{m+1}+F_m$. Then

$$
C_r=\inf_{\substack{n\ge1\\r\le k\le d_n}}G_{n,k}
=1-\frac{j}{F_{j+3}^2}.
$$

Every finite admissible pair satisfies $G_{n,k}>C_r$, and $G_{n,j}\to C_r$ as $n\to\infty$. Any sequence of admissible pairs for which the gaps tend to $C_r$ must eventually have $k=j$ and must have $n\to\infty$.

| Cutoff $r$ | Extremal column $j$ | Best uniform constant $C_r$ |
| --- | --- | --- |
| $1$ | $1$ | $1-1/F_4^2=8/9$ |
| $2$ or $3$ | $3$ | $1-3/F_6^2=61/64$ |
| $4$ or $5$ | $5$ | $1-5/F_8^2=436/441$ |

The finite-length proof compares neighboring entries in a two-parameter array by Newton's inequalities and a weighted Cassini inequality. At odd $k$ it bounds the gap strictly above its own fixed-column limit. At even $k$ the gap exceeds $1$. [Proof for arbitrary cutoffs](#proof-for-arbitrary-cutoffs)

Starting from pattern occurrences in the word, Lean proves the finite strict bound for every positive cutoff, the limit in its first odd column and the infimum over all supported pairs. The earlier $8/9$, $61/64$ and even-column theorems are also available. [Word-count model](Lean/Patterns/WordModel.lean) · [Uniform bounds](Lean/Patterns/OptimalBound.lean) · [Sharpness at $k=1$](Lean/Patterns/SharpWitness.lean) · [Sharpness at $k=3$](Lean/Patterns/ThirdColumn.lean) · [Fixed-column asymptotic](Lean/Patterns/CutoffLimit.lean) · [Formalized cutoff theorem](Lean/Patterns/CutoffOptimal.lean)

## Relation to earlier work

The [xzwwwwww/math manuscript of 14 October 2026](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex) already proves ordinary strict log-concavity on the interior (Theorem 1.1), with the run formula and support in Proposition 2.1 and Corollary 2.2. Lemma 3.1 and the proofs of Propositions 5.1 and 6.1 also supply ingredients for the weighted comparison and the even-column improvement. See the [change of indices and retained Newton factor](two-run/PRIOR_ART.md#binary). The two-layer compensation of Proposition 7.1 addresses ordinary strictness. Matching each odd-column limit requires the separate estimate for $L^2$ below.

[Schubr (2026), Theorems 1.1 and 3.1, Corollary 7.1](https://research.luminaryoddities.org/big-descent-log-concavity-pattern-avoiding-permutations/v/1) also gives ordinary strictness. His parameter additionally marks words starting with one. See the [conversion](two-run/PRIOR_ART.md#schubr). Optimizing ratios at a fixed distance from the right endpoint is a [different problem](two-run/PRIOR_ART.md#rays).

Elizalde, Rivera Jr. and Zhuang introduced the word model and gave its bivariate generating function in their 2024 preprint. Its generating function determines the coefficients in each fixed column, and their leading terms give upper bounds on the best constants. The finite-length inequalities require bounds uniform in the moving index $k$. [2024 preprint, Theorem 3.5 and Lemma 3.6](https://arxiv.org/html/2408.15111v1#S3.SS3)

In September 2026 Xiaojian Zeng proved conditional inequalities for the same events by fixing all but at most four event indicators, with an extension to separated blocks. The sharp factor $2$ in the two-free-position inequality concerns words with prescribed event sets. The coefficients $b_{n,k}$ here sum over all event sets of size $k$. [Zeng, *Conditional Schur positivity for binary-word events with at most four free positions*](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex)

On 1 December 2026, the FlareZ123/sniper project gave the positive support, the binomial sum used below, and an all-length proof of ordinary strict log-concavity. Its proof uses adjacent-row comparison and Newton's inequalities. In our reading, the companion uniform asymptotic estimate and edge formulas together imply the $8/9$ bound for all sufficiently large $n$. The same argument yields the eventual $61/64$ bound for $k\ge2$ once the old binomial formula is expanded at $k=3$ to determine the direction of convergence. Our second proof retains the Newton factor in the negative cross products of the earlier tiling recursion. The fixed-column leading terms and their Cassini calculation in the endpoint paper give all the limiting values used here. This paper proves the matching strict inequality at every finite length for each odd column and obtains the optimum for every cutoff. [Second proof via a scaled tiling recursion](tiling-proof.md) · [All-length proof, (R), (N), (1)–(2) and §4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [Uniform estimate (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md) · [Edge formulas](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md)

As of 19 December 2026 we found no equivalent strict lower bound covering every positive odd column and every supported finite length in the public material examined. See the [search scope and limitations](two-run/review.md#scope).

**Fixed columns and the uniform proof.** Applying the forward differences used by FlareZ123 to the sharp polynomial in place of the ordinary difference gives an [integer certificate](two-run/review.md#r9) for all lengths at $k=1,3,\ldots,149$. This test was made in the present review. The uniform estimate below is independent of this finite list. The odd-column estimate, the even bound and separation of the column limits imply the [cutoff infimum and characterization of all approaching sequences](../../CONTRIBUTIONS.md#cutoff).

## Corollary for big descents

A big descent of a permutation is a position $i$ with $\pi_i-\pi_{i+1}\ge2$. [Elizalde, Rivera Jr. and Zhuang, Lemmas 3.6 and 3.9](https://arxiv.org/pdf/2408.15111v2#page=22) identify the counts for the avoidance pairs $\{123,132\}$ and $\{132,213\}$ with $b_{n,k}$. Reverse complement preserves the adjacent drop at the reflected position and sends the first pair to $\{123,213\}$. The same sharp bound for all three distributions is therefore a direct corollary. [Original article, §§3.3–3.4, 4.2](https://doi.org/10.1007/s00026-026-00805-1)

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

The sign argument for this lemma comes from Johnson, Kontoyiannis and Madiman's 2008 preprint on compound Poisson measures. In their equation (32), take $Q(1)=Q(2)=1/2$. In the notation below, $Q^{*i}(r)=2^{-i}T(r,i)$. On the antidiagonal $i+j=L$, their symmetrized difference is our $c_{ij}$ multiplied by $\binom{L}{i}/\binom{L}{2r-L}$, a positive factor symmetric in $i,j$. Thus the single change of sign proved in their Lemma 4.3 applies here. The polynomial Cassini identity below supplies the unweighted sum on each antidiagonal. Combining it with that sign pattern gives the stated form for arbitrary log-concave weights. We include the direct argument to make both steps explicit. [Johnson, Kontoyiannis and Madiman, equation (32) and proof of Lemma 4.3](https://arxiv.org/pdf/0805.4112v1#page=18)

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

## The even bound and the first two odd-row terms

Take $a_m=\binom{n-m}{s}$. Its support is $[0,n-s]$, and $a_{m+1}/a_m=(n-m-s)/(n-m)$ is nonincreasing on adjacent positive terms. The lemma applies with $U_r=U$. Write $R=b_{n,k-1}b_{n,k+1}/b_{n,k}^2$, so $R\le HV$. For even $k$, $r=k+2$ is even and the lemma gives $H\le1$. The Newton bound yields $R\le\frac{k}{k+1}\frac{e}{e+1}<\frac{k}{k+1}$.

For odd $k=2h-3$, we have $h\ge2$, $r=2h-1$ and $D=n-h=e+k$. Put $L=U/a_h$, $B=\binom{h+1}{3}$ and $q=e/(e+k)$. The terms $m=h,h+1$ have respective tiling coefficients $h,B$. Since $a_{h+1}/a_h=q$, these two terms give $L\ge h+Bq$.

<a id="all-cutoffs"></a>

## Proof for arbitrary cutoffs

For each odd $k$ we will prove $G_{n,k}>1-k/F_{k+3}^2$. At the right endpoint $k=d_n\ge1$, $b_{n,k+1}=0$ and $G_{n,k}=k+1$. In the interior retain the notation $k=2h-3$, $e=n-h-k\ge1$ and $L=U/a_h$ from the preceding section, and write $T=F_{k+3}$ for the total number of tilings of a board of length $k+2$. The Cassini lemma gives $H\le1+(e+k+1)/[(e+1)L^2]$, since $a_{h-1}/a_h=(e+k+1)/(e+1)$. Multiplying by the Newton bound yields

$$
R\le\frac{k}{k+1}\left(\frac{e}{e+1}
    +\frac{e(e+k+1)}{(e+1)^2L^2}\right).
$$

To make the expression in parentheses strictly less than $1+1/T^2$, it suffices to prove

$$
L^2\ge\frac{T^2(e+k)}{e+T^2}
>\frac{T^2e(e+k+1)}{(e+1)(e+1+T^2)}.
$$

The strict comparison follows from $(e+1)(e+k)-e(e+k+1)=k>0$. To prove the first inequality, put $p=h-1=(k+1)/2$ and $A=kp$. We use $B=\binom{h+1}{3}\ge2k-2=4h-8$. This holds at $h=2,3$, and as $h$ increases from $3$ onward, $B$ increases by $\binom{h+1}{2}\ge6$. For $h\ge3$ the first two tiling counts give $T\ge h+B\ge2k+1$, and for $h=2$ one has $T=F_4=3$. Thus $T\ge2k+1$ in all cases.

- If $e\le k$, then $L^2\ge h^2\ge 2k\ge e+k$, since $h^2-2k=(h-2)^2+2$.
- If $k\le e\le 3A$, then $e/(e+k)\ge1/2$ and $L\ge h+B/2\ge(3k+1)/2$. Now $(3k+1)^2-4(k+3A)=(3k-1)(k-1)\ge0$, so $L^2\ge e+k$ in this range as well.
- Suppose $e\ge3A$. Let $t_i=\binom{h+i}{k+2-h-i}$ count tilings with $h+i$ tiles, for $0\le i\le p$. Then $\sum_i t_i=T$ and

  $$
  L=\sum_{i=0}^{p}t_i\frac{\binom{e+k-i}{k}}{\binom{e+k}{k}}.
  $$

  The ratio is the probability that a uniformly chosen $k$-subset of $e+k$ positions avoids $i$ specified positions. The union bound gives a probability at least $1-ik/(e+k)$. Consequently $L/T\ge1-A/e\ge2/3$, so $L^2/T^2\ge1-2A/e$. Since $T^2\ge(2k+1)^2\ge6A+3k$ and $e\ge3A$, we have $e(T^2-k-2A)\ge2AT^2$. Thus $2A/e\le(T^2-k)/(e+T^2)$, as required.

In the first two ranges, $e+k\ge T^2(e+k)/(e+T^2)$. This proves $R<k(1+1/T^2)/(k+1)$ and hence the strict odd-column bound.

For sharpness, the fixed-column binomial sum has leading term $F_{k+3}n^k/k!$. Substituting the leading terms of three adjacent columns and using the Fibonacci Cassini identity gives

$$
\lim_{n\to\infty}G_{n,k}
=(k+1)-k\frac{F_{k+2}F_{k+4}}{F_{k+3}^2}
=1+(-1)^k\frac{k}{F_{k+3}^2}.
$$

Both the leading coefficient and its Cassini calculation appear in the earlier endpoint analysis. [Fixed-column calculation](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

For odd $k\ge1$, the deficits $k/F_{k+3}^2$ strictly decrease with $k$ in steps of two, since $F_{k+5}\ge2F_{k+3}$ and $4k>k+2$. For a cutoff $r$, every odd $k>j$ therefore has $G_{n,k}>1-(j+2)/F_{j+5}^2>C_r$, uniformly in $k,n$. Every even positive $k$ satisfies $G_{n,k}>1$. Only the column $k=j$ can approach $C_r$, and its fixed-column limit does so. Within this column any bounded range of lengths has only finitely many values, each strictly above $C_r$. Thus approaching the infimum forces $n\to\infty$.

## Direct proof for the first cutoff

For a direct proof of the $8/9$ bound, return to $L\ge h+Bq$ with $q=e/(e+k)$. For $h\ge2$, one has $B\ge2h-3$. Indeed, equality holds at $h=2$, and increasing $h$ by one adds $\binom{h+1}{2}\ge3$ to $B$. Thus $h+Bq\ge(h-1)(1+2q)$ at $q=0,1$ and hence throughout $[0,1]$. Using $(h-1)^2-k=(h-2)^2$ and the identity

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

## The sharp improvement after removing the first index

Even indices already have $G_{n,k}>1$, and right endpoints have $G_{n,k}=k+1$. For an interior odd index $k\ge5$, keep $h=(k+3)/2\ge4$, $B=\binom{h+1}{3}$ and put $W=h(e+k)+Be$. The first two terms in the run formula give $L\ge W/(e+k)$. We have $(h+1)^2-4k=(h-3)^2+4>0$ and $B\ge2h+2$. The latter holds at $h=4$ and its left side increases by $\binom{h+1}{2}$ when $h$ increases by one. Consequently

$$
2W-(h+1)(5e+k)=(2B-3h-5)e+(h-1)k\ge0.
$$

Squaring and using

$$
(5e+k)^2(e+25k)-25(e+k)^3
=560e^2k+176ek^2\ge0
$$

gives $L^2\ge 25k(e+k)/(e+25k)$. Since $e(e+k+1)<(e+1)(e+k)$, we obtain

$$
L^2>\frac{25k\,e(e+k+1)}{(e+1)(e+1+25k)}.
$$

Substitution in the preceding bound on $R$ gives $R<(25k+1)/[25(k+1)]$, or $G_{n,k}>24/25>61/64$. Thus among $k\ge2$, only the third column can approach $61/64$.

It remains to treat $k=3$, whose support starts at $n=6$. Put $t=n-6\ge0$ and abbreviate $b_j=b_{n,j}$. Substituting $j=2,3,4$ into the binomial sum and collecting powers of $t$ gives

$$
\begin{aligned}
3(195b_3^2-256b_2b_4)
={}&2440t^5+16689t^4+38416t^3\\
&+38718t^2+24424t+5265>0 .
\end{aligned}
$$

Thus $G_{n,3}>61/64$ for every $n\ge6$. The leading coefficients of $b_2,b_3,b_4$ in degrees $2,3,4$ are $5/2$, $8/6$, $13/24$ respectively, obtained by summing the tiling coefficients and dividing by $j!$. Hence

$$
\lim_{n\to\infty}G_{n,3}
=4\left(1-\frac{(5/2)(13/24)}{(8/6)^2}\right)=\frac{61}{64}.
$$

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

**Terminology and research process.** Ronova is a name chosen for this project. OpenAI Codex assisted with the mathematical development, proof writing, programming, formalization and literature comparison. The author reports relying on the reported Lean checks of the original $8/9$ and $61/64$ results when submitting them. The present axiom audit concerns the linked Lean statements. It establishes neither publication priority nor independent human review of the manuscript.
