# Sharp log-concavity bounds by tiling recursion

**Proof attribution.** This is a refinement of the [FlareZ123/sniper recursion, §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md). [xzwwwwww/math (2026), Theorem 1.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex) also proves ordinary strictness. Retaining the Newton factor explains the even case. The odd estimates below treat the two stated cutoffs. See [the general proof](proof.en.md) and [the comparison](../../CONTRIBUTIONS.md#fibonacci).

Let $b_{n,k}$ count length-$n$ binary words ending in $1$ with $k$ occurrences of $10$ and $011$ in total, allowing overlaps. Write $d_n=\lfloor(2n-2)/3\rfloor$. For $1\le k\le d_n$ put

$$
R=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2},\qquad G_{n,k}=(k+1)(1-R).
$$

We prove $G_{n,k}>8/9$ at every such index, $G_{n,k}>61/64$ for $k\ge2$ and $G_{n,k}>1$ at even indices. The 1 December 2026 FlareZ123/sniper manuscript gives the tiling recursion and the row inequalities (R) and (N), and uses them to prove strict log-concavity. The derivation below adds a factor $c$ to the neighboring product throughout the recursion. The repository's Lean proof follows the separate weighted Cassini argument in the main text. [Earlier tiling proof, §§1–2](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [Weighted Cassini proof](proof.en.md) · [Lean theorem](Lean/Patterns/Optimal.lean)

## Two comparisons from the tiling array

For $0\le h\le N$, let

$$
L(h,j,N)=\sum_{m=0}^{N}\binom{m}{h-m}\binom{N-m}{j}.
$$

Use zero for out-of-range binomial coefficients and set $L(-1,j,N)=0$. Run counting gives $b_{n,k}=L(k+2,k,n)$ at interior indices and gives the same representation for the two neighboring coefficients. For $N\ge h$ the row indexed by $h$ is positive exactly from $j=0$ to $D=N-\lceil h/2\rceil$. We use two facts proved in §1 of the earlier tiling proof. For consecutive rows $B_j=L(h,j,N)$ and $A_j=L(h-1,j,N)$,

$$
B_j A_{j-1}\le B_{j-1} A_j .
$$

For any row $B$ of degree $D$ and $1\le k<D$, Newton's inequality gives

$$
\frac{B_{k+1}}{B_k}\le
\frac{k(D-k)}{(k+1)(D-k+1)}\frac{B_k}{B_{k-1}} .
$$

The earlier proof obtains both inequalities from the factorization of the row generating polynomial. [Tiling proof, comparisons (R) and (N)](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md#1-tiling-polynomials-and-adjacent-coefficient-ratios)

## A scaled recursion

Fix $1\le k<d_n$. Positivity of the right neighbor gives $n\ge k+1+\lceil(k+3)/2\rceil$. Start with $(h,N)=(k+2,n)$ and repeatedly replace it by $(h-2,N-1)$. At every stage with $h\ge1$, we have $N-1\ge h$. For a factor $c>0$, form

$$
D_c(h,N)=L(h,k,N)^2-c\,L(h-1,k-1,N)L(h+1,k+1,N).
$$

At one stage abbreviate $U_j=L(h-1,j,N-1)$, $V_j=L(h,j,N-1)$ and $X_j=L(h-2,j,N-1)$. Put

$$
\begin{aligned}
A_c&=U_k(V_k+V_{k-1})-c(U_{k-1}+U_{k-2})V_{k+1},\\
C_c&=X_k U_k-cX_{k-1}U_{k+1}.
\end{aligned}
$$

For $h\ge1$, separating tilings according to their final tile gives $L(h,j,N)=L(h-1,j,N-1)+L(h-2,j,N-1)$. Pascal's rule on the second binomial gives $L(h,j,N)=L(h,j,N-1)+L(h,j-1,N-1)$. In particular,
$L(h,k,N)=U_k+X_k=V_k+V_{k-1}$. Its square splits as $U_k(V_k+V_{k-1})+X_kU_k+X_k^2$. In the neighboring product, $L(h+1,k+1,N)=V_{k+1}+U_{k+1}$. Its other factor is $U_{k-1}+U_{k-2}$ and, when $h\ge2$, also $X_{k-1}+L(h-3,k-1,N-1)$. Multiplying these terms gives

$$
D_c(h,N)=A_c+C_c+D_c(h-2,N-1)\qquad(h\ge2).
$$

The initial rows give $D_c(0,N)=\binom Nk^2$ and

$$
D_c(1,N)=A_c-c\binom N{k-1}\binom{N-1}{k+1}.
$$

To make $A_c,C_c\ge0$, choose $c$ at most the reciprocal of the Newton factor $k(D-k)/[(k+1)(D-k+1)]$ for the rows $V,U$ of degree $D>k$. If $V_{k+1}>0$, Newton for $V$ followed by the adjacent-row comparison gives
$cV_{k+1}/V_k\le V_k/V_{k-1}\le U_k/U_{k-1}$.
This pays for $cU_{k-1}V_{k+1}$. For $k\ge2$, ordinary log-concavity of $U$ also gives $V_k/V_{k-1}\le U_{k-1}/U_{k-2}$. Multiplying the two comparisons pays for $cU_{k-2}V_{k+1}$. When $k=1$ the latter term vanishes. If $V_{k+1}=0$ both negative terms vanish. For $h\ge2$ the same first comparison with $X,U$ in place of $U,V$ gives $cX_{k-1}U_{k+1}\le X_kU_k$ whenever $U_{k+1}>0$. The remaining case $U_{k+1}=0$ gives $C_c\ge0$ directly. All divisions above are within the positive support since the degree weakly decreases from $X$ to $U$ to $V$.

## The even and odd bounds

For **even** $k$, take $c=(k+1)/k$. Every step contributes nonnegative terms and ends with $D_c(0,n-(k+2)/2)>0$. Hence $R<k/(k+1)$ and $G_{n,k}>1$.

For **odd** $k$, write $k=2a-3$, $n=k+d+a-1$ and $S=k+d$, so $a,d\ge2$. At stage $(h,N)=(2t+1,S+t)$, the degrees of $U,V$ are $S-1,S-2$. The reciprocal Newton factor is at least $(k+1)d/[k(d-1)]$ for each degree exceeding $k$. Take $c$ equal to this value. Unwinding the recursion leaves

$$
b_{n,k}^2-cb_{n,k-1}b_{n,k+1}
\ge -c\binom S{k-1}\binom{S-1}{k+1}.
$$

Set $f=b_{n,k}/\binom{S-1}{k}$. Dividing and simplifying binomial ratios gives

$$
R\le\frac{k(d-1)}{(k+1)d}
+\frac{k(k+d)(d-1)}{(k+1)d(d+1)f^2}.
$$

For the right side to be strictly less than $(9k+1)/[9(k+1)]$, it suffices that

$$
f^2>\frac{9k(k+d)(d-1)}{(d+1)(d+9k)}.
$$

In the binomial sum for $b_{n,k}$ the terms $m=a,a+1$ give $f\ge a+\binom{a+1}{3}q$, where $q=(d-1)/(k+d-1)$. This affine lower bound is at least $\sqrt{k}(1+2q)$ on $[0,1]$. At $q=0$ use $a\ge\sqrt{k}$. At $q=1$ use $\binom{a+1}{3}\ge2a-3=k$ (by induction from $a=2$) and $a+k=3(k+1)/2\ge3\sqrt{k}$.

The convex function $(1-8q/9)^{-1/2}$ has endpoint values $1,3$, so it lies below the chord $1+2q$. Consequently

$$
f^2\ge \frac{k}{1-8q/9}=\frac{9k(k+d-1)}{9k+d-1}
>\frac{9k(k+d)(d-1)}{(d+1)(d+9k)}.
$$

The strict comparison follows from $(k+d-1)(d+1)>(k+d)(d-1)$ and $9k+d-1<9k+d$. Thus $G_{n,k}>8/9$ for odd interior indices as well.

For odd $k\ge5$, the stronger bound follows from the same two terms. Here $a\ge4$ and $B=\binom{a+1}{3}\ge2k$ since $6(B-2k)=(a-4)(a^2+4a-9)\ge0$. Hence $f\ge a+Bq\ge\sqrt{k}(1+4q)$, using $a\ge\sqrt{k}$ and $2k\ge4\sqrt{k}$. The identity

$$
(1+4q)^2(64-61q)-64=q[11+(1-q)(976q+440)]\ge0
$$

gives $f^2\ge64k(k+d-1)/(64k+3(d-1))$. As above $(k+d-1)(d+1)>(k+d)(d-1)$, so

$$
f^2>\frac{64k(k+d)(d-1)}{(d+1)(3d+64k)}.
$$

Inserting this in the recursion bound on $R$ gives $G_{n,k}>61/64$. At $k=3$ the exact coefficient expansion in the main proof gives $195b_{n,3}^2-256b_{n,2}b_{n,4}>0$ for all $n\ge6$, which is the same strict inequality. At $k=d_n\ge1$ the right neighbor is zero, giving $G_{n,k}=k+1$. Finally, the limits in the columns $k=1$ and $k=3$ prove sharpness on the two ranges. [Column $k=3$](proof.en.md#the-sharp-improvement-after-removing-the-first-index) · [Column $k=1$](proof.en.md#why-the-constant-cannot-be-increased)
