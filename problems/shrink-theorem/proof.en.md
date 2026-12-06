# The shrink theorem for ascent sequences avoiding 0120 and 0121

An ascent sequence is a word of nonnegative integers starting with $0$ in which each subsequent letter is at most one plus the number of adjacent ascents in the preceding prefix. Let $A_n$ count the ascent sequences of length $n$ that avoid both $0120$ and $0121$, and set $A_0=1$. An occurrence uses four indices in increasing order. For some $a<b<c$ the letters at those indices are $a,b,c,a$ or $a,b,c,b$. Liu, Kitaev and Zhang give the first eleven counts in Table 1 and leave the enumeration of this pair open. [Source of the enumeration problem](https://doi.org/10.46298/dmtcs.17977)

## The shrink theorem

All logarithms are natural. Put $H_n=n\log n-2n\log\log n$. For every integer $n>1$ with $\log n\ge72$,

$$
H_n-35n\ \le\ \log A_n\ \le\ H_n+33n .
$$

In particular, $\log A_n=n\log n-2n\log\log n+O(n)$. The upper and lower bounds below explain why two factors of $\log n$ enter the count per letter. [Formal theorem for the original avoidance class](Lean/Ascent/Asymptotic.lean)

## An upper bound from increasing runs

Consider a word that uses a letter larger than $1$. Its initial binary prefix has length $p$ and contains $h$ ascents. At its first letter $M>1$ we have $2\le M\le h+1$. The subsequence $0,1,M$ permanently forbids both $0$ and $1$. After writing $M$, at most $h+1$ letters are available. This number cannot increase. If the next letter $y$ exceeds the previous letter $x$, the numerical cap increases by one, but the subsequence $0,x,y$ permanently forbids another $x$. The old last letter $x$ was available because repeating the last letter preserves avoidance. If $y\le x$, the cap stays fixed. [Formal bound on the number of available letters](Lean/Ascent/Width.lean)

Let $t$ be the number of positions beyond the first occurrence of each distinct letter. The word has $n-t$ distinct letters. Its binary prefix accounts for $p-2$ repetitions, so $p\le t+2$. Its largest letter is at least $n-t-1$, which forces at least $n-t-2$ ascents in the word. The suffix beginning at $M$ therefore splits into at most $t+2$ strictly increasing runs.

Record the equality classes of the positions in that suffix. They form a noncrossing partition. Indeed, alternating occurrences of two distinct values $x,y,x,y$ contain a subsequence $q,r,q$ with $0<q<r$, and adjoining the initial $0$ gives $0121$. The partition is determined by two bits per position. Join consecutive occurrences of each value by arcs and mark where an arc ends and where one begins. An ending arc closes the most recent unmatched opening, and an ending is processed before an opening at the same position.

Fix the binary prefix, the partition and the run boundaries. Suppose run $i$ has length $L_i$ and introduces $s_i$ new values. Before the run, there are at most $h+2$ available values, including the case of the first run. During the run, at most $L_i$ further values can enter above the old cap. Thus the number of possible choices in this run, conditional on its preceding prefix, is at most $\binom{h+2+L_i}{s_i}$. Increasing order fixes the new values in their marked positions, and previously used values are fixed by the partition. The sum of the $s_i$ is $n-t-2$. Taking the product of the binomial bounds and giving each run disjoint slots bounds that product by a single binomial coefficient. Its top index is at most $(t+2)(t+4)+n$.

The binary prefix, the arc marks and the run boundaries can be recorded in exponentially many ways. For a fixed split position $p$ there are at most $2^p8^{n-p}$ descriptions. Summing over $p$ and including the all-binary words costs at most $2^{6n}$ for $n\ge1$. Taking a maximizing $t$, we obtain

$$
A_n\le 2^{6n}\binom{(t+2)(t+4)+n}{(n-t-2)_+},
\qquad 0\le t\le n ,
$$

where $v_+=\max(v,0)$. The formal proof reconstructs repeated values from the positions marked as first and last occurrences. [Run decoder](Lean/Ascent/RunDecode.lean) · [Finite upper bound](Lean/Ascent/Upper.lean)

Write $L=\log n$, $u=t/n$, $B=(t+2)(t+4)+n$ and $s=(n-t-2)_+$. The single term of degree $s$ in $(1+n/B)^B$ gives
$\log\binom Bs\le n+s\log(B/n)$. Since $B/n\le16(1+nu^2)$ and $s\le n(1-u)$,

$$
\log\binom Bs\le n+n\log16+n(1-u)\log(1+nu^2).
$$

For $L\ge72$, $L^2\le2n$ gives $1+nu^2\le 2n(1+uL)^2/L^2$. Taking logarithms, using $2\log L\le L/2$, and writing $y=uL$ gives

$$
(1-u)\log(1+nu^2)
\le L-2\log L+\log2+2\log(1+y)-y/2
\le L-2\log L+11 .
$$

The last inequality follows from $\log x\le x/4+2$ for $x>0$. This proves the stated upper bound using $\log 16\le15$ and $\log 2\le1$. [Formal estimates](Lean/Ascent/Growth.lean)

## A lower bound from unused letters

For integers $1\le k\le m$, start with $(01)^{2m}$. There are $2m$ unused letters between $2$ and the current cap $2m+1$. Append $m$ blocks of length $k$. In each block choose $k$ currently available unused letters and write them in increasing order. A block consumes $k$ letters but raises the cap by at least $k-1$, so the pool shrinks by at most one. Each block starts with at least $m$ choices of letter. Every appended letter is new and hence cannot complete a forbidden pattern. The fixed block lengths recover the choices from the resulting word. Repeating the last letter then embeds this family into every larger length. Consequently

```math
A_n\ge\binom mk^{\,m}\ge(m/k)^{mk}
\quad\text{whenever}\quad m(k+4)\le n .
```

The second inequality follows by comparing each factor $(m-j)/(k-j)$ with $m/k$ for $0\le j<k$. [Pool construction](Lean/Ascent/Lower.lean) · [Padding injection](Lean/Ascent/Padding.lean)

Take $k=\lceil L\rceil$ and $m=\lfloor n/(k+4)\rfloor$. Here $k\le2L$, $k+4\le3L$, and $e^L\ge L^3/6\ge6L^2$, so $m\ge k$. From $n\le(m+1)(k+4)\le12mL$ we get $m/k\ge n/(24L^2)$. Also $0\le n-mk\le4m+k+4$. Since $mL\le mk\le n$ and $L^2\le2n$, this gives $(n-mk)L\le12n$. Thus

$$
\begin{aligned}
\log A_n
&\ge mk(L-2\log L-\log24)\\
&\ge nL-2n\log L-(n-mk)L-n\log24\\
&\ge H_n-35n .
\end{aligned}
$$

Together the two inequalities prove the shrink theorem. [Explicit constants and integer parameters](Lean/Ascent/Growth.lean)

## Exact enumeration and generating functions

For exact enumeration, split the word at each new maximum after the binary prefix. Given the current record $M$, it suffices to know how many unused smaller values remain available and how far the next-letter cap exceeds $M$. Compression of equal runs gives a finite transfer matrix at each fixed initial number of binary ascents. Restoring the runs substitutes $X=z/(1-z)$ in the compressed generating series. The resulting sum of rational functions is locally finite in the formal variable, since each additional initial ascent requires two binary positions. [Recurrence and matrix formula (5)](求解记录.md) · [Formal series identity](Lean/Ascent/MatrixGF.lean)

Let $F(z)=\sum_{n\ge0}A_nz^n$ and $E(z)=\sum_{n\ge0} A_nz^n/n!$. The shrink theorem gives $A_n^{1/n}\to\infty$ and $(A_n/n!)^{1/n}=O((\log n)^{-2})$, the latter by $n!\ge(n/e)^n$. Hence $F$ has radius zero and $E$ is entire. If $E$ had finite order, its maximum modulus would be bounded by $\exp(Cr^D)$ for some $C,D>0$ and all large $r$. Cauchy's estimate at $r=n^{1/D}$ would yield
$\log A_n\le (1-1/D)n\log n+Cn$, contradicting $\log A_n/(n\log n)\to1$. Thus $E$ has infinite order. [Radii of convergence](Lean/Ascent/AnalyticRadius.lean) · [Infinite order](Lean/Ascent/Entire.lean)

Finally, an eventual recurrence $\sum_{j=0}^d p_j(n)A_{n+j}=0$ with real polynomials $p_j$ would yield one for $A_n/n!$ by multiplying each $p_j$ by $(n+1)\cdots(n+j)$. If the coefficients were not all zero, $E$ would satisfy a nonzero polynomial-coefficient linear differential equation by the equivalence between P-recursive coefficients and D-finite series. An entire solution of such an equation has finite order. Indeed, outside a disk containing the zeros of the leading coefficient, the equation gives a first-order system for the solution and its derivatives with a rational coefficient matrix bounded by $C_1(1+|z|)^s$. Integrating along each ray from the boundary circle gives a uniform bound $\exp(O(r^{s+1}))$. This contradicts the infinite order of $E$. Hence $(A_n)$ admits no such recurrence from any starting index, and $F$ is not D-finite. The Lean proof obtains the recurrence obstruction directly from maximal terms of the factorial-normalized series. [Stanley, Theorem 1.5](https://math.mit.edu/~rstan/pubs/pubfiles/45.pdf#page=2) · [Formal non-P-recursiveness and non-D-finiteness](Lean/Ascent/Nonrecurrence.lean)
