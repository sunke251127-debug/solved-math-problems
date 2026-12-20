# A coefficientwise convolution theorem for scaled log-concavity

**Scope and predecessors.** At $c=1$ and nonnegative integer shifts, (2) follows from [Wang and Yeh (2007), Proposition 2.4(iii), Theorem 2.5, Corollary 3.4 and Remark 3.6](https://arxiv.org/pdf/math/0504164v7#page=6). For real shifts at this endpoint the same interval argument needs boundary terms. The proof below treats $0<c<1$ coefficientwise as well and proves strictness under the stated conditions. Keeping the central layer gives (2a). At $c=0$ even this coefficientwise remainder follows directly by [expanding a Toeplitz minor](review.md#r5). Scalar preservation alone cannot justify those steps. See the [explicit substitutions and limits of the comparison](convolution-prior.md) and the [entry on marked coefficients](../../../CONTRIBUTIONS.md#marked).

For bounds that depend on the individual columns, see the [two-row inequality](local-convolution.md) and the [sharp classification for powers of binomial weights](power-convolution.md).

## 1. Statement

Let $a=(a_i)_{i\ge0}$ be nonnegative with interval support. We allow a finite interval, a singleton or an infinite interval, and extend by zero to negative indices. For a real shift $s\ge0$, write
$$
G_s(a,i)=(i+s+1)\left(1-\frac{a_{i-1}a_{i+1}}{a_i^2}\right)
$$
when $i\ge1$ and $a_i>0$. For $0\le c\le1$, the condition $G_s\ge c$ is equivalent to
$$
(i+s+1)a_{i-1}a_{i+1}\le(i+s+1-c)a_i^2\quad(i\ge1).
\tag{1}
$$
The support condition rules out internal zeros. Write $P\preceq Q$ for coefficientwise inequality of real polynomials in $x$.

**Theorem.** Suppose $a,b$ satisfy (1) with a common $0\le c\le1$ and shifts $s,t\ge0$, respectively. For
$$
H_n(x)=\sum_{i=0}^n a_i b_{n-i}x^i
$$
and every $n\ge1$,
$$
\boxed{\displaystyle
(n+s+t+1)H_{n-1}(x)H_{n+1}(x)
\preceq (n+s+t+1-c)H_n(x)^2 .}
\tag{2}
$$
Thus $G_{s+t}(a*b,n)\ge c$ on the positive support. If both input inequalities are strict at every supported positive index, the output inequality is strict there. For $0<c<1$ and two supports of size at least two, the output has strict inequality even if the input bounds are weak. These strict conclusions concern evaluation at $x>0$.

**Quantitative form.** Define the normalized difference
$$
D_{s,c}(a,0)=a_0^2,\qquad
D_{s,c}(a,i)=a_i^2-\frac{i+s+1}{i+s+1-c}a_{i-1}a_{i+1}\quad(i\ge1).
$$
At the same shifts and gap parameter as in (2),
$$
\boxed{\displaystyle
\sum_{i=0}^n D_{s,c}(a,i)D_{t,c}(b,n-i)x^{2i}
\preceq D_{s+t,c}(H(x),n).}
\tag{2a}
$$
Here $D_{s+t,c}$ is applied to the sequence of polynomials in the total index. At $x=1$, the output difference dominates the convolution of the two input differences. Applying this repeatedly gives a quantitative lower bound for every finite number of factors. At $n=0$ we have equality by definition, including $c=1,\ s=t=0$.

[Lean 4.28](convolution-lean.md) proves (2), (2a), both strictness statements and the applications to literal Fibonacci tuples below. The [algebraic induction](../Lean/Patterns/ConvCurve.lean) used there also gives a probability-free proof of the array lemma.

Three consequences explain the role of the constants.

* Positive exponential tilts of either input preserve (1). Applying (2) repeatedly allows an arbitrary finite number of independent scores with different lengths, factors, weights and shifts.
* The interval $[0,1]$ is exact for closure of the unshifted class defined by the inequality at **interior** indices. For $c<0$ take $(1,1,1-c/2)$ and a point mass at 1. The gap $c$ at 1 moves to $3c/2<c$ at 2. For $c>1$ a Bernoulli sequence $(1,1)$ meets the interior condition vacuously, but its $m$-fold convolution has gap $1+1/m$ at 1. Closure under two inputs would imply closure under every finite power.
* With $s=t=0$ no larger output constant works in general, even with two nondegenerate inputs. Convolve $(1,1,1-c/2)$ with $(1,\varepsilon)$ and let $\varepsilon\downarrow0$. The same argument with a small decrease in the last entry of the first row covers strict input bounds.

The endpoints without shifts are classical. Ordinary log-concavity is the case $c=0$, and ultra-log-concavity relative to Poisson is the case $c=1$. See [Saumard and Wellner, Theorem 4.1](https://arxiv.org/pdf/1404.5886#page=21) for the convolution results and the score argument, and [Wang and Yeh, Proposition 2.4 and Theorem 2.5](https://arxiv.org/pdf/math/0504164#page=6) for double LC-positivity. We use the same idea of reducing to products on symmetric intervals. The work below is to obtain coefficientwise positivity for the whole interpolating family, including real shifts. A proof of the endpoints alone does not justify interpolation of (1).

## 2. A monotone array

Here is the auxiliary fact used to compare adjacent totals. Let
$$
0=r_0<r_1<\cdots<r_n,\qquad t_0>t_1>\cdots>t_n=0
$$
be two concave sequences, meaning that each has nonincreasing consecutive increments. The symbols $t_i$ here are rates, independent of the shift $t$.

**Lemma.** There are numbers $h_{i,k}$, $0\le i\le n+1$, $0\le k\le n$, such that
$$
0=h_{0,k}\le h_{1,k}\le\cdots\le h_{n+1,k}=1,
\qquad
1=\frac{r_i}{r_{k+1}}h_{i,k+1}
 +\frac{t_i}{t_k}(1-h_{i+1,k})
\tag{3}
$$
for $0\le i\le n$, $0\le k<n$. Moreover $h_{i,0}=0$, $h_{i,n}=1$ for $1\le i\le n$,
$h_{1,k}>0$ for $k>0$ and $h_{n,k}<1$ for $k<n$.

**Construction.** For $0\le i<k\le n$, set
$$
\lambda_{ik}=\frac{r_i t_k}{r_k t_i},\qquad
M_{ik}=\frac{t_i-t_k}{r_k t_i-r_i t_k}.
$$
We have $0\le\lambda_{ik}<1$. Construct a symmetric array $L$ on $1,\ldots,n$ by filling the upper triangle from the outside in,
$$
L_{i+1,k}=(1-\lambda_{ik})M_{ik}
                  +\lambda_{ik} L_{i,k+1}.
\tag{4}
$$
A term of weight zero is omitted. In particular $L_{i+1,n}=1/r_n$ and $L_{1,k}=M_{0k}$. Set $h_{i,k}=r_k L_{i,k}$ on this square and use the stated boundary values elsewhere.

For $i<k$, multiplying (4) by $r_k t_i$ gives
$$
r_k t_i L_{i+1,k}-r_i t_k L_{i,k+1}=t_i-t_k .
\tag{5}
$$
By symmetry it holds also for $k<i$, and the diagonal equality is immediate. An unused entry with a zero prefactor can be assigned zero. This proves the identity in (3), including $i=0$ and $k=0$.

**Monotonicity.** The numbers
$$
D_j=\frac{r_{j+1}-r_j}{t_j-t_{j+1}}
$$
are positive and nonincreasing by the two concavities. Hence $D(i,k)=(r_k-r_i)/(t_i-t_k)$ decreases weakly as either endpoint increases. It is the average of $D_i,\ldots,D_{k-1}$ with weights $t_j-t_{j+1}$. Since
$$
M_{ik}^{-1}=r_k+t_kD(i,k)=r_i+t_iD(i,k),
$$
$M$ increases weakly in either endpoint. Also $\lambda$ increases in its first endpoint and decreases in its second.

To see that (4) preserves both monotonicities, start at $(i,k)$. With probability $\lambda_{ik}$ move to $(i-1,k+1)$, otherwise stop. At either boundary the probability of moving is zero. If $J$ is the number of moves, then $L_{i+1,k}=\mathbb E[M_{i-J,k+J}]$. Let $Q_j=\Pr(J\ge j)$, the product of the first $j$ move probabilities, extended by zero after reaching the boundary.

* Increase $i$ by one, keeping $i+1<k$. The new tails satisfy $Q'_{j+1}\le Q_j\le Q'_j$. For the first inequality drop the first factor of $Q'_{j+1}$ and compare the rest. Using the same uniform number to invert the two tails gives $J\le J'\le J+1$.
* Increase $k$ by one with $k<n$. Now $Q_{j+1}\le Q'_j\le Q_j$, giving $J-1\le J'\le J$.

In each comparison both coordinates of the new stopping position are at least the old ones. This proves monotonicity of $L$ on the upper triangle and, by symmetry, on the square. The argument uses only finite weighted averages. All entries are positive and $L_{i,k}\le L_{i,n}=1/r_n$. This gives the remaining claims in (3).

## 3. Positive profiles with equality

First let $0<c\le1$ and suppose $a,b$ are strictly positive on all nonnegative indices and satisfy equality in (1). Such profiles are defined by any two positive starting values and the recurrence. Set
$$
r_i=\frac{a_{i-1}}{a_i},\quad u_j=\frac{b_{j-1}}{b_j},\qquad r_0=u_0=0.
$$
Since
$$
r_{i+1}-r_i=\frac{c\,r_i}{i+s+1-c}\quad(i\ge1),
$$
the first such increment is at most $r_1$. The ratio of two consecutive positive increments starting at $i\ge1$ is $(i+s+1)/(i+s+2-c)\le1$. Likewise $u$ is increasing and concave. Apply (3) to $r_i$ and $t_i=u_{n-i}$.

Fix $n\ge1$ and abbreviate $U_i=a_i b_{n-i}$, $V_i=a_i b_{n-1-i}$, with zero values outside their natural ranges. Put
$$
P_i(x)=\sum_{k=0}^n U_k h_{i,k}x^k .
$$
Then $0=P_0\preceq P_1\preceq\cdots\preceq P_{n+1}=H_n$. The identity in (3) is precisely
$$
V_{i-1}x^{i-1}P_i+V_i x^i(H_n-P_{i+1})=U_i x^i H_{n-1}
\quad(0\le i\le n).
\tag{6}
$$
Omit a term if its $V$ index is outside $0,\ldots,n-1$. To check (6), compare coefficients of $x^{i+k}$ and use $V_{i-1}=r_i U_i$, $V_i=t_i U_i$, $V_k=r_{k+1}U_{k+1}=t_k U_k$. The coefficients just outside that range vanish by $h_{i,0}=0$ and $h_{i,n}=1$ for the interior rows of $h$.

Define
$$
 f_i=(i+s+1)\frac{a_{i+1}}{a_i},\qquad
 g_j=(j+t+1)\frac{b_{j+1}}{b_j},\qquad
 F_m=\sum_{i=0}^m a_i b_{m-i}x^i(x f_i+g_{m-i}).
$$
Equality in (1) gives $f_i-f_{i-1}=(1-c)/r_i$ and $g_j-g_{j-1}=(1-c)/u_j$ for positive indices. Shifting the two sums in $F_m$ gives the **two boundary terms**
$$
 F_m=(m+s+t+1)H_{m+1}-s a_0 b_{m+1}-t a_{m+1} b_0 x^{m+1}.
\tag{7}
$$

Multiply (6) by $xf_i+g_{n-i}$, sum in $i$ and subtract $H_nF_{n-1}$. At each $V_jx^j$, one part increments the first coordinate and the other part increments the second. Consequently
$$
\begin{aligned}
H_{n-1}F_n-H_nF_{n-1}
 &=(1-c)\sum_{j=0}^{n-1} V_jx^j
 \left(\frac{xP_{j+1}}{r_{j+1}}+
 \frac{H_n-P_{j+1}}{u_{n-j}}\right)\\
 &=(1-c)\left[H_n^2-\sum_{i=0}^n U_i x^i(P_{i+1}-P_i)\right].
\end{aligned}
$$
Using (7), the right side minus the left side of (2) is exactly
$$
\begin{aligned}
 &(1-c)\sum_{i=0}^n U_i x^i(P_{i+1}-P_i)\\
 &\quad +s a_0(b_nH_n-b_{n+1}H_{n-1})
 +t b_0 x^n(a_nH_n-a_{n+1}xH_{n-1}).
\end{aligned}\tag{8}
$$
Every term is coefficientwise nonnegative. The first uses (3). The other two follow from ordinary log-concavity, for example $b_n b_{n-i}\ge b_{n+1}b_{n-1-i}$. If $0<c<1$, the first line is strictly positive at every degree $1,\ldots,2n-1$. Use $i=0$ for degrees through $n$ and $i=n$ above $n$, with the strict boundary claims of the lemma.

For $c=0$ take the limit with the first two entries fixed. The coefficients of the positive profiles at any finite degree depend continuously on $c$. This proves (2) for these profiles also at zero.

## 4. Arbitrary interval supports

Choose positive profiles $A,B$ with equality, and write $a_i=A_i X_i,\ b_i=B_i Y_i$. By (1), $X,Y$ are log-concave with interval supports. Fix $L\in\{0,\ldots,2n\}$ and put $M=2n-L$. In the coefficient of $x^L$ in the difference in (2), the factors from the two inputs always have the form
$$
X_i X_{L-i},\qquad Y_j Y_{M-j}.
$$
Indeed $j=n-i$ in the square and $j=n-1-i$ in the other product. Each factor is symmetric and nondecreasing up to its center, by ordinary log-concavity. For instance
$$
X_i X_{L-i}=\sum_{p=0}^{\lfloor L/2\rfloor} d_p\mathbf1_{\{p\le i\le L-p\}},\qquad
d_p=X_p X_{L-p}-X_{p-1}X_{L-p+1}\ge0.
\tag{9}
$$
Use the analogous expansion with coefficients $e_q$ for $Y$.

For a term $d_p e_q$ restrict each copy of $A$ to indices at least $p$ and each copy of $B$ to indices at least $q$. Reindexing gives exactly the coefficient of degree $L-2p$ in the difference (2) with
$$
n'=n-p-q,\quad s'=s+p,\quad t'=t+q,\quad
A'_i=A_{i+p},\quad B'_i=B_{i+q}.
$$
The scalar $n+s+t+1$ is unchanged. Both translated profiles have equality with the new shifts. When $n'=0$, only degree zero occurs and the product involving $H_{-1}$ vanishes. All terms of the expansion are therefore nonnegative. This proves (2).

To get (2a), take $L=2i$, $j=n-i$ and retain only the term $p=i,\ q=j$ in (9). Here $n'=0$. For $i>0$ the equality recurrence gives
$$
A_i^2 d_i
=a_i^2-\frac{A_i^2}{A_{i-1}A_{i+1}}a_{i-1}a_{i+1}
=D_{s,c}(a,i).
$$
This also holds at $i=0$ by the left boundary convention. The other factor is $B_j^2 e_j=D_{t,c}(b,j)$. The retained contribution to the coefficient in (2) is therefore $(n+s+t+1-c)D_{s,c}(a,i)D_{t,c}(b,j)$. Division by the positive common factor proves the assertion for even degrees. The odd degrees already satisfy (2).

If both inputs are strict and $a_i b_j>0$ with $i+j=n$, use $L=2i$ in (9). The coefficient $d_i$ is strictly positive by strictness or the zero boundary, and so is $e_j$. Their term has $n'=0$ and is positive. If instead $0<c<1$ and $n$ is interior to the sum of two nonsingleton intervals, there are adjacent splittings $(i,j)$ and $(i+1,j-1)$ with all four entries positive. Choose $L=2i+1$, $M=2j-1$. Both expansions have positive terms. For each such pair the translated degrees $L-2p$ and $M-2q$ are positive odd integers. Hence the strict part of (8) applies. Support endpoints are immediate. This completes the proof.

The [exact arithmetic checks](verify_convolution.py) reconstruct (3) from prefix sums independently of (4), check the secant recurrence, compare (8) coefficient by coefficient, expand (9) with two nonzero support offsets and test literal binary counts. The proof above does not require an exhaustive computation.

## 5. Applications to overlapping patterns

Each component counts its own word. A boundary between words contributes no extra hits. If a score is instead computed on a concatenation with cross-boundary hits, independence of the individual counts generally fails.

For the four models below, count each word ending in one with unit weight. Allow the component lengths to vary independently.

| Component | Shift | Sharp constant on all positive columns |
|---|---:|---:|
| $10,011$ | 0 | $8/9$ |
| $01,100$ | 0 | $7/9$ |
| $10,011,0111$ | 0 | $500025/528529$ |
| $01,001,0001,00001$ | 0 | $1$ |

These inputs come from the [pair theorem](pattern-families.md), [triple theorem](triple-sharp.md) and [chain classification](chains-uniform.md). Every nonempty finite list of these models, with repetitions, has **sharp** uniform constant equal to the smallest listed constant among its components. The lower bound follows by repeated convolution. For sharpness take every other word to have length one, so it contributes the constant score zero. A triple minimum can survive such an operation, whereas a minimum set by one of the pair limits is approached at unbounded lengths.

For example, adding two independent copies of the Fibonacci statistic with freely chosen lengths preserves the best constant $8/9$. With at least one Fibonacci component and any number of the third and fourth rows of the table, the answer is still $8/9$. Adding the second row changes it to $7/9$. These are statements about uniform bounds as the lengths vary. If the lengths are forced to be equal, the sharpness argument changes.

### Discarding low scores before summing

Let component $j$ have a verified bound $G_{e_j}\ge c_j$ for $k\ge K_j$, with $K_j\ge1$. Retain scores from $K_j-1$ upward and allow an optional upper truncation. Assume each retained support is a nonempty interval. Set
$$
D=\sum_j(K_j-1),\qquad E=\sum_j e_j,\qquad c=\min(1,c_1,c_2,\ldots)\ge0.
$$
After shifting each retained row to start at index zero, (1) holds with offset $e_j+K_j-1$. Undo the shift after convolution. For its sum-score row $h$ and $k\ge D+1$ with $h_k>0$,
$$
\boxed{\displaystyle
(k+E+1)\left(1-\frac{h_{k-1}h_{k+1}}{h_k^2}\right)\ge c.}
$$
A strict input hypothesis on all components gives strictness. For example, retaining scores at least one in each of $m$ Fibonacci words gives $G>61/64$ at every supported total $k\ge m+1$. Four or more consecutive nested patterns per word, in any of the four orientations, give $c=1$ with $E$ equal to the number of model IV components.

The order of operations matters. Without any conditioning, take three independent Fibonacci words of length 400. The coefficients of their sum at scores 3, 4 and 5 are
$$
8312521313,\qquad 3940312031115,\qquad 1499265675762744.
$$
At total score 4 the gap is $0.98652885\ldots<436/441$, below the single-word cutoff. For fixed $k$ and $m$ words of a common length tending to infinity, the leading coefficients of the sum count are $[x^k]W(x)^m$ with
$$
W(x)=\sum_{j\ge0} F_{j+3}\frac{x^j}{j!}.
$$
For $m=3$ the gap in column 4 tends to $99564/101761$. The [total-score cutoff theorem](sums.md) determines the eventual sharp constant when both $K$ and the number of components may grow. For Fibonacci words the limit is $0.97277777728\ldots$ and the worst power is one of the two integers bracketing $1.40381782879\ldots K + 0.01085520250\ldots$.
