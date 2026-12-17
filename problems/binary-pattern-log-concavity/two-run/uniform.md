# Sharp two-run cutoffs at every finite word length

**Contribution.** [Run enumeration](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) and a [tiling proof of the ordinary inequality](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) precede the normalized comparison. Here the finite strict estimate, including short words, matches the column limits in both scales for all four orientations on $0\le z\le1$. [Proof status and related results](../../../CONTRIBUTIONS.md#pairs)

[中文总览](overview.zh-CN.md) · [Lean theorem](../Lean/Patterns/StripFamily.lean) · [examples](../Lean/StripTest.lean) · [independent check](verify_strip.py)

## Statement

Count overlapping hits of one base and one extra pattern in binary words ending in 1. Both types add one to the score. Give a word with $h$ extra hits weight $z^h$, with $0\le z\le1$ and $0^0=1$. Let $b_{n,k}$ be the sum of weights at length $n$ and score $k$. Write $p=a+b-2\ge1$, where $a,b$ are positive run lengths. Lean stores the two exponents minus one.

| Type | Base | Extra | $\epsilon$ | $\rho$ | $d$ |
|---|---|---|---:|---:|---:|
| I | $10$ | $0^a1^b$ | 1 | 1 | 0 |
| II | $01$ | $1^a0^b$ | 1 | 0 | 0 |
| III | $01$ | $0^a1^b$ | 0 | 0 | 0 |
| IV | $10$ | $1^a0^b$ | 0 | 0 | 1 |

Let $r=k+\rho$, $s=k+d$, $j=r-\epsilon$ and
$$
C_0=1,\qquad C_1=p+\epsilon,\qquad C_{i+2}=pC_{i+1}+zC_i.
$$

**Theorem.** For $n,k\ge1$ with $b_{n,k}>0$,
$$
\boxed{\quad C_r^2(s+1)b_{n,k-1}b_{n,k+1}
       <s C_{r-1}C_{r+1}b_{n,k}^2.\quad} \tag{1}
$$
Thus the sequence $(k+d)!\,b_{n,k}/C_{k+\rho}$ is strictly log-concave at each positive center. All splits of a fixed extra length within a type give identical counts.

Set $D_r=C_r^2-C_{r-1}C_{r+1}=(-z)^{r-1}(\epsilon(p+\epsilon)-z)$. For either $v_k=k+1$ or $v_k=s+1$, write
$$
G_{n,k}=v_k\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right),
\qquad g_k=\frac{v_k}{s+1}\left(1+\frac{s D_r}{C_r^2}\right).
$$
For every positive cutoff $K$ we have
$$
G_{n,k}>g_k,\qquad \lim_{n\to\infty}G_{n,k}=g_k,\qquad
\inf_{\substack{n\ge1,\ k\ge K\\b_{n,k}>0}}G_{n,k}=\min(g_K,g_{K+1}).
$$
The finite inequality is (1). The leading term of $b_{n,k}$ is $C_r n^s/s!$. The [two-column comparison](../Lean/Patterns/WeightedCutoff.lean) gives $g_{k+2}\ge\min(g_k,g_{k+1})$. Taking the limit along one fixed column proves sharpness after removing any finite number of lengths. The [witness theorem](../Lean/Patterns/WeightedFamily.lean) produces a supported counterexample to every proposed larger constant. The same argument now applies to [parameter windows](parameter-window.md) and [unbounded bands](open-length.md) with **all** finite lengths allowed, as formalized in [StripBox](../Lean/Patterns/StripBox.lean).

In type I at $z=1$ the worst column is the least odd $\ell\ge K$ and the answer is $1-p\ell/C_{\ell+1}^2$. The [integer formulation](../Lean/Patterns/StripOriginal.lean) also handles the degenerate extra $01$ at $p=0$ via the earlier short-pattern result. At $p=1$ the mass is $C_{\ell+1}=F_{\ell+3}$. For $10,00111$ one has $p=3$. The first two distinct answers are $166/169$ and $20155/20164$.

## A sharp bound with the orientation left free

For the original scale $k+1$, put $x=z(p+1-z)/(p(p+1)+z)^2$. The four uncut constants in order are
$$
1-x,\qquad 1-2x,\qquad 1-z/p^2,\qquad \frac23(1-2z/p^2).
$$
They follow by evaluating the first two columns. Since
$(p+1+z)^2-8z(p+1-z)=(p+1-3z)^2$, we have $x\le1/8$. Only type IV minimizes the constant at fixed $p,z$.

Allow all four orientations, all $p\ge P\ge1$, all splits, $0\le z\le u\le1$ and all $n\ge N$ with $n\ge1$. At positive scores with positive counts, the joint infimum is
$$
\boxed{\displaystyle \frac23\left(1-\frac{2u}{P^2}\right).} \tag{2}
$$
Exactly type IV with $z=u$ and either $p=P$ or $u=0$ has this fixed-model infimum. Indeed $z/p^2\le u/P^2$, with precisely those parameter equalities. The infimum is approached in column one and is strict at finite length. In particular **every extra of length at least four has $G>1/3$**, sharply. See [StripClass](../Lean/Patterns/StripClass.lean) and [StripFloor](../Lean/Patterns/StripFloor.lean).

There is a complete sign test for ordinary log-concavity. A reversal can occur only for $10$ paired with $100$ or $110$, at $k=1$. For these pairs and $n\ge4$ the ordinary determinant is
$$
b_{n,1}^2-b_{n,0}b_{n,2}
=\frac{n(n-1)(n-2)(n-3)}6\left(z_n-z\right),\qquad
z_n=\frac12+\frac{3(n^2-2n-1)}{n(n-1)(n-3)}.
$$
The threshold decreases and first belongs to $[0,1]$ at $n=9$, where it equals $67/72$. Thus at a supported center equality occurs exactly in these two pairs with $k=1$, $n\ge9$, $z=z_n$. Strict reversal occurs exactly with $z>z_n$ there. The reversal criterion [includes padded zeros](../Lean/Patterns/StripRows.lean). The [equality theorem](../Lean/Patterns/StripEquality.lean) requires a positive center to exclude trivial zeros outside the support.

## Reducing (1) to a finite-width problem

Here is the proof path used in Lean. It gives a second route through the short rows in [weighted-kernel.md](weighted-kernel.md). The earlier multivariate Bernstein tables are independent checks and are unnecessary for the Lean theorem.

Put $N=n-\epsilon$, $U=x+\cdots+x^p$, $L=x/(1-x)$ and
$$
W_0=1,\quad W_1=U+\epsilon,\quad W_{i+2}=UW_{i+1}+zx^p W_i.
$$
Then $W_i(1)=C_i$. Define
$$
R_{i,a}(t)=\sum_{h\ge0}[x^h]W_i\,\binom{N-a-h}{t},
\quad c=s+1-r,\quad B_i=R_{i,0}(i+c-1).
$$
A negative upper argument gives zero. Equivalently $R_{i,a}(t)$ is the coefficient of $x^{N+1-a}$ in $L^{t+1}W_i$. The [word recurrence](../Lean/Patterns/WeightedBridge.lean) gives $B_r=b_{n,k}$ and the neighboring entries on the same diagonal. This explains the invariance under changing the split.

The [three-letter](../Lean/Patterns/WeightedThreeAll.lean) and [four-letter](../Lean/Patterns/FourFamily.lean) proofs settle $p=1,2$. The [first score](../Lean/Patterns/FirstBound.lean) is known at every length. A zero right neighbor immediately gives (1). The [long-word proof](../Lean/Patterns/RunFamily.lean) applies for $N\ge 2ps(s+1)$. Consequently it suffices to prove (1) under
$$
p\ge3,\quad j\ge1,\quad r=j+\epsilon\ge2,\quad
s\ge2,\quad j\le s\le j+1,\quad s+j+2\le N<2ps(s+1). \tag{3}
$$
The lower endpoint is the support condition for $b_{n,k+1}$. The precise reduction is [StripWords](../Lean/Patterns/StripWords.lean).

## Two estimates with the vertical index fixed

Write $A_i(a)=R_{i,a}(s)$, $f_a=A_0(a)$, $A=A_r(0)=B_r$,
$H=A_{r-1}(0)A_{r+1}(0)$, $S=C_{r-1}C_{r+1}$ and $E=1$ if $\epsilon=0$, $E=p+1$ otherwise.

**Ordering.** Write $X\preceq Y$ when $X_iY_j\ge X_jY_i$ for all $i\le j$, with coefficients extended by zero. At fixed $s$ set $X_i=L^{s+1}W_i$. The [length theorem](dimer.md) gives log-concavity with interval support for $X_i$ when $i\le s+1$. For each such $i$,
$$
X_i\preceq X_{i+1}\preceq x^pX_i.
$$
Indeed the shifts $x^h X_i$ for $0\le h\le p$ are ordered. This starts the induction at $i=0$. The extra term $zx^p X_{i-1}$ in the next step lies between the same endpoints by the preceding step. The induction also yields the comparison with $X_{s+2}$, without requiring that last sequence to be log-concave. Extracting coefficients and summing shifts gives
$$
A_i(a)A_{i+1}(b)\le A_i(b)A_{i+1}(a)\quad(a\le b),\qquad
A_r(0) B_{r+1}\le A_{r+1}(0) R_{r,0}(s+1).
$$
See [StripOrder](../Lean/Patterns/StripOrder.lean) and [StripMinor](../Lean/Patterns/StripMinor.lean).

**Cassini estimate.** Set $D_i(a)=A_i(a)^2-A_{i-1}(a)A_{i+1}(a)$ locally in this paragraph, and $J_a=\epsilon A_1(a)-zf_{a+p}$. The inequalities are
$$
D_1(a)\ge f_aJ_a,\qquad D_2(a)\ge-zf_{a+p}J_a,\qquad
D_{i+2}(a)\ge z^2D_i(a+p)\quad(1\le i\le s).
$$
To see the two-step bound, abbreviate $A_l=A_l(a)$, $Y_l=A_l(a+p)$, $V_l=\sum_{h=1}^p A_l(a+h)$. Then $A_{l+2}=V_{l+1}+zY_l$. The ordered shifts give
$A_l V_{l+1}\le A_{l+1}V_l$ and $V_l Y_{l+1}\le V_{l+1}Y_l$.
Consequently
$$
D_{i+2}(a)\ge z(A_{i+2}Y_i-A_{i+1}Y_{i+1})
=z(V_{i+1}Y_i-V_iY_{i+1})+z^2D_i(a+p).
$$
For the first two bounds use $A_1=V_0+\epsilon f_a$ and $f_aY_1\le f_{a+p}A_1$. For $\epsilon=1$, $0\le J_a\le(p+1)f_a$ since $f_a$ decreases. For $\epsilon=0$, $J_a=-zf_{a+p}$. Iteration, together with $C_r^2-S=(-z)^j(1+\epsilon(p-z))$, now gives

| Case | Finite determinant | Limiting determinant |
|---|---|---|
| $j$ even | $H\le A^2$ | $0\le C_r^2-S\le E$ |
| $j=2i+1$ | $H-A^2\le E f_{pi}f_{pi+p}$ | $C_r^2\le S$ |

The argument keeps both boundary terms. See [StripCassini](../Lean/Patterns/StripCassini.lean), [StripBudget](../Lean/Patterns/StripBudget.lean) and [StripEndpoint](../Lean/Patterns/StripEndpoint.lean).

**Insertion.** Apply the [uniform insertion inequality](dimer.md) at the preceding diagonal index. With $\delta=1/3-z/(6p-14+z)\ge2/15$ it gives
$$
\frac{(s+1)R_{r,0}(s+1)}{B_r}+\delta
<\frac{sA_{r-1}(0)}{B_{r-1}}\le N.
$$
The upper bound also follows termwise from the binomial coefficients. Using the forward comparison above gives the [strict diagonal estimate](../Lean/Patterns/StripSlack.lean)
$$
N(s+1)B_{r-1}B_{r+1}<(N-\delta)sH. \tag{4}
$$
In the even case (4) proves (1) as soon as $NE\le\delta C_r^2$. In the odd case put $G_a=\sqrt{f_a f_{a+p}}$. It suffices to find $Q\ge0$ such that
$$
A\ge Q G_{pi},\qquad NE\le\delta Q^2. \tag{5}
$$
Indeed $N(H-A^2)\le\delta A^2$, so $(N-\delta)H\le NA^2$. No division by a possibly vanishing $f_a$ is needed.

## Removing the infinite ranges

The first difference $A_l(a)-A_l(a+1)=R_{l,a+1}(s-1)$ is decreasing in $a$. This gives discrete convexity including the zero tail. Keep two successive monomers, each restricted to delays $1,\ldots,q$ for $1\le q\le p$. Pair $(u,v)$ with $(q+1-u,q+1-v)$. Convexity gives
$$
A_{l+2}(a)\ge q^2 A_l(a+q+1).
$$
With $q=p-1$ each pair advances exactly $p$. The last $1+\epsilon$ slots contribute at least $\sum_{u=1}^{p-1} f_{pi+u}$ because $W_\epsilon$ has constant coefficient one. The terms with indices $u,p-u$ have product at least $f_{pi}f_{pi+p}$ by log-concavity. Hence (5) has the first inequality with $Q=(p-1)^j$. See [convexity](../Lean/Patterns/StripConvex.lean), [paired monomers](../Lean/Patterns/StripPairs.lean) and the [geometric mean](../Lean/Patterns/StripGeometric.lean).

Since $C_r\ge p^r$ and $N<2p(j+1)(j+2)$, the following tests suffice.

| Case | Sufficient test | Range it settles |
|---|---|---|
| Even | $15p(j+1)(j+2)E\le p^{2r}$ | $j\ge4$, also $j=2,\ p\ge6$ |
| Odd | $15p(j+1)(j+2)(p+1)\le(p-1)^{2j}$ | $j\ge7$, also $j=5,\ p\ge4$ and $j=3,\ p\ge6$ |

For $j\ge4$ even, use the stronger test with $E=p+1$ and exponent $2j$. In both rows increasing $j$ by one multiplies the right side by at least four and the left by at most four. As the base $p$ or $p-1$ increases, the two linear factors on the left grow at most quadratically in that base. This reduces the comparison to the indicated starting values. For $j=2$, use $p^3\ge180$ and $p^2\ge p+1$ when the extra boundary slot is present. See [StripEnough](../Lean/Patterns/StripEnough.lean) and [StripGrowth](../Lean/Patterns/StripGrowth.lean).

Two more estimates substantially reduce the remaining check.

* When $j=5,p=3$ and $N\le34$, take $Q=32$ in (5). For $N\ge35$, use all three monomers in each of five slots with mean delay two. Convexity gives $A\ge243 f_{10}\ge90 f_6\ge90G_6$. The middle inequality follows by checking the binomial ratio at $N=35$ for $s=5,6$ and then using its monotonicity. We have $N<252$, so $Q=90$ suffices. See [StripFive](../Lean/Patterns/StripFive.lean).
* When $j=1$ condition (3) forces $r=s=2$ and $\epsilon=1$. For $p\ge20$ use $\delta\ge1/4$ and $(p-3)^4\ge192p(p+1)$, obtained by expanding at $p=20$. For $N\le3p$, take $q=\lfloor p/2\rfloor-1$ and $Q=q^2$. Then $2(q+1)\le p$ implies $f_{q+1}\ge G_0$, and $2q\ge p-3$. For $N\ge3p$ one has $f_0\le4f_p$. Taking $q=p-1$ gives $Q=(p-1)^2/2$. Here $N<12p$. Both choices satisfy (5). See [StripSmallBase](../Lean/Patterns/StripSmallBase.lean).

## The integer check

The remaining cases have full range $s+j+2\le N<2ps(s+1)$ in each row.

| $j$ | $p$ | $\epsilon$ | $s$ | Polynomials |
|---:|---|---|---|---:|
| 1 | 3 to 19 | 1 | 2 | 2,159 |
| 2 | 3 to 5 | 0 or 1 | 2 or 3 | 786 |
| 3 | 3 to 5 | 0 or 1 | 3 or 4 | 1,434 |

For the zero boundary, the row polynomial $R_{r,0}(s)$ equals
$$
\sum_{d'=0}^r\sum_{h=0}^{\min(d',r-d')}
(-1)^{d'-h}\binom{d'}h\binom{r-h}{d'}\binom{N-pd'}{s+r-2h}z^h.
$$
This is inclusion-exclusion for the upper bound on monomer length after placing $h$ dimers. For boundary one and $r>0$ add the same expression with $r-1$ in place of $r$. Use the mass recurrence and ordinary polynomial products to form
$$
P(z)=sS B_r^2-(s+1) C_r^2 B_{r-1}B_{r+1}.
$$
For a coefficient list in ascending order set $\lambda([])=0$ and
$\lambda([a_0,a_1,\ldots])=a_0+\min(0,\lambda([a_1,\ldots]))$.
Horner evaluation gives $P(z)\ge\lambda(P)$ throughout $[0,1]$. All **4,379** lists have positive lower bound. This is a check of whole intervals, including their endpoints.

Lean proves the [polynomial bound](../Lean/Patterns/StripPoly.lean), [coefficient identity](../Lean/Patterns/StripTable.lean) and [reduction](../Lean/Patterns/StripCheck.lean). The kernel evaluates the three blocks in [StripOne](../Lean/Patterns/StripOne.lean), [StripTwo](../Lean/Patterns/StripTwo.lean) and [StripThree](../Lean/Patterns/StripThree.lean). [StripAll](../Lean/Patterns/StripAll.lean) proves exhaustiveness. The independent Python check forms **22,604** coefficients, including zeros through degree $2r-1$. It also compares literal word distributions at 144 pattern pairs and five rational weights through length 36. All 230,064 supported positive centers satisfy (1) and (2), including 2 exact ordinary ties and 110 strict ordinary reversals.

Run the following commands in this directory. The full suite is described in the [proof guide](README.md).

```sh
python -B -E -S verify_strip.py
cd ../Lean
lake build
lake env lean StripTest.lean
lake env lean Audit.lean
```
