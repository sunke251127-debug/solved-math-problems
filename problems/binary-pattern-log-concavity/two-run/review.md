# How the candidate results compare with prior work

[简体中文](review.zh-CN.md) · [Statements, grades and Lean coverage](../../../CONTRIBUTIONS.md#section-review) · [Limits and reproduction](#scope) · [Search queries](review-queries.tsv)

**19 December 2026.** These notes give the calculations behind the reassessment of 48 records in the [reviewed snapshot](https://github.com/sunke251127-debug/solved-math-problems/tree/032f95fa57a3d55d0fc14cdac2d12e95c270fd0d). Use the numbered links for full hypotheses and proofs. The most consequential distinctions are [sufficiency at the quartic root](#r1), [global versus single-column switches](#r2), [one-sided versus simultaneous removal of truncations](#r3) and [a one-row test versus an asymptotic expansion](#r4).

The calculations below explain the scope of earlier tools. We make no separate priority or Lean claim for these derivations. Notation is local to each topic. In the word problems count overlapping hits in binary words ending in 1. The weight per extra hit is $z$, the score is $k$, and $b_{n,k}$ is the total weight at length $n$. For a positive center write $G=(k+1)(1-b_{n,k-1}b_{n,k+1}/b_{n,k}^2)$. A cutoff retains centers $k\ge K$ with their original neighbors. The [register](../../../CONTRIBUTIONS.md) defines the four orientations, offsets and minimum pattern length.

<a name="r1"></a>

## 1. Uniform bounds across lengths

Entries [03](../../../CONTRIBUTIONS.md#endpoint) · [01](../../../CONTRIBUTIONS.md#limits) · [04](../../../CONTRIBUTIONS.md#low)

[Elizalde, Rivera Jr. & Zhuang, Lemma 3.6](https://arxiv.org/pdf/2408.15111v2#page=21) encodes a permutation class by occurrences of 10 and 011. [Inoue & Aki (2005), Props. 2.2–2.3](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) gives generating functions indexed by run length. [Zhang (2022), Thm. 1.2](https://arxiv.org/pdf/2203.12008#page=2) treats neighboring coefficients at a fixed power. Here consecutive scores also change the recurrence index, and the comparison must be uniform in the weight. [Foundation-0’s composition bijection notes](https://github.com/Foundation-0/math0/blob/094890e00ebb1d9e36f5997515c9a84f2126ab74/studies/erz26-big-descent-composition-bijection/README.md) record the binomial sum and finite checks of ordinary log-concavity. [kpcpark’s project description](https://github.com/kpcpark/big-descents-real-rooted/blob/bfe4cde4e7b32bea00632372f8ba068dd31efd44/README.md) treats Conjecture 4.4 and other classes, lists a nonreal-root example at size seven for this class and leaves its log-concavity question aside. The [Schur positivity project](https://github.com/1337isnot1337/solved-conjectures/blob/9d67d41e9e3e54498f6e611d092bc4e3291a7856/results/erz-big-descent-schur/README.md) concerns Conjecture 4.9. These statements do not supply the required uniform comparison.

**How far a single column goes.** For type IV with $10,100$ take column 3. For $n\ge7$ put $C_{a,b}=\binom{n-a}b$. The three counts are

$$
b_2=C_{2,3}+z C_{1,3},\quad
b_3=C_{3,4}+2z C_{2,4},\quad
b_4=C_{4,5}+3z C_{3,5}+z^2 C_{2,5}.
$$

Write $t=1/n$ and denote the limiting value by $g_3(z)$. Near $t=0$ expand $4(1-b_2b_4/b_3^2)=g_3(z)+A(z)t+B(z)t^2+O(t^3)$. Polynomial division gives

$$
\begin{aligned}
g_3(z)&=\frac45\left(1-\frac{4z^3}{(1+2z)^2}\right),\\
A(z)&=\frac{-16(4z^4-10z^3-30z^2-16z-3)}{5(2z+1)^3},\\
B(z)&=\frac{-16(16z^5-132z^4-344z^3-329z^2-122z-19)}{5(2z+1)^4}.
\end{aligned}
$$

The quartic has one sign change and opposite signs at $22/5$ and $9/2$, so it has a unique, simple positive root $\zeta$. There $A=0,A'<0,B>0$, with the last sign following from $16\zeta<132$. Thus this column approaches its limit from above at the root and from below to its right for sufficiently long words at each fixed weight. Even the second term leaves the other patterns and the early rows open.

In the joint problem the negative correction disproves the formula for $P=1,K\in\{2,3\}$ when $z>\zeta$. The [uniform proof](envelope-endpoint.md) is needed in the opposite direction. The [integer check](verify_review.py) multiplies the expansion by the squared denominator. After clearing $(1+2z)^4$ the three coefficient identities have degree at most 7 in the weight and are checked at 11 distinct integers.

<a name="r2"></a>

## 2. Unbounded word lengths

Entries [08](../../../CONTRIBUTIONS.md#global) · [09](../../../CONTRIBUTIONS.md#accumulation) · [05](../../../CONTRIBUTIONS.md#switches) · [07](../../../CONTRIBUTIONS.md#effective) · [06](../../../CONTRIBUTIONS.md#subsets)

[8BitsOneByte, Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) and [Spaced ratios, first theorem](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex) fix the distance $d_n-k$ from the right edge, vary the length or spacing and study unscaled ratios. One locates peaks and the other allows adjacent ties. Here column $k=3$ is fixed, the weight varies and four families compete for the global minimum. [Basu, §2.1, Thm. 2.1](https://arxiv.org/pdf/1409.1534#page=5) applies to real algebraic comparisons after treating integer lengths separately. A repeat request for the old `8BitsOneByte/big-descent-edges` revision returned 404. Neither of the two available papers rules out overlap with that revision.

**Eventual switches within one column.** Denote the analytic expression in the preceding section by $H(t,z)$. Put $s=t/(1+t)$. Dividing the adjacent-length difference by $t-s$ removes a zero and gives an analytic function with expansion $A(z)+2B(z)t+O(t^2)$. The implicit function theorem puts the adjacent tie at

$$
z(t)=\zeta-\frac{2B(\zeta)}{A'(\zeta)}t+O(t^2).
$$

Since $z'(0)>0$, the values $z(1/n)$ decrease strictly for large $n$ and converge to $\zeta$. The derivative of the divided difference in $z$ is negative in this neighborhood. Between successive ties the tail decreases and then increases with length. Every sufficiently large integer therefore wins on an interval within this tail. The global statement additionally excludes every other pattern, score and earlier length and identifies the starting length 283. At $z=9/2$ the exact check here only compares 283 with 282 and 284. The original proof handles the full range.

The [single-column proof](envelope-steps.md) and [global separation](envelope-separation.md) play different roles. The [all-weight table](global-activity.md) is an existence theorem. It allows at most one accumulation point. It does not predict infinitely many switches at every cutoff.

<a name="r3"></a>

## 3. Relative log-concavity

Entries [30](../../../CONTRIBUTIONS.md#tilts) · [33](../../../CONTRIBUTIONS.md#bessel)

[Yu (2010), (2.9)](https://arxiv.org/pdf/1010.2043#page=8) asks which reference pairs preserve relative log-concavity under convolution. Theorem 3.1 of [Marsiglietti & Melbourne, Thm. 3.1 and Cor. 3.2](https://arxiv.org/pdf/2004.12005v4#page=9) applies once to each factor, leaving two integer intervals to choose. See the truncation following Corollary 3.2. [Krasikov (2004), Thm. 4 and (14)](https://arxiv.org/pdf/math/0401299#page=4) applies to the transformed geometric tests for a common Bessel reference. Classifying arbitrary relative inputs also requires dealing with the two truncations and matching different parameters.

**A one-sided consequence of convex order.** The following argument applies [Yu (2010), Thm. 12](https://arxiv.org/pdf/1010.2043#page=9) when one multiplier is geometric on its full interval and the other is any log-concave multiplier. Yu states a convex-order comparison. The convolution deduction below is part of this review.

Let $F_i,G_j$ be positive on $0,\ldots,m$ and $0,\ldots,n$ respectively, with $m,n\ge1$ and $1\le k<m+n$. Assume that both adjacent-ratio sequences of $G$ are discretely convex, including the natural endpoint zeros. After canceling a common geometric factor write $g=G,\ f_i=F_i a_i$ with $a$ log-concave and positive on an interval, zero elsewhere. Put $h=f*G$ and $P_j(t)=\sum_i F_i t^iG_{j-i}$. Whenever $h_k>0$,

$$
\frac{h_{k-1}h_{k+1}}{h_k^2}
\ \le\ \sup_{t>0}\frac{P_{k-1}(t)P_{k+1}(t)}{P_k(t)^2}.
$$

First suppose $a$ is positive throughout. A multiplier with endpoint zeros is a limit of positive ones, by attaching outward geometric tails with common ratio tending to zero. A sufficiently small ratio preserves log-concavity. Let $I=[l,r]\cap\mathbb Z$ with $l=\max(0,k-n),r=\min(m,k)$ and define

$$
\mu_i=\frac{f_iG_{k-i}}{h_k},\qquad
\nu_i=\frac{F_it^i G_{k-i}}{P_k(t)}\qquad (i\in I).
$$

Choose $t>0$ to match the two means. The derivative of the mean of $\nu$ with respect to $\log t$ is its positive variance. The limiting means are $l,r$. As the first mean lies strictly between them, such a $t$ exists. The ratio $w_i=\mu_i/\nu_i=(P_k(t)/h_k)a_it^{-i}$ is log-concave. By Yu’s Theorem 12 every convex function has expectation under $\mu$ at most its expectation under $\nu$. Apply this to the two endpoint indicators $\max(0,l+1-i),\max(0,i-r+1)$, convex on this integer interval, to get $w_l,w_r\le1$. Also $\sum\nu_iw_i=1$. If $w$ is nonconstant an interior value must exceed 1. In the constant case at least two adjacent values equal 1 since $r>l$. In either case log-concavity bounds the extensions $w_{l-1},w_{r+1}$ by 1 whenever defined.

Write $p_j=G_{j-1}/G_j,\ s_j=G_{j+1}/G_j$ with out-of-range numerators zero. Changing indices gives

$$
\begin{aligned}
h_{k-1}/h_k&=\mathbb E_\mu p_{k-i}+\mathbf1_{\{k>n\}} f_{l-1}G_n/h_k,\\
h_{k+1}/h_k&=\mathbb E_\mu s_{k-i}+\mathbf1_{\{k<m\}} f_{r+1}G_0/h_k .
\end{aligned}
$$

Replacing the law in each expectation by $\nu$ can only increase it. The two possible extra terms have ratios $w_{l-1},w_{r+1}$ to their reference terms. Thus the two left sides are bounded separately by $P_{k-1}(t)/P_k(t)$ and $P_{k+1}(t)/P_k(t)$. Multiply and then pass to the limit for truncated inputs.

**Why iteration needs more.** For $G_j=\binom6j$ both ratio sequences are convex including the natural zeros. Truncate to $2,\ldots,6$ and the backward ratios start at $0,3/4,4/3$ with second difference $-1/6$. The other multiplier can thus break a hypothesis of the comparison. Entry 30 handles arbitrary truncations on both sides.

**Strict log-concavity does not suffice.** Take both references equal to $F=(1,6/5,1)$, a strictly log-concave sequence. At $k=2$ put $c=36/25$ and $y=t+1/t\ge2$. For full geometric inputs the ratio satisfies

$$
\frac{P_1(t)P_3(t)}{P_2(t)^2}=\frac{c(y+2)}{(y+c)^2}\le\frac{4c}{(2+c)^2}=\frac{900}{1849}.
$$

The derivative has sign $c-y-4<0$. A point mass at 1 for the first input and the original second reference give the three values $1,6/5,1$ with larger ratio $25/36$. The forward ratios with the natural zero have second difference $6/5-2(5/6)=-7/15$. This strengthens the constant-row counterexample. It does not show that both convexity assumptions are necessary or settle priority.

For the [Bessel pair](bessel.md) the common-reference threshold is visible in $\beta_2-\beta_1=(2a-3)/(4(2a+1)(2a+3))$. Krasikov's identity and the subsequent differences control the geometric tests. Matching follows from the conditional-mean identities at scores 2 and 3. The [two-sided theorem](tilts.md) and extension of finite prefixes are needed to pass to arbitrary relative inputs. The [exact check](verify_review.py) also tests both neighboring bounds in 1,296 rational scenarios. This alternative derivation has no separate Lean claim.

<a name="r4"></a>

## 4. Arbitrary pattern sets

Entries [68](../../../CONTRIBUTIONS.md#bulk)

[Bertoni, Choffrut, Goldwurm & Lonati (2006), Thms. 10 and 15](https://lonati.di.unimi.it/lavori/tocs05.pdf#page=10) give symbol periods and residue-class leading terms in a two-letter rational model. Arbitrary integer edge scores require a phase check. [Kabluchko, Marynych & Sulzbach (2016, revised 2017), Thm. 2.1](https://arxiv.org/pdf/1606.03920v3#page=9) applies to deterministic arrays and gives expansions to any fixed order on compact tilt intervals. We also checked [Dolgopyat & Hafouta (2022 preprint), (4)](https://arxiv.org/pdf/2203.15907#page=4) and [Hafouta, Pathirana & Williams (2026), Assumption 2.1](https://arxiv.org/pdf/2611.20233#page=2). For memory $L\ge2$, distinct suffix states can have disjoint one-step successor sets. The original state chain lacks the one-step uniform lower bound used there. A block reformulation would need a separate argument.

**Checking A1–A4 of the expansion theorem.** Use the transition matrix $T(t)$, boundary vectors and period $d$ of entry 68. Put $f(\theta)=\log\lambda(e^\theta)$ for the positive leading eigenvalue $\lambda$, and take $L_n(k)=b_{n,k}$, $w_n=n$, $\varphi=f$. On a compact subinterval of the nondegenerate interior, the tilt stays in a compact interval with $V=f''>0$.

1. Finite support gives A1. The analytic projection at the simple dominant eigenvalue gives exponential convergence of $e^{-nf(\theta)}B_n(e^\theta)$ to an analytic amplitude positive on the real line. Take a sufficiently narrow complex neighborhood of the real compact interval for A2 and A3.
2. A4 also needs control away from the main arc. Near any nontrivial $d$-th root of unity $\omega$ the principal coefficient, up to a nonzero common factor, is $\sum_q\omega^q A_q(e^\theta)$. If all $A_q$ agree on the positive axis this sum vanishes identically on a complex neighborhood. The remaining spectrum decays exponentially after normalization. A strict spectral-radius gap handles the other closed arcs. Equality at $t=1$ alone does not justify this step.
3. At $\alpha=k/n=f'(\theta)$ the standardized position in Theorem 2.1, (13), is zero. Expand through order four. The odd polynomials in (16) and (17) vanish at zero, giving

$$
\log b_{n,k}=nH(\alpha)-\tfrac12\log n+M(\alpha)+c(\alpha)/n+O_J(n^{-2}),
\quad H=f(\theta)-\alpha\theta.
$$

The smooth coefficients are uniform on a slightly larger interior compact interval. Take second differences at three adjacent scores. Since $H''=-1/V$, we obtain $\log(b_{n,k-1}b_{n,k+1}/b_{n,k}^2)=-1/(nV)+O_J(n^{-2})$, hence $G=\alpha/V+O_J(n^{-1})$ and eventual positivity of the central count. Order six gives another term.

4. A permanently absent residue already violates the support condition. Otherwise, at an unbalanced tilt compress each residue to lattice span one. Fix $n\bmod d$ and $b=k\bmod d$, still using $n$ as scale on this subsequence. For $L_n(m)=b_{n,dm+b}$ the Laplace transform is $e^{-\beta b/d}d^{-1}\sum_{\omega^d=1}\omega^{-b}B_n(\omega e^{\beta/d})$. With $\varphi(\beta)=f(\beta/d)$ the leading amplitude is $e^{-\beta b/d}A_q(e^{\beta/d})/d$, where $q=b-a(n-L)\bmod d$, $a$ is the reference loop score and $L$ the memory length. Dividing a nonzero frequency by $d$ and shifting by the root phases misses every principal phase. At $\beta=d\theta$ the compressed score is $O(1)$ from the saddle center, so the standardized position tends to zero. The zeroth-order formula gives limiting adjacent ratio $A_{q-1}A_{q+1}/A_q^2$. If the amplitudes differ, the cyclic second differences of $\log A_q$ have a positive member. This gives a reversal.

This argument still requires the period representation and the amplitude condition. The single-row test also uses rank one of $T(1)^L$ at unit weights and a resultant degree bound. The expansion theorem alone does not supply them.

For the [one-row criterion](bulk-laws.md), $N=2^L$, $E$ is the maximum score of one transition, and $I$ the maximum initial score. With unit weights and $d>1$ the test is

$$
D=N((N-1)E+I),\qquad n_*=L+L(D+1),\qquad
(1+\cdots+t^{d-1})^{D+1}\mid B_{n_*}(t).
$$

The test decides the interior condition. It gives no information about uniformity up to either support edge.

<a name="r5"></a>

## 5. Convolution inequalities

Entries [26](../../../CONTRIBUTIONS.md#local) · [25](../../../CONTRIBUTIONS.md#marked)

[Wang & Yeh (2007)](https://arxiv.org/pdf/math/0504164v7#page=6), Proposition 2.4(iii), Theorem 2.5, Corollary 3.4 and Remark 3.6 cover the marked integer-shift endpoint. [Brändén & Huh, Thm. 3.2](https://arxiv.org/pdf/1902.03719v8#page=27) supplies an operator criterion. Only the publisher’s preview and bibliographic data were available for [Liu & Xiao (2026), Preservation of log-concavity on linear transformations](https://doi.org/10.1016/j.disc.2026.115083). Overlap with stronger statements in the full text remains possible.

**A direct argument for the endpoint remainder.** Set $A_i=a_iX^i$. Use lower triangular Toeplitz matrices $T(A)_{ij}=A_{i-j}$ and $T(b)$. Their product is $T(H)$. Expand the minor on rows $n,n+1$ and columns $0,1$ over intermediate pairs $p<q$. Log-concavity with interval support makes each term the product of two nonnegative minors times a monomial. Keeping only $q=p+1,\ 0\le p\le n$ gives

$$
H_n^2-H_{n-1}H_{n+1}
\succeq\sum_{p=0}^n X^{2(n-p)}(a_{n-p}^2-a_{n-p-1}a_{n-p+1})(b_p^2-b_{p-1}b_{p+1}).
$$

Here $\succeq$ means coefficientwise comparison. This is exactly (2a) at $c=0$. The argument does not give the additional factors for $0<c<1$.

See the [marked inequality](convolution.md) for real shifts, strictness and the full product remainder. In the [local comparison](local-comparison.md), the additional input to the operator theorem is the pair of three-row symbols. Once the harmonic bound is established, the arithmetic bound in [the two-row theorem](local-convolution.md) is a mean inequality.

<a name="r6"></a>

## 6. All sufficiently long rows

Entries [10](../../../CONTRIBUTIONS.md#eventual) · [11](../../../CONTRIBUTIONS.md#five)

Equation (9) of [FlareZ123, eventual strictness for the original pair, 1 December 2026](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md) already gives eventual ordinary strictness uniformly in the score for the original unweighted pair. [De Angelis (2003), Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) treats fixed analytic functions raised to large powers. [Goldwurm & Vignati, Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10) gives a large-deviation rate for a fixed primitive model. Varying pattern length, interval endpoints and exact integer choices require additional control.

For the first odd score $j\ge K$ the equation $A_j(t)^2=(j+1)t^j$ just sets the limiting candidate to zero. The [endpoint classification](envelope-eventual.md) includes the critical case. The [row minimum](eventual-minimum.md) and [target test](eventual-targets.md) also address rounding and ties.

<a name="r7"></a>

## 7. Four orientations

Entries [38](../../../CONTRIBUTIONS.md#pairs) · [42](../../../CONTRIBUTIONS.md#column-switch) · [41](../../../CONTRIBUTIONS.md#short-pairs) · [50](../../../CONTRIBUTIONS.md#tiles)

The run generating functions appear in [Inoue & Aki (2005), Props. 2.2–2.3](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4). [FlareZ123, tiling argument, §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) treats one unweighted special case. [Gross et al. (2015), Thms. 2.3, 2.4 and 2.8](https://arxiv.org/pdf/1407.6325#page=9) propagate local synchronization under common convolution and addition under its hypotheses. In the weaker framework of [Hu, Wang, Zhao & Zhao (2017), Thms. 3.3, 3.5 and 3.6](https://files.ele-math.com/articles/mia-20-06.pdf#page=7), Definition 2.4 controls a sum of two cross terms and Theorem 3.6 uses a common convolution factor. This alone does not imply each directed inequality for two different replacements.

For $p\ge3,c>0$ the ungrouped directed determinant $-c\binom p3$ is negative. This excludes a direct application of Theorem 2.8 to those factors. The [grouped argument](铺砖计数的对数凹性.md#synchronization) supplies a different comparison. For IV with $p=1$ one can read the first obstruction from $b_0=n$, $b_1=\binom{n-1}2$, $b_2=\binom{n-2}3+z\binom{n-1}3$. The [uniform theorem](pattern-families.md) must still control all the other columns.

<a name="r8"></a>

## 8. Nested chains

Entries [58](../../../CONTRIBUTIONS.md#chains) · [57](../../../CONTRIBUTIONS.md#triple)

Equivalent searches used zero runs capped at $q$ and $X_0=N_0-N_{0^{q+1}}$. Both [Inoue & Aki (2005), Props. 2.2–2.3](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) and [Holst & Konstantopoulos (2014), Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) give distributions for functions of runs. [Johnson, Kontoyiannis & Madiman (2011), Thms. 5.4–5.5](https://arxiv.org/pdf/0912.0581#page=19) supply sufficient conditions for ordinary log-concavity in a compound distribution. Turning those into factorial comparisons for dependent capped runs at every fixed length would require another argument.

The [exact check](verify_review.py) uses suffix states to count literal overlaps through $n=120$. For one representative of each orientation I–IV, the degree-scaled minima for three patterns are $500025/528529,5299/5808,222/275,92/143$ at column 2 and lengths $29,14,12,14$. For chain lengths $4,5,8$ the same scan finds strictness. It does not give [global exclusion for triples](triple-sharp.md) or [all-length strictness for longer chains](chains.md).

<a name="r9"></a>

## 9. Fibonacci cutoffs

Entries [19](../../../CONTRIBUTIONS.md#fibonacci) · [20](../../../CONTRIBUTIONS.md#cutoff)

[xzwwwwww (2026), Thm. 1.1 and Props. 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex), [FlareZ123, tiling argument, §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) and [Schubr, 8 December 2026 version, Thm. 1.1](https://research.luminaryoddities.org/LO-2026-0468/v/1) establish ordinary strictness. [FlareZ123, Lower edge, 1 December 2026](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) gives the fixed-column leading term, the Cassini calculation and a forward-difference method. [Zeng’s conditional count](https://github.com/ArtificialZeng/AI-Has-Taste/blob/ff1f8cbf2c19cdcc8f8f53630181478bb9acd125/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/problem.md) concerns two free event positions under conditioning. Removing those conditions by summation would require cross terms. [8BitsOneByte, Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) and [Spaced ratios, first theorem](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex) vary a different ratio or direction.

**What a uniform use of the Newton factor loses.** Use [the layer decomposition](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex#L336-L474) of xzwwwwww for $n\ge k+3$ and $R>k$. Their degree-$2k$ homogeneous part has coefficients $h_i$ satisfying $h_{k+1}\ge h_{k-1}$. Newton’s inequality for this real-stable form gives

$$
\begin{aligned}
h_k^2&\ge\left(\frac{k+1}{k}\right)^2 h_{k-1}h_{k+1},\\
\sum_r c_r U_r&=h_{k-1}\le\frac{k}{k+1}h_k
=\frac{k}{k+1}\sum_r c_r W_r
\le\frac{k}{k+1}\sum_r a_r W_r.
\end{aligned}
$$

The last step is their concentration estimate. For odd $k=2m+1$, the bottom layer contributes $A_0=\binom{n-m-1}{k-1}\binom{n-m-2}{k+1}$ to the neighboring product alone. Summing gives only

$$
b_{n,k-1}b_{n,k+1}\le \frac{k}{k+1}b_{n,k}^2+A_0 .
$$

At $n=7,k=3$ the entries are $31,16,1$ and $A_0=\binom52\binom44=10$. This gives only $G\ge27/32$, with $27/32<61/64$. The loss concerns this simplification. It does not exclude a finer use of the earlier argument.

**A separate certificate for finitely many columns.** Adapt the binomial sum and forward differences from [FlareZ123, Lower edge, 1 December 2026](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge). Set $F=F_{k+3}$ and $n_0=k+1+\lfloor(k+4)/2\rfloor$. For each positive odd $k$ consider

$$
Q_k(n)=k(F^2+1)b_{n,k}^2-(k+1)F^2b_{n,k-1}b_{n,k+1}.
$$

The desired bound is equivalent to $Q_k(n)>0$. From $n_0$ on, the binomial sum gives a polynomial of degree at most $2k$. For $u=n-n_0$ write $Q_k(n)=\sum_{i=0}^{2k}\Delta^i Q_k(n_0)\binom ui$. At $k=1,3,\ldots,149$ exact integer arithmetic gives 11,250 strictly positive coefficients with $i<2k$ and 75 zero top coefficients at $i=2k$. For $u\ge0$ the constant term already gives strict positivity. Earlier supported centers are right endpoints. This proves all lengths for the stated 75 columns. The earlier source tested the ordinary difference. This review tests the sharp polynomial. No finite list of columns settles the infinite family.

To reproduce the [integer certificate](verify_review.py) use

$$
b_{n,s}=\sum_{r=\lceil(s+2)/2\rceil}^{s+2}\binom r{s+2-r}\binom{n-r}s
\qquad(s=k-1,k,k+1).
$$

Here $n_0\ge k+3$, so each term is given by its polynomial in $n$ throughout this range. Also $d_n\ge k+1$ iff $n\ge n_0$ for odd $k$. Thus no interior center is omitted. Forward differences use $2k+1$ evaluations, and the program checks the sum against literal counts through length 50 where the formula is used. The [uniform argument](../tiling-proof.md) covers every odd score. The [infimum and approaching sequences](../proof.en.md) then follow by separation.

<a name="r10"></a>

## 10. Cutting off the total score

Entries [70](../../../CONTRIBUTIONS.md#sums) · [71](../../../CONTRIBUTIONS.md#mixed-sums) · [72](../../../CONTRIBUTIONS.md#even-sums)

[Adegoke (2025), Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) provides binomial convolutions. [Flajolet & Sedgewick (2009), Thm. VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=605) and [De Angelis (2003), Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) cover prescribed large powers. [Bender & Richmond (1999), Thm. 2.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v6i1r8/pdf/#page=4) allows products of powers, with multiplicities of comparable order and the saddle in a compact set. Formula (4) has an $o(1)$ error. Detecting the gap between three adjacent terms needs control at scale $1/k$, and optimization allows vanishing proportions.

At a common tilt let $\mu_i,V_i$ denote positive means and variances of independent components. Then

$$
\frac{\sum_i V_i}{\sum_i\mu_i}
=\sum_i\frac{\mu_i}{\sum_j\mu_j}\frac{V_i}{\mu_i}.
$$

Deterministic zero scores can be removed. This identity does not settle the [global optimization over numbers and lengths of words](sums.md) or distinguish the [large odd-score alternatives in II](sums-even.md). The Fibonacci computation gives $\gamma_*=0.97277777728454\ldots$ and $b_*=-0.01340374631669\ldots$. See [the numerical check](verify_sums.py) for the constants.

<a name="r11"></a>

## 11. Large cutoffs

Entries [13](../../../CONTRIBUTIONS.md#phases) · [47](../../../CONTRIBUTIONS.md#density) · [48](../../../CONTRIBUTIONS.md#activity) · [12](../../../CONTRIBUTIONS.md#density-envelope) · [46](../../../CONTRIBUTIONS.md#wide) · [49](../../../CONTRIBUTIONS.md#hermite)

[Flajolet & Sedgewick (2009), Thm. VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=605) and [De Angelis (2003), Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) give local expansions for fixed parameters and an interior saddle. Critical weights growing with the cutoff and competition across lengths require uniform errors and boundary comparisons. [Johnson, Kontoyiannis & Madiman (2011), Thms. 5.4–5.5](https://arxiv.org/pdf/0912.0581#page=19) applies to the step-one Hermite comparison.

**What follows from the adjacent comparison.** After normalization $E_j=[t^j]\exp(at+t^2)$ is compound Poisson with jumps 1 and 2. By [Johnson, Kontoyiannis & Madiman (2011), Thms. 5.4–5.5](https://arxiv.org/pdf/0912.0581#page=19), $a^2\ge2$ suffices, and $E_1^2\ge E_0E_2$ forces that condition. Multiplying successive ratio inequalities gives a step-three comparison in that range. The modified row $E_{j-1}+2aE_j$ also follows there by convolution with $(2a,1)$. The two positive critical roots recomputed from the contact equations are about $0.4971138902319274$ and $0.3814013263413587$, both far below $\sqrt2$. The adjacent argument therefore stops short of the sharp thresholds. The original proof gives uniqueness and excludes other indices.

The [rational check](verify_review.py) evaluates each contact equation at endpoints $10^{-16}$ apart and verifies opposite signs. See [the step-three proof](hermite.md), [the density comparison](density.md) and [the large-cutoff criterion](envelope-phases.md). An example at length 16 alone supplies no minimality proof. The least critical weight occurs at length 57.

<a name="r12"></a>

## 12. Weighted chains

Entries [61](../../../CONTRIBUTIONS.md#caps) · [62](../../../CONTRIBUTIONS.md#cap-window)

[Inoue & Aki (2005), Props. 2.2–2.3](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) and [Holst & Konstantopoulos (2014), Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) address run statistics, [De Angelis (2003), Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) gives a local expansion and [Tao, Poincaré’s Legacies, Thm. 1.4.1 (Weyl criterion)](https://terrytao.wordpress.com/wp-content/uploads/2009/01/whatsnew.pdf#page=29) explains the distribution after rounding. The leading term, endpoint decisions and integer rounding have different dependencies.

**The one-orientation triangular law.** Assume endpoints $an+c\pm d\sqrt n+o(1)$ with $a$ irrational and $d>0$. For a nonzero integer vector $(u,v)$ the phase combination up to a constant is $(u+v)an+(v-u)d\sqrt n$. If $u+v\ne0$, the linear exponential sum is bounded and summation by parts gives $O(\sqrt X)$. Otherwise the square-root coefficient is nonzero. The integral of the absolute derivative bounds the sum-to-integral error by $O(\sqrt X)$ and the substitution $s=\sqrt x$ gives the same order for the integral. The two fractional parts are jointly uniform in the limit. Perturbations tending to zero change the count on a set of density zero. The centered count converges in law to a difference of independent uniforms. This agrees with §5 of the project proof. Independence of the four half-widths is unnecessary for one orientation.

The [critical-window proof](cap-window.md) still has to establish the endpoints to the requisite accuracy and the arithmetic conditions for the joint law.

<a name="r13"></a>

## 13. Minimizing within a row

Entries [51](../../../CONTRIBUTIONS.md#fib-rows) · [53](../../../CONTRIBUTIONS.md#length27) · [52](../../../CONTRIBUTIONS.md#row-critical) · [55](../../../CONTRIBUTIONS.md#open) · [54](../../../CONTRIBUTIONS.md#finite-iv)

[8BitsOneByte, Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) and [Spaced ratios, first theorem](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex) vary $n$ at fixed $d_n-k$. The row problem fixes the length and optimizes $(k+1)(1-R_{n,k})$ with its varying factor $k+1$. [Saumard & Wellner (2014), Thm. 3.3](https://arxiv.org/pdf/1404.5886#page=13) supplies marginalization for the continuous step.

The [independent calculation](verify_review.py) checks the signs on the consecutive rows $N-1,N$ in the [Fibonacci problem](fibonacci-rows.md) at $N=26,77,329,1690,9339$ and in [IV](switches-finite.md) at $N=9,18,62,2308,68$. These checks say nothing about additional switches elsewhere. The [length-27 rule](length-profile.md) concerns minimizing in a fixed row. The length-16 transition concerns optimization across rows.

<a name="r14"></a>

## 14. Factorial normalization

Entries [43](../../../CONTRIBUTIONS.md#sign) · [66](../../../CONTRIBUTIONS.md#edge-laws)

[FlareZ123, Lower edge, 1 December 2026](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) and [xzwwwwww (2026), Thm. 1.1 and Props. 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex) cover the original count and ordinary strictness. Theorem 1.1 of [Omega Institute, Big Descents distribution theorem](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/BigDescents/DistributionAssembly.html) requires at least three forbidden permutations and treats ERZ Problem 4.2. The two forbidden permutations here fall outside that hypothesis. [De Angelis (2003), Prop. 1](https://vdeangel.xula.edu/Publications/asy.pdf#page=6) handles local integrals. Theorem 3 there assumes that the exponent times the saddle radius diverges uniformly and does not suffice by itself for small fixed columns.

For the original pair at $n\ge4$, $b_1^2-2b_0 b_2=-(n-3)(n-25)$ exhibits the tie. The [single-crossing theorem](sign-transition.md) rules out other ties in I at unit weight. Once the first-failure lengths on one parity satisfy $L_k\asymp R^k$ with $R>1$, single crossing gives $\log n/(2\log R)+O(1)$ failures. The controlled error in the [weighted crossing formula](edge-laws.md) is a stronger estimate.

<a name="r15"></a>

## 15. Restrictions on summands

Entries [74](../../../CONTRIBUTIONS.md#budget) · [75](../../../CONTRIBUTIONS.md#iv-budget) · [76](../../../CONTRIBUTIONS.md#fixed-sums) · [73](../../../CONTRIBUTIONS.md#two-ii) · [77](../../../CONTRIBUTIONS.md#parity)

[Bender & Richmond (1999), Thm. 2.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v6i1r8/pdf/#page=4) handles products of specified large powers and [Adegoke (2025), Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) gives binomial transforms. [Brändén (2014), Thm. 1.3 and discussion](https://arxiv.org/pdf/1410.6601#page=4) relates total positivity and real roots. Taking an arithmetic section of binomial coefficients corresponds to selecting a Toeplitz submatrix. The dimension-two equation in [Reeb & Wolf (2015), Remark 9](https://arxiv.org/pdf/1304.0036#page=8) reduces to $y\tanh(y/2)=2$, also a limiting equation for a length ratio.

**The boundary in entry 73.** For $p\ge1,0<z\le1$ let $d-h=p,\ dh=z,\ d,h>0$. The leading term for one word has the form $A d^k+B(-h)^k$ with $A=(1+d)/(d+h)>0,\ B=-(1-h)/(d+h)<0$. The binomial convolution is

$$
Q_k=A^2(2d)^k+2ABp^k+B^2(-2h)^k.
$$

For two exponential terms $u x^k,v y^k$ the cross term is $uv(xy)^{k-1}(x-y)^2$. For odd $k$ the cross term in $Q_{k-1}Q_{k+1}-Q_k^2$ from $2d,-2h$ is positive and the other two are negative. Dominance depends on the relative sizes of $2h$ and $p$. At equality, $A>2\lvert B\rvert$ makes the negative contribution dominate. Thus the limiting factorial comparison fails at all sufficiently large odd scores precisely when $2h>p$, equivalently $4z>3p^2$. This is a short application of the classical formula. We found no earlier explicit statement in these parameters.

**A second route to the fixed-column reduction in entry 77.** The one-sided argument of group 3 need not iterate for arbitrary truncated multipliers. It does iterate for two transition counts. For $u,v\in\{0,1\}$ take inputs $a_i=\binom n{2i+u}$ and $b_j=\binom m{2j+v}$ with references $F_i=1/(2i+u)!$ and $H_j=1/(2j+v)!$. The relative multipliers are falling factorials with decreasing adjacent ratios on their positive supports.

1. Keep the second **actual binomial row** fixed. For $w=2j+v$ the backward and forward ratios are $w(w-1)/((m-w+1)(m-w+2))$ and $(m-w)(m-w-1)/((w+1)(w+2))$. Both are discretely convex including the two natural zeros. In the first ratio the numerator and reciprocal denominator are nonnegative, increasing and convex. Their product is convex by $\Delta(fg)_j=f_{j+1}\Delta g_j+g_j\Delta f_j$. Reverse the order for the second. Group 3 thus bounds the ratio by a supremum with first row $F_it^i$.
2. Fix $t$. The new first row has convex ratios $(2i+u)(2i+u-1)/t$ and $t/((2i+u+1)(2i+u+2))$. Repeat the comparison to replace the second row by a supremum over $H_js^j$. Only scores $k-1,k,k+1$ matter, so retain infinite references through $k+1$. Convexity is used only at indices in the middle split, which go at most to $k$. No artificial convexity condition is needed at $k+1$. If the fixed row is a singleton, use log-concavity of the other multiplier and take a limiting tilt.
3. Cancel the common geometric factor and put $x=\sqrt{t/s}$. The common factor $x^{-u}$ cancels in the ratio. Binomial expansion gives the worst ratio at this column as

$$
\sup_{x>0}\frac{A_{k-1}(x)A_{k+1}(x)}{A_k(x)^2},
 \qquad A_j(x)=\frac{(1+x)^{2j+u+v}+(-1)^u(1-x)^{2j+u+v}}{2(2j+u+v)!}.
$$

For the reverse bound take leading terms as $m\to\infty,\ n=\lfloor xm\rfloor$ for each fixed score. To obtain finite strictness, increase entry $k+1$ of the first row slightly if its support reaches $k$. If its top is $a<k$, increase entry $k-1-a$ of the second row instead. With both neighbors positive, strict log-concavity of the relative multipliers allows the perturbation, raising just one neighbor while fixing the center. Replace the perturbed row first. A zero neighbor already gives strictness.

This reduces the literal counts in a fixed column to a single-variable extremum using convex order. Proving that the first retained column is always worst still requires comparing the maxima at different $k$. Yu’s theorem itself does not state this conclusion.

See the [two-word theorem](sums-critical.md) and [transition-count theorem](parity.md). The [exact checks](verify_review.py) compare the two equal type-II words at $p=z=1$ just before and at the reversals $246127,178726$ in columns $7,9$. For the parity rows they check convexity and 4,793 supported first columns for $1\le n,m\le40$ across the three pairs. The [budget problem](sums-budget.md) needs a separate passage from continuous mixtures to integer numbers of words.

<a name="r16"></a>

## 16. Minors across lengths

Entries [45](../../../CONTRIBUTIONS.md#minors)

[Dümbgen & Mösching (2023), Thm. 13](https://arxiv.org/pdf/2209.07868#page=6) relates total positivity of order two to likelihood-ratio order. [Chen, Liang & Wang (2016), Thm. 2.1](https://arxiv.org/pdf/1601.05637#page=3) requires a suitable Riordan coefficient matrix. Applying [Du & Li (2025 preprint), Thms. 3.1 and 3.3](https://arxiv.org/pdf/2512.11419#page=6) would also require verifying the production matrix conditions. [Wang & He (2004), §1](https://www.fq.math.ca/Papers1/42-4/quartwang04_2004.pdf#page=1) gives background on Fibonacci-type polynomials.

**An obstruction to a direct Riordan representation.** In I take $\alpha=1,p\ge3$. Each column first becomes nonzero at $n=2k+1$, with count 1. Read off the lowest power in $W_{j+2}=UW_{j+1}+zx^p W_j,\ W_0=1,\ W_1=1+U$. A dimer needs at least one extra degree. After normalization the first coefficient in each column is $1/\binom{4k+1}k$. The first three are $1,1/5,1/36$. If the column generating functions were directly $g(x)f(x)^k$, the leading coefficients would be geometric. This observation leaves rescalings, embeddings and other network arguments open.

The [critical-exponent proof](dimer.md) makes the other exponents transparent. For $k<l$ and $\alpha<1$, multiply the critical column ratio by the increasing factor $(\binom{D_n}l/\binom{D_n}k)^{1-\alpha}$. For $\alpha>1$ the ratio tends to zero by the leading terms. The [check](verify_review.py) at unit weight tests only the specified third minors for $3\le p\le10$.

<a name="r17"></a>

## 17. Replacing pattern sets

Entries [64](../../../CONTRIBUTIONS.md#replacement)

[Kiefer (2020), Prop. 2.1 and Thm. 2.3](https://arxiv.org/pdf/2009.01217#page=4) gives a direct length bound for fixed literal automata. In [Bassino, Clément & Nicodème, 2011 version, §5](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=18), Proposition 5.16, Theorem 5.18 and (19), (22) permit containment among patterns. These are closer than the reduced case in §4.3. The right-extension matrix is indexed by patterns, but its entries themselves depend on marking variables. Its size alone gives no such recurrence bound in the base score $q$.

**Why the mixed run test compresses.** In the run table let $s$ denote the previous block and $t$ the current one. Type II reads only the current block and contributes $y^{e(t)}$. Each of the other $L-1$ terms has a previous-block indicator $l_i$ and a current-block indicator $r_i$. The transition weight is

$$
y^{e(t)}\prod_i (1+(y-1)l_i(s)r_i(t)).
$$

The previous-block conditions are $Y\ge a$ or $Y=v,\ X\ge a$. Any intersection of a nonempty collection is empty or again a condition in the collection. Distinct specified values of $v$ conflict, and for a common threshold direction only the most restrictive one matters. Expanding in the variable $s$ therefore puts the column space in the span of $1,l_1,\ldots,l_{L-1}$. Partitioning at thresholds and multiplying by the current-block probabilities preserves the rank bound $L$. Starting at the constant function, iteration stays in this invariant space of dimension at most $L$. Subtract the target geometric sequence of order one and apply the characteristic polynomial. This identifies the structural input to the finite test without assigning priority to a proof.

The literal check through $n=17$ compares the extra set $\{0111,01001,000101,001100\}$ with the single $100$. At $n=12,q=4$ the zero-extra counts are 104 and 105. The difference polynomial is $(y-1)^3$. Equal first and second conditional moments do not imply joint equivalence.

Here the initial block can have a different distribution. Start the recurrence at base score 1, after its first transition. Dimension at most $L+1$ for the difference gives the sufficient test $q=1,\ldots,L+1$. The [run proof](run-criterion.md) sharpens this to the number of states actually reached plus one. The [structural tests](equivalence.md) precede this reduction.

<a name="scope"></a>

## Evidence, limitations and reproduction

The [query log](review-queries.tsv) records 224 searches across 17 topics, including 141 web searches, 34 full-text searches, 42 GitHub code searches and 7 repository searches. These are query counts. A returned result need not be relevant. There were 34 empty responses and one timeout followed by a reformulated query. Direct source visits, in-document searches and rereading earlier copies are outside that count. Some versions may be unindexed, unavailable, renamed or written in other languages.

- The historical revision `f4c3d33399c3b5e0eb32c67e703be2cf13f8ef90` of `8BitsOneByte/big-descent-edges` returned 404 again. See the [separate manuscripts](PRIOR_ART.md#rays).
- For [Liu & Xiao (2026), Preservation of log-concavity on linear transformations](https://doi.org/10.1016/j.disc.2026.115083) only a preview was available. We draw no inference about stronger statements in the unseen text.
- We reread the 8 December source of [Schubr, 8 December 2026 version, Thm. 1.1](https://research.luminaryoddities.org/LO-2026-0468/v/1). During the repository update the [versioned source archive](https://research.luminaryoddities.org/LO-2026-0468/v/1/files/ERZ_Big_Descent_Log_Concavity_package.zip) was accessible again. Its `main.tex` matched the saved text after line-ending normalization.

Run `python3 verify_review.py` in this directory with Python 3.10 or later. It uses only the standard library and is included in [the extension checks](check_extensions.py). The integer identities in groups 1 and 9 have explicit degree bounds. The remaining samples check examples and intermediate signs. Floating-point digits are illustrations. These comparisons neither recertify every line of every analytic proof nor establish priority.
