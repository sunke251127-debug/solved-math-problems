# Johnson's convolution question on the full nonnegative lattice

[Classification and scope](../../../CONTRIBUTIONS.md#johnson) · [中文贡献说明](../../../CONTRIBUTIONS.zh-CN.md#johnson) · [Local inequality](local-convolution.md)

Oliver Johnson (2017), [Definition 1.2, (3) and Condition 1](https://arxiv.org/pdf/1507.06268v3#page=2), uses the successive differences of the **backward** ratios. The [question after Lemma 5.1](https://arxiv.org/pdf/1507.06268v3#page=10) asks about a harmonic bound under convolution. Here are two derivations for full support on $\mathbb N=\{0,1,\ldots\}$. The statement for probability masses follows directly from discrete Efron monotonicity. The second route illustrates what the upper split distribution in the local inequality controls. We make no claim about priority or the current open status of variants of the question.

## Statement

For $a_i>0$ at every $i\ge0$ put $r_a(0)=0$ and $r_a(i)=a_{i-1}/a_i$ for $i\ge1$. Let $b$ satisfy the same positivity assumption. Suppose $c,d>0$ and for every $i\ge0$,
$$
r_a(i+1)-r_a(i)\ge c,\qquad r_b(i+1)-r_b(i)\ge d.
$$
With $h_n=\sum_{i=0}^n a_i b_{n-i}$ and $S=1/c+1/d$, one has
$$
\boxed{r_h(n+1)-r_h(n)\ge 1/S\quad(n\ge0).}
$$

No normalization assumption is necessary. Indeed $r_a(i)\ge ci$ gives $a_i\le a_0/(c^i i!)$ and similarly for $b$. Positive rescalings leave the ratios unchanged. For $a_i=1/(c^i i!)$, $b_i=1/(d^i i!)$ the binomial theorem gives $h_n=S^n/n!$ and equality at every index. No interpretation of ratios across a zero or beyond a finite endpoint is used. The additive increment $c$ here differs from the dimensionless parameter of the [coefficientwise theorem](convolution.md).

At total $n$, put mass $a_i b_j/h_n$ on $i+j=n$ and denote expectation by $\mathbb E_n$. A shift of the summation index gives, also for $n=0$,
$$
\mathbb E_n r_a(I)=\mathbb E_n r_b(J)=r_h(n).
\tag{1}
$$
For example, at $n\ge1$ the first numerator is $\sum_{i=1}^n a_{i-1} b_{n-i}=h_{n-1}$. Set $D(i)=r_a(i)/c$ and $E(j)=r_b(j)/d$. Thus $D(i)\ge i$, $E(j)\ge j$ and
$$
\mathbb E_n[D(I)+E(J)]=S r_h(n)\ge n.
\tag{2}
$$

## 1. A direct corollary of discrete Efron monotonicity

The ratios are increasing, so both sequences are log-concave. For independent variables with the normalized laws, the split above is exactly the conditional law given the sum. The function
$$
(i,j)\longmapsto D(i)-i+E(j)-j
$$
is nondecreasing in each coordinate. By [Efron (1965)](https://doi.org/10.1214/aoms/1177700288), in the integer version recorded in [Saumard and Wellner (2014), Theorem 6.1 and Remark 6.2, pp. 27–28](https://arxiv.org/pdf/1404.5886#page=27), its conditional expectation $S r_h(n)-n$ is nondecreasing. Subtract consecutive values. One may truncate the function from above for any two successive totals, since only finitely many pairs occur there.

The special monotonicity used here has a short finite proof. Reweight the law at $n+1$ by $R(i)=r_b(n+1-i)$. Its last weight vanishes and after normalization the law of $I$ is the one at $n$. For any nondecreasing $f$, $R$ is nonincreasing, so
$$
2\operatorname{Cov}_{n+1}(f(I),R(I))
=\mathbb E_{n+1}\big[(f(I)-f(I'))(R(I)-R(I'))\big]\le0
$$
with $I'$ an independent copy. Dividing by the positive mean of $R$ gives $\mathbb E_n f(I)\le\mathbb E_{n+1} f(I)$. Apply this to $D(i)-i$ and interchange the roles for $E(j)-j$. This proves the required monotonicity including $n=0$ without importing a probabilistic theorem.

## 2. From the local convolution inequality

For the first difference, (2) at total $1$ gives $S r_h(1)\ge1$. Now take an upper total $l\ge2$. Use [equations (3) and (4)](local-convolution.md) with $m=l-2$, gauges $D,E$, **local parameter $1$**, and both losses zero. The gauges start at zero and grow by at least one. In particular the denominators are positive at every tested index. The input inequality holds because
$$
\frac{a_i a_{i+2}}{a_{i+1}^2}
=\frac{D(i+1)}{D(i+2)}
\le 1-\frac{1}{D(i+2)}
$$
and likewise for $b$. With $F(x)=x/(x-1)$ and $X=D(I)+E(J)\ge l$ the conclusion is
$$
\mathbb E_l F(X)\le\frac{h_{l-1}^2}{h_{l-2}h_l}
=\frac{r_h(l)}{r_h(l-1)}.
$$
Convexity on $x>1$ and (2) give $F(S r_h(l))\le\mathbb E_l F(X)$. The tangent bound used in Lean is $t^2-x\le(t-1)^2F(x)$, since clearing $x-1$ leaves $(t-x)^2\ge0$. Take $t=S r_h(l)>1$. Substitution and cancellation of $r_h(l)>0$ yield $S r_h(l-1)\le S r_h(l)-1$. This gives every remaining difference.

## Verification

[ConvJohnson.lean](../Lean/Patterns/ConvJohnson.lean) proves §1 as `curvature_via_monotonicity` and §2 as `convolve_curvature` in `Patterns.Conv.Johnson`. Both are in the [axiom audit](../Lean/Audit.lean). The first proves only the required monotonicity of the two conditional means. The second invokes the audited local inequality. [JohnsonTest.lean](../Lean/JohnsonTest.lean) tests the public import and the sharp constant. [Exact arithmetic checks](verify_prior_art.py) include nonconstant increments.
