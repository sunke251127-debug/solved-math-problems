# Contributions and prior results

[简体中文](CONTRIBUTIONS.zh-CN.md) · [Home](README.md) · [Theorem index](problems/binary-pattern-log-concavity/RESULTS.md) · [Source comparisons and search limits](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#scope) · [Lean audit](problems/binary-pattern-log-concavity/Lean/README.md)

[**Second review in 17 topics**](#section-review)　Each assessment carries its latest review date in Beijing time. The links identify the closest public results checked and the local proofs. Numbers in a claim refer to its linked proof. The letters apply to the parts distinguished in each entry. They measure neither quality nor confidence in the proof.

| Class | Interpretation |
|---|---|
| A | An explicit public statement exists. A contemporaneous overlap is identified as such. |
| B | A direct consequence by substitution, specialization or a short calculation. Where the premise is itself a project result this is stated. |
| C | A short adaptation or natural extension of an existing argument. |
| D | A separate proof, simplification or Lean formalization. Independent derivability does not establish historical independence. |
| E | A specified mathematical increment. As of the review date no equivalent conclusion was found in the public material examined. |
| F | The comparison is incomplete. Priority is unsettled. |

An E entry is a candidate for further review. A failed search, a different proof and successful type checking cannot establish priority. The pinned `big-descent-edges` source could not be retrieved. [Two related manuscripts](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#rays) were checked separately. For the normalized composition result, see the [same-day overlap and exact change of variables](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#parts). For the corrected monic Jacobi formula see the [erratum](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md#correction).

**Terminology and research process.** Ronova is a name chosen for this project. OpenAI Codex assisted with the mathematical development, proof writing, programming, formalization and literature comparison. The author reports relying on the reported Lean checks of the original $8/9$ and $61/64$ results when submitting them. The present axiom audit concerns the linked Lean statements. It establishes neither publication priority nor independent human review of the manuscript.

[Extrema across pattern lengths](#section-joint) · [The original Fibonacci problem](#section-fib) · [Convolution inequalities and Johnson's bound](#section-conv) · [Reference measures and compositions](#section-refs) · [One extra two-run pattern](#section-pairs) · [Minimizing in a fixed row](#section-rows) · [Nested patterns and general pattern sets](#section-nested) · [Independent scores and their sum](#section-sums)

<a name="section-review"></a>

## Which results were reassessed?

[Derivations and references by topic](problems/binary-pattern-log-concavity/two-run/review.md) · [224 search queries](problems/binary-pattern-log-concavity/two-run/review-queries.tsv) · [Independent exact checks](problems/binary-pattern-log-concavity/two-run/verify_review.py)

The 2026-12-19 review covered the **48 entries** marked E in the [earlier register](https://github.com/sunke251127-debug/solved-math-problems/blob/032f95fa57a3d55d0fc14cdac2d12e95c270fd0d/CONTRIBUTIONS.md). The other 29 retain their 2026-12-18 assessments. “Retained” means the main increment stands as described. “Split” separates prior steps, deductions or internal dependencies. The counts of 23 retained and 25 split refer to records. After reassessment 47 records retain an E component. Several can share one increment. For example, 20 relies on 19 and is now classified as a deduction and formalization. Numbers link to statements and topics link to the comparisons.

| Review order | Retained | Split | Scope to examine |
|---|---|---|---|
| [1 · Uniform bounds across lengths](problems/binary-pattern-log-concavity/two-run/review.md#r1) | [03](#endpoint) | [01](#limits) · [04](#low) | Sufficiency at the quartic endpoint for every finite word |
| [2 · Unbounded word lengths](problems/binary-pattern-log-concavity/two-run/review.md#r2) | [08](#global) · [09](#accumulation) · [05](#switches) | [07](#effective) · [06](#subsets) | One finite table for all weights and a global example starting at 283 |
| [3 · Relative log-concavity](problems/binary-pattern-log-concavity/two-run/review.md#r3) | [30](#tilts) | [33](#bessel) | Removing both input truncations and classifying Bessel pairs |
| [4 · Arbitrary pattern sets](problems/binary-pattern-log-concavity/two-run/review.md#r4) | — | [68](#bulk) | One divisibility test at a specified length for unit weights |
| [5 · Convolution inequalities](problems/binary-pattern-log-concavity/two-run/review.md#r5) | — | [26](#local) · [25](#marked) | Two row distributions and coefficientwise interpolation for interior parameters |
| [6 · All sufficiently long rows](problems/binary-pattern-log-concavity/two-run/review.md#r6) | [11](#five) | [10](#eventual) | Uniform thresholds, endpoint membership and the five-candidate rules |
| [7 · Four orientations](problems/binary-pattern-log-concavity/two-run/review.md#r7) | [38](#pairs) · [42](#column-switch) | [41](#short-pairs) · [50](#tiles) | Strict normalization including short words and an exhaustive list of changes of column |
| [8 · Nested chains](problems/binary-pattern-log-concavity/two-run/review.md#r8) | [58](#chains) · [57](#triple) | — | The all-length classification and finite equality for three patterns |
| [9 · Fibonacci cutoffs](problems/binary-pattern-log-concavity/two-run/review.md#r9) | [19](#fibonacci) | [20](#cutoff) | One finite-length argument covering infinitely many odd columns |
| [10 · Cutting off the total score](problems/binary-pattern-log-concavity/two-run/review.md#r10) | [70](#sums) · [72](#even-sums) | [71](#mixed-sums) | Optimization over arbitrarily many unequal lengths and reduction to two integers |
| [11 · Large cutoffs](problems/binary-pattern-log-concavity/two-run/review.md#r11) | [13](#phases) · [47](#density) · [48](#activity) · [49](#hermite) | [12](#density-envelope) · [46](#wide) | Different roles of lengths 16 and 57, all weights and sharp step-three inequalities |
| [12 · Weighted chains](problems/binary-pattern-log-concavity/two-run/review.md#r12) | [61](#caps) | [62](#cap-window) | Endpoint inclusion and the arithmetic of four simultaneous windows |
| [13 · Minimizing within a row](problems/binary-pattern-log-concavity/two-run/review.md#r13) | [51](#fib-rows) · [53](#length27) · [52](#row-critical) · [54](#finite-iv) | [55](#open) | Unique switches, the length-27 threshold and critical jumps |
| [14 · Factorial normalization](problems/binary-pattern-log-concavity/two-run/review.md#r14) | — | [43](#sign) · [66](#edge-laws) | Single crossing, first failure and explicit coefficients for multiple patterns |
| [15 · Restrictions on summands](problems/binary-pattern-log-concavity/two-run/review.md#r15) | [75](#iv-budget) | [74](#budget) · [76](#fixed-sums) · [73](#two-ii) · [77](#parity) | Integer budgets and a two-word exception requiring a mixture |
| [16 · Minors across lengths](problems/binary-pattern-log-concavity/two-run/review.md#r16) | — | [45](#minors) | Strictness at the critical exponent |
| [17 · Replacing pattern sets](problems/binary-pattern-log-concavity/two-run/review.md#r17) | — | [64](#replacement) | Structural classification and a compressed run test independent of target length |

## Notation and scope

Binary words have length $n\ge1$ and last bit 1. Count overlapping occurrences. Each base or extra hit adds one to the score and each extra hit multiplies the weight by $z\ge0$, with $0^0=1$. Write $b_{n,k}$ for the weight at score $k$. At $b_{n,k}>0$, use

$$
R_k=\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2},\qquad
G=G_{n,k}=(k+1)(1-R_k),\qquad G^{(s)}=(k+s+1)(1-R_k).
$$

A cutoff only restricts centers to $k\ge K\ge1$. Keep both original neighbors. Write $g_k$ for the fixed-column limit of $G$ and $j$ for the first odd integer at least $K$. For a single two-run extra, $p=a+b-2\ge1$ with $a,b\ge1$. The four directions and their offsets are

| Type | Base | Extra | $\epsilon$ | $\rho$ | $d$ |
|---|---|---|---|---|---|
| I | $10$ | $0^a1^b$ | 1 | 1 | 0 |
| II | $01$ | $1^a0^b$ | 1 | 0 | 0 |
| III | $01$ | $0^a1^b$ | 0 | 0 | 0 |
| IV | $10$ | $1^a0^b$ | 0 | 0 | 1 |

$$
C_0=1,\quad C_1=p+\epsilon,\quad C_{i+2}=pC_{i+1}+zC_i,\qquad r=k+\rho,\quad s=k+d.
$$

In the joint problem $\Gamma$ is the infimum of $G$ over all four directions, $p\ge P\ge1$, all splits, $n$ and $k\ge K$. Use the following notation, with $\zeta$ the unique positive root of $F(z)$.

$$
\begin{aligned}
A_0(t)&=A_1(t)=1,\qquad A_{i+2}(t)=A_{i+1}(t)+tA_i(t),\\
Q_i&=(i+1)/(i+2),\quad B_j(t)=Q_j\left(1-\frac{(j+1)t^j}{A_j(t)^2}\right),\\
D&=\min\{Q_K,B_j(z/P^2)\},\\
F(z)&=4z^4-10z^3-30z^2-16z-3,\qquad \zeta=4.413436023838113\ldots
\end{aligned}
$$

Here $F_i$ with an integer subscript denotes Fibonacci numbers starting with $0,1$. Elsewhere the symbols of the linked theorem are local. A chain of $q$ patterns starts with a base transition and uses $q-1$ extra thresholds of a common direction obtained by increasing one coordinate at a time from $(1,1)$. In sums, each word is scored separately. No hit crosses a boundary. Unless specified, total-score results use a fixed finite menu with $0<z\le1$, without independent tilts.

Sequence comparisons use nonnegative rows with interval support, extended by zero. For a positive reference $F$, $\mathcal L(F)$ consists of $F_i a_i$ with $a$ log-concave and interval-supported. In finite convolution $(a*b)_k=\sum_{i=0}^k a_i b_{k-i}$ capacities and shifts add. A coefficientwise claim marks the split with a variable before comparison. A Lean link identifies a module and the sentence beside it limits the scope. All other proofs are analytic or combinatorial, sometimes with reproducible finite certificates. Numerical examples alone establish no uniform theorem.

<a name="section-joint"></a>

## Extrema across pattern lengths

<a name="limits"></a>

### 01 · Column limits and the unit interval　`B` `D` `E`

Across all four families, $\inf g_k=D$ for $z\ge0$. For $0\le z\le1$ also $\Gamma=D$ with no finite equality. Both allow weights in $[0,z]$ and any finite deletion of initial word lengths. [Proof](problems/binary-pattern-log-concavity/two-run/envelope-exact.md) · [2](problems/binary-pattern-log-concavity/two-run/uniform.md)

**Prior work**　Run counting and a single unweighted family give precedents for the ingredients. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

**Assessment · 2026-12-19**　The candidate increment is the optimization of column limits over unbounded pattern lengths, orientations and scores for every $z\ge0$. On $0\le z\le1$ the finite assertion then follows from [38](#pairs). Deleting finitely many initial lengths leaves the same approaching sequences after discarding an initial segment. [Comparison 1](problems/binary-pattern-log-concavity/two-run/review.md#r1)

**Verification**　Full statement. [`EnvelopeSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeSharp.lean) · [`EnvelopeUnit`](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeUnit.lean)

<a name="quartic"></a>

### 02 · The third-column obstruction　`B` `D`

In IV at $p=1,k=3$, $G_{n,3}-g_3=-16F(z)/(5(1+2z)^3 n)+O_z(n^{-2})$. Thus $z>\zeta$ rules out the universal formula. [Proof](problems/binary-pattern-log-concavity/two-run/envelope-steps.md) · [2](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md)

**Prior work**　Fixed-column expansions are available for the original pair. The cited works are background for the calculation. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)

**Assessment · 2026-12-18**　B here is direct from the explicit weighted counts in this project. No earlier statement of this polynomial is inferred. The leading correction vanishes at the root.

**Verification**　The decisive column and its obstruction. The expansion here is an analytic check. [`EndpointQuartic`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean) · [`ThresholdWords`](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdWords.lean)

<a name="endpoint"></a>

### 03 · Sufficiency at the quartic root　`D` `E`

$z\le\zeta$ iff every supported finite $G>g_k$ iff $\Gamma=D$ for all $P,K$. Deleting an arbitrary finite initial range of $n$ is allowed. [Proof](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) · [2](problems/binary-pattern-log-concavity/two-run/endpoint-insertion.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-exact.md)

**Prior work**　The original fixed-pattern results do not make this uniform comparison. The first correction tests necessity only. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**Assessment · 2026-12-19**　The first correction for IV, column 3, gives necessity. At the root it vanishes. The next term only settles the tail of this column. The increment is sufficiency through the root for every finite length, split and supported center, using insertion, small cases and separation. [Comparison 1](problems/binary-pattern-log-concavity/two-run/review.md#r1)

**Verification**　Full through 1. Beyond 1, the insertion estimate and critical column are formalized. Uniform sufficiency also uses analysis and integer certificates. [`EndpointInsertion`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointInsertion.lean) · [`EndpointQuartic`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointQuartic.lean) · [`EnvelopeUnit`](problems/binary-pattern-log-concavity/Lean/Patterns/EnvelopeUnit.lean)

<a name="low"></a>

### 04 · All cutoffs through weight 4.5　`B` `D` `E`

For $0\le z\le9/2$, $G>\eta$ everywhere iff $\eta\le D$ for $\eta\ge0$. The only failure of $\Gamma=D$ is $P=1,K\in\{2,3\},z>\zeta$, with a negative attained minimum. [Proof](problems/binary-pattern-log-concavity/two-run/envelope-low.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-endpoint.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-separation.md)

**Prior work**　Ordinary comparisons do not decide finite attainment for negative values. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)

**Assessment · 2026-12-19**　The separate small-target argument covers $0\le\eta\le1/8$. The stronger step is isolating the only exceptional family and determining finite equality through $z=9/2$. The nonnegative-target test follows. Outside the exception all finite values exceed $D$. In it the attained minimum lies below $D<-2$, so both sides of the test fail. [Comparison 1](problems/binary-pattern-log-concavity/two-run/review.md#r1)

**Verification**　Root, column three and consequences of a tail estimate. Global separation uses analytic bounds and certificates. [`LowRoot`](problems/binary-pattern-log-concavity/Lean/Patterns/LowRoot.lean) · [`LowThird`](problems/binary-pattern-log-concavity/Lean/Patterns/LowThird.lean) · [`LowTail`](problems/binary-pattern-log-concavity/Lean/Patterns/LowTail.lean)

<a name="switches"></a>

### 05 · Infinitely many optimal lengths　`C` `D` `E`

For $P=1,K\in\{2,3\},\zeta<z\le9/2$, IV at $p=1,k=3$ wins. Every integer $n\ge283$ uniquely minimizes in length on an open subinterval. Adjacent ties accumulate at $\zeta$ from above. [Proof](problems/binary-pattern-log-concavity/two-run/envelope-steps.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-separation.md)

**Prior work**　Right-edge ratio peaks vary length at fixed edge distance, with different normalization. [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**Assessment · 2026-12-19**　A divided difference and the implicit function theorem already give consecutive switches far out in one column. Establishing the first length 283 and excluding all other patterns, columns and earlier lengths is the global step. It concerns a negative minimum for $10$ paired with $100$ or $110$. [Comparison 2](problems/binary-pattern-log-concavity/two-run/review.md#r2)

**Verification**　Column from literal words. Exclusion of the other columns is analytic. [`ThresholdSwitches`](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdSwitches.lean) · [`ThresholdInfimum`](problems/binary-pattern-log-concavity/Lean/Patterns/ThresholdInfimum.lean)

<a name="subsets"></a>

### 06 · Arbitrary unbounded length sets　`B` `E`

For unbounded retained lengths and $[l,u]\subseteq[0,9/2]$, the upper weight determines the infimum. Only the exception above needs two neighboring retained lengths. The same quadratic law holds iff successive length ratios tend to one. [Proof](problems/binary-pattern-log-concavity/two-run/envelope-extremizers.md)

**Prior work**　The related ratio papers fix a different variable. [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**Assessment · 2026-12-19**　The additional work concerns the upper weight endpoint, the quadratic asymptotic on sparse sets and all approaching sequences. Once the turnover is known, only its two retained neighbors matter. The rounding criterion follows from their relative distances on the quadratic scale. [Comparison 2](problems/binary-pattern-log-concavity/two-run/review.md#r2)

**Verification**　Weight and tail comparisons in the third column. General sets and the asymptotic law are analytic. [`EndpointWeight`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointWeight.lean) · [`EndpointTail`](problems/binary-pattern-log-concavity/Lean/Patterns/EndpointTail.lean)

<a name="effective"></a>

### 07 · Effective reduction for algebraic inputs　`B` `E`

For algebraic $z\ge0$ or a bounded closed interval with algebraic endpoints, $\Gamma$ or its interval infimum and attainment are decidable. The value is algebraic, rational for a fixed rational $z$. [Proof](problems/binary-pattern-log-concavity/two-run/envelope-effective.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-tail.md)

**Prior work**　Real quantifier elimination handles bounded polynomial comparisons. Large-power estimates motivate the density analysis. [Basu 2014 · §2.1, Thm. 2.1](https://arxiv.org/pdf/1409.1534#page=5) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-19**　The effective reduction bounds the pattern parameter and score, then locates the relevant integer lengths even for negative minima. Real elimination gives algebraicity after reduction. At a fixed rational weight one compares finitely many rational values and rational limits. [Comparison 2](problems/binary-pattern-log-concavity/two-run/review.md#r2)

**Verification**　Analytic algorithm. The program solves individual columns.

<a name="global"></a>

### 08 · A finite list valid for every weight　`E`

For fixed $P,K$ the whole axis $z\ge0$ needs only $D$, a common finite list of triples $(p,k,n)$ with orientation and possibly IV with $p=P,k=j$ and unbounded $n$. [Proof](problems/binary-pattern-log-concavity/two-run/global-activity.md) · [2](problems/binary-pattern-log-concavity/two-run/global-tail.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-effective.md)

**Prior work**　Elimination for a fixed algebraic input does not give a list uniform in an unbounded weight. [Basu 2014 · §2.1, Thm. 2.1](https://arxiv.org/pdf/1409.1534#page=5) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**Assessment · 2026-12-19**　Uniform tail estimates and compactness give one table depending only on $P,K$, together with the two limiting candidates and at most one column with unbounded word length. This is an existence proof. It supplies no effective bound on the general table size. [Comparison 2](problems/binary-pattern-log-concavity/two-run/review.md#r2)

**Verification**　First-order column limit only. Global argument analytic and combinatorial. [`EventualRate`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualRate.lean)

<a name="accumulation"></a>

### 09 · At most one accumulation point　`E`

For $P\ge j$ the list can be finite also in $n$. For $P<j$ the only possible accumulation of switches is from the right at $P^2t_*$, where $t_*$ is the unique positive root in (2) of Theorem B. [Proof](problems/binary-pattern-log-concavity/two-run/global-activity.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-steps.md)

**Prior work**　Peak locations of other ratios do not supply an accumulation criterion. [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**Assessment · 2026-12-19**　The increment is the dichotomy at $P=j$, the equation for the only possible accumulation point and the side of approach. Near that point the stationary comparison leaves at most two adjacent lengths. Existence of infinitely many switches is asserted only for specified examples. [Comparison 2](problems/binary-pattern-log-concavity/two-run/review.md#r2)

**Verification**　First-order column limit only. [`EventualRate`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualRate.lean)

<a name="eventual"></a>

### 10 · Eventual strictness, including the endpoint　`B` `D` `E`

Set $U=P^2t$ with $A_j(t)^2=(j+1)t^j$. Uniform strict log-concavity eventually on $[l,u]$ holds iff $u<U$ or $u=U,\ j<J(P)$. The first excluded odds are $19,109,757$ for $P=1,2,3$. [Proof](problems/binary-pattern-log-concavity/two-run/envelope-eventual.md) · [2](problems/binary-pattern-log-concavity/two-run/eventual-targets.md)

**Prior work**　Fixed-pattern asymptotics and general coefficient estimates do not decide the endpoint with moving lengths. [FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10)

**Assessment · 2026-12-19**　Setting the least odd-column limit in [01](#limits) to zero gives the equation for $U$. Proving a common starting length for all patterns and weights, a single change in endpoint membership and a counterexample in every sufficiently long row on failure takes additional estimates. The numbers $19,109,757$ are odd column indices. [Comparison 6](problems/binary-pattern-log-concavity/two-run/review.md#r6)

**Verification**　Fixed-column equivalence, uniform necessity, three thresholds and a short reversal. Uniform sufficiency analytic. [`EventualSwitch`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualSwitch.lean) · [`EventualColumns`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualColumns.lean) · [`EventualExamples`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualExamples.lean) · [`EventualReversal`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualReversal.lean)

<a name="five"></a>

### 11 · Real targets and all row minima　`E`

For fixed real $\eta$, admissible weights for $G>\eta$ form an initial interval in every sufficiently long row, with at most five roots outside degeneracies. For fixed compact $[l,u]$, at most five values determine all row minima. [Proof](problems/binary-pattern-log-concavity/two-run/eventual-targets.md) · [2](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-shape.md)

**Prior work**　A local limit or an edge peak does not select exact integer competitors. [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**Assessment · 2026-12-19**　The initial interval and the five-root test concern a fixed real target. The separate minimum theorem handles a fixed compact weight interval, including competition near zero. A leading continuous minimizer alone misses integer rounding, ties and the moving even-column candidate. [Comparison 6](problems/binary-pattern-log-concavity/two-run/review.md#r6)

**Verification**　First correction formalized. The selection and tie analysis use analytic estimates and certificates. [`EventualRate`](problems/binary-pattern-log-concavity/Lean/Patterns/EventualRate.lean)

<a name="density-envelope"></a>

### 12 · The density minimum over lengths　`B` `E`

For $M=8/\eta\ge8$ finite, the critical log-weight as a function of real length parameter has a unique nondegenerate minimum with increasing location. The integer winner starts at $\max(P,55)$ and visits every larger integer in turn. [Proof](problems/binary-pattern-log-concavity/two-run/envelope-shape.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-series.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-saddle.md)

**Prior work**　Large-powers analysis supplies the density framework at fixed parameters. [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-19**　The continuous minimum is unique, nondegenerate and moves monotonically. Each neighboring integer difference changes sign only once. Given the single valley, checking the two neighbors is direct. At $M=8$ the minimizing $p=\max(P,55)$ corresponds to length at least 57. This comparison precedes finite-row corrections. [Comparison 11](problems/binary-pattern-log-concavity/two-run/review.md#r11)

**Verification**　Analysis, rational intervals and series checks.

<a name="phases"></a>

### 13 · Three regimes at large cutoffs　`E`

For fixed $P$ and all sufficiently large $K$, $z>0,\ 0\le\eta\le1$, the universal bound $G>\eta$ is equivalent to $\eta\le q_K(z),\ z<\min(S_K(\eta),L_K(\eta))$ as defined in the proof. [Proof](problems/binary-pattern-log-concavity/two-run/envelope.md) · [2](problems/binary-pattern-log-concavity/two-run/envelope-finite.md) · [3](problems/binary-pattern-log-concavity/two-run/envelope-phases.md) · [4](problems/binary-pattern-log-concavity/two-run/envelope-short.md) · [5](problems/binary-pattern-log-concavity/two-run/envelope-saddle.md)

**Prior work**　Fixed-length coefficient estimates do not cover the joint growth of weight, score and length. [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4)

**Assessment · 2026-12-19**　The quantifier order matters. After fixing $P$ and taking $K$ sufficiently large, one criterion handles all $z>0,0\le\eta\le1$. Column limits, I at $k=K$ and IV at $p=P,k=j$ account for the nonnegative optima including changes and ties. [Comparison 11](problems/binary-pattern-log-concavity/two-run/review.md#r11)

**Verification**　Analytic, with finite and interval checks.

<a name="section-fib"></a>

## The original Fibonacci problem

<a name="word-model"></a>

### 14 · Support and ordinary strict log-concavity　`A` `B` `D`

For $10,011$, the support is $0\le k\le d_n=\lfloor(2n-2)/3\rfloor$ and the interior is strictly log-concave. [Proof](problems/binary-pattern-log-concavity/proof.en.md) · [2](problems/binary-pattern-log-concavity/求解记录.md)

**Prior work**　ERZ give the coding and generating function. Both public proof drafts give the binomial sum, support and ordinary strictness. [Elizalde, Rivera Jr. & Zhuang 2024/26 · 3.5–3.6, 3.8–3.9](https://arxiv.org/pdf/2408.15111v2#page=21) · [xzwwwwww/math 2026 · 1.1, 2.1–2.2](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

**Assessment · 2026-12-18**　The repository derives counts from literal words. Transfer through ERZ and reverse complement is immediate for the avoidance pairs $\{123,132\},\{132,213\},\{123,213\}$.

**Verification**　Word side, including strictness via the stronger bound. The permutation bijection is cited. [`WordModel`](problems/binary-pattern-log-concavity/Lean/Patterns/WordModel.lean) · [`Words`](problems/binary-pattern-log-concavity/Lean/Patterns/Words.lean) · [`OptimalBound`](problems/binary-pattern-log-concavity/Lean/Patterns/OptimalBound.lean)

<a name="ordinary-variants"></a>

### 15 · Conditional counts and first-bit weights　`A`

Fix all but at most four event-ending indicators. The counts by number of free events are log-concave coefficientwise in their position weights. Separately, marking both extra hits and the initial one with $0<z\le1$ gives ordinary interior strictness. [Proof](problems/binary-pattern-log-concavity/main-theorem.md) · [2](problems/binary-pattern-log-concavity/two-run/PRIOR_ART.md)

**Prior work**　Zeng's two-position factor is $2$. Schubr's weight is $z^{N_{011}+\mathbf1_{\{w_1=1\}}}$ for the indicated refinement. [Zeng 2026 · Thm. 1, Cors. 2–3, §4](https://github.com/ArtificialZeng/AI-Has-Taste/blob/572809f57aca1ff5c9cfc781db1a0d71a574abfc/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex) · [Schubr 2026 · 1.1, 3.1, 7.1](https://research.luminaryoddities.org/big-descent-log-concavity-pattern-avoiding-permutations/v/1)

**Assessment · 2026-12-18**　Compare the conversion in the source notes. Neither substitution gives the arbitrary-cutoff bound on the unconditioned row.

**Verification**　Comparison only.

<a name="cassini"></a>

### 16 · Weighted Cassini inequality　`B` `C` `D`

For interval-supported log-concave $a\ge0$, $U_r=\sum_i\binom i{r-i}a_i$ satisfies $U_r^2-U_{r-1}U_{r+1}\ge(-1)^r a_{\lfloor r/2\rfloor}a_{\lceil r/2\rceil}$ for $r\ge1$. [Proof](problems/binary-pattern-log-concavity/proof.en.md) · [2](problems/binary-pattern-log-concavity/tiling-proof.md)

**Prior work**　Polynomial Cassini and the central sign pattern are available. The proof of Proposition 6.1 also uses centrally increasing weights. [Johnson, Kontoyiannis & Madiman 2008 · (32), Lem. 4.3](https://arxiv.org/pdf/0805.4112v1#page=18) · [Amdeberhan, Chen, Moll & Sagan 2013 · Thm. 4.1](https://arxiv.org/pdf/1306.6511#page=11) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**Assessment · 2026-12-18**　Sum by antidiagonals and retain the lowest layer. The general weights are a short adaptation. The application and machine proof have separate value.

**Verification**　Rational weights with centrally ordered products, including the needed binomial weights. [`CassiniSign`](problems/binary-pattern-log-concavity/Lean/Patterns/CassiniSign.lean) · [`Cassini`](problems/binary-pattern-log-concavity/Lean/Patterns/Cassini.lean)

<a name="fixed-limit"></a>

### 17 · The fixed-column Fibonacci term　`A` `B` `D`

For fixed $k\ge0$, $b_{n,k}\sim F_{k+3}n^k/k!$. For $k\ge1$, $g_k=1+(-1)^k k/F_{k+3}^2$. [Proof](problems/binary-pattern-log-concavity/main-theorem.md) · [2](problems/binary-pattern-log-concavity/proof.en.md)

**Prior work**　The earlier edge computation gives the leading term and Cassini calculation. The first three columns also follow by extraction from ERZ. [Elizalde, Rivera Jr. & Zhuang 2024/26 · 3.5–3.6, 3.8–3.9](https://arxiv.org/pdf/2408.15111v2#page=21) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**Assessment · 2026-12-18**　The upper bounds $8/9,61/64,436/441$ follow by substitution. The limit alone leaves the sign at finite length undecided.

**Verification**　Fixed-column leading term and the odd-column limit used for sharpness. [`CutoffLimit`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffLimit.lean)

<a name="even"></a>

### 18 · Positive even scores　`B` `D`

For every positive even supported $k$, $G_{n,k}>1$. [Proof](problems/binary-pattern-log-concavity/tiling-proof.md) · [2](problems/binary-pattern-log-concavity/proof.en.md)

**Prior work**　The earlier stable form has $h_{k+1}\ge h_{k-1}$ and a positive unmatched bottom layer. [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

**Assessment · 2026-12-18**　Keep the Newton factor in the proof of Proposition 5.1 and use 6.1. The right endpoint is immediate. See the derivation in the source notes.

**Verification**　Full statement. [`Newton`](problems/binary-pattern-log-concavity/Lean/Patterns/Newton.lean) · [`OptimalBound`](problems/binary-pattern-log-concavity/Lean/Patterns/OptimalBound.lean)

<a name="fibonacci"></a>

### 19 · All finite odd scores　`C` `D` `E`

For every finite supported odd $k\ge1$, $G_{n,k}>1-k/F_{k+3}^2$. [Proof](problems/binary-pattern-log-concavity/main-theorem.md) · [2](problems/binary-pattern-log-concavity/proof.en.md) · [3](problems/binary-pattern-log-concavity/tiling-proof.md)

**Prior work**　Edge limits and the earlier uniform expansion also lead to eventual bounds for the first two cutoffs after checking small columns. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

**Assessment · 2026-12-19**　Adapting earlier finite differences certifies every length separately in each of the first 75 odd columns. The sharp polynomial is tested in this review. The three-range normalized tiling estimate supplies the uniform step for all positive odd columns, including short rows. [Comparison 9](problems/binary-pattern-log-concavity/two-run/review.md#r9)

**Verification**　Full statement. [`CutoffFinite`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffFinite.lean) · [`CutoffOptimal`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean)

<a name="cutoff"></a>

### 20 · Sharp cutoffs and approaching sequences　`B` `D`

For $K\ge1$, $\inf G=1-j/F_{j+3}^2$. Convergence iff eventually $k=j$ and $n\to\infty$. [Proof](problems/binary-pattern-log-concavity/main-theorem.md) · [2](problems/binary-pattern-log-concavity/proof.en.md)

**Prior work**　Fixed-column limits supply the upper bound. The two ratio papers fix distance to the right edge and optimize an unscaled ratio. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**Assessment · 2026-12-19**　The old limits give $8/9,61/64,436/441$ as upper bounds. Given [19](#fibonacci) and the even bound, $F_{j+5}\ge2F_{j+3}$ and $j+2<4j$ separate the later odd columns uniformly. Finite strictness then gives the exact characterization. This deduction shares the mathematical increment of 19 and is counted here under B and D. [Comparison 9](problems/binary-pattern-log-concavity/two-run/review.md#r9)

**Verification**　Full statement. [`CutoffOptimal`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [`CutoffExtremizers`](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffExtremizers.lean)

<a name="section-conv"></a>

## Convolution inequalities and Johnson's bound

<a name="powers"></a>

### 21 · One binomial power　`A` `B` `D`

Dividing each capacity-$M$ row by $\binom Mi^\alpha$ preserves log-concavity under ordinary convolution for all capacities iff $0\le\alpha\le1$. [Proof](problems/binary-pattern-log-concavity/two-run/power-convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-prior.md)

**Prior work**　Liu already states sufficiency including capacities larger than the degree. Liggett gives the upper endpoint. [Liu 2026 · Lem. A.1, v1](https://arxiv.org/pdf/2610.06338v1#page=49) · [Liu 2026 · Lem. A.1, v3](https://arxiv.org/pdf/2610.06338v3#page=48) · [Liggett via Gurvits 2008 · Thm. 1.1](https://arxiv.org/pdf/0804.1181#page=1)

**Assessment · 2026-12-18**　A shifted point mass rules out negative powers. Two Bernoulli rows exclude powers above one. These are elementary necessity tests.

**Verification**　Both directions via elementary inequalities. [`ConvBinomial`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvBinomial.lean) · [`ConvPowerRange`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerRange.lean)

<a name="power-pair"></a>

### 22 · Independent factorial powers　`C` `D`

Log-concavity after multiplication at site $i$ by $(i!)^\alpha((M-i)!)^\beta$ is preserved under convolution for all finite capacities iff $(\alpha,\beta)\in[0,1]^2$. [Proof](problems/binary-pattern-log-concavity/two-run/power-convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-prior.md)

**Prior work**　The two coordinate factors of Liu's symbol can take separate powers in Proposition 3.25. [Liu 2026 · Lem. A.1, v3](https://arxiv.org/pdf/2610.06338v3#page=48) · [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22)

**Assessment · 2026-12-18**　This is a small extension on the sufficient side. The reverse direction uses a three-entry row at increasing capacities, a point mass and reversal.

**Verification**　Both directions, independent of Lorentzian theory. [`ConvPower`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPower.lean) · [`ConvPowerSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerSharp.lean)

<a name="shifted"></a>

### 23 · Integer shifts at the endpoints　`B` `D`

For integer $s,t\ge0$, the one-end bound $G^{(s)}\ge1$ transfers coefficientwise with shift $s+t$. For two ends with integer shifts and $c=d=1$ the conclusion is scalar. [Proof](problems/binary-pattern-log-concavity/two-run/convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-prior.md)

**Prior work**　The shifted Pascal triangle is double LC-positive. Theorem 3.10 allows a second factor on three rows. [Wang & Yeh 2007 · 2.4(iii), 2.5, 3.4, 3.6](https://arxiv.org/pdf/math/0504164v7#page=6) · [Wang & Yeh 2007 · Thm. 3.10](https://arxiv.org/pdf/math/0504164v7#page=12) · [Saumard & Wellner 2014 · Thm. 4.1](https://arxiv.org/pdf/1404.5886#page=21) · [Johnson & Goldschmidt 2006 · Thm. 1.4](https://www.numdam.org/item/10.1051/ps%3A2006008.pdf#page=2)

**Assessment · 2026-12-18**　Factorial substitution gives both conclusions directly. The constant triangle also gives the marked $c=0$ endpoint.

**Verification**　As cases of the general statements. [`ConvCoefficients`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvCoefficients.lean) · [`ConvFinite`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvFinite.lean)

<a name="profiles"></a>

### 24 · Real shifts and two-sided scalar bounds　`C` `D`

If both inputs have $R_k\le(1-f(x)/x)(1-g(y)/y)$ with $x=k+s+1,\ y=M-k+u+1$ and common nonincreasing $f,g$ valued in $[0,1]$, so does their convolution with added capacities and nonnegative real shifts, as in (3). [Proof](problems/binary-pattern-log-concavity/two-run/power-convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-prior.md)

**Prior work**　The Lorentzian bivariate criterion and operator theorem give a route to scalar preservation. [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22) · [Liu 2026 · Lem. A.1, v3](https://arxiv.org/pdf/2610.06338v3#page=48) · [Wang & Yeh 2007 · Thm. 3.10](https://arxiv.org/pdf/math/0504164v7#page=12)

**Assessment · 2026-12-18**　A new symbol check by a two-by-two Schur complement is needed. Marked two-end positivity fails even for $(1,1)*(1,1)$.

**Verification**　Local derivation of the scalar theorem. [`ConvFinite`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvFinite.lean) · [`ConvProfilePair`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvProfilePair.lean)

<a name="marked"></a>

### 25 · Coefficientwise bounds, strictness and remainder　`B` `C` `D` `E`

For real $s,t\ge0$ and $0\le c\le1$, assume $G^{(s)},G^{(t)}\ge c$ respectively. For $H_n=\sum_i a_i b_{n-i}X^i$ the difference $(n+s+t+1-c)H_n^2-(n+s+t+1)H_{n-1}H_{n+1}$ is coefficientwise nonnegative for $n\ge1$. At supported centers and $X>0$ it is positive under strict input bounds, or for $0<c<1$ with two nonsingletons. [Proof](problems/binary-pattern-log-concavity/two-run/convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution-lean.md)

**Prior work**　Wang–Yeh supplies symmetric interval reduction and the integer endpoints. Positive real evaluations do not imply a coefficientwise result. [Wang & Yeh 2007 · 2.4(iii), 2.5, 3.4, 3.6](https://arxiv.org/pdf/math/0504164v7#page=6) · [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22)

**Assessment · 2026-12-19**　At $c=0$ even the product remainder (2a) follows from Cauchy–Binet. At $c=1$ real shifts require boundary terms. The main increment is coefficientwise interpolation for $0<c<1$ and automatic strictness for two nonsingleton inputs there. Once every layer is nonnegative, retaining the central one gives (2a) and strictness for strict inputs. [Comparison 5](problems/binary-pattern-log-concavity/two-run/review.md#r5)

**Verification**　Marked bound, remainder and both forms of strictness. [`ConvCoefficients`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvCoefficients.lean) · [`ConvSum`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvSum.lean)

<a name="local"></a>

### 26 · Two conditional split distributions　`B` `D` `E`

Under local (3), for $h_mh_{m+2}>0$ one has $h_m h_{m+2}\mathbb E_{m+2}F(D+E)\le h_{m+1}^2(1-\mathbb E_m P)$, including terminal splits. [Proof](problems/binary-pattern-log-concavity/two-run/local-convolution.md) · [2](problems/binary-pattern-log-concavity/two-run/local-comparison.md)

**Prior work**　Scalar preservation alone does not retain both conditional distributions. The operator theorem needs a separate three-row symbol. [Wang & Yeh 2007 · Thm. 3.10](https://arxiv.org/pdf/math/0504164v7#page=12) · [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22)

**Assessment · 2026-12-19**　The candidate increment is the allocation of losses across the two split distributions, including terminal splits, and construction of the three-row symbols. Given these symbols the operator theorem gives the stronger harmonic bound. The arithmetic bound then follows by the mean inequality. [Comparison 5](problems/binary-pattern-log-concavity/two-run/review.md#r5)

**Verification**　Two-input inequality. The last many-input iteration is analytic. [`ConvLocal`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvLocal.lean) · [`ConvQuadratic`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvQuadratic.lean)

<a name="harmonic"></a>

### 27 · Harmonic improvement of the local bound　`C`

With the same hypotheses and positive outer rows, replace $1-\mathbb E_m P$ by $1/\mathbb E_m[(1-P)^{-1}]$ in (4). [Proof](problems/binary-pattern-log-concavity/two-run/local-comparison.md) · [2](problems/binary-pattern-log-concavity/two-run/local-convolution.md)

**Prior work**　The operator criterion is classical. The starting local proof is already in this repository. [Brändén & Huh 2020 · 2.25–2.26, 2.32, 3.2, 3.25](https://arxiv.org/pdf/1902.03719v8#page=22) · [Wang & Yeh 2007 · Thm. 3.10](https://arxiv.org/pdf/math/0504164v7#page=12)

**Assessment · 2026-12-18**　A reweighted prefix identity suffices. A second proof checks two three-row symbols. Strict improvement occurs for nonconstant losses.

**Verification**　Two analytic proofs and exact sample checks.

<a name="johnson"></a>

### 28 · Johnson's full-support question　`B` `D`

For positive rows on $\mathbb N$, $r_a(0)=0,\ r_a(i)=a_{i-1}/a_i$. If $\Delta r_a\ge c>0,\Delta r_b\ge d>0$, then $\Delta r_{a*b}\ge(1/c+1/d)^{-1}$. [Proof](problems/binary-pattern-log-concavity/two-run/johnson.md) · [2](problems/binary-pattern-log-concavity/two-run/local-convolution.md)

**Prior work**　Johnson asks for this bound. Apply discrete Efron monotonicity directly to the sum of the two centered scores. [Johnson 2017 · Def. 1.2, after Lem. 5.1](https://arxiv.org/pdf/1507.06268v3#page=10) · [Efron 1965 via Saumard & Wellner 2014 · 6.1–6.2](https://arxiv.org/pdf/1404.5886#page=27)

**Assessment · 2026-12-18**　An alternative application of (4) uses a tangent bound and handles zero separately. Poisson inputs attain equality. No priority claim.

**Verification**　Both proofs, including the required conditional monotonicity and index zero. [`ConvJohnson`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvJohnson.lean)

<a name="section-refs"></a>

## Reference measures and compositions

<a name="intervals"></a>

### 29 · Localization to interval multipliers　`A` `B` `D`

For $F,G>0$ on $[0,m],[0,n]$, testing $h_{k-1}h_{k+1}\le r h_k^2$ on $\mathcal L(F)*\mathcal L(G)$ reduces to two interval-restricted geometric multipliers. [Proof](problems/binary-pattern-log-concavity/two-run/tilts.md)

**Prior work**　Marsiglietti–Melbourne give the interval method. Corollary 3.2 uses one reference. [Marsiglietti & Melbourne 2023 v4 · 2.9, 3.1–3.2](https://arxiv.org/pdf/2004.12005v4#page=9) · [Yu 2010 · (2.9), Thms. 2, 11](https://arxiv.org/pdf/1010.2043#page=8)

**Assessment · 2026-12-18**　Theorem 3.1 applied once to each input gives two distinct references directly. A separate finite extremum proof is formalized.

**Verification**　Full statement. [`TiltIntervals`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltIntervals.lean) · [`TiltLocalize`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltLocalize.lean) · [`TiltCriterion`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltCriterion.lean)

<a name="tilts"></a>

### 30 · Eliminating all interval endpoints　`C` `D` `E`

For two finite positive references assume discrete convexity of both adjacent-ratio sequences, including the natural endpoint zeros. For infinite references also require strictly decreasing forward ratios. At a positive center the sharp $r$ is $\sup_{z>0}P_{k-1}P_{k+1}/P_k^2$ with $P_j=\sum_iF_iG_{j-i}z^i$. [Proof](problems/binary-pattern-log-concavity/two-run/tilts.md) · [2](problems/binary-pattern-log-concavity/two-run/bessel.md)

**Prior work**　Interval reduction still requires a search over four endpoints. Yu asks for the output reference $F*G$. [Marsiglietti & Melbourne 2023 v4 · 2.9, 3.1–3.2](https://arxiv.org/pdf/2004.12005v4#page=9) · [Yu 2010 · (2.9), Thms. 2, 11](https://arxiv.org/pdf/1010.2043#page=8)

**Assessment · 2026-12-19**　Yu’s convex order yields the one-sided comparison derived here when one multiplier is geometric on its full interval. An artificial endpoint can destroy ratio convexity, so this does not justify iteration. The candidate increment removes both arbitrary truncations. Even strictly log-concave $F=G=(1,6/5,1)$ can fail without the convexity hypotheses. [Comparison 3](problems/binary-pattern-log-concavity/two-run/review.md#r3)

**Verification**　Finite criterion and infinite version with decreasing forward ratios as in §2. [`TiltFull`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltFull.lean) · [`TiltMaximum`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltMaximum.lean) · [`TiltCriterion`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltCriterion.lean) · [`TiltInfinite`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltInfinite.lean)

<a name="rigidity"></a>

### 31 · Necessary conditional means　`C` `D`

For $m,n>0$, closure relative to $F*G$ forces $\mathbb E[I\mid I+J=k]=mk/(m+n)$ and $(F(X)/F_0)^n=(G(X)/G_0)^m$ for independent variables with weights $F,G$. [Proof](problems/binary-pattern-log-concavity/two-run/tilts.md) · [2](problems/binary-pattern-log-concavity/two-run/bessel.md)

**Prior work**　Yu formulates the general question. Full exponential perturbations are admissible even without convex ratios. [Yu 2010 · (2.9), Thms. 2, 11](https://arxiv.org/pdf/1010.2043#page=8) · [Marsiglietti & Melbourne 2023 v4 · 2.9, 3.1–3.2](https://arxiv.org/pdf/2004.12005v4#page=9)

**Assessment · 2026-12-18**　Differentiating the necessary tilt test at equality gives this short obstruction. It is insufficient by itself.

**Verification**　Finite identities and the infinite mean condition. [`TiltMean`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltMean.lean) · [`TiltPowers`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltPowers.lean) · [`TiltInfiniteMean`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltInfiniteMean.lean)

<a name="turan"></a>

### 32 · Turán comparison for full Bessel tilts　`B` `C` `D`

For $F=G=B(a,1)$, $B_i(a,t)=t^i/(i!(a)_i)$, all full tilts satisfy the comparison iff $a\ge3/2$. [Proof](problems/binary-pattern-log-concavity/two-run/bessel.md)

**Prior work**　After the monic change of variable, Krasikov gives the Turán recurrence and sufficiency. [Krasikov 2004 · Thm. 4, (5), (14)](https://arxiv.org/pdf/math/0401299#page=4) · [Yuan & Kalbfleisch 2000 · (1.1)](https://www.ism.ac.jp/editsec/aism/pdf/052_3_0438.pdf#page=1)

**Assessment · 2026-12-18**　The first coefficient difference gives necessity near $z=1$. A coefficient proof supplies the explicit failed tilt $z=6/(2a+3)$ in column two below threshold.

**Verification**　Via coefficients, including $a=1/2$. [`BesselRecurrence`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselRecurrence.lean) · [`BesselTuran`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselTuran.lean) · [`BesselThreshold`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselThreshold.lean)

<a name="bessel"></a>

### 33 · Two Bessel references and the Poisson boundary　`B` `C` `D` `E`

For positive shapes and scales, $\mathcal L(B(a,t))*\mathcal L(B(b,s))\subseteq\mathcal L(B(a,t)*B(b,s))$ iff $a=b\ge3/2,\ t=s$. Two Poisson references allow arbitrary scales. No mixed pair works. [Proof](problems/binary-pattern-log-concavity/two-run/bessel.md) · [2](problems/binary-pattern-log-concavity/two-run/tilts.md)

**Prior work**　Yu covers the Poisson pair. The full-tilt inequality by itself says nothing about arbitrary multiplier intervals. [Yu 2010 · (2.9), Thms. 2, 11](https://arxiv.org/pdf/1010.2043#page=8) · [Marsiglietti & Melbourne 2023 v4 · 2.9, 3.1–3.2](https://arxiv.org/pdf/2004.12005v4#page=9) · [Krasikov 2004 · Thm. 4, (5), (14)](https://arxiv.org/pdf/math/0401299#page=4) · [Yuan & Kalbfleisch 2000 · (1.1)](https://www.ism.ac.jp/editsec/aism/pdf/052_3_0438.pdf#page=1)

**Assessment · 2026-12-19**　For equal references, the Turán recurrence and the sign of $\beta_2-\beta_1$ explain the threshold. The conditional means at scores 2 and 3 force matching by a short calculation. The classification for arbitrary relative inputs combines these steps with [30](#tilts) and its infinite extension. The Poisson pair is known. The argument also excludes mixed pairs. It does not classify general references. [Comparison 3](problems/binary-pattern-log-concavity/two-run/review.md#r3)

**Verification**　Full statement. [`BesselPair`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselPair.lean) · [`BesselMixed`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselMixed.lean) · [`BesselPoisson`](problems/binary-pattern-log-concavity/Lean/Patterns/BesselPoisson.lean)

<a name="parts"></a>

### 34 · Directions and equality in normalized compositions　`A` `B` `D`

For log-concave part weights $m_i$ on positive lengths, $A_s(n)=[x^n]\,m(x)^s/\binom{n-1}{s-1}$ is log-concave along $(u,v)$ for $u\ge1,\ v\le u$. With minimum length $d+1$, (3) uses $\binom{n-ds-1}{s-1}$ at fixed $n$. [Proof](problems/binary-pattern-log-concavity/two-run/compositions.md)

**Prior work**　Contemporaneous public overlap on 17 December 2026. Xie's submission gives the descending-excess direction and geometric equality test. Ordinary bounded compositions provide a weaker comparison. [OpenAI Codex / Zhongjia Xie 2026 · Thm. 1.1 (1.2)–(1.3)](https://projectdiderot.com/papers/e64818b4-d0d4-4ce1-9f20-d4c0f17a3222) · [Belbachir & Mendonça 2026 · §5.2](https://arxiv.org/pdf/2610.31865v2) · [Heim & Neuhauser 2025 · Thm. 1.1, §4](https://publications.rwth-aachen.de/record/1011737/files/1011737.pdf?version=1#page=3)

**Assessment · 2026-12-18**　Subtract one or the minimum from each part, then use a limit for initial zeros. No priority determination.

**Verification**　Rectangle form covers negative steps. Minimum-length equality for positive center and $n\ge(d+1)(s+2)$. [`LengthRectangle`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthRectangle.lean) · [`LengthDirection`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthDirection.lean) · [`LengthMinimum`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthMinimum.lean) · [`LengthSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthSharp.lean) · [`LengthEquality`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthEquality.lean)

<a name="tails"></a>

### 35 · The reverse tests　`C` `D`

Every $v>u$ fails universally. Fixed-total normalized log-concavity with interval support for every reindexed tail is equivalent to log-concavity with interval support of $m$. [Proof](problems/binary-pattern-log-concavity/two-run/compositions.md)

**Prior work**　The public sufficient direction does not supply the converses. [OpenAI Codex / Zhongjia Xie 2026 · Thm. 1.1 (1.2)–(1.3)](https://projectdiderot.com/papers/e64818b4-d0d4-4ce1-9f20-d4c0f17a3222)

**Assessment · 2026-12-18**　Use $m_i=i,\ (s,n)=(u,v)$ for the slope test and total four plus support for the tails. Both tests are short.

**Verification**　Full statement. [`LengthFailure`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthFailure.lean) · [`LengthDirection`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthDirection.lean) · [`LengthConverse`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthConverse.lean) · [`LengthCharacter`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthCharacter.lean)

<a name="heterogeneous"></a>

### 36 · Different weights on different parts　`B` `C` `D`

For $H=g_1*\cdots*g_s$, $B=m*H$, $C=m*B$ with log-concave part weights $g_i\preceq m$ as in §6, $(s+1)(1-H(n)C(n)/B(n)^2)\ge n/(n-s)$ when $B(n)>0$. [Proof](problems/binary-pattern-log-concavity/two-run/compositions.md)

**Prior work**　Efron's conditional monotonicity applies to independent log-concave integer variables with interval supports. The contemporaneous composition theorem uses identical factors. [Efron 1965 via Saumard & Wellner 2014 · Thm. 6.1, Rem. 6.2](https://arxiv.org/pdf/1404.5886#page=27) · [OpenAI Codex / Zhongjia Xie 2026 · Thm. 1.1, §3.2](https://projectdiderot.com/papers/e64818b4-d0d4-4ce1-9f20-d4c0f17a3222)

**Assessment · 2026-12-18**　The conditional expectation for [merging two parts](problems/binary-pattern-log-concavity/two-run/compositions.md#efron) is $(t-s)H(t)/B(t)$. Efron and a pairwise comparison give (9) directly (B). Comparing each tagged part naturally extends the homogeneous argument (C). The determinant proof and Lean verification count separately (D).

**Verification**　Lean proves (9). The added conditional-expectation proof and reversed-order counterexample are analytic. [`LengthOrder`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthOrder.lean) · [`LengthMass`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthMass.lean) · [`LengthPower`](problems/binary-pattern-log-concavity/Lean/Patterns/LengthPower.lean)

<a name="section-pairs"></a>

## One extra two-run pattern

<a name="runs"></a>

### 37 · Counting by runs and boundary conventions　`A` `B` `C` `D`

At given $a+b$ and direction, the counts do not depend on the split. For $10,01$ they are $\binom{n-1}k$. With $10,00$ they are $2\binom{n-2}k$ for $n\ge2$. [Proof](problems/binary-pattern-log-concavity/two-run/计数模型.md) · [2](problems/binary-pattern-log-concavity/two-run/pattern-families.md) · [3](problems/binary-pattern-log-concavity/two-run/uniform.md)

**Prior work**　Run generating functions and the original binary encoding are available. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [Elizalde, Rivera Jr. & Zhuang 2024/26 · 3.5–3.6, 3.8–3.9](https://arxiv.org/pdf/2408.15111v2#page=21)

**Assessment · 2026-12-18**　Marking a qualifying turn is a natural extension. The two boundary counts follow by choosing transitions or zeros after the first bit.

**Verification**　Two-run words and $10,01$. The $10,00$ comparison is elementary. [`TwoRunBinomial`](problems/binary-pattern-log-concavity/Lean/Patterns/TwoRunBinomial.lean) · [`StripWords`](problems/binary-pattern-log-concavity/Lean/Patterns/StripWords.lean) · [`WeightedWords`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedWords.lean)

<a name="pairs"></a>

### 38 · All four orientations at every finite length　`D` `E`

For $p\ge1,\ 0\le z\le1$ in each direction, $(k+d)!\,b_{n,k}/C_{k+\rho}$ is strictly log-concave. In both scales the sharp cutoff is the smaller of limits at $K,K+1$. [Proof](problems/binary-pattern-log-concavity/two-run/uniform.md) · [2](problems/binary-pattern-log-concavity/two-run/weighted-kernel.md) · [3](problems/binary-pattern-log-concavity/two-run/pattern-families.md) · [4](problems/binary-pattern-log-concavity/two-run/任意长度的最优常数.md) · [5](problems/binary-pattern-log-concavity/two-run/一般模式的矩阵引理.md) · [6](problems/binary-pattern-log-concavity/two-run/前十列的整数证书.md)

**Prior work**　The single unweighted pattern, run model and Cassini mechanism give only parts of the comparison. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**Assessment · 2026-12-19**　The strict finite comparison covers all four orientations, every split and short words. Comparing limits then gives the two-column rule. In I at $z=1$ the constant $1-pj/C_{j+1}^2$ also extends to $p=0$, where it is 1. [Comparison 7](problems/binary-pattern-log-concavity/two-run/review.md#r7)

**Verification**　Full statement. [`StripFamily`](problems/binary-pattern-log-concavity/Lean/Patterns/StripFamily.lean) · [`WeightedFamily`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedFamily.lean) · [`StripOriginal`](problems/binary-pattern-log-concavity/Lean/Patterns/StripOriginal.lean)

<a name="windows"></a>

### 39 · Parameter windows and the first score　`B` `D`

For $P\le p\le Q,\ l\le z\le u\le1$, one or two parameter points suffice per direction. When $l=0$, $Q$ may be omitted. For $K=1,\ p\ge P,\ z\in[0,u]$ the joint infimum is $\frac23(1-2u/P^2)$. [Proof](problems/binary-pattern-log-concavity/two-run/parameter-window.md) · [2](problems/binary-pattern-log-concavity/two-run/first-score.md) · [3](problems/binary-pattern-log-concavity/two-run/uniform.md)

**Prior work**　Classical counting gives the ingredients. The direct dependence here is on the project's pair theorem. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**Assessment · 2026-12-18**　Optimizing the two limits, including the clipped $2/3$ weight, gives the window rule. Column one alone has joint infimum $1/3$ for $P=2,u=1$.

**Verification**　Full statement. [`StripFloor`](problems/binary-pattern-log-concavity/Lean/Patterns/StripFloor.lean) · [`StripRows`](problems/binary-pattern-log-concavity/Lean/Patterns/StripRows.lean) · [`StripEquality`](problems/binary-pattern-log-concavity/Lean/Patterns/StripEquality.lean) · [`WindowMinimum`](problems/binary-pattern-log-concavity/Lean/Patterns/WindowMinimum.lean) · [`StripBox`](problems/binary-pattern-log-concavity/Lean/Patterns/StripBox.lean) · [`FirstClass`](problems/binary-pattern-log-concavity/Lean/Patterns/FirstClass.lean)

<a name="avoidance"></a>

### 40 · Avoidance and the finite correction　`B` `D`

At $z=0$, $R_k\le\frac{s}{s+1}\frac{C_{r-1}C_{r+1}}{C_r^2}\frac{t-s-1}{t-s}$ with $r=k+\rho,s=k+d,t=n+1-\epsilon$. With scaling $k+1$, the cutoff is $(K+1)/(K+2)$ in IV and 1 elsewhere. [Proof](problems/binary-pattern-log-concavity/two-run/avoidance.md) · [2](problems/binary-pattern-log-concavity/two-run/compositions.md)

**Prior work**　Type II thresholds $1,p+1$ with marks $u,0$ give the unrestricted endpoint count. [Inoue & Aki 2005 · Props. 2.2–2.3, (2.7)–(2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=5) · [Saumard & Wellner 2014 · Thm. 6.1, Rem. 6.2](https://arxiv.org/pdf/1404.5886#page=27)

**Assessment · 2026-12-18**　[Splitting at the endpoints](problems/binary-pattern-log-concavity/two-run/avoidance.md#joint-runs) gives the four rows. The finite factor follows from [entry 36](#heterogeneous), with $M_i\le pY_i/(p+1)$ also needed in the first column of II. Fixed-column limits give sharpness (B). The runs paper supplies the count and does not state this inequality.

**Verification**　The original proofs for all four word models are formalized (D). The new change of variables from the literature is analytic. [`AvoidLiteral`](problems/binary-pattern-log-concavity/Lean/Patterns/AvoidLiteral.lean) · [`AvoidBridge`](problems/binary-pattern-log-concavity/Lean/Patterns/AvoidBridge.lean) · [`AvoidFormula`](problems/binary-pattern-log-concavity/Lean/Patterns/AvoidFormula.lean) · [`AvoidOptimal`](problems/binary-pattern-log-concavity/Lean/Patterns/AvoidOptimal.lean)

<a name="short-pairs"></a>

### 41 · Lengths three and four　`B` `D` `E`

For $0\le z\le1$, length three has a negative gap somewhere iff IV and $z>1/2$. At $z=1$ the first reversal is $n=9$. At length four, $\inf G=(2-z)/3$ jointly for $K=1$. [Proof](problems/binary-pattern-log-concavity/two-run/weighted-three.md) · [2](problems/binary-pattern-log-concavity/two-run/weighted-four.md) · [3](problems/binary-pattern-log-concavity/two-run/四位模式的最优常数.md) · [4](problems/binary-pattern-log-concavity/two-run/四位模式的矩阵引理.md)

**Prior work**　The unweighted original pattern has an earlier ordinary bound. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [xzwwwwww/math 2026 · 1.1, 2.1–2.2](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**Assessment · 2026-12-19**　The constants follow by specialization. In IV the first column gives determinants $1,-35$ at $z=1$ and $n=8,9$. The extra work rules out earlier failure in any other column. The path and root arguments give separate proofs. [Comparison 7](problems/binary-pattern-log-concavity/two-run/review.md#r7)

**Verification**　Full statement. [`WeightedThreeThreshold`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedThreeThreshold.lean) · [`WeightedThreeRows`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedThreeRows.lean) · [`FourFamily`](problems/binary-pattern-log-concavity/Lean/Patterns/FourFamily.lean) · [`FourClass`](problems/binary-pattern-log-concavity/Lean/Patterns/FourClass.lean)

<a name="column-switch"></a>

### 42 · Selecting the extremal limit column　`D` `E`

At $0<z\le1$ only IV in the original scale can switch minimizing columns as the weight varies. The four irrational thresholds for $z/p^2$ have $K=2,4,6,8$. [Proof](problems/binary-pattern-log-concavity/two-run/switches.md) · [2](problems/binary-pattern-log-concavity/two-run/uniform.md)

**Prior work**　The original limits and right-edge peaks concern different optimizations. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**Assessment · 2026-12-19**　Equating two limits gives the individual equations. The exhaustive list, irrationality and restrictions on approaching sequences require more. For $p=1$ and positive weight these sequences require $n\to\infty$ and eventual membership in the minimizing columns. The zero-weight degree scaling requires $k/n\to0$, with eventual avoidance of column 1 in II. [Comparison 7](problems/binary-pattern-log-concavity/two-run/review.md#r7)

**Verification**　Limit selection for every length, finite sequence tests for length three. [`SwitchClassification`](problems/binary-pattern-log-concavity/Lean/Patterns/SwitchClassification.lean) · [`SwitchExtremizers`](problems/binary-pattern-log-concavity/Lean/Patterns/SwitchExtremizers.lean) · [`ZeroMoving`](problems/binary-pattern-log-concavity/Lean/Patterns/ZeroMoving.lean)

<a name="sign"></a>

### 43 · Crossing the factorial threshold　`B` `D` `E`

For $z\in[0,1]$ the factorial determinant in the weighted kernel is always positive if $C_r^2\ge C_{r-1}C_{r+1}$ and crosses once otherwise. At $z=1$ in I, equality occurs only at $(p,k,n)=(1,1,25)$. [Proof](problems/binary-pattern-log-concavity/two-run/weighted-transition.md) · [2](problems/binary-pattern-log-concavity/two-run/sign-transition.md) · [3](problems/binary-pattern-log-concavity/two-run/exact-transition.md)

**Prior work**　Leading terms give eventual signs away from cancellation. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**Assessment · 2026-12-19**　A nonnegative mass determinant gives positivity by [38](#pairs). A negative one gives the eventual sign by limits. In the original pair at $k=1,n\ge4$ the determinant is $-(n-3)(n-25)$. The increment is a single crossing for all parameters and exclusion of every other equality in I at unit weight. [Comparison 14](problems/binary-pattern-log-concavity/two-run/review.md#r14)

**Verification**　Only the original first-column sign change. [`SignWindow`](problems/binary-pattern-log-concavity/Lean/Patterns/SignWindow.lean)

<a name="walk"></a>

### 44 · Long words by reflection　`C` `D`

For $p\ge2$ and $N=n-\epsilon\ge2p(k+d)(k+d+1)$ the same strict pair bound and exact infimum hold, with a finite error bound and a first correction. [Proof](problems/binary-pattern-log-concavity/two-run/long-walk.md) · [2](problems/binary-pattern-log-concavity/two-run/weighted-kernel.md) · [3](problems/binary-pattern-log-concavity/two-run/uniform.md) · [4](problems/binary-pattern-log-concavity/two-run/长串范围的统一估计.md)

**Prior work**　Run transforms and tiling recurrences are existing tools. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [FlareZ123/sniper 2026 · Agent 14 §§1–4](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md)

**Assessment · 2026-12-18**　Reflection and moment comparisons give a separate sufficient range. The main inequality is also a restriction of the all-length theorem.

**Verification**　Full statement. [`RunFamily`](problems/binary-pattern-log-concavity/Lean/Patterns/RunFamily.lean) · [`RunRate`](problems/binary-pattern-log-concavity/Lean/Patterns/RunRate.lean) · [`RunVariance`](problems/binary-pattern-log-concavity/Lean/Patterns/RunVariance.lean)

<a name="minors"></a>

### 45 · Minors across word lengths　`B` `D` `E`

For $p\ge3,\ 0\le z\le1$, each column pair on any length tail of $b_{n,k}/\binom{D_n}k^\alpha$ has all order-two minors nonnegative iff $\alpha\le1$, with $D_n=2(n+1-\epsilon)-d-1$. [Proof](problems/binary-pattern-log-concavity/two-run/dimer.md)

**Prior work**　Order-two positivity, array criteria and path roots are classical. [Dümbgen & Mösching 2023 · Thm. 13](https://arxiv.org/pdf/2209.07868#page=6) · [Chen, Liang & Wang 2016 · Thm. 2.1](https://arxiv.org/pdf/1601.05637#page=3) · [Wang & He 2004 · §1](https://www.fq.math.ca/Papers1/42-4/quartwang04_2004.pdf#page=1)

**Assessment · 2026-12-19**　The critical case $\alpha=1$ needs strictness for arbitrary column pairs on the stated support and a local slope estimate. Below it a monotone binomial ratio suffices. Above it the ratio for $k<l$ is asymptotic to a positive multiple of $n^{(l-k)(1-\alpha)}$. Failure of the specified third minor for $p\ge7$ or $p=6,z>28/87$ concerns only that minor. [Comparison 16](problems/binary-pattern-log-concavity/two-run/review.md#r16)

**Verification**　Full statement. [`DimerLiteral`](problems/binary-pattern-log-concavity/Lean/Patterns/DimerLiteral.lean) · [`DimerSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/DimerSharp.lean) · [`DimerLimits`](problems/binary-pattern-log-concavity/Lean/Patterns/DimerLimits.lean) · [`DimerThird`](problems/binary-pattern-log-concavity/Lean/Patterns/DimerThird.lean)

<a name="wide"></a>

### 46 · Arbitrary fixed positive weight　`B` `D` `E`

At fixed $p,z>0$ and orientation, columns $K$ through $K+3$ suffice for both limit minima. All four can be needed, as at $10,011$, $z=20,K=1$. The eventual strictness criteria are the five tests in §3. [Proof](problems/binary-pattern-log-concavity/two-run/positive-pairs.md)

**Prior work**　A single unweighted column calculation need not minimize a weighted tail. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

**Assessment · 2026-12-19**　The alternating Cassini difference gives the necessary cancellation for eventual factorial strictness as both the row and the score grow. The extra work is the sharp four-column rule, exceptional low scores and finite-length sufficiency. In I or II with $z=p+1,p=1$ strictness holds at every length with infimum 1. The eventual row question overlaps [10](#eventual). [Comparison 11](problems/binary-pattern-log-concavity/two-run/review.md#r11)

**Verification**　Four-column rule, fixed-column sign comparisons, necessary condition and $p=1$ resonance. The zero sign and moving columns also use analysis. [`WideCutoff`](problems/binary-pattern-log-concavity/Lean/Patterns/WideCutoff.lean) · [`WideSigns`](problems/binary-pattern-log-concavity/Lean/Patterns/WideSigns.lean) · [`ResSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/ResSharp.lean) · [`ResAvoid`](problems/binary-pattern-log-concavity/Lean/Patterns/ResAvoid.lean)

<a name="density"></a>

### 47 · Transition at extra length 16　`D` `E`

For fixed $p,z>0$ and sufficiently large $K$, through length 15 the first two limits suffice. From length 16 a finite minimum occurs above a threshold, lowest at length 57. [Proof](problems/binary-pattern-log-concavity/two-run/density.md) · [2](problems/binary-pattern-log-concavity/two-run/density-onset.md) · [3](problems/binary-pattern-log-concavity/two-run/density-shape.md)

**Prior work**　Saddle estimates explain a density limit. [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10) · [Zhang 2022 · Thms. 1.2, 1.4](https://arxiv.org/pdf/2203.12008#page=2)

**Assessment · 2026-12-19**　For $p=14,e=5/6$, substitution gives $(4/3-e)^2-e(1-e^2)=-1/216$, a witness on one side. Excluding shorter patterns, locating the least critical weight at length 57 and controlling direction-dependent endpoint rounding require separate arguments. [Comparison 11](problems/binary-pattern-log-concavity/two-run/review.md#r11)

**Verification**　Length 16 for the limiting series ratio and derivatives. Finite passage and ordering use analysis and interval checks. [`DensityWords`](problems/binary-pattern-log-concavity/Lean/Patterns/DensityWords.lean) · [`DensitySharp`](problems/binary-pattern-log-concavity/Lean/Patterns/DensitySharp.lean) · [`DensityVariance`](problems/binary-pattern-log-concavity/Lean/Patterns/DensityVariance.lean)

<a name="activity"></a>

### 48 · The critical weight at a target gap　`E`

At fixed direction, $p$, $0\le\eta<1$ and sufficiently large $K$, the positive weights giving $G>\eta$ at every retained center form an open interval from zero. Its endpoint has a finite limit, linear growth or order $K^2/\log^2 K$. [Proof](problems/binary-pattern-log-concavity/two-run/activity.md) · [2](problems/binary-pattern-log-concavity/two-run/activity-edge.md) · [3](problems/binary-pattern-log-concavity/two-run/activity-saddle.md)

**Prior work**　Classical fixed-parameter estimates motivate the saddle method. [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-19**　Limits suggest the growth scale in some cases. Proving the entire open interval for each fixed target, excluding earlier finite failure and locating the first equality with at most two adjacent lengths require uniform estimates at growing weights and the upper edge. [Comparison 11](problems/binary-pattern-log-concavity/two-run/review.md#r11)

**Verification**　Analytic proof.

<a name="hermite"></a>

### 49 · The three-letter threshold　`D` `E`

For $p=1$, sufficiently large $K$ and target zero, ordinary strictness first fails at a single center with score $K$ or $K+1$ and excess 7 or 20 depending on the initial bits. [Proof](problems/binary-pattern-log-concavity/two-run/hermite.md) · [2](problems/binary-pattern-log-concavity/two-run/activity.md)

**Prior work**　Johnson, Kontoyiannis and Madiman prove ordinary adjacent log-concavity for the compound Poisson coefficients of $\exp(at+t^2)$ when $a^2\ge2$. This does not locate the critical index at step three. [Johnson, Kontoyiannis & Madiman 2011 · 5.4–5.5](https://arxiv.org/pdf/0912.0581#page=19) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Krasikov 2004 · Thm. 4, (5), (14)](https://arxiv.org/pdf/math/0401299#page=4)

**Assessment · 2026-12-19**　Ordinary log-concavity of the Hermite coefficients gives a sufficient step-three bound for $a\ge\sqrt2$. The two sharp thresholds are smaller. The proof locates the unique contacts at 7 and 20 and transfers the limit calculation to finite words at large cutoffs. [Comparison 11](problems/binary-pattern-log-concavity/two-run/review.md#r11)

**Verification**　Coefficient inequalities, unique critical indices and simple roots. Finite words require a uniform analytic step. [`HermiteSharp`](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteSharp.lean) · [`HermiteThreshold`](problems/binary-pattern-log-concavity/Lean/Patterns/HermiteThreshold.lean)

<a name="tiles"></a>

### 50 · Tiling inequalities and integer certificates　`A` `B` `C` `D` `E`

In the unweighted I proof with $p\ge2$, the series $G_j=H_j+LH_{j-1}$ in the tiling notation has log-concave coefficients on $[2j-1,\infty)$ for $j\ge1$. The short-column certificate covers $1\le k\le10$. [Proof](problems/binary-pattern-log-concavity/two-run/铺砖计数的对数凹性.md) · [2](problems/binary-pattern-log-concavity/two-run/插入一格砖的统一估计.md) · [3](problems/binary-pattern-log-concavity/two-run/局部斜率证书.md) · [4](problems/binary-pattern-log-concavity/two-run/一般模式的矩阵引理.md) · [5](problems/binary-pattern-log-concavity/two-run/四位模式的矩阵引理.md) · [6](problems/binary-pattern-log-concavity/two-run/前十列的整数证书.md)

**Prior work**　Closure under common convolution and nonnegative sums for synchronized sequences is explicit (A). The matrix method and Fibonacci roots have precedents. [Gross, Mansour, Tucker & Wang 2014/15 · (2.1), Thms. 2.3–2.4](https://arxiv.org/pdf/1407.6325#page=6) · [(2.4), Thm. 2.8](https://arxiv.org/pdf/1407.6325#page=9) · [Johnson & Goldschmidt 2006 · Thm. 1.4](https://www.numdam.org/item/10.1051/ps%3A2006008.pdf#page=2) · [Dümbgen & Mösching 2023 · Thm. 13](https://arxiv.org/pdf/2209.07868#page=6) · [Wang & He 2004 · §1](https://www.fq.math.ca/Papers1/42-4/quartwang04_2004.pdf#page=1) · [xzwwwwww/math 2026 · 3.1, 5.1, 6.1, 7.1](https://github.com/xzwwwwww/math/blob/7b1263d66bcf89bcf901f04e88db6afdd5a25b39/%E5%AF%B9%E6%95%B0%E5%87%B9%E7%8C%9C%E6%83%B3/binary_pattern_log_concavity.tex)

**Assessment · 2026-12-19**　Theorem 2.8 applies directly at $p=2$. For $p\ge3,c>0$ the directed determinant $-c\binom p3$ blocks that use. Partial synchronicity controls a sum of cross terms under common convolution. The increment is the directed comparison after grouping three or four cells, the local slope and the $1/3$ insertion estimate for $p\ge3,k\ge11,n\ge2k+1$. Summing the local comparisons is direct. [Comparison 7](problems/binary-pattern-log-concavity/two-run/review.md#r7)

**Verification**　Analytic arguments and integer certificates (D). The Lean proof for general words takes a different route.

<a name="section-rows"></a>

## Minimizing in a fixed row

<a name="fib-rows"></a>

### 51 · The Fibonacci row switch　`D` `E`

For $10,011$ or $10,001$ on every nonempty row tail, odd $K$ wins. Even $K$ gives exactly one change to $K+1$, without ties. The strictly log-convex switch lengths start $26,77,329,1690,9339$. [Proof](problems/binary-pattern-log-concavity/two-run/fibonacci-rows.md) · [2](problems/binary-pattern-log-concavity/two-run/fibonacci-integrals.md) · [3](problems/binary-pattern-log-concavity/two-run/fibonacci-error.md) · [4](problems/binary-pattern-log-concavity/two-run/fibonacci-middle.md)

**Prior work**　A limit in a fixed column or a peak at fixed distance from the right edge does not locate the minimum in a fixed finite row. [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**Assessment · 2026-12-19**　The increment is uniqueness on every nonempty row tail, exactly one switch for even cutoffs, integer rounding and strict log-convexity of the switch lengths. Comparing two adjacent rows at the first five switches checks the signs there only. [Comparison 13](problems/binary-pattern-log-concavity/two-run/review.md#r13)

**Verification**　All rows for $1\le K\le11$ and a rounding criterion. General result uses analysis and integer certificates. [`FibTrace`](problems/binary-pattern-log-concavity/Lean/Patterns/FibTrace.lean) · [`FibRound`](problems/binary-pattern-log-concavity/Lean/Patterns/FibRound.lean)

<a name="row-critical"></a>

### 52 · The degree-14 critical weight　`E`

At $p=1$ and fixed $0<z\le1$, at most four candidates suffice for large $K$. A degree-14 threshold $z_c=0.0087937406\ldots$ separates bounded, square-root and linear jump regimes. [Proof](problems/binary-pattern-log-concavity/two-run/row-profile.md) · [2](problems/binary-pattern-log-concavity/two-run/row-critical.md) · [3](problems/binary-pattern-log-concavity/two-run/row-saddle.md)

**Prior work**　A saddle estimate is a starting point for the smooth profile. [FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**Assessment · 2026-12-19**　Differentiation suggests stationary points at nondegenerate weights. The degree-14 threshold, square-root jump at criticality and exhaustive discrete candidates need uniform estimates including ties and rounding near the degenerate point. [Comparison 13](problems/binary-pattern-log-concavity/two-run/review.md#r13)

**Verification**　Four complete rows at $n=100,K=48,z=1/1000$ only. General proof analytic. [`TiltJumps`](problems/binary-pattern-log-concavity/Lean/Patterns/TiltJumps.lean)

<a name="length27"></a>

### 53 · Length 27 and a growing pattern　`E`

Uniformly for $p\ge2,\ 0\le z\le1$ and large $K$, at most three candidates suffice. Lengths 4–26 need only $K,K+1$. Each fixed length at least 27 permits linear jumps even at $z=1$. [Proof](problems/binary-pattern-log-concavity/two-run/length-profile.md) · [2](problems/binary-pattern-log-concavity/two-run/length-growing.md) · [3](problems/binary-pattern-log-concavity/two-run/length-shape.md) · [4](problems/binary-pattern-log-concavity/two-run/length-saddle.md)

**Prior work**　The linked general coefficient theorems do not give a uniform integer selection rule with growing $p$. [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex)

**Assessment · 2026-12-19**　Length 27 concerns the minimum within a row. Length 16 in [47](#density) concerns comparison across rows. The uniform rule also handles growing lengths. When both $p,n/p$ diverge, Theorem 2 puts the threshold for $Kp/n$ at $0.83175<\alpha_0<0.83176$. No effective common starting cutoff is given. [Comparison 13](problems/binary-pattern-log-concavity/two-run/review.md#r13)

**Verification**　Counts and support, plus four length-87 examples at $n=420$. [`LongJumps`](problems/binary-pattern-log-concavity/Lean/Patterns/LongJumps.lean) · [`LongLayers`](problems/binary-pattern-log-concavity/Lean/Patterns/LongLayers.lean) · [`LongSupport`](problems/binary-pattern-log-concavity/Lean/Patterns/LongSupport.lean)

<a name="finite-iv"></a>

### 54 · Five finite switching cases in IV　`D` `E`

In IV with $0\le z\le1$, $(p,K)=(1,2),(1,4),(1,6),(1,8),(2,2)$ first switch at unit weight at $n=9,18,62,2308,68$ respectively. [Proof](problems/binary-pattern-log-concavity/two-run/switches-finite.md) · [2](problems/binary-pattern-log-concavity/two-run/switches.md)

**Prior work**　The related peak results use different rays and unscaled ratios. [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [8BitsOneByte 2026 · Spaced ratios, §1](https://github.com/8BitsOneByte/spaced-big-descent-ratios/blob/5eb4a331de5e3c4a3dd1cd99cbb90fdaadf91f8b/source/shape.tex)

**Assessment · 2026-12-19**　The proof establishes existence and uniqueness of the finite-row tie weight from each specified length on, then strict decrease to the limiting threshold. Recomputing signs on consecutive rows at all five switches does not prove monotonicity across rows. [Comparison 13](problems/binary-pattern-log-concavity/two-run/review.md#r13)

**Verification**　Unit-weight adjacent pairs and whole rows for $p=1,\ K\le9$. Real-weight transitions also need analytic and integer certificates. [`IVWords`](problems/binary-pattern-log-concavity/Lean/Patterns/IVWords.lean) · [`IVGlobal`](problems/binary-pattern-log-concavity/Lean/Patterns/IVGlobal.lean)

<a name="open"></a>

### 55 · Optimizing over unbounded pattern length　`B` `E`

In IV, even $K$, $p\ge P$ and $[l,u]\subseteq[0,9/2]$, there are ten normalized tie thresholds and fourteen admissible $(K,P)$ ties. For a winning even column and $l>0$, $p\sim(2K l^K n)^{1/(2K+1)}$. [Proof](problems/binary-pattern-log-concavity/two-run/open-length.md) · [2](problems/binary-pattern-log-concavity/two-run/eventual-minimum.md)

**Prior work**　The fixed-length profile does not optimize an unrestricted pattern length. [8BitsOneByte 2026 · Ratio peaks, Thms. 1–2](https://github.com/8BitsOneByte/big-descent-ratio-peaks/blob/a79bb76b91f0ff976ac8432b43c02f1814bd0bb6/ratio-peaks.tex) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Prékopa via Saumard & Wellner 2014 · Thm. 3.3](https://arxiv.org/pdf/1404.5886#page=13)

**Assessment · 2026-12-19**　The limiting tie equation at fixed $K,P$ follows by substitution in [01](#limits). The added work classifies feasible ties and controls minimization over growing lengths with rounding corrections. At $l=0$ an interior weight may tend to zero. [Comparison 13](problems/binary-pattern-log-concavity/two-run/review.md#r13)

**Verification**　Unit-range rules, restricted escape and an example. Asymptotic choice analytic. [`OpenThreshold`](problems/binary-pattern-log-concavity/Lean/Patterns/OpenThreshold.lean) · [`StripBox`](problems/binary-pattern-log-concavity/Lean/Patterns/StripBox.lean) · [`OpenEscape`](problems/binary-pattern-log-concavity/Lean/Patterns/OpenEscape.lean) · [`OpenExample`](problems/binary-pattern-log-concavity/Lean/Patterns/OpenExample.lean)

<a name="section-nested"></a>

## Nested patterns and general pattern sets

<a name="nested"></a>

### 56 · Joint counts and skipped thresholds　`C` `D`

For nested thresholds, even with skipped lengths, the joint law of base count and total extra count depends only on orientations and lengths. At least two extras give $\lim G^{(d)}=1$ in positive fixed columns except II at $k=1$, where it is $1+1/(p+1)$ for the first extra parameter $p$. [Proof](problems/binary-pattern-log-concavity/two-run/nested-lean.md) · [2](problems/binary-pattern-log-concavity/two-run/chains.md) · [3](problems/binary-pattern-log-concavity/two-run/pattern-families.md)

**Prior work**　Block marking and run generating functions are available. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [Bassino, Clément & Nicodème 2011 MS · §4.3](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=10)

**Assessment · 2026-12-18**　Nested block counts telescope. The second extra cancels the leading dependence on the weight. At zero weight only exclusion of the first extra matters.

**Verification**　Joint counts and leading terms even for fixed real weights, plus the avoidance reduction. [`NestedTransfer`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedTransfer.lean) · [`NestedLimit`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedLimit.lean) · [`ResZero`](problems/binary-pattern-log-concavity/Lean/Patterns/ResZero.lean) · [`ResAvoid`](problems/binary-pattern-log-concavity/Lean/Patterns/ResAvoid.lean)

<a name="triple"></a>

### 57 · Three patterns, finite attainment　`D` `E`

For $q=3,z=1$, both scales have finite minima. For I at $K=1$ the only minimum is $500025/528529$ at $(29,2)$. The winning score is $\max(2,K)$ except II at 5, III at 4, and IV on the degree scale at 4, where it is $K+1$. [Proof](problems/binary-pattern-log-concavity/two-run/triple-sharp.md) · [2](problems/binary-pattern-log-concavity/two-run/triple-cutoffs.md) · [3](problems/binary-pattern-log-concavity/two-run/triple-phase.md)

**Prior work**　Run counting and general saddle estimates leave the finite minimizer undetermined. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-19**　Column limits alone miss the attained minimum. The proof eliminates competing centers for sixteen choices and gives uniqueness, exceptional columns and the rule for integer lengths. Recounting four representatives through $n=120$ checks the values only. [Comparison 8](problems/binary-pattern-log-concavity/two-run/review.md#r8)

**Verification**　Values at four proposed centers only. Global exclusion and arbitrary cutoffs are analytic with certificates. [`NestedEval`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedEval.lean)

<a name="chains"></a>

### 58 · All unit-weight chains　`B` `D` `E`

For unit-weight chains of $q$ patterns, every finite supported $G^{(d)}>1$ iff $q=1$ or $q\ge4$. When $q\ge4$, $\inf G^{(d)}=1$ and $\inf G=(K+1)/(K+1+d)$. [Proof](problems/binary-pattern-log-concavity/two-run/chains-uniform.md) · [2](problems/binary-pattern-log-concavity/two-run/chains-finite.md) · [3](problems/binary-pattern-log-concavity/two-run/chains-arc.md) · [4](problems/binary-pattern-log-concavity/two-run/chains-bounds.md)

**Prior work**　Run laws and ultra-log-concavity criteria furnish background. They do not by themselves classify overlapping capped runs. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [Johnson, Kontoyiannis & Madiman 2011 · 5.4–5.5](https://arxiv.org/pdf/0912.0581#page=19)

**Assessment · 2026-12-19**　The key direction is the uniform strict finite estimate for $q\ge4$. Short-chain counterexamples give necessity and $q=1$ is elementary. Combining strictness with the column limits gives both infima. The all-length step for $q\ge4$ remains analytic. [Comparison 8](problems/binary-pattern-log-concavity/two-run/review.md#r8)

**Verification**　$q=1$, exclusions for 2 and 3, joint reduction, limits and sharpness conditional on the strict bound. For $q\ge4$ that bound is analytic. [`NestedBase`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedBase.lean) · [`NestedReduction`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedReduction.lean) · [`NestedLimit`](problems/binary-pattern-log-concavity/Lean/Patterns/NestedLimit.lean)

<a name="run-mgf"></a>

### 59 · The concentration corollary　`B`

For $N$ fair tosses let $X=\sum\min(\ell,q)$ over zero runs. For $q=1$ or $q\ge4$, $\mathbb E e^{u(X-\mu)}\le\exp(\mu(e^u-1-u))$ with $\mu=N/2-(N-q)_+/2^{q+1}$. [Proof](problems/binary-pattern-log-concavity/two-run/chains-uniform.md)

**Prior work**　Existing concentration for ultra-log-concave laws supplies this inequality. [Aravinda, Marsiglietti & Melbourne 2021 · Thm. 1.1](https://arxiv.org/pdf/2104.05054#page=2) · [Marsiglietti & Melbourne 2026 v4 · Thm. 2.3](https://arxiv.org/pdf/2205.08293#page=5)

**Assessment · 2026-12-18**　Apply it after the chain classification and the identity $X=N_0-N_{0^{q+1}}$. No converse for the exponential bound is claimed.

**Verification**　Analytic proof.

<a name="overlap"></a>

### 60 · A nonnested counterexample　`C` `D`

For $10,001,011$ at unit weight the first column reverses ordinary log-concavity exactly for $n\ge5$ and has unbounded negative gap. [Proof](problems/binary-pattern-log-concavity/two-run/pattern-families.md) · [2](problems/binary-pattern-log-concavity/two-run/edge-laws.md)

**Prior work**　Joint occurrence enumeration is classical. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Bassino, Clément & Nicodème 2011 MS · §4.3](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=10)

**Assessment · 2026-12-18**　Direct small-column counts give $(b_0,b_1,b_2)=(1,3,3n-4)$ for $n\ge7$. This rules out a naive extension to arbitrary sets.

**Verification**　Full statement. [`Multiple`](problems/binary-pattern-log-concavity/Lean/Patterns/Multiple.lean)

<a name="caps"></a>

### 61 · Weights for high scores and entire rows　`E`

For fixed $q\ge3,z>0$, uniform $G^{(d)}>1$ on all sufficiently high scores holds exactly for $z\le(\sqrt7-1)/2$ at 3, $z<z_4=1.34896834719741984\ldots$ at 4, $z\le3/2$ at $q\ge5$. [Proof](problems/binary-pattern-log-concavity/two-run/weighted-caps.md) · [2](problems/binary-pattern-log-concavity/two-run/chains-uniform.md)

**Prior work**　The run model gives the support and motivates coefficient extraction. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Holst & Konstantopoulos 2014 · Thm. 3](https://arxiv.org/pdf/1407.6831#page=10) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-19**　The four-pattern case has an interior tangency and an excluded endpoint. The other chains have a low-density boundary with an included endpoint. Theorem 2 also resolves orientation exceptions for entire rows. Ordinary strictness eventually holds at every fixed positive weight. [Comparison 12](problems/binary-pattern-log-concavity/two-run/review.md#r12)

**Verification**　Analytic with coefficient and interval certificates.

<a name="cap-window"></a>

### 62 · The four-pattern window　`B` `E`

At $q=4,z=z_4$, after specified low columns the failure count is $2d_i\sqrt n+O(1)$ in orientation $i$. For $n$ uniform on the first $X$ positive integers as $X\to\infty$ the centered count tends to the triangular law of density $(1-\vert x\vert)_+$. [Proof](problems/binary-pattern-log-concavity/two-run/cap-window.md) · [2](problems/binary-pattern-log-concavity/two-run/weighted-caps.md)

**Prior work**　A Gaussian or saddle approximation alone does not determine rounding fluctuations at tangency. [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603)

**Assessment · 2026-12-19**　The additional work locates the real endpoints and half-widths, proves that the critical density is irrational and the four half-widths are rationally independent, and excludes ties by conjugation. The count follows by rounding. For one orientation Weyl’s criterion gives the triangular law from those endpoints. The joint law has a shared phase. [Comparison 12](problems/binary-pattern-log-concavity/two-run/review.md#r12)

**Verification**　Analysis, elimination, directed rounding and exact samples.

<a name="automata"></a>

### 63 · Testing two weighted automata　`B`

Two joint pattern counters with prefix-state dimensions $d,d'$ agree on all terminal-one rows iff they agree through length $d+d'$. [Proof](problems/binary-pattern-log-concavity/two-run/equivalence.md)

**Prior work**　Weighted automata equivalence and finite multivariate pattern counting predate this project. [Kiefer 2020 · Prop. 2.1, Thm. 2.3](https://arxiv.org/pdf/2009.01217#page=4) · [Bassino, Clément & Nicodème 2011 MS · §4.3](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=10)

**Assessment · 2026-12-18**　Apply the linear representation over rational functions to the direct sum, using the final 1 in the output vector.

**Verification**　Analytic proof.

<a name="replacement"></a>

### 64 · Replacing a family of patterns　`B` `E`

There are at most four two-run target candidates. For a fixed $01$ base and a descending target, after the structural tests, $L$ mixed extras need only base counts $1,\ldots,L+1$ for joint equivalence. [Proof](problems/binary-pattern-log-concavity/two-run/equivalence.md) · [2](problems/binary-pattern-log-concavity/two-run/run-criterion.md)

**Prior work**　An automaton bound depends on prefix lengths. [Kiefer 2020 · Prop. 2.1, Thm. 2.3](https://arxiv.org/pdf/2009.01217#page=4) · [Bassino, Clément & Nicodème 2011 MS · §4.3](https://lipn.univ-paris13.fr/~nicodeme/Publications/BaClNi2011.pdf#page=10)

**Assessment · 2026-12-19**　Theorems 2–4 classify the specified structural families. For mixed replacement the substantial step compresses the run states independently of target length. Once compressed, comparison through $L+1$ is finite-dimensional linear algebra. General automaton equivalence alone gives a different bound. [Comparison 17](problems/binary-pattern-log-concavity/two-run/review.md#r17)

**Verification**　Analytic proof.

<a name="column-algorithm"></a>

### 65 · An algorithm for a fixed column　`B` `C`

At rational $z\ge0$, a fixed positive column admits exact sign intervals by residue, a support and attainment test and a rational infimum if nonempty and bounded below, when cyclic zero-score components are simple cycles. [Proof](problems/binary-pattern-log-concavity/two-run/fixed-column.md)

**Prior work**　Polynomial-growth automata and rational generating functions give eventual quasi-polynomials. [Krieger, Rampersad & Shallit 2007 · Lem. 3, Thm. 5](https://arxiv.org/pdf/0711.4990#page=2) · [Kiefer 2020 · Prop. 2.1, Thm. 2.3](https://arxiv.org/pdf/2009.01217#page=4) · [Basu 2014 · §2.1, Thm. 2.1](https://arxiv.org/pdf/1409.1534#page=5)

**Assessment · 2026-12-18**　Apply this to the layered graph and compare the three neighboring counts by polynomial signs. A transition pattern in either group suffices for the graph condition.

**Verification**　Analytic proof.

<a name="edge-laws"></a>

### 66 · How many factorial failures occur　`B` `C` `D` `E`

Let $s=k+e$ with $e=1$ in IV and $e=0$ otherwise. For $d_r<0$ in Theorem 1, the first failure length is $L_k=\kappa C_r^2/|d_r|+O_{p,z}(k^2)$. One extra with $0<z\le1$ gives $\log n/(2\log R)+O(1)$ factorial failures with $R$ as in Theorem 1. For fixed $z\ge0$, at least two distinct same-direction extras and positive $d$ of Theorem 2, $G^{(e)}=1+\kappa s/n+O(s(s+1)/n^2)$ uniformly on $4\le s\le\eta n$ for some $\eta>0$. [Proof](problems/binary-pattern-log-concavity/two-run/edge-laws.md) · [2](problems/binary-pattern-log-concavity/two-run/edge-expansion.md) · [3](problems/binary-pattern-log-concavity/two-run/triple-phase.md)

**Prior work**　Large-power estimates already allow fixed shifts and saddle radii tending to zero. For the original binary row, (9) gives a log-curvature error bound of $O(k^{-2})$ when $k$ is logarithmic. This is too coarse to decide the factorial sign. [De Angelis 2003 · Prop. 1](https://vdeangel.xula.edu/Publications/asy.pdf#page=6) · [Thms. 2–3](https://vdeangel.xula.edu/Publications/asy.pdf#page=12) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge) ·[FlareZ123/sniper 2026 · Agent 4 (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603)

**Assessment · 2026-12-19**　The uniform expansion adapts Proposition 1 with a second term. The adjacent-ratio recurrence gives a separate proof. The increment is the controlled error in the first-failure length and explicit $\kappa$ for multiple patterns. Single crossing and geometric growth on one parity give the logarithmic count. For $\kappa<0$ the expansion implies linearly many failures. [Comparison 14](problems/binary-pattern-log-concavity/two-run/review.md#r14)

**Verification**　Analytic proofs and rational checks. Finite tests do not prove uniformity.

<a name="periodicity"></a>

### 67 · Symbol periods and residue classes　`A` `C`

In the nondegenerate interior, a primitive counting matrix has finitely many dominant phases. Conditioning on score modulo the symbol period gives class amplitudes. [Proof](problems/binary-pattern-log-concavity/two-run/bulk-laws.md)

**Prior work**　Bertoni et al. give the spectral period test and residue factors in their local limit. Goldwurm–Vignati analyze primitive models under tilting. [Bertoni, Choffrut, Goldwurm & Lonati 2006 · Thms. 10, 15 (19)](https://lonati.di.unimi.it/lavori/tocs05.pdf#page=19) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-18**　The spectral test applies to the tilted matrix. A higher-order comparison is needed when the leading amplitudes agree.

**Verification**　Analytic proof.

<a name="bulk"></a>

### 68 · Interior densities and the divisibility test　`C` `E`

Eventual absence of holes and strict log-concavity on every compact interior density interval are equivalent to equal amplitudes for all $t>0$. Then $G^{(e)}=\alpha/V(\alpha)+O(1/n)$ there. With unit weights and period $d>1$ it suffices to test $(1+\cdots+t^{d-1})^{D+1}\mid B_{n_*}(t)$ with Theorem 2's $D,n_*$. [Proof](problems/binary-pattern-log-concavity/two-run/bulk-laws.md)

**Prior work**　The leading Gaussian law does not resolve a difference of relative order $1/n$. [Bertoni, Choffrut, Goldwurm & Lonati 2006 · Thms. 10, 15 (19)](https://lonati.di.unimi.it/lavori/tocs05.pdf#page=19) · [Goldwurm & Vignati 2023 · Thms. 2–3](https://arxiv.org/pdf/2306.07877#page=10) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-19**　The Kabluchko–Marynych–Sulzbach Edgeworth expansion applies after verifying the phase cancellation for all tilts. It gives the balanced interior ratio. Separate residue classes explain reversals or missing scores in the unbalanced case. The distinct finite step is the one-row test with $D=N((N-1)E+I)$ and $n_*=L+L(D+1)$ in Theorem 2. No conclusion at support edges follows. [Comparison 4](problems/binary-pattern-log-concavity/two-run/review.md#r4)

**Verification**　Analytic proof.

<a name="section-sums"></a>

## Independent scores and their sum

<a name="trim"></a>

### 69 · Trimming each summand　`B` `D`

For $m$ Fibonacci components scored separately with each score at least $d$, the sharp constant over variable $m$ and total score above $md$ is $1-j/F_{j+3}^2$ with $j$ first odd above $d$. For $d=0$ each fixed $m\ge1$ gives $8/9$. [Proof](problems/binary-pattern-log-concavity/two-run/convolution-lean.md) · [2](problems/binary-pattern-log-concavity/two-run/convolution.md)

**Prior work**　Classical convolution preservation is a precursor. Here the direct inputs are the project's sharp bound and shifted theorem. [Wang & Yeh 2007 · 2.4(iii), 2.5, 3.4, 3.6](https://arxiv.org/pdf/math/0504164v7#page=6) · [Liggett via Gurvits 2008 · Thm. 1.1](https://arxiv.org/pdf/0804.1181#page=1)

**Assessment · 2026-12-18**　Mixed length-three types preserve a valid common $c\in[0,1]$ with shifts added. Trimming only the total differs. Three length-400 words at score four give $G<436/441$.

**Verification**　Full statement. [`ConvFibonacci`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvFibonacci.lean) · [`WeightedMixtures`](problems/binary-pattern-log-concavity/Lean/Patterns/WeightedMixtures.lean) · [`ConvWitness`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvWitness.lean)

<a name="sums"></a>

### 70 · Fibonacci total-score optimization　`E`

For Fibonacci scores with unrestricted positive component count and lengths, total cutoff $K$ gives $C_K^\Sigma=\gamma_*+b_*/K+O(K^{-2})$, $\gamma_*=0.97277777728\ldots,\ b_*=-0.01340374631\ldots$. [Proof](problems/binary-pattern-log-concavity/two-run/sums.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-analytic.md) · [3](problems/binary-pattern-log-concavity/two-run/sums-rounding.md) · [4](problems/binary-pattern-log-concavity/two-run/sums-variance.md)

**Prior work**　Binomial sums evaluate coefficients. A saddle approximation treats a specified product. [Adegoke 2025 · §2, Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**Assessment · 2026-12-19**　Optimizing a specified large power predicts the leading constant. The remaining uniform problem permits unboundedly many unequal lengths. Eventually only total score $K$ and the two roundings around $K/\mu_*+\eta$ in (2) matter. Equal lengths tending to infinity approach the bound. No effective starting cutoff is given. [Comparison 10](problems/binary-pattern-log-concavity/two-run/review.md#r10)

**Verification**　Only the finite counterexample above. Asymptotic optimization analytic. [`ConvWitness`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvWitness.lean)

<a name="mixed-sums"></a>

### 71 · A finite choice of types　`B` `E`

For a fixed finite menu of types with $0<z\le1$, without individual tilts, $\lim C_K^\Sigma=1/\max_i\sup_{y>0}h_i(y)$, where $h_i$ is the variance-to-mean ratio for $W_i$ in §2. [Proof](problems/binary-pattern-log-concavity/two-run/sums.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-variance.md) · [3](problems/binary-pattern-log-concavity/two-run/sums-ties.md) · [4](problems/binary-pattern-log-concavity/two-run/sums-four.md)

**Prior work**　A saddle calculation relates a fixed power to its variance. [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-19**　At a common tilt the total variance-to-mean ratio is the mean-weighted average of the individual ratios. The additional work is uniformity over counts, lengths, types, ties and endpoints. Independent tilts give the same limit when all individual infima are positive. A near point mass gives the zero and negative cases, with every cutoff value respectively zero and $-\infty$. [Comparison 10](problems/binary-pattern-log-concavity/two-run/review.md#r10)

**Verification**　Analytic proof.

<a name="even-sums"></a>

### 72 · The second orientation and parity　`E`

With only II and a fixed finite menu, every large total cutoff is governed by one factor at the first retained even score. At large odd scores the infimum is 1 unless a type has $p=1,z>3/4$, when it is the two-equal-factor value in (30). [Proof](problems/binary-pattern-log-concavity/two-run/sums-even.md) · [2](problems/binary-pattern-log-concavity/two-run/sums.md)

**Prior work**　A two-factor identity alone does not optimize the number of factors. [Adegoke 2025 · §2, Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603)

**Assessment · 2026-12-19**　The first retained even score and the exact large odd-score alternative must hold uniformly over repetitions, positive tilts and lengths. Distinguishing the equal-length pair for $p=1,z>3/4$ from the value 1 requires control beyond the common leading term. [Comparison 10](problems/binary-pattern-log-concavity/two-run/review.md#r10)

**Verification**　Analytic proof.

<a name="two-ii"></a>

### 73 · Two equal words in II　`B` `D` `E`

For two equal-length II factors of common $p,z$, fixed-column limits fall below 1 for every sufficiently large odd score iff $4z>3p^2$. For $p=z=1$, the first reversed lengths in columns 7 and 9 are 246127 and 178726. [Proof](problems/binary-pattern-log-concavity/two-run/sums-critical.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-even.md)

**Prior work**　Classical binomial convolutions and fixed-column limits give the exponential sum. [Adegoke 2025 · §2, Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**Assessment · 2026-12-19**　Comparing three exponential bases already yields $4z=3p^2$ for the asymptotic boundary. Ordering the column roots, proving persistence and locating finite reversals require more. Exact binomial sums check the signs on both sides of the two displayed switches. [Comparison 15](problems/binary-pattern-log-concavity/two-run/review.md#r15)

**Verification**　Full statement. [`ConvDownLimit`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvDownLimit.lean) · [`ConvDownUnit`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvDownUnit.lean) · [`ConvDownWords`](problems/binary-pattern-log-concavity/Lean/Patterns/ConvDownWords.lean)

<a name="budget"></a>

### 74 · A budget on the number of summands　`B` `E`

With at most $M$ factors from a fixed finite menu, the leading value uniformly in $M$ is $[1+(M/K)F(K/M)]^{-1}+O(K^{-1})$ with the concave envelope in (25). For one type I or III, large $K$ needs equal lengths or one longer. [Proof](problems/binary-pattern-log-concavity/two-run/sums-budget.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-budget-proof.md) · [3](problems/binary-pattern-log-concavity/two-run/sums-budget-series.md)

**Prior work**　The cited coefficient estimates do not perform the budget optimization. [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-19**　In the continuous relaxation with one mean constraint the concave envelope uses at most two points on a boundary segment. Recovering at most $M$ integer summands, uniform error, optimizer shapes and the $\sqrt M$ switch corrections takes additional work. [Comparison 15](problems/binary-pattern-log-concavity/two-run/review.md#r15)

**Verification**　Analytic estimates, rational intervals and symbolic expansion.

<a name="iv-budget"></a>

### 75 · Budgets including IV　`E`

For a fixed finite menu including IV and all large $K$, $M\ge3$ needs only an equal-length limit of the maximizing IV type in (37). Two factors may require distinct types. [Proof](problems/binary-pattern-log-concavity/two-run/sums-budget-iv.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-budget-pair.md)

**Prior work**　A single series power excludes unequal factors by construction. [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [De Angelis 2003 · Thms. 1–2](https://vdeangel.xula.edu/Publications/asy.pdf#page=9)

**Assessment · 2026-12-19**　The dichotomy between two words and $M\ge3$ requires comparing endpoint terms. At $p=1$ with weights $44/49,161/256$ the mixture wins for sufficiently large even cutoffs and its length ratio tends to $7/8$. Continuous optimization of one mean alone does not decide this. [Comparison 15](problems/binary-pattern-log-concavity/two-run/review.md#r15)

**Verification**　Analytic proof and rational checks over length ratios.

<a name="fixed-sums"></a>

### 76 · Prescribed length proportions　`B` `E`

Fix component types, lengths $s_i n$ with $s_i\in\mathbb N_{>0}$ and positive tilts. If $b$ counts IV terms and $g_k$ is the limiting shifted gap, for all sufficiently large $K$ one has $\inf_{n\ge1,k\ge K}G^{(b)}=\min(1,g_K,g_{K+1})$. [Proof](problems/binary-pattern-log-concavity/two-run/sums-fixed.md) · [2](problems/binary-pattern-log-concavity/two-run/sums-variance.md)

**Prior work**　Exponentials encode the parity effect. They do not themselves compare all finite centers. [Adegoke 2025 · §2, Thm. 2.1](https://arxiv.org/pdf/2507.04179#page=8) · [Flajolet & Sedgewick 2009 · VIII.8](https://algo.inria.fr/flajolet/Publications/book.pdf#page=603) · [FlareZ123/sniper 2026 · Agent 4, Lower edge](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

**Assessment · 2026-12-19**　Binomial transforms give the finite exponential sum for a fixed combination. The increment is the exact large-cutoff formula, strict finite-row control and unique turnover in each adverse large column. The logarithmic count follows from the crossing lengths in (22)–(27). [Comparison 15](problems/binary-pattern-log-concavity/two-run/review.md#r15)

**Verification**　Analytic proof.

<a name="parity"></a>

### 77 · Two transition counts　`B` `C` `D` `E`

For two words counting $01$ or $10$ separately, the sharp constants (1)–(2) come from score $K$ and increase strictly to 2. At $K=1$ they are $4/3,5/4,6/5$ respectively for zero, one or two $10$ scores. [Proof](problems/binary-pattern-log-concavity/two-run/parity.md)

**Prior work**　Run counting, real-rooted sections and the scalar hyperbolic equation have separate precedents. [Inoue & Aki 2005 · 2.2, 2.3, (2.8)](https://www.ism.ac.jp/editsec/aism/pdf/057_2_0353.pdf#page=4) · [Brändén 2014 · §1, after Thm. 1.3](https://arxiv.org/pdf/1410.6601#page=4) · [Reeb & Wolf 2015 · Rem. 9](https://arxiv.org/pdf/1304.0036#page=8)

**Assessment · 2026-12-19**　The fixed-column reduction follows from [30](#tilts) or two one-sided convex-order comparisons as derived here. The three first-column values then follow by optimization. The remaining steps exclude all later scores, prove strict increase and classify every approaching ratio and rate. For one of each type at cutoff 1 the ratio of $01$ to $10$ lengths tends to $1/\sqrt5$. [Comparison 15](problems/binary-pattern-log-concavity/two-run/review.md#r15)

**Verification**　Full statement. [`ParityWords`](problems/binary-pattern-log-concavity/Lean/Patterns/ParityWords.lean) · [`ParityCutoff`](problems/binary-pattern-log-concavity/Lean/Patterns/ParityCutoff.lean) · [`ParityRigidity`](problems/binary-pattern-log-concavity/Lean/Patterns/ParityRigidity.lean) · [`ParityRate`](problems/binary-pattern-log-concavity/Lean/Patterns/ParityRate.lean)
