<a name="solved-math-problems"></a>

# Sharp constants for binary pattern counts at every cutoff (Ronova theorem)

**English** · [简体中文](README.zh-CN.md) · [Results and Lean coverage (中文)](problems/binary-pattern-log-concavity/RESULTS.md)

Let $b_{n,k}$ count length-$n$ binary words ending in $1$ with exactly $k$ occurrences of the consecutive patterns $10$ and $011$ in total, allowing overlaps. The support ends at $d_n=\lfloor(2n-2)/3\rfloor$. The Ronova theorem gives the best uniform lower bound for the scaled log-concavity gap when only indices $k\ge r$ are retained.

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)>C_r,\qquad C_r=1-\frac{j}{F_{j+3}^2}.
$$

For each positive integer $r$, let $j$ be the smallest odd integer at least $r$, and let $F_0=0$, $F_1=1$ be the initial Fibonacci numbers. The inequality is strict for every finite $n\ge1$ and $r\le k\le d_n$. Fixing $k=j$ and letting $n$ tend to infinity gives the infimum $C_r$. Only this column can approach it. At every positive even index, $G_{n,k}>1$.

| Cutoff $r$ | Best constant $C_r$ | Column approaching it |
| --- | --- | --- |
| $1$ | $8/9$ | $k=1$ |
| $2$ or $3$ | $61/64$ | $k=3$ |
| $4$ or $5$ | $436/441$ | $k=5$ |

The earlier fixed-column asymptotic formula gives the upper bound on $C_r$ for each cutoff. Version 0.3.4 proves the matching strict lower bound over all admissible indices at every finite length. [Proof for all cutoffs](problems/binary-pattern-log-concavity/proof.en.md#all-cutoffs) · [Earlier fixed-column formula](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md#lower-edge)

## Proof and formalization

The proof separates the change in two directions of a binomial array. Newton's inequalities control consecutive entries in a row. A weighted Cassini inequality controls the other direction and explains the stronger even-index bound. Starting from pattern occurrences in the word, Lean proves the strict bound for every positive cutoff, convergence in its first odd column and the resulting infimum. The formula also has an analytic proof and exact integer checks at all 13,200 positive support indices through $n=200$ and all 332,667 through $n=1000$. The accompanying tiling proof recovers the earlier sharp bounds from a tiling recursion. [English proof](problems/binary-pattern-log-concavity/proof.en.md) · [Tiling proof](problems/binary-pattern-log-concavity/tiling-proof.md) · [Formalized cutoff theorem](problems/binary-pattern-log-concavity/Lean/Patterns/CutoffOptimal.lean) · [Paper (PDF)](https://github.com/sunke251127-debug/solved-math-problems/releases/download/v0.3.4/binary-pattern-log-concavity.pdf)

The weighted Cassini lemma follows by combining the coefficient sign change proved by Johnson, Kontoyiannis and Madiman in 2008 with the classical polynomial Cassini identity. We use it to control the gap at odd indices. [2008 preprint, Eq. (32) and proof of Lemma 4.3](https://arxiv.org/pdf/0805.4112v1#page=19)

## Extension to two-run factors

For $10$ paired with $0^a1^b$ at any positive exponents, the [sharp column and cutoff bounds](problems/binary-pattern-log-concavity/two-run/uniform.md) depend only on $a+b$. [Lean proves the finite inequality and the infimum](problems/binary-pattern-log-concavity/Lean/Patterns/StripOriginal.lean) from overlapping counts for every length. At extra length five the first two distinct constants are $166/169$ and $20155/20164$.

## Multiple patterns and weights

The [extension guide](problems/binary-pattern-log-concavity/two-run/README.md) covers $10$ or $01$ paired with either orientation of a two-run extra of length at least three. For each real hit weight $z\in[0,1]$ and positive cutoff $K$, [Lean proves](problems/binary-pattern-log-concavity/Lean/Patterns/StripFamily.lean) the sharp constant is the smaller of two column limits at $K$ and $K+1$. Across all orientations and extra lengths at least four, the common bound $G>1/3$ is sharp. [Only two pairs](problems/binary-pattern-log-concavity/Lean/Patterns/StripRows.lean) admit ordinary reversals, $10$ with $100$ or $110$. These require $z>1/2$ and score one. At unit weight the first reversal occurs at length 9.

[When a finite length gives the sharp gap](problems/binary-pattern-log-concavity/two-run/density.md). For a fixed positive weight and sufficiently large cutoff, extra lengths through 15 always reduce to two fixed-column limits. From length 16 on, a large enough weight makes a finite word length in the first retained column decisive. Length 57 has the lowest critical weight. Lean proves the length boundary for the logarithmic derivatives of the limiting series ratio. The finite minimizer uses analytic estimates and integer certificates.

[How much weight can a hit carry?](problems/binary-pattern-log-concavity/two-run/activity.md) Fix any target $0\le\eta<1$ and require $G>\eta$ for all lengths and scores above or at $K$. For each fixed extra length and orientation, the supremum of admissible weights can grow linearly, grow on the scale $K^2/\log^2 K$, or converge to a finite value. At extra length four, weight 5220 and $K=256$, all column limits exceed 0.18 but each orientation has a strict reversal at length 701. The threshold theorem uses analytic estimates. The example uses exact integers.

For [arbitrary positive weights](problems/binary-pattern-log-concavity/two-run/positive-pairs.md), minimizing the fixed-column limits can require the fourth retained column. For example, at $10,011$ with weight 20 on each $011$, column 4 beats columns 1 to 3. At weight 2 the sharp infimum is 1 at every positive cutoff and is strict at every finite position.

Adding a third factor can change the nature of the bound. For $10,011,0111$ the [sharp minimum](problems/binary-pattern-log-concavity/two-run/triple-sharp.md) is $500025/528529$, attained only at $n=29,k=2$. For $10,001,011$ the gap is [unbounded below](problems/binary-pattern-log-concavity/Lean/Patterns/Multiple.lean). The [general criterion](problems/binary-pattern-log-concavity/two-run/bulk-laws.md) addresses densities away from both edges. Lean checks the [finite values at the triple minimizers](problems/binary-pattern-log-concavity/Lean/Patterns/NestedEval.lean). The global lower bounds for triples and the general criterion use written proofs with exact checks.

At unit weight, for $10,011,0111,01111,\ldots,01^q$ with $q\ge4$, every supported positive column has $G>1$. The sharp infimum is 1 at every positive cutoff. The [all-length classification](problems/binary-pattern-log-concavity/two-run/chains-uniform.md) covers four orientations with consecutive nested thresholds. [Lean proves](problems/binary-pattern-log-concavity/two-run/nested-lean.md) the counting identities, support, fixed-column limits and the obstruction to a larger bound. The strict finite inequality uses exact integer and interval certificates outside Lean.

With [positive extra-hit weights](problems/binary-pattern-log-concavity/two-run/weighted-caps.md), the chain of four patterns has a [critical weight](problems/binary-pattern-log-concavity/two-run/cap-window.md) of approximately 1.3489683472. An interval of order $\sqrt n$ then fails the factorial comparison, with a triangular limiting law for its centered size. The proof uses asymptotic analysis and exact certificates.

When words are scored independently, a [convolution theorem](problems/binary-pattern-log-concavity/two-run/convolution.md) with a [Lean proof](problems/binary-pattern-log-concavity/two-run/convolution-lean.md) preserves their common scaled lower bound in $[0,1]$. For any fixed positive number of Fibonacci words, [the best constant is $8/9$](problems/binary-pattern-log-concavity/Lean/Patterns/ConvFibonacci.lean) when all scores are allowed. Imposing a cutoff only on the **sum** produces a new limit. As the cutoff increases with the number of words unrestricted, the [best constant](problems/binary-pattern-log-concavity/two-run/sums.md) tends to $0.97277777728\ldots$. For sufficiently large cutoffs $K$, two powers of the Fibonacci exponential generating function suffice to compute the infimum. There is no explicit starting $K$ yet.

For $01$ paired with $100$ or $110$, one word has $G>1$ at every positive odd score. With two equal lengths the first limiting violation occurs at score 7. The [Lean proof](problems/binary-pattern-log-concavity/two-run/sums-critical.md) establishes the sharp weight threshold $3/4$ and the exact finite switches at lengths 246127 and 178726 for scores 7 and 9. [Fixed mixtures](problems/binary-pattern-log-concavity/two-run/sums-fixed.md) and [unrestricted sums of such pairs](problems/binary-pattern-log-concavity/two-run/sums-even.md) have separate large-cutoff formulas.

A [local convolution inequality](problems/binary-pattern-log-concavity/two-run/local-convolution.md) also applies to arbitrary nonnegative rows with interval support. A [sharp consequence](problems/binary-pattern-log-concavity/two-run/power-convolution.md) is that log-concavity after dividing a row of capacity $M$ by $\binom Mi^\alpha$ is preserved by convolution for all inputs exactly when $0\le\alpha\le1$. [Lean proves both directions](problems/binary-pattern-log-concavity/Lean/Patterns/ConvPowerRange.lean).

## Relation to earlier work

The 2024 generating function of Elizalde, Rivera Jr. and Zhuang already implies the $k=1$ limit and rules out constants greater than $8/9$ when $r=1$. Their bijection transfers our quantitative bound to big descents in permutations avoiding both $123$ and $132$. In September 2026, Xiaojian Zeng obtained a sharp factor of $2$ in a conditional inequality for two free event positions. [Elizalde, Rivera Jr. and Zhuang, Theorem 3.5 and Lemma 3.6](https://arxiv.org/html/2408.15111v1#S3.SS3) · [Zeng's manuscript](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex)

On 1 December 2026, FlareZ123/sniper gave the support, the binomial sum and strict log-concavity at every interior index. For all sufficiently large lengths, its endpoint and uniform asymptotic formulas imply the $8/9$ bound. For $k\ge2$, the same argument gives the eventual $61/64$ bound after expanding the third column to determine the sign of the error. The result proved here covers every length, including all possible finite exceptions. The linked tiling proof identifies the additional estimates needed to recover that result from the earlier recursion. [Strict log-concavity and the tiling recursion](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [Endpoint formulas](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md) · [Uniform asymptotic estimate, Eq. (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

Among the public sources examined through 7 December 2026, we found no proof stating the sharp $8/9$ inequality for every length and positive support index that predates this project’s v0.2.0 release. [First project release with the sharp bound](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.2.0)

[Reproduction instructions](problems/binary-pattern-log-concavity/README.md) · [Citation metadata](CITATION.cff)

I just let AI have a go at this. It said the proofs for $8/9$ and $61/64$ passed Lean’s checks, so I turned them in. If you spot any mistakes, please let me know! I made up the theorem names on a whim, so go easy on me ヽ(*≧ω≦)ﾉ
