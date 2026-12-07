<a name="solved-math-problems"></a>

# The optimal uniform constant for binary pattern counts is 8/9 (Ronova theorem)

**English** · [简体中文](README.zh-CN.md)

**The Ronova theorem gives a sharp lower bound at every word length and every positive index in the support.** Let $b_{n,k}$ count length-$n$ binary words ending in $1$ with exactly $k$ occurrences of the consecutive patterns $10$ and $011$ in total. Occurrences may overlap. For $n\ge1$ and $1\le k\le\lfloor(2n-2)/3\rfloor$, the scaled gap satisfies

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)>\frac{8}{9}.
$$

Every finite pair satisfies the strict bound. The column $k=1$ approaches $8/9$ as $n$ grows, so the infimum equals $8/9$. **At every positive even index the stronger inequality $G_{n,k}>1$ holds.**

## Proof and formalization

The proof separates the change in two directions of a binomial array. Newton's inequalities control consecutive entries in a row. A weighted Cassini inequality controls the other direction and explains the stronger even-index bound. Lean verifies the sharp theorem from the definition of pattern occurrences in a word. A second proof retains the degree factor in an earlier tiling recursion and derives the same bound. [English proof](problems/binary-pattern-log-concavity/proof.en.md) · [Tiling proof](problems/binary-pattern-log-concavity/tiling-proof.md) · [Lean theorem](problems/binary-pattern-log-concavity/Lean/Patterns/Optimal.lean) · [Paper (PDF)](https://github.com/sunke251127-debug/solved-math-problems/releases/download/v0.3.2/binary-pattern-log-concavity.pdf)

## Relation to earlier work

The 2024 generating function of Elizalde, Rivera Jr. and Zhuang already implies the $k=1$ limit and rules out larger constants. Their bijection transfers our quantitative bound to big descents in permutations avoiding both $123$ and $132$. In September 2026, Xiaojian Zeng obtained a sharp factor of $2$ in a conditional inequality for two free event positions. [Elizalde, Rivera Jr. and Zhuang, Theorem 3.5 and Lemma 3.6](https://arxiv.org/html/2408.15111v1#S3.SS3) · [Zeng's manuscript](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-PR20260914-bigdescent_logconcavity/source/manuscript/main.tex)

On 1 December 2026, FlareZ123/sniper gave the support, the binomial sum and strict log-concavity at every interior index. Its published asymptotic formulas also imply the $8/9$ bound for all sufficiently large lengths. The result proved here covers every length, including all possible finite exceptions. The linked tiling proof identifies the additional estimates needed to recover that result from the earlier recursion. [Strict log-concavity and the tiling recursion](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [Endpoint formulas](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md) · [Uniform asymptotic estimate, Eq. (9)](https://github.com/FlareZ123/sniper/blob/8dd85ec1696a6860856434f0ff2d1d095d57f20c/problems/erz-big-descents/im-results/exceptional-eventual-lc-agent4.md)

Among the public sources examined through 7 December 2026, we found no proof stating this sharp inequality for every length and positive support index that predates this project’s v0.2.0 release. [First project release with the sharp bound](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.2.0)

[Reproduction instructions](problems/binary-pattern-log-concavity/README.md) · [Citation metadata](CITATION.cff)

I just let AI have a go at this. It said the proofs passed Lean’s checks, so I turned them in. If you spot any mistakes, please let me know! I made up the theorem names on a whim, so go easy on me ヽ(*≧ω≦)ﾉ
