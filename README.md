<a name="solved-math-problems"></a>

# The optimal uniform constant for binary pattern counts is 8/9 (Ronova theorem)

**English** · [简体中文](README.zh-CN.md)

Let $b_{n,k}$ count the binary words of length $n\ge1$ that end in $1$ and contain exactly $k$ occurrences of $10$ and $011$ in total. Occurrences may overlap. Set $d_n=\lfloor(2n-2)/3\rfloor$.

**Theorem.** For a real constant $C$, the following inequality holds for every $n\ge1$ and every $1\le k\le d_n$ if and only if $C\le8/9$.

```math
b_{n,k}^{\,2}-b_{n,k-1}b_{n,k+1}>\frac{C}{k+1}\,b_{n,k}^{\,2}.
```

The optimal uniform constant is $8/9$. The case $k=1$ shows why it is sharp. As $n\to\infty$, the scaled gap $2(b_{n,1}^2-b_{n,0}b_{n,2})/b_{n,1}^2$ tends to $8/9$. The coefficients are positive exactly for $0\le k\le d_n$. For $k\ge1$, equality in the ordinary log-concavity inequality holds exactly when $k>d_n$. [English proof](problems/binary-pattern-log-concavity/proof.en.md) · [Lean proof](problems/binary-pattern-log-concavity/Lean/Patterns/Optimal.lean) · [Theorem and proof in Chinese](problems/binary-pattern-log-concavity/main-theorem.md)

**Corollary for big descents.** The statistic-preserving bijection of Elizalde, Rivera Jr., and Zhuang transfers the same bound to permutations avoiding both $123$ and $132$, counted by their number of big descents. In particular, these counts are log-concave, as Conjecture 4.6 predicts for this class. [Original paper, Lemma 3.6, Theorem 3.8, and Conjecture 4.6](https://doi.org/10.1007/s00026-026-00805-1)

## Earlier results

On December 1, 2026, FlareZ123/sniper gave the positive support and proved strict log-concavity in its interior. Their fixed-index coefficient asymptotics also give the $k=1$ limit of $8/9$, ruling out every larger constant. This repository proves that $C=8/9$ satisfies the strict inequality at every length and every positive index in the support. [Earlier proof of strict log-concavity](https://github.com/FlareZ123/sniper/blob/76f7a25d8d44fad282408a9b6483424069c1fff0/problems/erz-big-descents/im-results/exceptional-lc-tiling-agent14.md) · [Fixed-index asymptotics](https://github.com/FlareZ123/sniper/blob/3d562aaa807a0b89c119c58796b32be65540994b/problems/erz-big-descents/im-results/exceptional-lc-agent4.md)

[Reproduction instructions and integer checks](problems/binary-pattern-log-concavity/README.md) · [Citation metadata](CITATION.cff)

I just let AI have a go at this. It said the proofs passed Lean’s checks, so I turned them in. If you spot any mistakes, please let me know! I made up the theorem names on a whim, so go easy on me ヽ(*≧ω≦)ﾉ
