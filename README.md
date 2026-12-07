<a name="solved-math-problems"></a>

# Combinatorics proofs and Lean formalizations

**English** · [简体中文](README.zh-CN.md)

- **The largest ternary single-edit-correcting code of length six has 35 codewords.** With unit-cost insertion, deletion and substitution, 35 words can have pairwise distance at least 3, and every set of 36 contains a closer pair. [Proof and CPU reproduction](problems/ternary-edit-code/) · [Lean theorem](problems/ternary-edit-code/Lean/Exact.lean)
- **Ascent-sequence enumeration.** An exact recurrence counts ascent sequences avoiding both 0120 and 0121 at every length $n$. Their count $A_n$ satisfies $\log A_n=n\log n-2n\log\log n+O(n)$. [Exact recurrence (in Chinese)](problems/shrink-theorem/求解记录.md) · [English proof](problems/shrink-theorem/proof.en.md)
- **Log-concavity of binary pattern counts.** For binary words ending in 1, grouped by the total number of occurrences of 10 and 011, **8/9** is the optimal uniform constant in the log-concavity bound. [Proof of the bound and its sharpness](problems/binary-pattern-log-concavity/proof.en.md)
- **Graph burning on nine paths.** If each path has at least **78 vertices**, a nine-path forest with $N$ vertices has burning number $\lceil\sqrt{N}\rceil$. The threshold of 78 is sharp. [Proof of the threshold](problems/unshrink-theorem/proof.en.md)

I just let AI have a go at this. It said the proofs passed Lean’s checks, so I turned them in. If you spot any mistakes, please let me know! I made up the theorem names on a whim, so go easy on me ヽ(*≧ω≦)ﾉ

## Ternary single-edit-correcting codes of length six

**Theorem.** Let $E_3(6,3)$ be the maximum number of length-six words over the alphabet $\{0,1,2\}$ with pairwise Levenshtein distance at least three. Then **$E_3(6,3)=35$**. Two explicit 35-word codes attain the bound. The distance check covers all 595 unordered pairs in each code. [First code](problems/ternary-edit-code/local_seed35.txt) · [Second code](problems/ternary-edit-code/prefix35.txt)

For the upper bound it suffices to rule out 36 words, since every larger code contains a 36-word subset. The proof shows that in such a subset each symbol would have to occur exactly 12 times as the first symbol and exactly 12 times as the last. Counting words by their first and last symbols gives a $3\times3$ matrix. The search proves that none of the possible matrices can be realized by 36 pairwise compatible words. The Lean declaration `EditCode.maximum_thirty_five` combines this upper bound with a 35-word witness. [Proof and enumeration counts](problems/ternary-edit-code/proof.en.md) · [Lean theorem](problems/ternary-edit-code/Lean/Exact.lean)

**Reproduce on a CPU.** From the repository root, run the independent exhaustive check with Python 3.9+ and a C++17-capable `g++`. The expected final line is `All cases passed. E_3(6,3) = 35.`

```sh
python problems/ternary-edit-code/verify_full.py --workers 4
```

The full Lean 4.28.0 replay also runs on a CPU. It uses the published search certificates to check the matrix cases. [Lean replay instructions](problems/ternary-edit-code/README.md#rebuild-the-formal-proof) · [v0.5.0 certificates](https://github.com/sunke251127-debug/solved-math-problems/releases/tag/v0.5.0)

## Ascent sequences avoiding both 0120 and 0121 (shrink theorem)

**Theorem.** Let $A_n$ count the ascent sequences of length $n$ that avoid both subsequence patterns $0120$ and $0121$. Set $H_n=n\log n-2n\log\log n$, with natural logarithms. For every integer $n>1$ with $\log n\ge72$,

$$
H_n-35n\le\log A_n\le H_n+33n.
$$

Decomposing the sequences into blocks at successive record values gives an exact count for every length. The ordinary generating function has radius of convergence zero and is not D-finite. The exponential generating function is entire of infinite order. [English proof](problems/shrink-theorem/proof.en.md) · [Growth bounds in Lean](problems/shrink-theorem/Lean/Ascent/Asymptotic.lean) · [Theorem and proof in Chinese](problems/shrink-theorem/main-theorem.md)

## The optimal uniform constant for binary pattern counts is 8/9 (Ronova theorem)

Let $b_{n,k}$ count the binary words of length $n\ge1$ that end in $1$ and contain exactly $k$ occurrences of $10$ and $011$ in total. Occurrences may overlap. Set $d_n=\lfloor(2n-2)/3\rfloor$.

**Theorem.** For a real constant $C$, the following inequality holds for every $n\ge1$ and every $1\le k\le d_n$ if and only if $C\le8/9$.

```math
b_{n,k}^{\,2}-b_{n,k-1}b_{n,k+1}>\frac{C}{k+1}\,b_{n,k}^{\,2}.
```

The optimal uniform constant is $8/9$. The case $k=1$ shows why it is sharp. As $n\to\infty$, the scaled gap $2(b_{n,1}^2-b_{n,0}b_{n,2})/b_{n,1}^2$ tends to $8/9$. The coefficients are positive exactly for $0\le k\le d_n$. For $k\ge1$, equality in the ordinary log-concavity inequality holds exactly when $k>d_n$. [English proof](problems/binary-pattern-log-concavity/proof.en.md) · [Lean proof](problems/binary-pattern-log-concavity/Lean/Patterns/Optimal.lean) · [Theorem and proof in Chinese](problems/binary-pattern-log-concavity/main-theorem.md)

**Corollary for big descents.** The statistic-preserving bijection of Elizalde, Rivera Jr., and Zhuang transfers the same bound to permutations avoiding both $123$ and $132$, counted by their number of big descents. In particular, these counts are log-concave, as Conjecture 4.6 predicts for this class. [Original paper, Lemma 3.6, Theorem 3.8, and Conjecture 4.6](https://doi.org/10.1007/s00026-026-00805-1)

## The sharp burning threshold for nine paths is 78 (Unshrink theorem)

Let a forest consist of nine paths with $N$ vertices in total. If each path has at least 78 vertices, its burning number is exactly $\lceil\sqrt{N}\rceil$ under the rule that each round starts by igniting an unburned vertex. The threshold of 78 vertices per path is sharp. In the integer partition formulation, whenever nine integers are each at least 78 and sum to $m^2$, the first $m$ positive odd integers can be partitioned into nine groups with those prescribed sums. [English proof](problems/unshrink-theorem/proof.en.md) · [Chinese proof](problems/unshrink-theorem/求解记录.md) · [Lean theorem and verification notes](problems/unshrink-theorem/Lean形式化.md)

## Problem index

| Problem | Materials |
| --- | --- |
| [Ternary single-edit-correcting codes of length six](problems/ternary-edit-code/) | [Two 35-word witnesses and an independent exhaustive check](problems/ternary-edit-code/verify_full.py) · [Lean replay](problems/ternary-edit-code/Lean/reproduce.py) |
| [Ascent sequences avoiding both 0120 and 0121 (shrink theorem)](problems/shrink-theorem/) | [Exact enumeration](problems/shrink-theorem/求解记录.md) · [Growth bounds](problems/shrink-theorem/增长与非D有限性.md) · [Exact integer checks](problems/shrink-theorem/verify.py) |
| [The optimal uniform constant for binary pattern counts is 8/9 (Ronova theorem)](problems/binary-pattern-log-concavity/) | [Chinese proof](problems/binary-pattern-log-concavity/求解记录.md) · [Exact integer checks](problems/binary-pattern-log-concavity/verify.py) |
| [The sharp burning threshold for nine paths is 78 (Unshrink theorem)](problems/unshrink-theorem/) | [Full proof and certificates for all ten layers](problems/unshrink-theorem/求解记录.md) · [Independent checker](problems/unshrink-theorem/verify_cover.cpp) · [Partition construction](problems/unshrink-theorem/partition.py) |

Each problem has its own directory under `problems/`. When citing a result, include the problem name and a version tag or commit hash. [Citation metadata](CITATION.cff)
