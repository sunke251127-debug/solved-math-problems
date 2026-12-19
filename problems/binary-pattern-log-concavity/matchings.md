# Reading the count from one binary word

[简体中文](matchings.zh-CN.md) · [Home](../../README.md) · [Source of the formula](../../CONTRIBUTIONS.md#word-model) · [Verifier](verify_matchings.py)

A binary word ends in 1. Each occurrence of `10` or `011` scores one point, including overlaps. This guide interprets the [known run formula](proof.en.md#counting-the-runs) using a path graph.

## Encode a word as two sets

The word `110001011` has length $n=9$. The two hits of `10` start at positions 2 and 6. The hit of `011` starts at position 7. Its score is $k=3$.

| Step | Example | Rule |
|---|---|---|
| Runs | `11 / 000·1 / 0·11` | Separate the possibly empty initial run of ones. Pair each run of zeros with the following run of ones. |
| Path matching | $2,1,2$ gives $\{\{1,2\},\{4,5\}\}$ | The first block has length 2 if the initial run is nonempty and 1 otherwise. For each later pair use length 2 if it ends in at least two ones, and 1 otherwise. The blocks of length 2 are the matching edges. |
| Extra lengths | $(1,2,0,0)$ | In word order, take the nonempty initial run of ones, all runs of zeros and all subsequent long runs of ones. Subtract their respective minima of 1, 1 and 2. A subsequent single one stays fixed. |
| Separator positions | `*│**││` gives $\{2,5,6\}$ | Put one star per extra letter. Record where the bars separating successive entries fall. Adjacent and trailing bars are allowed. |

The path has five vertices. Double lines mark the chosen edges. Vertex 3 is unmatched.

```text
1 ═ 2 ─ 3 ─ 4 ═ 5
```

Conversely, given $n,k$, read each matched edge as a block of length 2 and each uncovered vertex as a block of length 1, from left to right. The first block determines whether there is an initial run of ones. The other blocks fix the minima and identify the runs that may grow. The separator positions recover the extra lengths and hence a unique word. See [encode and decode](verify_matchings.py) for both directions.

## What the two binomial coefficients count

Let $q$ count the zero runs, $e$ indicate an initial 1 and $h$ count the zero runs followed by at least two ones. Each zero run except a possible initial one starts with the zero of a `10` hit. A hit of `011` can start only at the last zero of a run. Hence $k=q-1+e+h$. There are $m=q+1$ blocks covering $m+e+h=k+2$ vertices. They specify a matching of the path $P_{k+2}$ with $k+2-m$ edges. The minimum word length is $2q+e+h=m+k$ and $q+e+h=k+1$ runs may grow.

For each $m$, first choose which of the $m$ blocks have length 2. Distribute the $n-m-k$ extra letters among the $k+1$ runs that may grow. The stars and $k$ bars occupy $n-m$ positions, so we need only choose the $k$ bar positions. Only $n-m\ge k$ is feasible. Hence

$$
b_{n,k}=\sum_{m=\lceil(k+2)/2\rceil}^{\min(k+2,n-k)}
\binom{m}{k+2-m}\binom{n-m}{k}.
$$

In the example, $m=3,4,5$ contribute $3\cdot20,\ 4\cdot10,\ 1\cdot4$ respectively, so $b_{9,3}=104$. The lower endpoint does not exceed the upper endpoint exactly when $3k+2\le 2n$. In particular, for $n=1,k=0$ only $m=1$ is feasible.

## Why Fibonacci numbers occur

Splitting on the last vertex shows that the path on $r$ vertices has $F_{r+1}$ matchings including the empty one, with $F_0=0,F_1=1$. For fixed $k$, the number of separator sets for each matching has leading term $n^k/k!$. Thus $b_{n,k}\sim F_{k+3}n^k/k!$. Three adjacent leading terms give the [candidate constants](../../CONTRIBUTIONS.md#section-fib). The [finite-word proof](proof.en.md#all-cutoffs) must also control columns that vary with $n$.

**Reproduction.** From the repository root run `python3 problems/binary-pattern-log-concavity/verify_matchings.py`. The script checks all 16,383 words for $1\le n\le14$ and as many pairs of sets. The [Lean counting theorem](Lean/Patterns/Words.lean) proves the run sum and the [cutoff theorem](Lean/Patterns/CutoffOptimal.lean) proves the strict bound and infimum. The encoder and decoder here have separate finite tests.
