# Sharp cutoff constants for two-run binary factors

[中文证明](任意长度的最优常数.md) · [计数模型](计数模型.md) · [文献核对与贡献边界](PRIOR_ART.md) · [Lean reduction](../Lean/Patterns/TwoRunReduction.lean)

Fix $a,b\ge1$. Count overlapping occurrences of $10$ and $0^a1^b$ together in binary words ending in 1. Let $b_{n,k}$ count the words of length $n$ and score $k$. The distribution depends on the two exponents only through $m=a+b$. Set $p=m-2$ and define

$$
C_{-1}=1,\qquad C_0=p+1,\qquad C_{k+1}=pC_k+C_{k-1}.
$$

For $k\ge1$ with $b_{n,k}>0$, the [computer-assisted proof](任意长度的最优常数.md) gives

$$
G_{n,k}=(k+1)\left(1-\frac{b_{n,k-1}b_{n,k+1}}{b_{n,k}^2}\right)
> c_k=1+(-1)^k\frac{pk}{C_k^2},\qquad \lim_{n\to\infty} G_{n,k}=c_k.
$$

Equivalently, $k!b_{n,k}/C_k$ is strictly log-concave on the interior of the support. For each positive cutoff $r$, the infimum of $G_{n,k}$ over all supported $k\ge r$ and all lengths is $1-pj/C_j^2$, where $j$ is the least odd integer at least $r$. For example, $0001$, $0011$ and $0111$ all give $47/49$ at $r=1$ and $1675/1681$ at $r=2,3$.

## What Lean proves

All names below are under `Patterns.TwoRun`. The function `count a b n k` uses the actual exponents. Theorems written for `count (a+1) (b+1) n k` use $p=a+b$.

| Step | Formal result |
|---|---|
| Literal overlapping counts, equality for all splits of one length | [count_eq_of_add_eq](../Lean/Patterns/TwoRunWords.lean) |
| Exact binomial expansion and positive support for $m\ge4$ | [count_eq_rows](../Lean/Patterns/TwoRunBridge.lean), [coeff_eq_rows](../Lean/Patterns/TwoRunDecomp.lean), [count_eq_coeff and count_pos_iff](../Lean/Patterns/TwoRunOptimal.lean) |
| Mass recurrence, Cassini identity and least column limit at every cutoff | [C_cassini, column_firstOdd and cutoff_le_column](../Lean/Patterns/TwoRun.lean) |
| Fixed-column leading term, convergence and impossibility of a larger uniform lower bound, all lengths | [count_leading, scaled_tendsto, scaled_cutoff_tendsto, larger_fails and uniform_le_cutoff](../Lean/Patterns/TwoRunOptimal.lean) |
| Strict finite bounds and exact cutoff infima for $01,001,011$ | [small_column_bound and small_cutoff_sInf](../Lean/Patterns/TwoRunBounds.lean), [even Fibonacci estimate](../Lean/Patterns/EvenLimitBound.lean) |
| Right endpoint for all patterns and the range $n<m$ | [last_column_bound](../Lean/Patterns/TwoRunBounds.lean), [count_short](../Lean/Patterns/TwoRunShort.lean), [short_column_bound](../Lean/Patterns/TwoRunReduction.lean) |

**Open Lean obligation.** [remaining_iff](../Lean/Patterns/TwoRunReduction.lean) proves an equivalence. The full finite column bound reduces to the following integer inequality for $p\ge2$, $k\ge1$, $n\ge\max(p+2,2k+3)$, with $b_k$ given by [coeff](../Lean/Patterns/TwoRunWeights.lean) at fixed $p,n$.

$$
C_k^2(k+1)b_{k-1}b_{k+1}<kC_{k-1}C_{k+1}b_k^2.
$$

This last inequality throughout the stated region, hence the matching general finite lower bound and infimum for $m\ge4$, still needs a Lean proof. The Python certificates do not enter Lean as assumptions.

## Checking the proof

From this directory, run the following with Python 3.10 or newer and the project's pinned Lean 4.28.0 toolchain.

```sh
python3 check_proof.py
python3 ../verify.py
cd ../Lean
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' Patterns/*.lean | sort -u)
lake build
lake env lean TwoRunTest.lean
lake env lean CutoffTest.lean
lake env lean Audit.lean
```

The [proof](任意长度的最优常数.md) explains the parameter regions and polynomial degree bounds. Four exact integer programs rebuild 711,223 Newton coefficients for the [first ten columns](前十列的整数证书.md), [tiling counts](铺砖计数的对数凹性.md), [local slopes](局部斜率证书.md) and [insertion inequality](插入一格砖的统一估计.md). The [four-bit case](四位模式的最优常数.md) has a separate analytic argument. The [independent checks](verify_unified.py) compare literal counts and row recurrences and test 376,160 supported cases. Those finite examples provide a cross-check only.
