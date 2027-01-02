# How large can the normalized three-step loss be?

[中文](HermiteRate.zh-CN.md) · [High-score estimates](../two-run/global-tail.md#hermite-rate) · [Examples](HermiteRateTest.lean)

For $a>0$ set $E_{-1}=0$ and define the two [Hermite profiles](../two-run/hermite.md) by

$$
E_m=[t^m]\exp(at+t^2),\qquad B_m^{(0)}=E_m,\qquad B_m^{(1)}=E_{m-1}+2aE_m.
$$

With $m\ge3$ and $B=B^{(\epsilon)}$, consider the signed loss

$$
L_\epsilon(m,a)=4a^2\frac{B_{m-3}B_{m+3}-B_m^2}{B_m^2}.
$$

<a name="peaks"></a>
## 1　Sharp bounds for all indices

| Profile | Supremum | Indices approaching it | Supremum over the other indices |
|---|---|---|---|
| Ordinary, $\epsilon=0$ | $2/3$ | $m=3,5$ | $3/5$ at $m=7$ |
| Boundary, $\epsilon=1$ | $40/147$ | $m=10$ | $15/56$ at $m=12$ |

Every entry is a strict upper bound at $a>0$. Even if the index varies, the loss converges to the supremum **if and only if** $a\to0^+$ and eventually only the indicated indices occur. Alternation between $3$ and $5$ is allowed in the first row.

* [`Patterns.Weighted.HermiteRate.sharp`](Patterns/HermiteRateSharp.lean) · [`Patterns.Weighted.HermiteRate.strict`](Patterns/HermiteRateSharp.lean) · [`Patterns.Weighted.HermiteRate.outside`](Patterns/HermiteRateSharp.lean)
* [`Patterns.Weighted.HermiteRate.optimal_iff`](Patterns/HermiteRateSequences.lean) · [`Patterns.Weighted.HermiteRate.second`](Patterns/HermiteRateMaximum.lean)

<a name="proof"></a>
## 2　What the boundary term changes

Put $D_m=B_m^2-B_{m-3}B_{m+3}$. Its [nonconstant coefficients](Patterns/HermiteThreshold.lean) are nonnegative. The constant coefficient is positive unless $m=2h+1+\epsilon$ for $h\ge1$. In those remaining cases

$$
D_m(0)=-\frac1{(h-1)!(h+2)!},\quad
B_m(0)=0,\qquad [a]B_m=\frac1{h!}\begin{cases}1&\epsilon=0,\\(h+3)/(h+1)&\epsilon=1.\end{cases}
$$

The factor $2aE_m$ contributes to this linear coefficient in the boundary case. Divide $B_m$ by $a$. The quotient has nonnegative coefficients and a positive quadratic coefficient, so it increases strictly for nonnegative arguments. Replacing $D_m$ by its value at zero now gives a decreasing upper bound. Its limit is the actual right limit

$$
\lim_{a\downarrow0}L_\epsilon(2h+1+\epsilon,a)=
\begin{cases}
4h/((h+1)(h+2))&\epsilon=0,\\
4h(h+1)/((h+2)(h+3)^2)&\epsilon=1.
\end{cases}
$$

The Lean files use $r=h-1$. For the boundary row check $h=1,2,3,4$ directly. Substituting $h=5+s$ in the comparison with $15/56$ leaves $15s^3+121s^2+176s\ge0$. This gives the uniform separation in the table. On any remaining maximizing index the decreasing upper bound forces $a\to0^+$.

* [`Patterns.Weighted.HermiteRate.singular`](Patterns/HermiteRateOrigin.lean) · [`Patterns.Weighted.HermiteRate.initial`](Patterns/HermiteRateSign.lean) · [`Patterns.Weighted.HermiteRate.ratio`](Patterns/HermiteRateBound.lean)
* [`Patterns.Weighted.HermiteRate.limit`](Patterns/HermiteRateLimit.lean) · [`Patterns.Weighted.HermiteRate.decreases`](Patterns/HermiteRateLimit.lean) · [`Patterns.Weighted.HermiteRate.best_iff`](Patterns/HermiteRateMaximum.lean)

<a name="scope"></a>
## 3　Which limit is this?

In the [three-bit word problem](../two-run/global-tail.md), $a=\sqrt{k/(4z)}$ and $m$ is the excess length in doubled units. The table concerns the limiting ratio for fixed excess. It does not assert an upper bound for each finite word. The [bounded-excess proof](Excess.md) starts with the exact counts and treats every positive weight. [Growing excess](../two-run/global-tail.md) requires a separate estimate. The indices $7,20$ in the [sign test](Patterns/HermiteSharp.lean) answer a different question, namely where strict log-concavity first fails.
