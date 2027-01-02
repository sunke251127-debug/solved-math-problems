# Which odd score reaches its first-correction root first?

[简体中文](04-discrete.zh-CN.md) · [Hyperbolic proof](04-critical.md) · [Lean guide](../../Lean/Axis.md) · [Integer table](verification/critical.txt)

Fix a positive integer $P$. In direction IV the basic pattern is $10$ and the extra is $1^a0^b$ with $a+b=P+2$. Fix an odd score $j$ and write $m=j+1$. The column limit $g_j$ and its [first correction](../../Lean/Patterns/AxisRatio.lean) $d_j$ satisfy

$$
\lim_{n\to\infty}n(G_{n,j}-g_j)=(m-g_j)d_j(P,z),\qquad m-g_j>0.
$$

**Theorem.** A positive root $W_j$ exists exactly when $j>P$, and then it is unique. The set of these roots has a minimum. To certify $W_j$ as a minimum, it suffices to check that $d_{j-2}(P,W_j)$ and $d_{j+2}(P,W_j)$ are nonnegative. Both signs are strictly positive exactly when $j$ is the sole minimizing odd score.

The following argument uses integer differences throughout. Weak comparisons allow an adjacent tie. The [general exclusion of ties](04-rigidity.md) uses a separate elimination argument. The minimum here concerns the first correction for long words. [A finite length may fail earlier](02-boundary.md).

## 1. Compare scores at a fixed weight

Put $L=P+1$ and $y=P^2/(P^2+4z)$. For $z>0$ we have $0<y<1$. Starting at $v_0=0$, define

$$
v_{m+1}=\frac{y+v_m}{1+v_m},\quad
D_m=\frac{(1-y)v_m}{y-v_m^2},\quad C_m=v_mD_m,\quad
H_m=C_m+L(D_m+v_m).
$$

The sequences $C_m,D_m$ are local to this calculation. For $m\ge1$ let

$$
F_m=2v_m+\frac{H_m}{m}-m.
$$

The [rescaling identity](../../Lean/Patterns/AxisSecant.lean) is

$$
(v_m+D_m)d_{m-1}=m F_m\qquad(m\ge2).
$$

To see this, let $b$ be the value at step $m-1$ of the [other branch](../../Lean/Patterns/AxisFraction.lean) of the fractional iteration. Thus $bv_m=y$. The first correction is

$$
L+b-\frac{(m+1)^2(b-v_{m+1})+(m-1)^2(b-v_{m-1})}{2}.
$$

Multiplying by $v_m+D_m$ sends $b,b-v_{m+1},b-v_{m-1}$ to $1+C_m,1-v_m,1+v_m$, respectively. Substitution gives the identity. At even scores this expression serves only to interpolate between the odd scores.

## 2. A positive second difference

Write $\Delta f_m=f_{m+1}-f_m$. For every $m\ge1$ we will prove

$$
\Delta^2 F_m\ \ge\ \frac{2y(1-y)}{3}>0.
$$

**Bounded term.** The [fractional iteration](../../Lean/Patterns/AxisCurve.lean) gives $0\le v_m$, $v_m^2<y$ and $0<\Delta v_m\le y$. Put $q_m=(y-v_m^2)/(1-v_m^2)$. Then $0<q_m\le y$ and $q_m$ decreases. From

$$
\Delta^2v_m=-2v_{m+1}q_{m+1},\qquad 2v_m<1+y
$$

we get $\Delta^2v_m\ge-y(1+y)$. Taking one more difference, use $v_{m+2}(q_{m+2}-q_{m+1})\le0$ and $q_{m+1}\Delta v_{m+1}\le y^2$ to obtain $\Delta^3v_m\ge-2y^2$.

**Growing terms.** [Clearing denominators](../../Lean/Patterns/AxisGrowth.lean) gives

$$
\begin{aligned}
\Delta D_m&=1+\frac{2(yD_m+C_m)}{1-y},&
\Delta C_m&=y+\frac{2y(D_m+C_m)}{1-y},\\
\Delta^2D_m&=\frac{4y}{1-y}D_{m+1},&
\Delta^2C_m&=2y+\frac{4y}{1-y}C_{m+1}.
\end{aligned}
$$

In particular $\Delta D_m\ge1,\ \Delta C_m\ge0$. Since $L\ge2$,

$$
\Delta^3 H_m\ge L\left(\frac{4y}{1-y}-2y^2\right)\ge 8y+4y^2.
$$

**Division by the index.** For a sequence with $R_0=0$ put

$$
N_m=m(m+1)\Delta^2R_m-2\{m R_{m+1}-(m+1)R_m\}.
$$

Direct subtraction gives $N_0=0$ and $\Delta N_m=(m+1)(m+2)\Delta^3R_m$. If $\Delta^3R_m\ge c$, induction gives $N_m\ge c\,m(m+1)(m+2)/3$. Thus for $m\ge1$,

$$
\Delta^2(R_m/m)=\frac{N_m}{m(m+1)(m+2)}\ge c/3.
$$

Taking $R=H$ and adding the bound on $2\Delta^2v_m$ gives the desired [curvature estimate](../../Lean/Patterns/AxisCurvature.lean).

## 3. From three points to an integer certificate

Fix $z>0$. If two odd scores have nonpositive corrections, strict convexity makes every intermediate odd correction negative. The positive curvature bound is uniform in the score, so $F_m$ is eventually positive. [Each correction decreases strictly with the weight](../../Lean/Patterns/AxisRoot.lean), from $P+2$ at zero to the limit $P-j$ at infinity. Hence only finitely many scores reach their root in any bounded range of weights. A least positive root exists.

At a candidate root $W_j$, any farther score with a nonpositive correction would force the intervening neighbor to have a strictly negative correction. The [two neighboring signs](../../Lean/Patterns/AxisMinimum.lean) thus exclude every farther competitor. Strict signs also exclude a tie with either neighbor.

In practice it is enough to find nonnegative rationals $l,h$ with

$$
d_j(P,l)>0,\quad d_j(P,h)\le0,\quad
d_{j-2}(P,h)>0,\quad d_{j+2}(P,h)>0.
$$

Then $l<W_j\le h$ and $j$ is the sole minimizer. The [integer recurrence](../../Lean/Patterns/AxisInteger.lean) proves that the integer in [critical.py](critical.py) has the sign of $d_j$. The [four-sign test](../../Lean/Patterns/AxisBracket.lean) works independently of the method used to propose $j$.

| $P$ | Unique $j$ | Strict lower bound | Upper bound |
|---|---|---|---|
| 2 | 5 | 34.40365248857920 | 34.40365248857921 |
| 3 | 7 | 130.46067250831554 | 130.46067250831555 |
| 500 | 867 | 5142410143649292545105455 / $10^{14}$ | 5142410143649292545105456 / $10^{14}$ |

The [Lean kernel](../../Lean/Patterns/AxisTable.lean) checks all [25 rows](verification/critical.txt). Run `lake build Patterns.AxisTable` from the [Lean directory](../../Lean/README.md). To regenerate the numerical table independently, run `python -B -E -S -X utf8 critical.py` here. Each computation concerns the least positive odd-column root.
