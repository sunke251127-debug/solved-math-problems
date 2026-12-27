# Which center fails first, and which one wins last?

[中文](Champion.zh-CN.md) · [Full list](Permanent.md#list) · [Root intervals](Slope.md#six) · [Lean examples](ChampionTest.lean)

Take one of $(5,4),(5,5),(6,4),(6,5),(7,4),(7,6)$ for $(P,K)$. Let $j$ be the first odd score at least $K$. Two different comparisons occur.

* Among the [fixed centers that fail permanently](Permanent.md#list), the first contact and the subsequent switches are explicit. Other centers may still obstruct the full formula before this contact.
* Among **all** supported centers with $K\le k\le J$ for any fixed $J\ge j$, the eventual minimizers are explicit. The threshold for this second claim may depend on $J$.

<a name="first"></a>
## 1. One upper bound replaces the whole list

For $P=5$ use score $5$. For $P=6,7$ use score $K$. In each case take orientation III, $p=P$ and $n=2k+P-3$, with any split. Let $t$ be its [isolated crossing](Slope.md#six). Every listed center is strictly above $D$ on $[0,t)$. At $t$ only the indicated position, with all its splits, attains $D$. For $z>t$ that position fails.

Therefore the unrestricted validity test is exactly $0\le z\le t$ together with the comparisons outside the list. Proving that $t$ is the global endpoint requires the latter comparisons too. See the [separate analysis](../two-run/critical-function/07-small.md).

[`Patterns.Weighted.Champion.Root.first`](Patterns/ChampionFirst.lean) · [`Patterns.Weighted.Champion.Root.equality`](Patterns/ChampionRoot.lean) · [`Patterns.Weighted.Champion.Root.exact`](Patterns/ChampionFirst.lean) · [`Patterns.Weighted.Champion.Root.reduce`](Patterns/ChampionFirst.lean)

<a name="switches"></a>
## 2. Two switches within the list

At every $z\ge200$, orientation III suffices for the minimum over the list. For $P=6,7$ only $k=K$ wins. For $P=5$ the winner changes from $5$ to $6$ and then to $7$ at

$$
 r=\frac{239239}{431},\qquad s=\frac{355628}{53}.
$$

At each switch both adjacent scores win. If the list is restricted by $J$, discard scores above that limit. In particular, $J=5$ removes both switches and $J=6$ leaves only the first. The first contact for $P=5$ satisfies $504<t<505<r$.

| $(p,k)$ | Word length | Gap in orientation III |
|---|---:|---|
| $(5,5)$ | $12$ | $(23166-126z)/4356$ |
| $(5,6)$ | $14$ | $(50960-252z)/8281$ |
| $(5,7)$ | $16$ | $(100640-440z)/14400$ |
| $(6,4)$ | $11$ | $(110715-550z)/27225$ |
| $(6,5)$ | $13$ | $(390390-1638z)/81796$ |
| $(7,4)$ | $12$ | $(920205-3300z)/245025$ |
| $(7,6)$ | $16$ | $(16460080-30240z)/3312400$ |

To exclude any other line, use a single comparison at $200$ and a strict rate inequality. For $P=5$ compare with score $\min(7,\max(k,5))$. Otherwise compare with $K$. The chosen score survives every upper cutoff containing both $j$ and $k$. An [independent check](../two-run/check_index.py) reconstructs these lines by counting overlapping hits directly.

[`Patterns.Weighted.Champion.literal`](Patterns/ChampionLiteral.lean) · [`Patterns.Weighted.Champion.comparisons`](Patterns/ChampionCompare.lean) · [`Patterns.Weighted.Champion.five_six`](Patterns/ChampionBreaks.lean) · [`Patterns.Weighted.Champion.six_seven`](Patterns/ChampionBreaks.lean) · [`Patterns.Weighted.Champion.minimum_iff`](Patterns/ChampionMinimum.lean)

<a name="last"></a>
## 3. Eventual winners among all supported centers

For each fixed upper score $J\ge j$, eventually the entire set of failing centers equals the list restricted to that band. It is nonempty, so its minimum is the true minimum in the band. The only winners are in orientation III, with $p=P$, $n=2k+P-3$ and

$$
 k=\begin{cases}\min(J,7)&P=5,\\ K&P=6,7.\end{cases}
$$

[`Patterns.Weighted.Champion.winners`](Patterns/ChampionBand.lean) identifies every minimizing center and [`Patterns.Weighted.Champion.formula`](Patterns/ChampionBand.lean) gives the corresponding affine value. Neither requires an analytic estimate.

Without a score bound it suffices to assume that no score $k>14$ fails beyond a common weight. Under this hypothesis the same result holds with $J=14$. [`Patterns.Weighted.Champion.all_winners`](Patterns/ChampionGlobal.lean) · [`Patterns.Weighted.Champion.all_formula`](Patterns/ChampionGlobal.lean). [`Patterns.Weighted.Champion.safe_of_estimate`](Patterns/ChampionGlobal.lean) derives the hypothesis from the [separate high-score estimate](../two-run/global-tail.md).
