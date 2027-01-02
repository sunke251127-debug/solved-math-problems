# Which weights can give a finite tie?

[简体中文](Contacts.zh-CN.md) · [Model and notation](Axis.md#model) · [First failures and optimizers](Joint.md) · [Full argument, §3 (中文)](../two-run/critical-function/25-axis.md) · [Check](#check)

**Every weight at a finite tie with the reference is algebraic.** This holds for arbitrary positive integers $P,K$, all four orientations, all word lengths and all splits. It only requires equality between one finite center and the reference. Another center may have a lower value at that weight.

Take $p=a+b-2\ge P$ and $k\ge K$. A center $c$ specifies both patterns, the length $n$ and the score $k$. Write $j$ for the first odd score at least $K$, $D$ for the two-term reference and $\Gamma$ for the infimum over all positive centers. Define
$$
T_c=\{z\ge0:b_{n,k}(z)>0,\ G_c(z)=D(z)\},\qquad E=\{z\ge0:\Gamma(z)=D(z)\}.
$$

<a name="bounds"></a>
## Degrees, word lengths and numbers of ties

Set $\delta=1$ when the base is $10$ and the extra is $0^a1^b$, and $\delta=0$ otherwise. Write $r=k+\delta$. The following statements are proved in Lean from the literal counts.

| Result | Theorem |
|---|---|
| Every $z\in T_c$ satisfies $z>1$ and is algebraic | [`Patterns.Weighted.Joint.contact.above_one`](Patterns/ContactFinite.lean) · [`Patterns.Weighted.Joint.contact.algebraic`](Patterns/ContactFinite.lean) |
| $\#T_c\le2r+j\le3(k+1)$ | [`Patterns.Weighted.Joint.contact_count`](Patterns/ContactCount.lean) · [`Patterns.Weighted.Joint.contact_bound`](Patterns/ContactCount.lean) |
| The minimal polynomial of $z\in T_c$ has degree at most $r+j$. For $p\ge2$ the degree is strictly smaller than $n$ | [`Patterns.Weighted.Joint.contact.degree`](Patterns/ContactMinimal.lean) · [`Patterns.Weighted.Joint.contact.length_degree`](Patterns/ContactMinimal.lean) |
| Bounding only $n\le N$ leaves a finite union of all $T_c$. The union over all lengths is at most countable | [`Patterns.Weighted.Joint.bounded_finite`](Patterns/ContactFinite.lean) · [`Patterns.Weighted.Joint.contacts_countable`](Patterns/ContactFinite.lean) |
| At transcendental $z\in E$, every finite center is strictly above the reference and there is no finite optimizer | [`Patterns.Weighted.Joint.transcendental_strict`](Patterns/ContactFinite.lean) · [`Patterns.Weighted.Joint.transcendental_unattained`](Patterns/ContactFinite.lean) |

For instance, in orientation IV with $k=5,\ K=4$, a fixed center contributes at most 15 tie weights. It may have none. This bound is per center and allows the union over lengths to be larger.

### Why can the cross-products be used to count roots?

1. [`Patterns.Weighted.Joint.row_degree`](Patterns/ContactDegree.lean) counts the turn inside each extra hit. The degree of the count polynomial is at most $\lfloor(k+\delta)/2\rfloor$. Since the last bit is 1, at most one more ascent than descent is possible. The numerator and denominator of the gap have degrees at most $r$.
2. If the flat branch is active at a tie, it must also be active at weight 1. [Strictness on the unit interval](Axis.md) rules out an identity. For the odd branch with $k\ge j$, test at weight 1 using cutoff $j$.
3. This leaves $k=j-1$. If $\delta=0$, the difference between the odd branch and its constant term is a nonzero multiple of $z^j/C_j(z/P^2)^2$. Since $C_j(0)=1$, an identity would make a nonzero polynomial of degree below $j$ divisible by $z^j$. See [`Patterns.Weighted.Joint.Law.odd_distinct`](Patterns/ContactPolynomial.lean). If $\delta=1$, [`Patterns.Weighted.Joint.shifted_strict`](Patterns/ContactOdd.lean) compares directly to the odd branch at weight 1.
4. Each branch that can give a tie thus contributes roots of a nonzero polynomial. The respective degree bounds are $r$ and $r+j$. See [`Patterns.Weighted.Joint.contact.roots`](Patterns/ContactFinite.lean).

<a name="boundary"></a>
## How large must counterexamples near a boundary be?

Let $t>0$ with $t\in E$. Suppose some counterexamples with $p,k\le B$ occur arbitrarily close to this point. Then $t$ is algebraic. It is either a first-order root or a point where a finite center in the same range ties. The word length is unrestricted and there is no requirement to detect every nearby failure. See [`Patterns.Weighted.Joint.recurrent_boundary`](Patterns/ContactNearby.lean).

Conversely, if $t$ is transcendental, for each $B$ there is a neighborhood throughout which all positive centers in this range, at all lengths, are strictly above the reference. The neighborhood may depend on $B$. See [`Patterns.Weighted.Joint.transcendental_rectangle`](Patterns/ContactNearby.lean).

<a name="arithmetic"></a>
## Arithmetic of the optimum

If $z\in E$ or a finite center attains the infimum, then $\Gamma(z)\in\mathbb Q(z)$. Algebraic weights give algebraic optima and rational weights give rational optima. A [finite column cover](Joint.md#switch) at this single weight also ensures the premise. See [`Patterns.Weighted.Joint.Decided.in_field`](Patterns/ContactField.lean), [`Patterns.Weighted.Joint.Decided.algebraic`](Patterns/ContactField.lean) and [`Patterns.Weighted.Joint.Decided.rational`](Patterns/ContactField.lean).

If two finite centers are both optimal at a positive transcendental weight, their gaps agree on the whole positive axis. See [`Patterns.Weighted.Joint.optimizer.same_law`](Patterns/ContactField.lean). They may have different patterns or lengths.

<a name="location"></a>
## Contacts in the two-interval reduction

Here $2\le P\le24$ and the [contact and restoration hypotheses](Axis.md#reduction) apply. If $t\in E$ and a center with $p<55$ ties, then $p\le24$ and the tilt is less than 6. Except at the sole possible corner of the reference, the center crosses down to the right and $t$ is the greatest element both of the initial segment and of the full validity set. See [`Patterns.Weighted.Joint.contact.location`](Patterns/ContactLocation.lean).

A positive first-order root $W$ [cannot be the corner](Patterns/ContactSmooth.lean). At a valid root assume also that each tying center with $p\ge55$ passes on its own right neighborhood. The first failure then stabilizes exactly when a finite tie with $p\le24$ exists. Given a right-hand finite cover as well, no finite list of rational functions suffices for the optimum exactly when the root is valid and no such short extra ties. See [`Patterns.Weighted.Joint.short_criterion`](Patterns/ContactSwitch.lean) and [`Patterns.Weighted.Joint.short_switch`](Patterns/ContactSwitch.lean). Verifying the local inputs across the full parameter range still uses [analysis and certificates](../two-run/critical-function/25-axis.md).

<a name="check"></a>
## Check

Run in this directory. The [tests](ContactTest.lean) separate unconditional and conditional applications. See the [Lean project guide](README.md) for setup and full verification.

```sh
lake build
lake env lean ContactTest.lean
python3 check_axioms.py
```
