"""Independent finite tests, not premises of the proof.
Rebuild the distribution on orders. The second test searches graphs
with large, uneven and mixed neighbourhood types at fixed random seed.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial
from random import Random


def event_checks(t, n):
    T = frozenset(range(t))
    V = frozenset(range(n))
    orders = []
    for a, b in permutations(T, 2):
        for order in permutations(V - {a, b}):
            # Insert the second cover point at all positions preceded only by U.
            for k in range(n - t + 1):
                if k and order[k - 1] in T:
                    break
                word = (a,) + order[:k] + (b,) + order[k:]
                p = Q(1, t)
                for i in range(k):
                    p *= Q(2, t - 1 + 2 * (n - t - i))
                p /= (t - 1 + 2 * (n - t - k)) * factorial(n - 2 - k)
                orders.append((word, p))
    assert len(orders) == len({w for w, _ in orders}) == t * factorial(n - 1)
    assert sum(p for _, p in orders) == 1

    @cache
    def mask(scope, prefix):
        outcomes = 0
        prob = Q()
        for index, (word, p) in enumerate(orders):
            w = tuple(u for u in word if u in scope)
            if w[: len(prefix)] == prefix:
                outcomes |= 1 << index
                prob += p
        return outcomes, prob

    @cache
    def main(e, W):
        a, b = e
        x, p = mask(W, (a, b))
        y, q = mask(W, (b, a))
        h = len(W)
        ell = len(T - W)
        z = Q(t - 1, 2) + h - t
        H = z + ell
        # The two orders of an exterior pair are allowed.
        inner = int(b in T)
        part = 1 + Q((1 + inner) * ell, h - 1) + Q(ell * (ell - 1), h * (h - 1))
        if not inner:
            part += ell / (2 * (H - 1)) * (1 + Q(ell - 1, h - 1))
        assert p + q == part / (t * H) and p + q >= 1 / (t * z)
        assert (p + q == 1 / (t * z)) == (ell == 0)
        return x | y

    @cache
    def extra(j, a, v, S):
        hits, p = mask(S, (j, a, v))
        G = Q(t - 1, 2) + len(S - T)
        assert p == 1 / (2 * t * G * (len(S) - 2 if a in T else G - 1))
        return hits

    # Check all primary probabilities, including non-minimum witnesses.
    for h in range(t + 1, n + 1):
        for region in combinations(range(n), h):
            for e in combinations(region, 2):
                if e[0] in T:
                    main(e, frozenset(region))

    subsets = sorted(
        (frozenset(u) for k in range(n + 1) for u in combinations(range(n), k)),
        key=lambda s: (len(s), tuple(sorted(s))),
    )
    edges = list(combinations(range(t), 2))
    graphs = ties = 0
    for columns in combinations_with_replacement(range(1, 1 << t), n - t):
        exterior = [
            (i, x) for x, col in enumerate(columns, t) for i in range(t) if col >> i & 1
        ]
        if len({i for i, _ in exterior}) < t:
            continue
        for code in range(1 << len(edges)):
            E = exterior + [e for j, e in enumerate(edges) if code >> j & 1]
            witness = {}
            for C in subsets:
                missing = [e for e in E if e[0] not in C and e[1] not in C]
                if not missing and len(C) < t:
                    break
                if len(missing) == 1:
                    witness.setdefault(missing[0], C)
            else:
                assert len(witness) == len(E)
                graphs += 1
                assigned = 0
                for e, C in witness.items():
                    W = C.union(e)
                    primary = main(e, W)
                    assert not (assigned & primary)
                    assigned |= primary
                    for j in T & C:
                        N = frozenset(x if y == j else y for x, y in E if j == x or j == y)
                        for a, v in (e, e[::-1]):
                            if a not in N:
                                part = extra(j, a, v, T | W | N)
                                assert part and not (assigned & part)
                                assigned |= part
                                ties += int(v in N)
    print(
        "Orders",
        t,
        n,
        "graphs",
        graphs,
        "primary masks",
        main.cache_info().currsize,
        "tie events",
        ties,
    )
    return graphs


def stress():
    rng = Random(2718281828)
    seen = usable = uneven = 0
    for t in range(6, 13):
        allrows = (1 << t) - 1
        edges = [(1 << i) | (1 << j) for i, j in combinations(range(t), 2)]
        low, high = (t + 1) // 2, (9 * t + 3) // 4
        targets = {
            s: max(t + b + (s + 2 - b) * (t * b + len(edges)) for b in range(1, s + 2))
            for s in range(low, high + 1)
        }
        for k in range(240):
            s = rng.randint(low, high)
            density = rng.choice([0, 0.18, 0.5, 0.85, 0.98, 1])
            D = [e for e in edges if rng.random() < density]
            B = max(1, (2 * s + 7 - t) // 4)
            cols = [allrows] * rng.randrange(B + 1)
            for _ in range(rng.randint(1, 2 * B + 2)):
                how = rng.randrange(5)
                bit = 1 << rng.randrange(t)
                cols.append(
                    [
                        bit,
                        allrows ^ bit,
                        rng.randint(1, allrows),
                        allrows,
                        bit | (1 << rng.randrange(t)),
                    ][how]
                )
            if k % 4 == 0:
                D = edges[:]
                cols = [allrows] * B
                if rng.getrandbits(1):
                    D.pop(rng.randrange(len(D)))
                cols[rng.randrange(B)] ^= 1 << rng.randrange(t)
            seen += 1
            pair = {e: 10**6 for e in D}
            link = {(i, c): 10**6 for c in cols for i in range(t) if c >> i & 1}
            for M in range(1, allrows + 1):
                unique = 0
                for e in D:
                    if e & M == e:
                        if unique:
                            break
                        unique = e
                else:
                    cost = t - M.bit_count() + sum(bool(c & M) for c in cols)
                    if unique:
                        pair[unique] = min(pair[unique], cost)
                    else:
                        for c in cols:
                            x = c & M
                            if x and not x & (x - 1):
                                key = (x.bit_length() - 1, c)
                                link[key] = min(link[key], cost - 1)
            prices = list(pair.values()) + [
                link[i, c] for c in cols for i in range(t) if c >> i & 1
            ]
            assert max(prices) < 10**6
            if max(prices) >= t + high:
                continue
            usable += 1
            uneven += int(len(set(prices)) > 1)
            # Each cost is independent. Thus the maximum tests *all*
            # positive weights, even when they differ along each star.
            for s0 in range(max(low, max(prices) + 1 - t), high + 1):
                score = t + len(cols) + len(prices) * (t + s0) - sum(prices)
                if score > targets[s0] or (
                    score == targets[s0]
                    and (
                        D != edges
                        or set(cols) != {allrows}
                        or len(cols) != max(1, (2 * s0 + 7 - t) // 4)
                    )
                ):
                    raise ArithmeticError((t, s0, D, cols, prices))
    print("Seed 2718281828, generated, feasible and nonuniform", seen, usable, uneven)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for args in ((3, 4), (3, 5), (3, 6), (4, 5), (4, 6)):
        event_checks(*args)
    stress()
