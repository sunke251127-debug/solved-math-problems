"""Prescribed-cover certificate at t=3, using only integer arithmetic.

An exterior type is the nonempty bit mask of its incident cover vertices.
The three internal bits follow (0,1),(0,2),(1,2). Permutations of the
cover are retained. See the companion mathematical proof for completeness.
"""

import sys
from collections import Counter
from itertools import combinations, product
from math import comb


def types(t, edges, K):
    """All multiplicities with b_i + deg_D(i) <= K, including zeros."""
    masks = sorted(range(1, 1 << t), key=int.bit_count, reverse=True)
    rows = {m: [i for i in range(t) if m >> i & 1] for m in masks}
    room = [K - sum(e >> i & 1 for e in edges) for i in range(t)]
    ns = [0] * (1 << t)

    def visit(index):
        if index == len(masks):
            yield tuple(ns)
            return
        m = masks[index]
        ids = rows[m]
        limit = min(room[i] for i in ids)
        for n in range(limit + 1):
            ns[m] = n
            yield from visit(index + 1)
            for i in ids:
                room[i] -= 1
        for i in ids:
            room[i] += limit + 1

    yield from visit(0)


def patterns(t, edges):
    """For a target edge keep exactly its possible omitted sets J in T."""
    result = {}
    for J in range(1, 1 << t):
        inner = [e for e in edges if (J & e) == e]
        if len(inner) > 1:
            continue
        if inner:
            result.setdefault((inner[0], 0), []).append(J)
        else:
            for m in range(1, 1 << t):
                if (m & J).bit_count() == 1:
                    result.setdefault((m & J, m), []).append(J)
    return {k: tuple(v) for k, v in result.items()}


def scores(t, edges, K):
    """Output multiplicities, intercept, slope and smallest feasible budget."""
    tab = tuple((m, js) for (_, m), js in patterns(t, edges).items())
    cols = range(1, 1 << t)
    touch = {J: [m for m in cols if m & J] for J in cols}
    base = [t - J.bit_count() for J in range(1 << t)]
    for ns in types(t, edges, K):
        f = [0] + [base[J] + sum(map(ns.__getitem__, touch[J])) for J in cols]
        cost = width = 0
        need = 1
        for m, js in tab:
            n = ns[m] if m else 1
            if not n:
                continue
            price = min(map(f.__getitem__, js)) - int(m != 0)
            width += n
            cost += n * price
            need = max(need, price + 1)
        yield ns, t + sum(ns) - cost, width, need


def internal(t, g):
    return [
        (1 << i) | (1 << j)
        for bit, (i, j) in enumerate(combinations(range(t), 2))
        if g >> bit & 1
    ]


def check_direct(t, g, ns):
    """Second method. Try all subsets of actual vertices as witnesses."""
    pairs = internal(t, g)
    masks = pairs.copy()
    v = t
    keys = [(e, 0) for e in pairs]
    for m, n in enumerate(ns):
        for _ in range(n):
            masks.extend((1 << v) | (1 << i) for i in range(t) if m >> i & 1)
            keys.extend((1 << i, m) for i in range(t) if m >> i & 1)
            v += 1
    want = {}
    tab = patterns(t, pairs)
    for (a, m), js in tab.items():
        if m and not ns[m]:
            continue
        val = min(
            t - J.bit_count() + sum(n for h, n in enumerate(ns) if h & J) for J in js
        ) - int(m != 0)
        want[a, m] = val
    got = [v + 1] * len(masks)
    for chosen in range(1 << v):
        rem = [i for i, a in enumerate(masks) if not (chosen & a)]
        if len(rem) == 1:
            j = rem[0]
            got[j] = min(got[j], chosen.bit_count())
    assert got == [want[key] for key in keys] and max(got, default=0) <= v


def independent_size(t, edges, K):
    # Generating function product over nonempty masks of 1/(1-x^mask).
    caps = tuple(K - sum(e >> i & 1 for e in edges) for i in range(t))
    cells = list(product(*(range(b + 1) for b in caps)))
    a = Counter({(0,) * t: 1})
    for m in range(1, 1 << t):
        v = [m >> i & 1 for i in range(t)]
        for q in cells:
            a[q] += a[tuple(x - y for x, y in zip(q, v))]
    return sum(a.values())


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise RuntimeError("Run with Python 3.10 or later and assertions enabled.")
    # These totals are thresholds for regression tests. Only the individual
    # inequalities and the enumeration bounds are used to prove the result.
    counts = [152171, 306363, 202974, 44426]
    rows = [
        [(160, 15), (294, 15), (132, 15), (37, 16)],
        [(532, 21), (951, 21), (468, 21), (127, 23)],
        [(1600, 30), (2628, 29), (1350, 30), (359, 32)],
        [(4264, 39), (6411, 39), (3366, 39), (883, 42)],
        [(10187, 51), (14166, 50), (7524, 51), (1955, 54)],
        [(22201, 63), (28902, 63), (15444, 63), (3985, 67)],
        [(44837, 78), (55233, 77), (29601, 78), (7598, 82)],
    ]
    hist = Counter()
    totals = [0] * 4
    for g in range(8):
        edges = internal(3, g)
        i = len(edges)
        num = 0
        for ns, r, e, k in scores(3, edges, 10):
            num += 1
            hist[i, r, e, k] += 1
            if sum(ns) <= 3:
                check_direct(3, g, ns)
        assert num == independent_size(3, edges, 10)
        totals[i] += num
    assert totals == counts and sum(totals) == 705934
    print("Configurations by internal size:", *totals)
    for s, row in enumerate(rows, 1):
        K = s + 3
        actual = []
        for i in range(4):
            selected = [
                (r + K * e, n) for (j, r, e, k), n in hist.items() if i == j and K >= k
            ]
            actual.append((sum(n for _, n in selected), max(v for v, _ in selected)))
        assert actual == row
        opt = max(v for _, v in actual)
        multiplicity = sum(
            n for (i, r, e, k), n in hist.items() if K >= k and r + K * e == opt
        )
        b = 1 + s // 2
        assert opt == 5 * s + 10 + (3 * s * s + 3) // 4
        assert opt == 3 + b + (s + 2 - b) * (3 * b + comb(3, 2))
        assert multiplicity == 1
        assert all(v < opt for _, v in actual[:-1])
        print(
            "s =",
            s,
            "feasible counts and maxima",
            actual,
            "optimum",
            opt,
            "multiplicity",
            multiplicity,
        )
    print("Prescribed-cover certificate passed.")


if __name__ == "__main__":
    main()
