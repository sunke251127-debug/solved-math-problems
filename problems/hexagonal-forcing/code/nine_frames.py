"""Reconstruct every binary order-nine frame from its marked central clip."""
from functools import cache
from itertools import permutations
from lean_wing_caps import (info as wing, transform, extend_rooms, Posts, O,
    tables, states, near, port, turn, bump, transforms, sets, usable_ids)
from lean_eight import atlas, levels
from lean_cold import shelves
from lean_catalogue8 import Hub, map_S, match
from lean_six_tips import all_tails
from lean_wide_caps import longarms


@cache
def ten_bodies():
    reps = set()
    for j in range(29):
        C, sites, _ = wing(5, j)
        for p, d in sites:
            for f in (False, True):
                X = set(C)-port(p, d)
                reps.add(tuple(sorted(transform(X, p, d, O, 0, f))))
    return sorted(reps)


@cache
def small_bodies():
    start = Posts['A']
    out = []
    for j in 'BC':
        post = Posts[j]
        for i, Z in enumerate(all_tails(2)):
            cells = turn(Z, post)
            if bump([p for p in Hub if p not in port(*post)], cells):
                continue
            for f in (False, True):
                side = set(Hub+cells)-port(*start)
                out.append((tuple(sorted(transform(side, *start, O, 0, f))), j, i, f))
    return sorted(out)


@cache
def stock(x):
    if x == 'V':
        return extend_rooms([v[0] for v in small_bodies()])[0]
    if x == 'P10':
        return extend_rooms(ten_bodies())[0]
    if x == 'W':
        return longarms()
    return all_tails({'5': 5, '6': 6, 'P8': 8}[x])


@cache
def centres(q):
    if q == 6:
        return sum(atlas(levels(), 3)[0], [])
    if q == 4:
        return [Hub]
    return shelves(q)


def seats(C, minimum):
    P, ids, _, _ = tables(C)[2]
    ballot = list(states(P))
    seats = []
    for i, t in enumerate(ids):
        if t not in P.terminals:
            continue
        D = P.inter[t]
        u, v = D
        p, = near(u)&near(v)&set(C)
        d = next(d for d in range(6) if port(p, d) == D)
        if minimum and any((f >> t & 1) != (t in P.sources)
                           and pin >> t & 1 and pin.bit_count() <= minimum
                           for f, pin in ballot):
            continue
        seats.append(((p, d), i, t))
    return seats, ballot


# arity, left and right stocks, centre cost, neutral contacts
FORMS = {
    'HD': (4, 'P10', '6', 1, 2),
    'HE': (4, 'P8', 'P8', 1, 2),
    'SE': (6, 'P8', '6', 2, 2),
    'ES': (8, '6', '6', 3, 2),
    'FS': (5, '6', 'W', 2, 1),
    'SF': (6, '5', 'W', 3, 0),
    'SB': (6, 'V', 'W', 3, 0),
}


@cache
def spec(tag, j):
    return sites_for(FORMS[tag], j)


@cache
def sites_for(form, j):
    """Build an ordered seat table without modifying the order-nine family index."""
    q, first, last, k, low = form
    C = centres(q)[j]
    if q == 4:
        return C, [Posts[a] for a in 'ABC'], [(0, 1), (0, 2)]
    L, ballot = seats(C, k if low < 2 else 0)
    sites = [s for s, i, t in L]
    motions = list(transforms(C, set(C)))
    sources = tables(C)[2][0].sources
    pairs = []
    for u, v in permutations(range(len(L)), 2):
        s, i, t = L[u]
        r, b, a = L[v]
        mask = (1 << t if low else 0) | (1 << a if low == 2 else 0)
        if min((pin & ~mask).bit_count() for f, pin in ballot) < k:
            continue
        if low == 1 and any((pin & ~mask & ~(1 << a)).bit_count() < k
                            for f, pin in ballot if (f >> a & 1) != (a in sources)):
            continue
        def same(x, y):
            return any(match(s, sites[x], g) and match(r, sites[y], g) for g in motions)
        if not any(same(x, y) or (first == last and same(y, x)) for x, y in pairs):
            pairs.append((u, v))
    return C, sites, pairs


@cache
def approved(tag, j, u, x):
    C, S, _ = spec(tag, j)
    return usable_ids(C, S[u], stock(x))


def options(tag):
    q, first, last, k, low = FORMS[tag]
    for j in range(len(centres(q))):
        C, S, pairs = spec(tag, j)
        for u, v in pairs:
            yield j, u, v, approved(tag, j, u, first), approved(tag, j, v, last)


def exchanges(tag, j, u, v):
    if FORMS[tag][1] != FORMS[tag][2]:
        return None
    C, S, _ = spec(tag, j)
    z = [p for p in transforms(C, set(C))
         if match(S[u], S[v], p) and match(S[v], S[u], p)]
    assert len(z) <= 1
    return z[0] if z else None


def plates(tag, j, u, v, left, right):
    _, first, last, *_ = FORMS[tag]
    C, S, _ = spec(tag, j)
    X = [turn(stock(first)[i], S[u]) for i in left]
    Y = [turn(stock(last)[i], S[v]) for i in right]
    ex = exchanges(tag, j, u, v)
    if ex:
        ranks = {frozenset(map_S(x, ex)): i for i, x in enumerate(X)}
        assert len(ranks) == len(X) == len(Y)
        right = sorted(right, key=lambda i: ranks[frozenset(turn(stock(last)[i], S[v]))])
        Y = [turn(stock(last)[i], S[v]) for i in right]
    return C, X, Y, left, right, ex
