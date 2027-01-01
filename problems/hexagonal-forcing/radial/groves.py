"""Count admissible rooted subtree profiles for each five-arm parameter triple.

The 'nine' column counts actual tables given by the nine-ray construction.
The 'forest' column counts abstract profiles, hence bounds the number of
realizable tables from above. No coordinates enter this upper bound.
"""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
import argparse
import json


def partitions(n, k, low=1):
    if n == 0:
        yield ()
        return
    if k == 0:
        return
    for a in range(low, n+1):
        for rest in partitions(n-a, k-1, a):
            yield (a,)+rest


def merge(*sets):
    return tuple(sorted(j for part in sets for j in part))


@cache
def trees(n, k=5):
    assert n >= 1
    return frozenset(merge((n,), *profiles)
                     for p in partitions(n-1, k)
                     for profiles in product(*(trees(a, k) for a in p)))


@cache
def rays(n, ports):
    return frozenset(merge((n,), *(range(1, a+1) for a in p))
                     for p in partitions(n-1, ports))


def triples(n):
    for x in range(1, n//3+1):
        for y in range(1, n//4+1):
            z = (n-3*x-2*y)//2
            if y < z and 3*x+2*y+2*z == n:
                yield x, y, z


def arms(t):
    x, y, z = t
    return x, y, x+y, z, x+z


def profiles(t, nine=False):
    sets = [rays(a, 2 if i else 1) if nine else trees(a)
            for i, a in enumerate(arms(t))]
    return {merge(*v) for v in product(*sets)}


def signature(t, q):
    n = len(q)
    x, y, z = t
    h = 14+35*n
    T = Counter({2: 6*n+6, 35*(x+y+z)+2: 1})
    for j in q:
        for v in (35*j-13, 35*j):
            T[v+2] += 1
            T[h-v+2] += 1
    T.subtract(35*j+2 for j in t)
    assert all(c >= 0 for c in T.values())
    assert Counter({i: T[35*i-11] for i in set(q)}) == Counter(q)
    delta = Counter({j: c-T[h+4-j] for j, c in T.items() if 2 < j < h+2})
    assert +delta == Counter((35*(x+y+z)+2, h-35*x+2, h-35*y+2, h-35*z+2))
    return tuple(sorted((+T).items()))


def counts(n, detail=False):
    lo = hi = 0
    seen = set()
    for t in triples(n):
        q, a = profiles(t), profiles(t, nine=True)
        assert a <= q
        assert len(q) == len({sum((n+1)**i for i in r) for r in q})
        if n <= 18:
            for r in q:
                s = signature(t, r)
                assert s not in seen
                seen.add(s)
                assert len(r) == n and 2*max(r) < n
        lo += len(a)
        hi += len(q)
        if detail:
            print('   ', t, len(a), len(q))
    return lo, hi


def check():
    assert __debug__, 'checks require assertions'
    reference = [2, 0, 6, 6, 28, 17, 119, 79, 430, 372]
    for n, c in enumerate(reference, 9):
        assert counts(n)[1] == c
    t = (1, 1, 2)
    assert list(triples(9)) == [t]
    assert profiles(t) == profiles(t, nine=True)
    root = Path(__file__).resolve().parent
    data = root.parent/'data' if root.name == 'code' else root/'data'
    doc = json.loads((data/'branched38.json').read_text('utf8'))
    assert {signature(t, q) for q in profiles(t)} == {
        tuple(map(tuple, b['T'])) for pair in doc['pairs'] for b in pair}
    print('Matched the profile recurrence and four explicit 329-cell boards.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n', type=int, nargs='?', help='parameter N, where k = 4N+2')
    p.add_argument('--detail', action='store_true')
    a = p.parse_args()
    if a.n is None:
        check()
    print('N k nine forest')
    for n in range(9, 19) if a.n is None else [a.n]:
        print(n, 4*n+2, *counts(n, a.detail))
