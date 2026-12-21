"""All weights and unbounded p for the low scores of 07-search-low.md."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path

import two_search as S
from critical import critical
from finite import CASES, row
from two_search_mid import rates


# Cases with first odd index <= P and a known finite failure.
EXCEPT = {(5, 4), (5, 5), (6, 4), (6, 5), (7, 4), (7, 6)}
LAST = 15


def first_odd(k):
    return k+1-k%2


@lru_cache(None)
def target(p, k):
    # Largest K that occurs among the remaining pairs with P<=p and K<=k.
    K = max(K for P in range(1, p+1) for K in range(1, k+1)
            if first_odd(K) <= P and (P, K) not in EXCEPT)
    j = first_odd(K)
    assert j <= p and K == min(k, j)
    return K, j


@lru_cache(None)
def multipliers():
    return tuple(S.Poly([a, b])**16 for a, b in ((1, 1), (1, 100), (100, 1)))


def entire(f, strict):
    if not f:
        return not strict
    return min(f) >= 0 or any(min(f*v) >= 0 for v in multipliers())


def fixed(task):
    from range131 import rows
    p, hi = task
    pts = coeffs = groups = 0
    for idx, (e, sh, d) in enumerate(CASES):
        it = rows(p, e, sh, d, hi+1+sh+((hi+2)//3 if p == 1 else 0))
        for _ in range(sh):
            next(it)
        a, b = next(it), next(it)
        for k in range(1, hi+1):
            c = next(it)
            if k <= LAST and p >= max(8, first_odd(k)):
                a, b = b, c
                continue
            K, j = target(p, k)
            F, H = S.odd_factors(p, k, j)
            D = (k+1)*(K+2)
            C = D-K-1
            s, r = k+d, k+sh
            T = max(p*(r+1), 2*s+2)
            lo = s+((r-e+1)//2 if p == 1 else r-e)
            assert T+2*s+1 < len(a)
            assert not any(b[:lo+1]) and b[lo+1]
            for N in (lo, T, T+2*s):
                for i, v in enumerate((a, b, c), -1):
                    assert v[N+1] == S.Poly(row(r+i, s+i, N, p, e))
            for N in range(lo, T):
                t = N+1
                if not a[t] or not c[t]:
                    continue
                assert b[t]
                x, y = b[t]**2, a[t]*c[t]
                assert entire(F*x-H*y, True) or entire(C*x-D*y, True), (
                    'point', p, k, idx, N+e)
                pts += 1
            tail = [(b[t]**2, a[t]*c[t]) for t in range(T+1, T+2*s+2)]
            assert any(all(entire(f, h == 0) for h, f in enumerate(
                       S.diffs([u*x-v*y for x, y in tail])))
                       for u, v in ((F, H), (C, D))), ('tail', p, k, idx)
            coeffs += 2*s+1
            groups += 1
            a, b = b, c
    assert groups == 4*(hi if p < 8 else hi-(p-1+p%2))
    return p, hi, groups, pts, coeffs


def chart(task):
    k, idx = task
    e, sh, d = CASES[idx]
    r, s = k+sh, k+d
    j = first_odd(k)
    p0 = max(8, j)
    assert target(p0, k) == (k, j)
    degree = 2*(r+s)
    mult = S.Poly([1, 2])**8
    tests = positive = extra = 0

    def diffcheck(values):
        nonlocal tests, extra
        for u, f in enumerate(S.diffs(values)):
            tests += 1
            if f and min(f) < 0:
                assert min(f*mult) >= 0, (k, idx, M, u)
                extra += 1

    def at(t, p):
        nonlocal positive
        N = M*p+t
        x = S.Poly([0, p*p])
        a, b, c = (S.Poly(row(r+i, s+i, N, p, e))(x) for i in (-1, 0, 1))
        f = F*b**2-H*a*c
        assert bool(b) == (N >= r+s-e)
        if b:
            assert f
            positive += 1
        return f

    for M in range(1, r+2):
        F, H = (k+1, k+2) if M == r+1 and r%2 == 0 else S.odd_factors(1, k, j)
        if M <= r:
            for t in range(p0):
                diffcheck([at(t, p0+v) for v in range(degree+1)])
            grid = [[at(p0+u, p0+1+u+v) for v in range(degree+1-u)]
                    for u in range(degree+1)]
        else:
            grid = [[at(u, p0+v) for v in range(degree+1-u)]
                    for u in range(degree+1)]
        tmp = [list(S.diffs(line)) for line in grid]
        for v in range(degree+1):
            diffcheck([line[v] for line in tmp[:degree+1-v]])
    assert tests == r*p0*(degree+1)+(r+1)*comb(degree+2, 2)
    return k, r*(p0+1)+1, tests, positive, extra


def high():
    print('p  j  z0  slope bound  odd target at z0')
    for p, z0 in enumerate((4, 34, 130, 353), 1):
        assert critical(p, 9)[1][0] > z0
        K, j = target(p, 75)
        assert K == j == p-1+p%2
        rate = Q(2, 3)*(1+Q(2, 77)) if p == 1 else Q(4, (p-1)**2*77)
        c = -S.odd(Q(z0), p, j)/z0
        assert rate < c
        print(p, j, z0, rate, c)
    print('PASS high scores for p=1,...,4')
    assert critical(14, 9)[1][0] > 31657
    print('p  j  z0  upper ratios for odd and even rows (ceil, ppm)')
    for p in range(7, 14):
        z0 = 840 if p == 7 else int(critical(p, 9)[1][0])
        K, j = target(p, 75)
        assert K == j == p-1+p%2
        c = -S.odd(Q(z0), p, j)/z0
        o, e = rates(p, 38, 31657)
        assert max(o, e) < c
        print(p, j, z0, -(-o*10**6//c), -(-e*10**6//c))
    print('PASS high scores for p=7,...,13', flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--flint-dir', type=Path)
    parser.add_argument('--jobs', type=int, default=1, choices=[1, 2, 3])
    parser.add_argument('--part', choices=['all', 'fixed', 'charts'], default='all')
    args = parser.parse_args()
    path = str(args.flint_dir.resolve()) if args.flint_dir else None
    S.init(path)
    if args.part != 'charts':
        high()
    with ProcessPoolExecutor(max_workers=args.jobs, initializer=S.init, initargs=(path,)) as pool:
        if args.part != 'fixed':
            tasks = [(k, i) for k in range(LAST, 0, -1) for i in range(4)]
            print('k  charts  Newton  supported  multiplied')
            out = []
            for v in pool.map(chart, tasks):
                out.append(v)
                if len(out)%4 == 0:
                    print(v[0], *(sum(t) for t in zip(*(r[1:] for r in out[-4:]))), flush=True)
            print('PASS all-p charts', *(sum(t) for t in zip(*(r[1:] for r in out))))
        if args.part != 'charts':
            tasks = [(p, 74) for p in range(1, LAST)]
            print('p  last k  groups  individual  Newton')
            out = []
            for v in pool.map(fixed, tasks):
                out.append(v)
                print(*v, flush=True)
            print('PASS fixed p', *(sum(t) for t in zip(*(r[2:] for r in out))))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
