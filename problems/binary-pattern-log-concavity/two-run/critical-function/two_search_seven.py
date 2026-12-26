"""Delayed (7,6) exception and neighboring starts. See 07-search-seven.md."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path

import two_search as S
import two_search_more as M
from critical import bracket, critical, sign
from finite import CASES, diff, row
from order354 import basis
from regular import data

CAP = 31657
START = 75
BLOCKS = {7: 34, 8: 26, 9: 22, 10: 19, 11: 18, 12: 16, 13: 15}
FIRST = {8: 9, 9: 11, 10: 11, 11: 13, 12: 15, 13: 19}
LAST = 23


@lru_cache(None)
def contact(P, j):
    if P > 7:
        L, U = bracket(P, j+1, 9)
        assert sign(P, j+1, L) > 0 > sign(P, j+1, U)
    else:
        assert j == 7
        a, b, c = [S.Poly(row(6+i, 6+i, 16, 7, 0)) for i in (-1, 0, 1)]
        assert len(b) == len(c) == 1 and len(a) == 2
        F, H = S.odd_factors(7, 6, 7)
        f = F*b*b-H*a*c
        v = [x > 0 for x in f if x]
        assert v[0] and not v[-1]
        assert sum(a != b for a, b in zip(v, v[1:])) == 1
        g = S.scaled(f, 1, S.SCALE)
        lo, hi = (CAP-1)*S.SCALE, CAP*S.SCALE
        assert g(lo) > 0 > g(hi)
        while hi-lo > 1:
            t = (lo+hi)//2
            if g(t) > 0:
                lo = t
            else:
                hi = t
        assert g(lo) > 0 > g(hi)
        L, U = Q(lo, S.SCALE), Q(hi, S.SCALE)
    assert U <= CAP and S.odd(L, P, j) < Q(j, j+1)
    return L, U


def requests():
    yield 7, 7
    for p in FIRST:
        for j in range(FIRST[p], LAST+1, 2):
            yield p, j


def endpoints():
    print('P  j  lower  upper  z0')
    for P, j in requests():
        L, U = contact(P, j)
        z0 = 840 if P == 7 else int(critical(P, 9)[1][0])
        m = (START+1)//2
        c = -S.odd(Q(z0), P, j)/z0
        for p in range(P, 14):
            w = Q(2*U, p*(p-1))
            d = sum(comb(2*m-i, i)*w**i for i in range(m))/(comb(m+1, 2)*w**(m-1))
            assert Q(16, p*p*(2*m+1))/d**2 < c, (p, P, j)
        assert L >= z0
        print(P, j, S.decimal(L), S.decimal(U), z0)
    assert critical(14, 9)[1][0] > CAP
    print('PASS all endpoint brackets and high-column rates', flush=True)


def lc_block(task):
    # Same 2-D order-ideal minimum as order354.check, rolling over j.
    p, m = task
    r, T = 2*m, 2*m*p+2
    n = T+2*r
    vectors = [data(p, r, w) for w in basis(p, m, 2*CAP)]
    def polar(x, y):
        v = [2*b*e-a*f-c*d for (a, b, c, _), (d, e, f, _) in zip(x, y)]
        return v[:T-1]+diff(v[T-1:T+2*r])
    states = [None]*n
    for j in range(m, -1, -1):
        lines = []
        for i in range(j+1):
            v = polar(vectors[i], vectors[j])
            assert len(v) == n
            lines.append(v if i == j else [2*x for x in v])
        for t, vals in enumerate(zip(*lines)):
            dp = states[t]
            if dp is None:
                if min(vals) >= 0:
                    continue
                dp = [0]*(2*m+1)
            s = v = 0
            for h in range(j, 2*m+1):
                if h <= 2*j:
                    s += vals[h-j]
                q = s + dp[h]
                if q < v:
                    v = q
                dp[h] = v
            states[t] = dp if v else None
    assert not any(states), ('block', p, m, next((i for i, dp in enumerate(states) if dp), None))
    return p, m, n


def small(p):
    even = sum(M.even_initial(p, rho, 32) for rho in (0, 1))
    short = M.lc_short(p, CAP, BLOCKS[p], START-3)
    return p, even, short


def chosen(p, k):
    if k > LAST:
        J = 7 if p == 7 else LAST
        yield p, J, J, Q(CAP)
        return
    largest = {}
    for P, j in requests():
        if P > p or j-1 > k:
            continue
        L, U = contact(P, j)
        if j in largest:
            assert L > largest[j][1]
        largest[j] = (P, U)
    for j, (P, U) in largest.items():
        yield P, 6 if P == 7 else min(k, j), j, U


def finite(task):
    from range131 import rows
    p, idx = task
    e, sh, d = CASES[idx]
    it = rows(p, e, sh, d, START+sh)
    for _ in range(5+sh):
        next(it)
    a, b = next(it), next(it)
    pts = coeffs = exceptions = 0
    for k in range(6, START):
        c = next(it)
        s, r = k+d, k+sh
        T = p*(r+1)
        assert T+2*s+1 < len(a)
        start = s+r-e
        assert not any(b[:start+1]) and b[start+1]
        for N in (start, T, T+2*s):
            for i, vector in enumerate((a, b, c), -1):
                assert vector[N+1] == S.Poly(row(r+i, s+i, N, p, e))
        vals = [(b[i]**2, a[i]*c[i]) for i in range(start+1, T+2*s+2)]
        baseline = vals[:T-start]
        tail = vals[T-start:]
        assert len(tail) == 2*s+1
        for P, K, j, U in chosen(p, k):
            F, H = S.odd_factors(P, k, j)
            D = (k+1)*(K+2)
            C = D-K-1
            for N, (x, y) in enumerate(baseline, start):
                if not y:
                    continue
                if p == 7 and k == 6 and idx == 1 and N == 16:
                    exceptions += 1
                    continue
                assert S.positive(C*x-D*y, U, True) or M.on_axis(F*x-H*y, U), (
                    'point', p, idx, k, P, K, N+e)
                pts += 1
            qrow = [C*x-D*y for x, y in tail]
            if not all(S.positive(f, U, i == 0) for i, f in enumerate(S.diffs(qrow))):
                orow = [F*x-H*y for x, y in tail]
                for i, f in enumerate(S.diffs(orow)):
                    if P > 7 and P == p and k == j and idx == 0:
                        if i == 2*s:
                            assert not f
                        if i == 2*s-1:
                            exceptions += 1
                            continue
                    assert S.positive(f, U, i == 0), ('tail', p, idx, k, P, K, i)
            coeffs += 2*s+1
        a, b = b, c
    return p, ('IV', 'III', 'II', 'I')[idx], pts, coeffs, exceptions


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--flint-dir', type=Path)
    parser.add_argument('--jobs', type=int, default=1, choices=[1, 2, 3])
    parser.add_argument('--part', choices=['all', 'smooth', 'finite', 'roots'], default='all')
    args = parser.parse_args()
    path = str(args.flint_dir.resolve()) if args.flint_dir else None
    S.init(path)
    endpoints()
    if args.part == 'roots':
        return
    with ProcessPoolExecutor(max_workers=args.jobs, initializer=S.init, initargs=(path,)) as pool:
        if args.part in ('all', 'smooth'):
            print('p  even  short')
            for v in pool.map(small, BLOCKS):
                print(*v, flush=True)
            print('p  m  absolute and Newton positions')
            tasks = [(p, m) for p, h in BLOCKS.items() for m in range(h, 2*h+h%2)]
            for v in pool.map(lc_block, tasks):
                print(*v, flush=True)
            print('PASS all smoothing checks', len(tasks), flush=True)
        if args.part in ('all', 'finite'):
            tasks = [(p, i) for i in range(4) for p in BLOCKS]
            out = list(pool.map(finite, tasks))
            print('p  direction  individual  Newton  distinguished')
            for v in sorted(out):
                print(*v)
            total = tuple(sum(v) for v in zip(*(r[2:] for r in out)))
            assert total[-1] == sum(1 for _ in requests())
            print('PASS finite scores', *total)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
