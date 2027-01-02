"""Long-string thresholds at several adjacent cutoffs. See 07-search-mid.md."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path

import two_search as S
from critical import bracket, critical, sign
from finite import CASES, row
from two_search_more import on_axis


@lru_cache(None)
def contact(p, j):
    L, U = bracket(p, j+1, 9)
    assert sign(p, j+1, L) > 0 > sign(p, j+1, U)
    assert S.odd(L, p, j) < Q(j, j+1)
    return L, U


@lru_cache(None)
def band(p):
    assert 8 <= p <= 13
    return 25, 33, 75


def rates(p, m, Z):
    w = Q(Z, (p-1)**2)
    L = sum(comb(2*m-i, i)*w**i for i in range(m))/(comb(m+1, 2)*w**(m-1))
    M = sum(comb(2*m-1-i, i)*w**i for i in range(m))/(m*w**(m-1))
    c = 1-Q(3, 2*(p-1)*(p-2))
    d = comb(p//2, 2)
    odd = Q(4, p*p*(2*m+1))/(c*M)**2
    even = Q(4*(2*m+1)*(p+1), (m*(m+1)*d)**2)/L**2
    return odd, even


def endpoints(ps):
    print('P  j  k0  lower  upper  z0  odd/effective  even/effective (ceil, ppm)')
    for p in ps:
        first, last, start = band(p)
        assert start%2 == 1 and start > last and first > p
        z0 = int(critical(p, 9)[1][0])
        for j in range(first, last+1, 2):
            L, U = contact(p, j)
            Z = int(U)+1
            if p <= 13:
                assert Z <= 31657
                if p < 13:
                    assert U < contact(p+1, j)[0]
                else:
                    assert U < critical(14, 9)[1][0]
            else:
                assert U < critical(p+1, 9)[1][0]
            c = -S.odd(Q(z0), p, j)/z0
            o, e = rates(p, (start+1)//2, Z)
            assert z0 < L and max(o, e) < c
            print(p, j, start, S.decimal(L), S.decimal(U), z0, -(-o*10**6//c), -(-e*10**6//c))
    print('PASS first corrections, adjoining parameters and both rates', flush=True)


def targets(p, k):
    first, last, _ = band(p)
    if k > last:
        cap = 1+max(int(contact(p, j)[1]) for j in range(first, last+1, 2))
        yield last, last, Q(cap)
        return
    prev = Q(0)
    for j in range(min(k+1-k%2, last), first-1, -2):
        L, U = contact(p, j)
        if U <= prev:
            continue
        assert L >= prev
        yield min(k, j), j, Q(1+int(U))
        prev = L


def finite(task):
    from range131 import rows
    p, idx = task
    first, last, start = band(p)
    e, sh, d = CASES[idx]
    it = rows(p, e, sh, d, start+sh)
    for _ in range(first-2+sh):
        next(it)
    a, b = next(it), next(it)
    points = coeffs = exceptional = extra = 0
    for k in range(first-1, start):
        c = next(it)
        s, r = k+d, k+sh
        T = p*(r+1)
        lo = s+r-e
        assert T+2*s+1 < len(a)
        assert not any(b[:lo+1]) and b[lo+1]
        for N in (lo, T, T+2*s):
            for i, vector in enumerate((a, b, c), -1):
                assert vector[N+1] == S.Poly(row(r+i, s+i, N, p, e))
        vals = [(b[i]**2, a[i]*c[i]) for i in range(lo+1, T+2*s+2)]
        tail = vals[T-lo:]
        assert len(tail) == 2*s+1
        requests = list(targets(p, k))
        assert requests
        extra += len(requests)-1
        for K, j, U in requests:
            F, H = S.odd_factors(p, k, j)
            D = (k+1)*(K+2)
            C = D-K-1
            for N, (x, y) in enumerate(vals[:T-lo], lo):
                if not y:
                    continue
                assert S.positive(C*x-D*y, U, True) or on_axis(F*x-H*y, U), (
                    'point', p, idx, k, K, N+e)
                points += 1
            qrow = [C*x-D*y for x, y in tail]
            if not all(S.positive(f, U, i == 0) for i, f in enumerate(S.diffs(qrow))):
                orow = [F*x-H*y for x, y in tail]
                for i, f in enumerate(S.diffs(orow)):
                    if k == j and idx == 0:
                        if i == 2*s:
                            assert not f
                        if i == 2*s-1:
                            exceptional += 1
                            continue
                    assert S.positive(f, U, i == 0), ('tail', p, idx, k, K, i)
            coeffs += 2*s+1
        a, b = b, c
    assert exceptional == ((last-first)//2+1 if idx == 0 else 0)
    return p, ('IV', 'III', 'II', 'I')[idx], points, coeffs, exceptional, extra


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--flint-dir', type=Path)
    parser.add_argument('--jobs', type=int, default=1, choices=[1, 2, 3])
    parser.add_argument('--part', choices=['finite', 'roots'], default='finite')
    parser.add_argument('--p', type=int, nargs='+')
    args = parser.parse_args()
    ps = args.p or list(range(8, 14))
    path = str(args.flint_dir.resolve()) if args.flint_dir else None
    S.init(path)
    endpoints(ps)
    if args.part == 'roots':
        return
    with ProcessPoolExecutor(max_workers=args.jobs, initializer=S.init, initargs=(path,)) as pool:
        tasks = [(p, idx) for p in ps for idx in range(4)]
        print('P  direction  individual  Newton  distinguished  extra targets')
        out = []
        for t in pool.map(finite, tasks):
            out.append(t)
            print(*t, flush=True)
        print('PASS finite scores', *(sum(v) for v in zip(*(r[2:] for r in out))))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
