"""Window up to 130379 for short cutoffs. See 07-search-fill.md."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

import two_search as S
import two_search_more as M
import two_search_seven as V
from critical import critical
from finite import CASES, row
from two_search_mid import rates, contact


START = 49
H = {12: 20, 13: 18, 14: 20, 15: 20, 16: 18, 17: 18, 18: 18, 19: 18}


def cap(p):
    return 64112 if p < 14 else 130379


def last(p):
    return 17 if p < 14 else 33


def pair(p, j):
    return p < j <= last(p) and contact(p, j)[1] < cap(p)


def roots():
    print('P  j  lower  upper  root in window')
    count = 0
    for p in H:
        for j in range(p+1+p%2, last(p)+1, 2):
            a, b = contact(p, j)
            assert a > cap(p) or b < cap(p)
            if p+1 < j:
                assert b < contact(p+1, j)[0]
            hit = pair(p, j)
            count += hit
            print(p, j, S.decimal(a), S.decimal(b), int(hit))
    assert critical(20, 9)[1][0] > cap(19)
    print('PASS root brackets and neighboring P, cutoffs with root inside', 2*count)
    print('p  last  cap  H  z0  upper ratios for odd and even rows (ceil, ppm)')
    for p in H:
        z0 = int(critical(p, 9)[1][0])
        assert 2*H[p] <= START-3 and H[p]%2 == 0
        c = -S.odd(Q(z0), p, last(p))/z0
        o, e = rates(p, (START+1)//2, cap(p))
        assert max(o, e) < c
        print(p, last(p), cap(p), H[p], z0, -(-o*10**6//c), -(-e*10**6//c))
    print('PASS high scores', flush=True)


def small(p):
    return p, M.lc_short(p, cap(p), H[p], START-3)


def block(task):
    V.CAP = cap(task[0])
    return V.lc_block(task)


@lru_cache(None)
def requests(p, k):
    K = min(k, last(p))
    j = K+1-K%2
    Z = Q(cap(p))
    if k == j and pair(p, j):
        # The smaller reference is still required all the way to Z.
        return ((K, j, Q(int(contact(p, j)[1])+1), True), (j-2, j-2, Z, False))
    return ((K, j, Z, False),)


def finite(task):
    from range131 import rows
    p, idx = task
    e, sh, d = CASES[idx]
    first = p+p%2 if p < 15 else 16
    it = rows(p, e, sh, d, START+sh)
    for _ in range(first-1+sh):
        next(it)
    a, b = next(it), next(it)
    pts = coeffs = exceptions = 0
    for k in range(first, START):
        c = next(it)
        s, r = k+d, k+sh
        T = p*(r+1)
        assert T+2*s+1 < len(a)
        lo = s+r-e
        assert not any(b[:lo+1]) and b[lo+1]
        for N in (lo, T, T+2*s):
            for i, vector in enumerate((a, b, c), -1):
                assert vector[N+1] == S.Poly(row(r+i, s+i, N, p, e))
        vals = [(b[i]**2, a[i]*c[i]) for i in range(lo+1, T+2*s+2)]
        tail = vals[T-lo:]
        assert len(tail) == 2*s+1
        for K, j, U, lead in requests(p, k):
            F, H0 = S.odd_factors(p, k, j)
            D = (k+1)*(K+2)
            C = D-K-1
            for N, (x, y) in enumerate(vals[:T-lo], lo):
                if not y:
                    continue
                assert S.positive(C*x-D*y, U, True) or M.on_axis(F*x-H0*y, U), (
                    'point', p, idx, k, K, N+e)
                pts += 1
            qrow = [C*x-D*y for x, y in tail]
            if not all(S.positive(f, U, i == 0) for i, f in enumerate(S.diffs(qrow))):
                orow = [F*x-H0*y for x, y in tail]
                for i, f in enumerate(S.diffs(orow)):
                    if lead and idx == 0:
                        assert k == K == j and p < j
                        if i == 2*s:
                            assert not f
                        if i == 2*s-1:
                            exceptions += 1
                            continue
                    assert S.positive(f, U, i == 0), ('tail', p, idx, k, K, i)
            coeffs += 2*s+1
        a, b = b, c
    expected = sum(pair(p, j) for j in range(p+1+p%2, last(p)+1, 2))
    assert exceptions == (expected if idx == 0 else 0)
    return p, ('IV', 'III', 'II', 'I')[idx], pts, coeffs, exceptions


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--flint-dir', type=Path)
    parser.add_argument('--jobs', type=int, default=1, choices=[1, 2, 3])
    parser.add_argument('--part', choices=['all', 'smooth', 'finite', 'roots'], default='all')
    args = parser.parse_args()
    path = str(args.flint_dir.resolve()) if args.flint_dir else None
    S.init(path)
    roots()
    if args.part == 'roots':
        return
    with ProcessPoolExecutor(max_workers=args.jobs, initializer=S.init, initargs=(path,)) as pool:
        if args.part in ('all', 'smooth'):
            print('p  short')
            for v in pool.map(small, H):
                print(*v, flush=True)
            print('p  m  absolute and Newton positions')
            tasks = [(p, m) for p, h in H.items() for m in range(h, 2*h)]
            for v in pool.map(block, tasks):
                print(*v, flush=True)
            print('PASS all smoothing checks', len(tasks), flush=True)
        if args.part in ('all', 'finite'):
            print('p  direction  individual  Newton  distinguished')
            tasks = [(p, i) for i in range(4) for p in H]
            out = []
            for v in pool.map(finite, tasks):
                out.append(v)
                print(*v, flush=True)
            print('PASS finite scores', *(sum(t) for t in zip(*(r[2:] for r in out))))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
