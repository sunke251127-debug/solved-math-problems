"""Full-axis integer certificate for P=4..7, see 07-search-more.md."""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path

import two_search as S
from critical import bracket, sign
from finite import CASES, diff, row
from order354 import basis, check
from regular import data

# Actual p: cap, first k handled analytically, ordinary block threshold
PARAMS = {4: (679, 97, 0), 5: (679, 73, 21),
          6: (1644, 101, 17), 7: (3670, 93, 17)}
# P, first and last K, cap, weight at which -O_j/z is bounded below,
# highest actual p that must still be checked
BANDS = [(4, 4, 19, 679, 353, 6), (5, 4, 11, 505, 280, 6),
         (5, 12, 13, 576, 354, 6), (6, 4, 13, 1644, 434, 7),
         (7, 4, 4, 841, 840, 7), (7, 8, 15, 3670, 840, 7)]


@lru_cache(None)
def contact(P, K):
    j = K+1-K%2
    if P == 4 or (P == 6 and K >= 9) or (P == 7 and K >= 8):
        k, n = j, None
        L, U = bracket(P, j+1, 9)
        assert sign(P, j+1, L) > 0 > sign(P, j+1, U)
    else:
        k = max(5, K) if P == 5 else K
        n = 2*k+P-3
        a, b, c = [S.Poly(row(k+i, k+i, n, P, 0)) for i in (-1, 0, 1)]
        assert len(b) == len(c) == 1 and len(a) == 2
        F, H = S.odd_factors(P, k, j)
        f = F*b*b-H*a*c
        v = [x > 0 for x in f if x]
        assert v[0] and not v[-1]
        assert sum(i != j0 for i, j0 in zip(v, v[1:])) == 1
        g = S.scaled(f, 1, S.SCALE)
        lo, hi = 0, PARAMS[P][0]*S.SCALE
        assert g(hi) < 0
        while hi-lo > 1:
            m = (lo+hi)//2
            if g(m) > 0:
                lo = m
            else:
                hi = m
        assert g(lo) > 0 > g(hi)
        L, U = Q(lo, S.SCALE), Q(hi, S.SCALE)
    assert S.odd(L, P, j) < Q(K+1, K+2)
    return j, k, n, L, U


def endpoints():
    print('P  K  j  k  n  lower  upper')
    for P, lo, hi, cap, z0, last in BANDS:
        for K in range(lo, hi+1):
            j, k, n, L, U = contact(P, K)
            assert z0 <= L < U <= cap
            print(P, K, j, k, n or 'infinity', S.decimal(L), S.decimal(U))
        for p in range(P, last+1):
            C, k0, _ = PARAMS[p]
            assert cap <= C and k0%2
            m = (k0+1)//2
            w = Q(2*cap, p*(p-1))
            f = sum(comb(2*m-i, i)*w**i for i in range(m))/(comb(m+1, 2)*w**(m-1))
            rate = Q(16, p*p*(2*m+1))/f**2
            assert rate < -S.odd(Q(z0), P, hi+1-hi%2)/z0, (P, hi, p)
    print('PASS all endpoint tests and infinite score constants', flush=True)


def lc_block(p, m, cap):
    # 02-orders.md. For the ordinary block only log concavity is needed.
    r, t0 = 2*m, 2*m*p+2
    vectors = [data(p, r, w) for w in basis(p, m, 2*cap)]
    def polar(x, y):
        v = [2*b*e-a*f-c*d for (a, b, c, _), (d, e, f, _) in zip(x, y)]
        return v[:t0-1]+diff(v[t0-1:t0+2*r])
    q = []
    for j in range(m+1):
        line = []
        for i in range(j+1):
            v = polar(vectors[i], vectors[j])
            line.append(v if i == j else [2*u for u in v])
        q.append(line)
    size = len(q[0][0])
    assert size == t0+2*r and check(q, m, size) is None, ('block', p, m)
    return size


def lc_short(p, cap, H, h):
    n = 2*p*H+2*h+10
    curr = [S.Poly([comb(t-1, h-1)]) if t >= h else S.Poly() for t in range(n)]
    prev = [S.Poly()]*n
    tests = 0
    for i in range(1, 2*H):
        y = S.Poly()
        new = [S.Poly()]
        for t in range(1, n):
            y += curr[t-1]
            if t > p:
                y -= curr[t-p-1]
            new.append(y if t < p else y+prev[t-p].left_shift(1))
        prev, curr = curr, new
        T = i*p+2
        for t in (T, T+2*h):
            assert curr[t] == S.Poly(row(i, h-1, t-1, p, 0))
        arr = [curr[t]**2-curr[t-1]*curr[t+1] for t in range(1, T+2*h+1)]
        vals = arr[:T-1]+list(S.diffs(arr[T-1:]))
        assert not vals[-1] and not vals[-2]
        for j, v in enumerate(vals):
            assert S.positive(v, Q(cap), False), ('short', p, i, j+1)
        tests += len(vals)
    return tests


def even_initial(p, rho, m0):
    from all_short import difference
    from last_space import deltas
    sz = 4*p+9
    A = [[difference(p, rho, m, t) for t in range(p+3, p+3+sz)]
         for m in range(m0, m0+sz)]
    B = [list(deltas(row)) for row in A]
    C = [list(deltas(row)) for row in zip(*B)]
    assert min(map(min, C)) >= 0 and A[0][0] > 0
    return sz*sz


def smooth(p):
    cap, k0, H = PARAMS[p]
    assert k0 >= 65 and H >= 2
    even = sum(even_initial(p, rho, 32) for rho in (0, 1))
    short = lc_short(p, cap, H, k0-3)
    blocks = sum(lc_block(p, m, cap) for m in range(H, 2*H+H%2))
    return p, even, short, blocks


def targets(p, k):
    if k >= 20:
        # Deliberately stronger common test for all allowed starts.
        yield p, 19, 19, None, 0, Q(PARAMS[p][0])
        return
    for P, lo, hi, _, _, last in BANDS:
        if P <= p <= last:
            for K in range(lo, min(k, hi)+1):
                j, win, n, _, U = contact(P, K)
                yield P, K, j, win, n, U


def on_axis(f, U):
    if S.positive(f, U, True):
        return True
    return S.positive(f, Q(100), True) and min(f(S.Poly([100, 1]))) > 0


def finite(task):
    from range131 import rows
    p, idx = task
    _, k0, _ = PARAMS[p]
    e, sh, d = CASES[idx]
    it = rows(p, e, sh, d, k0+sh)
    for _ in range(3+sh):
        next(it)
    a, b = next(it), next(it)
    pts = coeffs = exceptions = 0
    for k in range(4, k0):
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
        for P, K, j, win, n, U in targets(p, k):
            F, H = S.odd_factors(P, k, j)
            D = (k+1)*(K+2)
            C = D-K-1
            lead = (P == p and k == win)
            for N, (x, y) in enumerate(baseline, start):
                if not y:
                    continue
                if lead and idx == 1 and N == n:
                    exceptions += 1
                    continue
                assert S.positive(C*x-D*y, U, True) or on_axis(F*x-H*y, U), (
                    'point', p, idx, k, P, K, N+e)
                pts += 1
            qrow = [C*x-D*y for x, y in tail]
            if not all(S.positive(f, U, i == 0) for i, f in enumerate(S.diffs(qrow))):
                orow = [F*x-H*y for x, y in tail]
                for i, f in enumerate(S.diffs(orow)):
                    if lead and idx == 0 and n is None:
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
            print('p  even  short  blocks')
            for v in pool.map(smooth, (5, 6, 7)):
                print(*v, flush=True)
            print('PASS unmarked smoothing and marked even initial terms', flush=True)
        if args.part in ('all', 'finite'):
            tasks = [(p, i) for i in range(4) for p in PARAMS]
            out = list(pool.map(finite, tasks))
            print('p  direction  individual  Newton  distinguished')
            for v in sorted(out):
                print(*v)
            total = tuple(sum(v) for v in zip(*(r[2:] for r in out)))
            assert total[-1] == sum(hi-lo+1 for _, lo, hi, _, _, _ in BANDS)
            print('PASS finite scores', *total)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
