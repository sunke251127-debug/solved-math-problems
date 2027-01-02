"""Full-axis bridge across the short- to long-string change at P=5.
Proof and exact coverage in 07-search-bridge.md.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path

import two_search as S
import two_search_more as M
from critical import bracket, sign
from finite import CASES, row
from tails import E

# P: (first K, cap, first analytic score, H, B, 100*alpha)
PARAMS = {5: (14, 1630, 121, 34, 42, 33),
          6: (14, 2670, 125, 23, 30, 46),
          7: (16, 4106, 131, 26, 32, 60)}
LAST = 27


def span(p):
    return p-2


def block(task):
    # Supply the new cap and reflection span to the existing exact order test.
    import order841 as O
    p, m, case = task
    _, cap, _, _, _, alpha = PARAMS[p]
    O.D, O.AVERAGE, O.span = 4*cap, 2*cap, span
    assert O.R.C == 1000
    failure = O.condition(p, m, alpha, case)
    assert failure is None, (task, failure)
    return task


def block_tasks():
    for p in PARAMS:
        _, _, _, H, B, _ = PARAMS[p]
        for case in (1, 2):
            yield p, B, case
        for m in range(H, 2*H+H%2):
            yield p, m, 0


def direct(task):
    import direct841 as D
    p, e = task
    _, cap, k0, H, B, alpha = PARAMS[p]
    assert D.Poly is S.Poly and D.core.Poly is S.Poly and D.C == 1000
    D.core.CAP = cap
    D.core.init()
    h, end = k0-1, 2*(H+B*e)
    total = 0
    for i, vec in enumerate(D.scan(p, e, h, end)):
        if i >= 2:
            total += D.check(p, e, i, max(h, i), alpha, vec)
    assert i == end-1
    return p, e, end, total


def seeds(p, h, cap):
    # Certify A_4 and A_5 in the marked case, after removing x^h.
    n = 2*h+p*7+1
    y = [S.Poly([comb(t+h-1, h-1)]) for t in range(n)]
    x = [S.Poly()]*n
    tests = 0
    for i in range(6):
        w = []
        a = S.Poly()
        for t in range(n):
            if t:
                a += y[t-1]
            if t > p:
                a -= y[t-p-1]
            b = a+y[t] if i == 0 else a
            w.append(b if t < p else b+x[t-p].left_shift(1))
        x, y = y, w
        if i < 4:
            continue
        T = p*(i+2)
        u, a = [S.Poly()], S.Poly()
        for t in range(1, T+2*h+1):
            a += y[t-1]
            if t > span(p):
                a -= y[t-1-span(p)]
            u.append(a)
        v = [S.Poly()]*p+x[:len(u)-p]
        for t in (T, T+2*h):
            assert x[t] == S.Poly(row(i, h-1, t+h-1, p, 1))
            assert y[t] == S.Poly(row(i+1, h-1, t+h-1, p, 1))
        f = [a*d-b*c for a, b, c, d in zip(u, u[1:], v, v[1:])]
        assert len(f) == T+2*h
        q = list(S.diffs(f[T:]))
        assert not q[-1]
        for m, g in enumerate(f[:T]+q):
            assert S.positive(g, Q(cap), False), ('seed', p, i, m)
        tests += len(f)
    return tests


def high():
    print('P  cap  k0  H  B  100*alpha  A4+A5  G lower bound (millionths)')
    for p, (_, cap, k0, H, B, alpha) in PARAMS.items():
        assert k0%2 and 2*H <= k0-2 and B%2 == 0 and B >= 4
        assert 0 <= alpha <= 100 and 1 <= span(p) <= p-2
        w = Q(2*cap, p*(p-1))
        err = (Q(p, 2*(p-1))+1/(4*w))*E(k0, w)
        rate = Q(k0+1, k0+2)*(1-(k0+2)*err)
        assert rate > Q(LAST+1, LAST+2)
        v = seeds(p, k0, cap)
        print(p, cap, k0, H, B, alpha, v, int(10**6*rate))
    print('PASS marked seeds and rates', flush=True)


@lru_cache(None)
def contact(p, K):
    j = K+1-K%2
    cap = PARAMS[p][1]
    WL, WU = bracket(p, j+1, 9)
    assert sign(p, j+1, WL) > 0 > sign(p, j+1, WU)
    if p == 5 and (14 <= K <= 22 or K == 24):
        k, n = K, 2*K+2
        a, b, c = [S.Poly(row(k+i, k+i, n, p, 0)) for i in (-1, 0, 1)]
        assert a == S.Poly([comb(n, 2*k-2), (k-2)*(2*k-3)])
        assert b == S.Poly([comb(n, 2*k)]) and c == S.Poly([1])
        F, H = S.odd_factors(p, k, j)
        f = F*b*b-H*a*c
        v = [x > 0 for x in f if x]
        assert v[0] and not v[-1]
        assert sum(x != y for x, y in zip(v, v[1:])) == 1
        g = S.scaled(f, 1, S.SCALE)
        lo, hi = 0, cap*S.SCALE
        assert g(hi) < 0
        while hi-lo > 1:
            mid = (lo+hi)//2
            if g(mid) > 0:
                lo = mid
            else:
                hi = mid
        assert g(lo) > 0 > g(hi)
        L, U = Q(lo, S.SCALE), Q(hi, S.SCALE)
        assert U < WL
    else:
        L, U, k, n = WL, WU, j, None
    assert L < U <= cap and S.odd(L, p, j) < Q(K+1, K+2)
    return j, k, n, L, U


def endpoints():
    print('P  K  j  k  n  lower  upper')
    for p, (first, _, _, _, _, _) in PARAMS.items():
        prev = None
        for K in range(first, LAST+1):
            j, k, n, L, U = contact(p, K)
            if prev:
                assert prev[1] < L or prev == (L, U)
            prev = (L, U)
            if p < 7:
                # For p=6, K=14,15 this uses the previous theorem at P=7.
                assert U < contact(p+1, K)[3]
            print(p, K, j, k, n or 'infinity', S.decimal(L), S.decimal(U))
    from critical import critical
    assert PARAMS[7][1] < critical(8, 9)[1][0]
    print('PASS roots and dominance', flush=True)


def finite(task):
    from range131 import rows
    p, idx = task
    first, cap, k0 = PARAMS[p][:3]
    e, sh, d = CASES[idx]
    it = rows(p, e, sh, d, k0+sh)
    for _ in range(first-1+sh):
        next(it)
    a, b = next(it), next(it)
    pts = coeffs = exceptions = 0
    for k in range(first, k0):
        c = next(it)
        s, r = k+d, k+sh
        T = p*(r+1)
        assert T+2*s+1 < len(a)
        start = s+r-e
        assert not any(b[:start+1]) and b[start+1]
        for N in (start, T, T+2*s):
            for i, vector in enumerate((a, b, c), -1):
                assert vector[N+1] == S.Poly(row(r+i, s+i, N, p, e))
        K = min(k, LAST)
        j, win, n, _, U = contact(p, K)
        if k > LAST:
            U = Q(cap)
        F, H = S.odd_factors(p, k, j)
        D = (k+1)*(K+2)
        C = D-K-1
        vals = [(b[i]**2, a[i]*c[i]) for i in range(start+1, T+2*s+2)]
        for N, (x, y) in enumerate(vals[:T-start], start):
            if not y:
                continue
            if k == win and idx == 1 and N == n:
                exceptions += 1
                continue
            assert S.positive(C*x-D*y, U, True) or M.on_axis(F*x-H*y, U), (
                'point', p, idx, k, K, N+e)
            pts += 1
        tail = vals[T-start:]
        assert len(tail) == 2*s+1
        qrow = [C*x-D*y for x, y in tail]
        if not all(S.positive(f, U, i == 0) for i, f in enumerate(S.diffs(qrow))):
            orow = [F*x-H*y for x, y in tail]
            for i, f in enumerate(S.diffs(orow)):
                if k == win and idx == 0 and n is None:
                    if i == 2*s:
                        assert not f
                    if i == 2*s-1:
                        exceptions += 1
                        continue
                assert S.positive(f, U, i == 0), ('tail', p, idx, k, K, i)
        coeffs += 2*s+1
        a, b = b, c
    return p, ('IV', 'III', 'II', 'I')[idx], pts, coeffs, exceptions


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--flint-dir', type=Path)
    parser.add_argument('--jobs', type=int, default=1, choices=[1, 2, 3])
    parser.add_argument('--part', choices=['all', 'blocks', 'direct', 'finite', 'roots'], default='all')
    parser.add_argument('--p', type=int, choices=list(PARAMS))
    args = parser.parse_args()
    ps = list(PARAMS) if args.p is None else [args.p]
    path = str(args.flint_dir.resolve()) if args.flint_dir else None
    S.init(path)
    high()
    endpoints()
    if args.part == 'roots':
        return
    with ProcessPoolExecutor(max_workers=args.jobs, initializer=S.init, initargs=(path,)) as pool:
        if args.part in ('all', 'blocks'):
            tasks = [v for v in block_tasks() if v[0] in ps]
            print('P  block size  case')
            for t in pool.map(block, tasks):
                print(*t, flush=True)
            print('PASS all blocks', len(tasks), flush=True)
        if args.part in ('all', 'direct'):
            print('P  mark  end  individual and Newton checks')
            tasks = [(p, e) for p in ps for e in (0, 1)]
            for t in pool.map(direct, tasks):
                print(*t, flush=True)
            print('PASS direct smoothing', flush=True)
        if args.part in ('all', 'finite'):
            tasks = [(p, idx) for p in ps for idx in range(4)]
            print('P  direction  individual  Newton  distinguished')
            out = []
            for t in pool.map(finite, tasks):
                out.append(t)
                print(*t, flush=True)
            total = tuple(sum(v) for v in zip(*(r[2:] for r in out)))
            assert total[-1] == sum({5: 13, 6: 7, 7: 6}[p] for p in ps)
            print('PASS finite scores', *total, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
