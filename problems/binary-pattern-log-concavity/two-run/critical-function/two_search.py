"""Integer checks for the full-axis results in 07-search.md.

Run in the critical-function directory with python-flint 0.9.0.
python -B -E -S -X utf8 two_search.py --flint-dir PATH --jobs 3
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

from critical import bracket, sign
from finite import CASES, mass, row


# P: (least K tested, greatest K tested, integral activity cap, last finite k)
RANGES = {1: (4, 35, 34, 140), 2: (2, 21, 118, 104), 3: (4, 15, 222, 110)}
LENGTHS = {11: 51, 13: 32, 15: 32, 17: 34, 19: 36, 21: 39, 23: 41,
           25: 44, 27: 47, 29: 50, 31: 52, 33: 55, 35: 58}
SCALE = 10**9
Poly = None


def init(path):
    global Poly
    if path:
        sys.path.insert(0, path)
    from flint import fmpz_poly, ctx
    ctx.threads = 1
    Poly = fmpz_poly


@lru_cache(None)
def odd_factors(P, k, j):
    d = (k+1)*(j+2)
    c = Poly(mass(j, P, 0))**2
    return (d-j-1)*c + Poly([(j+1)**2]).left_shift(j), d*c


def odd(n, p, j):
    c = sum(a*n**i for i, a in enumerate(mass(j, p, 0)))
    return Q(j+1, j+2)*(1-(j+1)*n**j/c**2)


def scaled(f, a, b):
    """b^deg(f) f(a x / b) with integer coefficients."""
    if b == 1:
        return f(Poly([0, a]))
    return Poly([c*a**i*b**(len(f)-1-i) for i, c in enumerate(f)])


def positive(f, U, strict):
    """Certify f>0 (or >=0 if not strict) on (0,U]."""
    if not f:
        return not strict
    if min(f) >= 0:
        return True
    if U.denominator == 1:
        v = f(U.numerator)
        if v < 0 or (strict and not v):
            return False
        if f.leading_coefficient() < 0 and all(x >= 0 for x in f.coeffs()[:-1]):
            return True
    a = scaled(f, U.numerator, U.denominator)
    b = Poly(a.coeffs()[::-1])(Poly([1, 1]))
    return (not strict or b[0] > 0) and min(b) >= 0


@lru_cache(None)
def contact(p, j):
    n = LENGTHS.get(j) if p == 1 else None
    if n:
        a, b, c = [Poly(row(j+i, j+1+i, n, 1, 0)) for i in (-1, 0, 1)]
        u, v = odd_factors(1, j, j)
        f = u*b*b - v*a*c
        signs = [x > 0 for x in f if x]
        assert signs[0] and not signs[-1]
        assert sum(a != b for a, b in zip(signs, signs[1:])) == 1
        g = scaled(f, 1, SCALE)
        lo, hi = 0, RANGES[p][2]*SCALE
        assert g(hi) < 0
        while hi-lo > 1:
            t = (lo+hi)//2
            if g(t) > 0:
                lo = t
            else:
                hi = t
        assert g(lo) > 0 > g(hi)
        L, U = Q(lo, SCALE), Q(hi, SCALE)
        assert sign(p, j+1, U) > 0
    else:
        L, U = bracket(p, j+1, 9)
        assert sign(p, j+1, L) > 0 >= sign(p, j+1, U)
    assert 1 < L < U <= RANGES[p][2]
    assert odd(L, p, j) < Q(j, j+1)
    return L, U, n


def tail_constants():
    # p=1. All displayed comparisons are weakest at h=70.
    h = 70
    S, q = 2*h+3, comb(h+2, 3)
    assert (h+1)**2 > 34*(S+1)
    assert (h+1)*q > 34**2*S
    assert (h+1+Q(q, 68))**2 > 68*60*S
    assert Q(142, 143)*Q(59, 60) > Q(36, 37)
    # p=2. The odd row b is at least 105.
    b, w = 105, 118
    c = sum(a*w**i for i, a in enumerate(mass(b, 1, 0)))
    err = (1+Q(1, 4*w))*Q(w**b, c**2)
    assert Q(b, b+1)*(1-(b+2)*err) > Q(22, 23)
    # p=3. The paired singletons give the additional factor L_m(w).
    m, w = 56, Q(222, 3)
    L = sum(comb(2*m-i, i)*w**i for i in range(m))/(comb(m+1, 2)*w**(m-1))
    assert Q(16, 9*(2*m+1))/L**2 < -odd(Q(130), 3, 15)/130
    print('PASS infinite score bounds for p=1,2,3')


def diffs(values):
    while values:
        yield values[0]
        values = [b-a for a, b in zip(values, values[1:])]


@lru_cache(None)
def targets(p, k):
    # A larger j with a larger cap controls smaller j. The upper endpoints
    # need not increase from the first j, so keep every undominated request.
    first, last, cap, _ = RANGES[p]
    out = []
    for j in range(min(last, k+1-k%2), first, -2):
        _, U, n = contact(p, j)
        if k > last:
            U = Q(cap)
        if not out or U > out[-1][1]:
            out.append((j, U, n))
    assert out
    return tuple(out)


def worker(task):
    p, idx = task
    first, last, cap, hi = RANGES[p]
    e, sh, d = CASES[idx]
    from range131 import rows
    it = rows(p, e, sh, d, hi+1+sh+((hi+2)//3 if p == 1 else 0))
    for _ in range(first+sh-1):
        next(it)
    a, b = next(it), next(it)
    pts = coeffs = exceptions = extra = 0
    for k in range(first, hi+1):
        c = next(it)
        s, r = k+d, k+sh
        checks = targets(p, k)
        extra += len(checks)-1
        T = max(p*(r+1), 2*s+2, 1+(LENGTHS.get(k, 0) if p == 1 else 0))
        assert T+2*s+1 < len(a)
        # Check the recurrence against inclusion-exclusion around both ends.
        for N in (r+s-e, T, T+2*s):
            for i, vector in enumerate((a, b, c), -1):
                assert vector[N+1] == Poly(row(r+i, s+i, N, p, e))
        start = s+(r-e+1)//2 if p == 1 else s+r-e
        assert not any(b[:start+1]) and b[start+1]
        for j, U, n in checks:
            K = min(j, k)
            D = (k+1)*(K+2)
            C = D-K-1
            F, H = odd_factors(p, k, j)
            lead = idx == 0 and j == k
            for N in range(start, T):
                i = N+1
                if not a[i] or not c[i]:
                    continue
                assert b[i]
                if lead and N == n:
                    exceptions += 1
                    # The distinguished point was checked by contact().
                    continue
                x, y = b[i]**2, a[i]*c[i]
                assert positive(C*x-D*y, U, True) or positive(F*x-H*y, U, True), (
                    'point', p, idx, k, j, N+e)
                pts += 1
            # All Newton coefficients of a tail must use the SAME reference.
            qrow = [C*b[i]**2-D*a[i]*c[i] for i in range(T+1, T+2*s+2)]
            if not all(positive(f, U, i == 0) for i, f in enumerate(diffs(qrow))):
                orow = [F*b[i]**2-H*a[i]*c[i] for i in range(T+1, T+2*s+2)]
                for i, f in enumerate(diffs(orow)):
                    if lead and n is None and i == 2*s-1:
                        # This coefficient has the sign of d_j up to W_j.
                        exceptions += 1
                        continue
                    if lead and i == 2*s:
                        assert not f
                    assert positive(f, U, i == 0), ('tail', p, idx, k, j, i)
            coeffs += 2*s+1
        a, b = b, c
    assert exceptions == ((last-first+1)//2 if idx == 0 else 0)
    return p, ('IV', 'III', 'II', 'I')[idx], pts, coeffs, exceptions, extra


def decimal(x):
    a = x*SCALE
    assert a.denominator == 1
    q, r = divmod(a.numerator, SCALE)
    return f'{q}.{r:09d}'


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--flint-dir', type=Path)
    parser.add_argument('--jobs', type=int, default=1, choices=[1, 2, 3])
    parser.add_argument('--endpoints-only', action='store_true')
    args = parser.parse_args()
    path = str(args.flint_dir.resolve()) if args.flint_dir else None
    init(path)
    tail_constants()
    print('P  K-pair  j  n  lower  upper')
    for p, (first, last, _, _) in RANGES.items():
        for j in range(first+1, last+1, 2):
            L, U, n = contact(p, j)
            print(p, f'{j-1},{j}', j, n or 'infinity', decimal(L), decimal(U))
    if args.endpoints_only:
        return
    print('p  direction  individual  Newton  distinguished  extra-targets', flush=True)
    tasks = [(p, i) for i in range(4) for p in RANGES]
    with ProcessPoolExecutor(max_workers=args.jobs, initializer=init, initargs=(path,)) as pool:
        out = list(pool.map(worker, tasks))
    for res in sorted(out):
        print(*res)
    print('PASS fixed-p checks', *(sum(v) for v in zip(*(r[2:] for r in out))))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required.')
    main()
