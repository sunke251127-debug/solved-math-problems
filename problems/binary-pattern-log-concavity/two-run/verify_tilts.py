"""Exact finite regressions for the full-support tilt criterion.

No polynomial root finder is needed. The coefficientwise majorant in
majorants() gives a valid test constant even when it is not optimal.
For binomial powers and several non-binomial examples we additionally
test the sharp constants from the untwisted convolution.
"""
from fractions import Fraction
from itertools import product
from math import comb


def conv(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return tuple(h)


def power(f, n):
    g = (1,)
    for _ in range(n):
        g = conv(f, g)
    return g


def convex(f):
    q = [Fraction(y, x) for x, y in zip(f, f[1:])] + [Fraction(0)]
    return all(a+c >= 2*b for a, b, c in zip(q, q[1:], q[2:]))


def rows(m):
    for v in product(range(4), repeat=m+1):
        I = [i for i, x in enumerate(v) if x]
        if not I or I[-1] - I[0] + 1 != len(I):
            continue
        if all(y*y >= x*z for x, y, z in zip(v, v[1:], v[2:])):
            yield v


def majorants(f, g):
    p = [[0] * len(f) for _ in range(len(f)+len(g)-1)]
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            p[i+j][i] = x*y
    bounds = []
    for L, C, R in zip(p, p[1:], p[2:]):
        numerator, denominator = conv(L, R), conv(C, C)
        assert all(not x or y > 0 for x, y in zip(numerator, denominator))
        q = max(Fraction(x, y) for x, y in zip(numerator, denominator) if y)
        bounds.append((q.numerator, q.denominator))
    return bounds


def regress(f, g, sharp):
    assert all(convex(r) and convex(r[::-1]) for r in (f, g)), (f, g)
    m, n = len(f)-1, len(g)-1
    H = conv(f, g)
    bounds = majorants(f, g)
    if sharp:
        bounds = [(x*z, y*y) for x, y, z in zip(H, H[1:], H[2:])]
    A = [tuple(x*y for x, y in zip(f, a)) for a in rows(m)]
    B = [tuple(x*y for x, y in zip(g, b)) for b in rows(n)]
    centers = 0
    attained = [False]*len(bounds)
    for a in A:
        for b in B:
            z = conv(a, b)
            for i, (p, q) in enumerate(bounds):
                x, y, w = z[i:i+3]
                assert x*w*q <= y*y*p, (f, g, a, b, i, p, q)
                centers += y > 0
                if y and x*w*q == y*y*p:
                    attained[i] = True
    if sharp:
        assert all(attained)
    return centers


def rigidity():
    refs = [(1,) + x for m in range(1, 5)
            for x in product(range(1, 5), repeat=m)]
    count = both = 0
    powers = {(f, n): power(f, n) for f in refs for n in range(1, 5)}
    for f in refs:
        m = len(f)-1
        D = tuple(i*x for i, x in enumerate(f))
        for g in refs:
            n = len(g)-1
            H, L = conv(f, g), conv(D, g)
            linear = all((m+n)*x == m*k*y for k, (x, y) in enumerate(zip(L, H)))
            assert linear == (powers[f, n] == powers[g, m])
            if m == n:
                assert linear == (f == g)
            count += 1
            both += linear
    return count, both


def main():
    bins = [tuple(comb(m, i) for i in range(m+1)) for m in range(1, 5)]
    tests = [(f, g, True) for i, f in enumerate(bins) for g in bins[:i+1]]
    for f in [(1, 2, 2), (1, 3, 2), (2, 3, 1), (1, 3, 3), (2, 6, 3)]:
        tests.append((f, f, True))
    extra = [(1, 4, 5, 2), (1, 4, 3, 1), (2, 5, 4, 1), (1, 3, 1)]
    tests.extend((f, g, False) for f in extra for g in bins)
    centers = sum(regress(*case) for case in tests)
    pairs, same = rigidity()
    U = (1, 1, 1)
    assert not convex(U)
    assert conv((0, 1, 0), U) == (0, 1, 1, 1, 0)
    # 4 P_2^2 - 9 P_1 P_3 = (t-1)^2(4t^2+7t+4).
    assert tuple(4*x-9*y for x, y in zip(conv(U, U), conv((1, 1, 0), (0, 1, 1)))) == \
        conv((1, -2, 1), (4, 7, 4))
    print(f"{len(tests):,} reference pairs, {centers:,} positive centers.")
    print(f"{pairs:,} mean and power comparisons, {same:,} simultaneous identities.")


if __name__ == "__main__":
    main()
