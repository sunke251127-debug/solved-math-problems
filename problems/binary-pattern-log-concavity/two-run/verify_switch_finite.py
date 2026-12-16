"""Exact certificates for finite length at every type-IV switch cutoff.

A list encodes a polynomial in z, lowest power first. Its length is kept
independent of n, even if its top coefficient is zero at some lengths.
The finite-difference bounds for n are proved in switches-finite.md.
"""

from functools import cache
from itertools import zip_longest
from math import comb
from fractions import Fraction as Q

from verify_switches import bracket


def sub(a, b):
    return [x-y for x, y in zip_longest(a, b, fillvalue=0)]


def mul(a, b):
    result = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                result[i+j] += x*y
    return result


def scale(a, m):
    return [m*x for x in a]


def derivative(a):
    return [i*x for i, x in enumerate(a) if i]


@cache
def choose(a, b):
    return comb(a, b) if a >= b >= 0 else 0


@cache
def row(n, k, p):
    """Weights by number of dimers in the downward, base-10 model."""
    if p == 1:
        return [choose(k-i, i)*choose(n-k+i, k+1) for i in range(k//2+1)]
    if p == 2:
        return [choose(k-i, i)*sum(choose(k-2*i, j)*choose(n-k-j, k+1)
                                   for j in range(k-2*i+1)) for i in range(k//2+1)]
    raise ValueError(p)


@cache
def gap(n, k, p):
    """Numerator and denominator of the original scaled gap."""
    a, b, c = [row(n, i, p) for i in (k-1, k, k+1)]
    d = mul(b, b)
    return scale(sub(d, mul(a, c)), k+1), d


def difference(x, y):
    a, b = x
    c, d = y
    return sub(mul(a, d), mul(b, c)), mul(b, d)


@cache
def adjacent(n, k, p):
    return difference(gap(n, k, p), gap(n, k+1, p))


def increment(n, k, p):
    return difference(adjacent(n+1, k, p), adjacent(n, k, p))[0]


def partial(n, k, p):
    a, b = adjacent(n, k, p)
    return sub(mul(derivative(a), b), mul(derivative(b), a))


def later(n, j, k, p):
    a, b = gap(n, k, p)
    c, d = gap(n, j, p)
    return sub(mul(a, d), mul(b, c))


def upper(n, j, p):
    a, b = gap(n, j, p)
    if p == 1:  # G_j < (25/26)(1+21/(n-36))
        return sub(scale(b, 25*(n-15)), scale(a, 26*(n-36)))
    # G_j < 41/42
    return sub(scale(b, 41), scale(a, 42))


def bernstein(a):
    """Coefficients of (1+x)^d a(x/(1+x)), with d fixed by list length."""
    d = len(a)-1
    return [sum(x*choose(d-j, i-j) for j, x in enumerate(a[:i+1])) for i in range(d+1)]


def certify(start, degree, polynomial, zero_start=None):
    """Strict for n >= start, 0 < z <= 1. Include z=0 from zero_start."""
    if zero_start is None:
        zero_start = start
    # One redundant sample checks that the next difference vanishes.
    grid = [bernstein(polynomial(start+i)) for i in range(degree+2)]
    width = len(grid[0])
    assert all(len(v) == width for v in grid)
    assert grid[0][-1] > 0 and polynomial(zero_start)[0] > 0
    assert start <= zero_start <= start+degree
    for i in range(degree+1):
        assert min(grid[0]) >= 0, (start, degree, i)
        grid = [sub(b, a) for a, b in zip(grid, grid[1:])]
    assert not any(grid[0])
    return (degree+1)*width


def dominance():
    tests = short = 0
    for p, last, tail, large in ((1, 9, 24, 37), (2, 3, 40, 81)):
        for j in range(1, last+1, 2):
            tests += certify(large, 2*j+3, lambda n: upper(n, j, p))
            for k in range(j+1, tail):
                degree = 2*(k+j+2)
                if p == 1:
                    start = k+1+(k+1)//2
                    zero = 2*k+1
                else:
                    # At n=2k+1 the right neighbor vanishes.
                    early = bernstein(later(2*k+1, j, k, p))
                    assert min(early) > 0
                    short += len(early)
                    start = zero = 2*k+2
                tests += certify(start, degree, lambda n: later(n, j, k, p), zero)
    return tests, short


def switches():
    tests = short = 0
    for p, k, first in ((1, 2, 9), (1, 4, 18), (1, 6, 62), (1, 8, 2308), (2, 2, 68)):
        start = 2*k+4 if p == 1 else 10
        minimum = k+2+(k+2)//2 if p == 1 else 2*k+3
        for n in range(minimum, start):
            c = bernstein(adjacent(n, k, p)[0])
            assert max(c) <= 0 and c[-1] < 0
            assert c[0] < 0 or not row(n, k+1, p)[0]
            short += len(c)
        for f in (increment, partial):
            tests += certify(start, 8*k+12, lambda n: f(n, k, p))
        assert start < first
        assert sum(adjacent(first-1, k, p)[0]) < 0 < sum(adjacent(first, k, p)[0])
        print(f"p={p}, K={k}: first strict switch at z=1 is n={first}.")
    return tests, short


def value(a, z):
    v = 0
    for c in reversed(a):
        v = v*z+c
    return v


def top(p, k):
    """Top three ordinary coefficients in n of d! times the gap numerator."""
    d, m = 4*k+6, p*(k+2)
    grid = [adjacent(m+j, k, p)[0] for j in range(d+1)]
    for _ in range(d-2):
        grid = [sub(b, a) for a, b in zip(grid, grid[1:])]
    u = grid[0]
    v = sub(grid[1], u)
    a = sub(sub(grid[2], grid[1]), v)
    # Newton basis d!/(d-i)! times (n-m) falling d-i
    t = range(m, m+d)
    b = sub(scale(v, d), scale(a, sum(t)))
    c = sub(scale(u, d*(d-1)), scale(v, d*sum(t[:-1])))
    c = sub(c, scale(a, -sum(x*y for x in t for y in t if x < y)))
    return a, b, c


def times(x, y):
    t = [a*b for a in x for b in y]
    return min(t), max(t)


def enclosure(a, z):
    lo = hi = Q(0)
    for c in reversed(a):
        lo, hi = times((lo, hi), z)
        lo, hi = lo+c, hi+c
    return lo, hi


def expansion(p, k):
    a, b, c = top(p, k)
    z = tuple(Q(t*p*p, 10**20) for t in bracket(k))
    assert value(a, z[0]) < 0 < value(a, z[1])
    da = enclosure(derivative(a), z)
    assert da[0] > 0
    inv = (1/da[1], 1/da[0])
    A = times(enclosure(scale(b, -1), z), inv)
    assert A[0] > 0
    # B/A = -(c/A + b' + a'' A/2)/a'
    part = [times(enclosure(c, z), (1/A[1], 1/A[0])),
            enclosure(derivative(b), z),
            times(enclosure(derivative(derivative(a)), z), (A[0]/2, A[1]/2))]
    shift = times(tuple(-sum(u[i] for u in part) for i in (1, 0)), inv)
    return A, shift


def first(p, k, z):
    """Least n with G_{n,k+1} < G_{n,k} for an above-threshold rational z."""
    assert (p, k) in ((1, 2), (1, 4), (1, 6), (1, 8), (2, 2))
    assert isinstance(z, Q) and 0 <= z <= 1
    a, _, _ = top(p, k)
    if value(a, z) <= 0:
        return None

    def switch(n):
        return value(adjacent(n, k, p)[0], z) > 0

    lo = 2*k+4 if p == 1 else 10
    assert not switch(lo)
    hi = 2*lo
    while not switch(hi):
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        m = (lo+hi)//2
        if switch(m):
            hi = m
        else:
            lo = m
    assert not switch(hi-1) and switch(hi)
    return hi


def check_expansion():
    for p, k, ap, shift, num, answer in (
        (1, 2, 4413389595, -2707144503, 1594320920, 156817571889),
        (1, 4, 13342486629, -21414665034, 3948754563, 1030100957631),
        (1, 6, 29913726036, -47075461792, 6681003683, 438787876694),
        (1, 8, 57199515403, -79888177122, 9760157102, 742047176746),
        (2, 2, 24574107980, -3018564422, 6377283679, 1954381586646),
    ):
        for (l, h), m in zip(expansion(p, k), (ap, shift)):
            assert Q(m, 10**9) < l <= h < Q(m+1, 10**9)
        assert first(p, k, Q(num-1, 10**10)) is None
        assert first(p, k, Q(num, 10**10)) == answer
        print(f"p={p}, K={k}: {num}/10^10 first switches at n={answer}.")
    assert first(1, 8, Q(49, 50)) == 14277


def literal():
    """Enumerate ending-one words and keep the entire extra-hit histogram."""
    from collections import Counter
    from itertools import product
    checked = 0
    for p in (1, 2):
        for i in range(1, p+2):
            extra = "1"*i+"0"*(p+2-i)
            for n in range(1, 15):
                counts = Counter()
                for prefix in product("01", repeat=n-1):
                    w = "".join(prefix)+"1"
                    t = sum(w.startswith(extra, j) for j in range(n))
                    counts[w.count("10")+t, t] += 1
                expected = {(k, t): v for k in range(n+1)
                            for t, v in enumerate(row(n, k, p)) if v}
                assert expected == counts
                checked += 2**(n-1)
    print(f"Checked {checked:,} literal word-pattern pairs.")


if __name__ == "__main__":
    literal()
    check_expansion()
    a, b = dominance()
    c, d = switches()
    print(f"Dominance: {a:,} mixed coefficients and {b:,} short cases.")
    print(f"Monotonicity: {c:,} mixed coefficients and {d:,} short cases.")
