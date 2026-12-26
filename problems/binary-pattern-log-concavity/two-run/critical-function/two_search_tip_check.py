"""Check the 158 p=1 root intervals of 07-search-tip.md independently.

The counts use the single binomial for a given number of dimers.
No polynomial package, generic inclusion-exclusion, or root solver is used.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path


TABLE = Path(__file__).resolve().parent/'verification'/'two_search_tip.txt'
SCALE = 10**9


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            out[i+j] += c*d
    return out


def value(a, z):
    """Evaluate a(z) multiplied by denominator(z)**degree(a)."""
    x, y = z.numerator, z.denominator
    q, v = 1, 0
    for t in reversed(a):
        v = v*x+t*q
        q *= y
    return v


def mass(k):
    return [comb(k-i, i) for i in range(k//2+1)]


def pair(k, z):
    c = mass(k)
    return value(c, z), value([i*t for i, t in enumerate(c)], z)


def check(j, n, lo, hi):
    assert n == 3*((j+1)//2)+(4 if j <= 69 else 3)
    assert lo*SCALE == int(lo*SCALE) and hi-lo == Q(1, SCALE)
    assert hi < min(354, Q(203*(j-1), 200))
    if j >= 101:
        assert lo > Q(49*j, 50)
    m = j+1
    d = (j+1)*(j+2)
    # Common lowest power across the three rows.
    start = 2*j-1-n
    assert start >= 0
    a, b, c = [[comb(k-i, i)*comb(n-k+i, k+1)
                for i in range(start, k//2+1)] for k in (j-1, j, j+1)]
    B, A = multiply(b, b), multiply(a, c)
    assert len(A) == len(B)+1
    residual = [(d-m)*x-d*y for x, y in zip(B+[0], A)]
    C = mass(j)
    f = multiply(multiply(C, C), residual)
    for i, v in enumerate(B):
        f[i+j] += m*m*v
    signs = [v > 0 for v in f if v]
    assert signs[0] and not signs[-1] and signs == sorted(signs, reverse=True)
    assert value(f, lo) > 0 > value(f, hi)
    # O_j(lo) < Q_{j-1}, then d_j(hi)>0 by the direct moment formula.
    assert lo.denominator*value(C, lo)**2 < m**3*lo.numerator**j
    (l, x), (b0, y), (r, z) = (pair(k, hi) for k in (j-1, j, j+1))
    assert 3*l*b0*r+2*m*y*l*r-j*x*b0*r-(j+2)*z*l*b0 > 0


def entries():
    """Yield (P,K,j,score,n,lo,hi) after all 158 checks."""
    if not __debug__:
        raise RuntimeError('Assertions are required.')
    lines = TABLE.read_text(encoding='utf-8-sig').splitlines()
    start = lines.index('j n lower upper')+1
    end = lines.index('PASS all root brackets')
    assert end-start == 158
    previous = Q(0)
    items = []
    for j, line in zip(range(37, 352, 2), lines[start:end], strict=True):
        jj, n, lo, hi = line.split()
        assert int(jj) == j
        n, lo, hi = int(n), Q(lo), Q(hi)
        assert previous < lo
        previous = hi
        check(j, n, lo, hi)
        for k in (j-1, j):
            items.append((1, k, j, j, n, lo, hi))
    yield from items


if __name__ == '__main__':
    print('PASS independent root intervals', sum(1 for _ in entries())//2)
