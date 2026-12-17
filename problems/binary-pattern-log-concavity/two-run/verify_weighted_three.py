"""Independent exact checks for the weighted length-three Lean theorems."""

from collections import Counter
from functools import cache
from fractions import Fraction as Q
from itertools import product
from math import comb, floor


def literal(n, base, extra):
    hist = Counter()
    for x in range(1 << (n - 1)):
        word = (format(x, f"0{n-1}b") if n > 1 else "") + "1"
        h = sum(word.startswith(extra, i) for i in range(n))
        k = h + sum(word.startswith(base, i) for i in range(n))
        hist[k, h] += 1
    return hist


@cache
def matchings(r):
    """Count edge subsets directly, recording whether they use edge 0."""
    hist = Counter()
    for mask in range(1 << max(r-1, 0)):
        if mask & (mask << 1) == 0:
            hist[r - mask.bit_count(), mask & 1] += 1
    return hist


@cache
def row(z, c, r):
    a = [Q(0)] * (r+1)
    for (i, edge), count in matchings(r).items():
        a[i] += count * c**edge * z**(r-i-edge)
    return a


def entry(n, r, s, z, c):
    return sum((v * comb(n-i, s) for i, v in enumerate(row(z, c, r))
                if i <= n), Q(0))


def critical(n):
    return Q(1, 2) + Q(3*(n*n-2*n-1), n*(n-1)*(n-3))


def first(z):
    j = floor(2 + 3/(z-Q(1, 2))) + 1
    return j + (z <= critical(j))


def check_words():
    counts = minors = 0
    for n, base, extra in product(range(1, 12), ("01", "10"), ("001", "011", "100", "110")):
        hist = literal(n, base, extra)
        offset = int(base[0] != extra[0])
        shift = int(base == "10" and extra[0] == "0")
        degree = int(base == "10" and extra[0] == "1")
        for z in (Q(0), Q(1, 3), Q(1, 2), Q(2, 3), Q(67, 72), Q(1)):
            c = Q(1) if offset else z
            b = [Q(0)] * (n+2)
            for (k, h), cnt in hist.items():
                b[k] += cnt*z**h
            for k in range(n+1):
                r, s = k+shift+offset, k+degree
                assert b[k] == entry(n, r, s, z, c)
                counts += 1
                if not k:
                    continue
                assert (b[k] > 0) == (s+((r+1)//2 if z else r-offset) <= n)
                d = b[k]**2 - b[k-1]*b[k+1]
                assert (d < 0) == (degree and k == 1 and z > Q(1, 2) and n >= first(z))
                if degree and k == 1 and n >= 4:
                    assert d == 4*comb(n, 4)*(critical(n)-z)
                elif b[k]:
                    assert d > 0
                minors += 1
    return counts, minors


def check_diagonals():
    tested = 0
    for z in (Q(0), Q(1, 7), Q(1, 2), Q(1)):
        for c in sorted({z, (2*z+1)/3, (1+z)/2, Q(1)}):
            for r in range(1, 16):
                a, b, d = (sum(row(z, c, j)) for j in (r-1, r, r+1))
                if r >= 2:
                    assert b*b-a*d == (-z)**(r-2)*(c*c+c-z)
                for s in range(max(1, r-2), r+2 if z == c else r):
                    for n in (s+(r+1)//2, s+r-1, s+r, s+2*r, 97, 10**5):
                        x, y, t = (entry(n, r+j, s+j, z, c) for j in (-1, 0, 1))
                        if y:
                            assert (s+1)*b*b*x*t < s*a*d*y*y
                            tested += 1
    return tested


def check_rounding():
    # Test both branches, exact ties and very small distances from 1/2.
    weights = {Q(a, b) for b in range(1, 80) for a in range(b//2+1, b+1)}
    weights.update(critical(n) for n in range(9, 251))
    weights.update(Q(1, 2) + Q(1, 10**j) for j in (5, 20, 100))
    weights.update(critical(10**j) for j in (5, 20, 100))
    assert first(Q(1)) == 9
    assert first(Q(67, 72)) == 10
    cases = Counter()
    for z in weights:
        n = first(z)
        assert n >= 9 and critical(n) < z <= critical(n-1)
        cases[n-floor(2+3/(z-Q(1, 2)))] += 1
    assert set(cases) == {1, 2}
    return len(weights), cases[2]


if __name__ == "__main__":
    a, b = check_words()
    c = check_diagonals()
    d, e = check_rounding()
    print(f"Length-three pairs: {a} literal entries, {b} adjacent minors, "
          f"{c} strict path bounds and {d} rounded lengths ({e} second choices).")
