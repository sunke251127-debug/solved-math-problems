"""Check the three entries at the first score directly from binary words."""

from fractions import Fraction as F
from itertools import product
from math import comb


def entries(base, start, p, n, z):
    """Closed forms for the first three scores, with N adjusted for the ends."""
    e = int(base != start)
    N = n-e
    shift = int(base and not start)
    degree = int(base and start)

    def b(j, i):
        return comb(N-i*p, j) if N >= i*p else 0

    def tile(r, s):
        if r < 0:
            return 0
        if r == 0:
            return b(s, 0)
        if r == 1:
            return b(s+1, 0) - b(s+1, 1)
        if r == 2:
            return b(s+2, 0) - 2*b(s+2, 1) + b(s+2, 2) + z*b(s, 1)
        assert r == 3
        return (b(s+3, 0) - 3*b(s+3, 1) + 3*b(s+3, 2) - b(s+3, 3)
                + 2*z*(b(s+1, 1) - b(s+1, 2)))

    def col(k):
        r, s = k+shift, k+degree
        return tile(r, s) + e*tile(r-1, s)

    return [col(k) for k in range(3)]


def literal():
    checked = 0
    for n in range(1, 12):
        words = ["".join(t)+"1" for t in product("01", repeat=n-1)]
        for base, start in product(range(2), repeat=2):
            pref = str(base)+str(1-base)
            runs = [w.count(pref) for w in words]
            for p in range(1, 7):
                for a in range(1, p+2):
                    extra = str(start)*a + str(1-start)*(p+2-a)
                    freq = [[0]*3 for _ in range(3)]
                    for w, r in zip(words, runs):
                        if r > 2:
                            continue
                        t = sum(w.startswith(extra, i) for i in range(n-p-1))
                        if r+t <= 2:
                            freq[r+t][t] += 1
                    for z in [F(0), F(1, 2), F(2, 3), F(1)]:
                        counts = [u+v*z+w*z*z for u, v, w in freq]
                        assert counts == entries(base, start, p, n, z)
                        checked += 3
    return checked


def edges():
    checked = 0
    for p in [1, 2, 3, 4, 5, 8, 21, 75, 512, 10**7]:
        for base, start in product(range(2), repeat=2):
            e = int(base != start)
            s, r = 1+int(base and start), 1+int(base and not start)
            tests = {1, 2, 3, 4, 8, 9, 10, 10**10}
            tests.update(i*p+j+e for i in [1, 2, 3] for j in [-1, 0, 1, 2])
            for z in [F(0), F(1, 10000), F(1, 2), F(2, 3), F(19, 20), F(1)]:
                c = [1, p+e]
                for _ in range(2):
                    c.append(p*c[-1]+z*c[-2])
                for n in sorted(tests):
                    if n < 1:
                        continue
                    a, b, d = entries(base, start, p, n, z)
                    if b:
                        assert s*c[r-1]*c[r+1]*b*b > (s+1)*c[r]**2*a*d
                        if p >= 2:
                            assert 6*a*d < 5*b*b
                    if p == 1 and base and start and n >= 4:
                        critical = F(1, 2)+F(3*(n*n-2*n-1), n*(n-1)*(n-3))
                        assert (b*b < a*d) == (z > critical)
                    else:
                        assert b*b >= a*d
                    checked += 1
    return checked


if __name__ == "__main__":
    print(f"First score: {literal():,} literal counts, {edges():,} boundary cases.")
