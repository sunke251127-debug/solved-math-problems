"""Rational checks of the four switch points and the zero-weight estimates."""

from fractions import Fraction as Q
from math import comb


def pol(k, x):
    # Expand by the number of dimers, without a recurrence.
    return sum((comb(k-i, i) * x**i for i in range(k//2+1)), Q(0))


def comparison(k, x):
    u = x**k / pol(k, x)**2
    v = x**(k+1) / pol(k+1, x)**2
    return (k+3)*(k+1)**2*u+(k+2)**3*v


def limits(p, z, n):
    # Derive G by taking the ratio of the three original leading terms.
    a = [Q(1), Q(p)]
    for k in range(n):
        a.append(p*a[-1]+z*a[-2])
    return [None] + [(k+1)*(1-Q(k+1, k+2)*a[k-1]*a[k+1]/a[k]**2)
                     for k in range(1, n+1)]


def bracket(k):
    lo, hi = 0, 10**20
    while hi-lo > 1:
        m = (lo+hi)//2
        if comparison(k, Q(m, 10**20)) < 1:
            lo = m
        else:
            hi = m
    assert comparison(k, Q(lo, 10**20)) < 1 < comparison(k, Q(hi, 10**20))
    return lo, hi


def switches():
    for k, integer, j in ((2, 1594320919, 6), (4, 3948754562, 2),
                          (6, 6681003682, 1), (8, 9760157101, 1)):
        lo, hi = bracket(k)
        assert lo//10**10 == integer
        assert Q(1, j+1) < Q(lo, 10**20) < Q(hi, 10**20) < Q(1, j)
        print(f"K={k}: {lo}/10^20 < t < {hi}/10^20")
    assert comparison(10, Q(1)) == Q(26797, 95052)
    cases = 0
    for p in (1, 2, 3, 5, 20):
        for j in range(17):
            z = Q(j, 16)
            x = z/p**2
            g = limits(p, z, 42)
            previous = None
            for k in range(1, 41):
                h = comparison(k, x)
                assert (k+2)*(k+3)*(g[k]-g[k+1]) == (-1)**k*h-1
                assert g[k] != g[k+1]
                assert min(g[k], g[k+1]) < min(g[k+2:])
                if k % 2 or k >= 10 or p >= 3 or (p == 2 and k >= 4):
                    assert g[k] < g[k+1]
                if not k % 2:
                    assert previous is None or h <= previous
                    previous = h
                cases += 1
    return cases


def flat():
    # r, o, d encode row shift, the extra boundary term and degree shift.
    checked = exceptional = 0
    for r, o, d in ((1, 1, 0), (0, 1, 0), (0, 0, 0), (0, 0, 1)):
        for n in range(1, 151):
            def count(k):
                u = n-k-r
                if u < k+d:
                    return 0
                return comb(u, k+d) + (comb(u-1, k+d) if o and k+r and u else 0)

            for k in range(1, (n-d-r)//2+1):
                s, e = k+d, n-(k+r)-(k+d)
                gap = (s+1)*(1-Q(count(k-1)*count(k+1), count(k)**2))
                if o and k+r == 1:
                    assert gap > Q(3, 2)
                    exceptional += 1
                    continue
                assert Q(s, e+1) <= gap-1 <= Q(6*s, e+1)
                assert Q(k, n) <= gap-1
                if 8*k < n:
                    assert gap-1 <= Q(24*k, n)
                checked += 1
    return checked, exceptional


if __name__ == "__main__":
    a = switches()
    b, c = flat()
    print(f"Checked {a} adjacent limits, {b} two-sided estimates and {c} exceptions.")
