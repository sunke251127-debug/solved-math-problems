"""Positive activities for two-run pairs. Python 3.10+, standard library.

The literal word oracle is shared with verify_dimer. The closed binomial
formula is independent of its prefix automaton. All comparisons are exact.
"""

from fractions import Fraction

from verify_dimer import evaluate, rows
from verify_kernel import row_z


TYPES = (("10", "0", 1, 1, 0), ("01", "1", 1, 0, 0),
         ("01", "0", 0, 0, 0), ("10", "1", 0, 0, 1))


def active_weights(p):
    return ((0, 1), (p, 1), (p+1, 1), (2*p+3, 2), (p*p, 2),
            (p*p, 1), (23, 4), (400, 1), (10**5, 3))


def gate(p, a, b, edge, shift, extra):
    if not edge:
        return p*p*b-(1+extra)*a
    third = b*(p*p*(p+1)*b+(2*p+1)*a)**2 - (3-shift)*a*a*(a-(p+1)*b)
    return third if shift else min((p+1)*(p+2)*b-a, third)


def signs(x):
    return (x > 0) - (x < 0)


def limits(p, a, b, edge, shift, extra, n):
    # b^j times the total mass, obtained from the recurrence.
    c = [1, (p+edge)*b]
    for _ in range(n+shift):
        c.append(p*b*c[-1]+a*b*c[-2])
    degree, ordinary = [None], [None]
    for k in range(1, n+1):
        r, s = k+shift, k+extra
        d = c[r]**2-c[r-1]*c[r+1]
        assert d == (-a*b)**(r-1)*b*(edge*(p+edge)*b-a)
        degree.append(1+Fraction(s*d, c[r]**2))
        ordinary.append(degree[-1]*Fraction(k+1, s+1))
        if k >= 3 and degree[k-2] < 1:
            val = (s-2)*c[r]**2-s*(a*b*c[r-2])**2
            assert signs(degree[k]-degree[k-2]) == signs(val)
    return degree, ordinary


def test_limits():
    n = 80
    count = skipped = 0
    for p in range(1, 33):
        for _, _, edge, shift, extra in TYPES:
            for a, b in (*active_weights(p), (2, 1), (5, 1), (20, 1),
                         ((p+1)*(p+2), 1), (36, 1)):
                for f in limits(p, a, b, edge, shift, extra, n):
                    best = f[-1]
                    for k in range(n-1, 0, -1):
                        best = min(best, f[k])
                        if k+3 > n:
                            continue
                        assert best == min(f[k:k+4])
                        if best < min(f[k:k+2]):
                            skipped += 1
                            assert p <= 2 and edge and a > (p+1)*b
                            assert k <= 1+shift
                        count += 1
                    assert signs(best) == signs(gate(p, a, b, edge, shift, extra))
    assert skipped > 0
    f = limits(1, 20, 1, 1, 1, 0, 8)[0]
    assert min(f[1:]) == f[4] == Fraction(-2121359, 758641)
    print(f"{count:,} score tails on both scales, {skipped} strict skips.")


def closed(p, a, b, edge, shift, extra, n, k):
    coeff = row_z(k+shift, k+extra, n-edge, p, edge)
    return sum(v*a**i*b**(k-i) for i, v in enumerate(coeff))


def test_counts():
    nmax = 24
    cache = {}
    cases = checked = 0
    for p in range(1, 7):
        for base, bit, edge, shift, extra in TYPES:
            for l in range(1, p+2):
                pat = bit*l + str(1-int(bit))*(p+2-l)
                for n, hist in enumerate(rows(base, pat, nmax), 1):
                    for a, b in active_weights(p):
                        row = evaluate(hist, n, a, b)
                        key = (p, base, bit, n, a, b)
                        if key not in cache:
                            cache[key] = [closed(p, a, b, edge, shift, extra, n, k)
                                          for k in range(n+2)]
                        assert row == cache[key], (key, pat)
                        cases += n+2
                        if a == (p+1)*b and edge:
                            for k in range(1, n+1):
                                if row[k]:
                                    assert k*row[k]**2 > (k+1)*row[k-1]*row[k+1]
                                    checked += 1
    print(f"{cases:,} literal count comparisons. {checked:,} balanced centers.")


def test_critical():
    # Types I and II have different exceptional low columns.
    # Include the integral type I cubic root at p = 3.
    count = 0
    for p in range(1, 33):
        for _, _, edge, shift, extra in TYPES:
            if shift:
                if p != 3:
                    continue
                k, a, b = 2, 36, 1
            elif edge:
                if p == 1:
                    continue
                k, a, b = 1, (p+1)*(p+2), 1
            else:
                k, a, b = 1, p*p, 1+extra
            assert gate(p, a, b, edge, shift, extra) == 0
            for n in (1000, 10000, 100000):
                x, y, z = [closed(p, a, b, edge, shift, extra, n, j)
                           for j in (k-1, k, k+1)]
                assert y*y > x*z
                count += 1
    print(f"{count} positive finite determinants at zero limiting gap.")


if __name__ == "__main__":
    test_limits()
    test_counts()
    test_critical()
