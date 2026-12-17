"""Exact checks of the finite strip, the literal bounds and all sign cases.

Usage: python verify_strip.py. The first check uses inclusion-exclusion
and ordinary polynomial products. The second one uses a suffix automaton
with a brute-force comparison through word length ten.
"""

from fractions import Fraction
from itertools import product

from verify_dimer import evaluate, rows
from verify_kernel import residual


def check_strip():
    counts = []
    total = 0
    for j, bound in ((1, 19), (2, 5), (3, 5)):
        cases = 0
        for edge in ((1,) if j == 1 else (0, 1)):
            r = j + edge
            for s in ((2,) if j == 1 else (j, j+1)):
                for p in range(3, bound+1):
                    for n in range(s+j+2, 2*p*s*(s+1)):
                        poly = residual(r, s, n, p, edge)
                        lower = 0
                        for c in reversed(poly):
                            lower = c + min(0, lower)
                        assert lower > 0, (p, j, edge, s, n, poly)
                        cases += 1
                        total += len(poly)
        counts.append(cases)
    assert counts == [2159, 786, 1434] and total == 22604
    print(f"Strip verified for {sum(counts):,} polynomials, {total:,} coefficients.")


def test_words(base, extra, hist, a, b):
    p = len(extra)-2
    offset = int(base[0] != extra[0])
    d = int(base[0] == extra[0] == "1")
    shift = int(base == "10" and extra[0] == "0")
    # Scale mass r by b^r and score k by b^k, cancelling in the ratios.
    mass = [1, b*(p+offset)]
    for _ in range(len(hist)+2):
        mass.append(b*p*mass[-1]+a*b*mass[-2])
    seen = ties = reversals = 0
    z = Fraction(a, b)
    floor = Fraction(2, 3)*(1-2*z/p**2)
    for n, h in enumerate(hist, start=1):
        x = evaluate(h, len(hist), a, b)
        for k in range(1, len(x)-1):
            minor = x[k]**2 - x[k-1]*x[k+1]
            special = (p == 1 and d == 1 and k == 1 and n >= 9)
            if special:
                threshold = Fraction(1, 2)+Fraction(3*(n*n-2*n-1), n*(n-1)*(n-3))
            assert (minor < 0) == (special and z > threshold)
            if not x[k]:
                assert minor == 0
                continue
            assert (minor == 0) == (special and z == threshold)
            r, s = k+shift, k+d
            assert ((s+1)*mass[r]**2*x[k-1]*x[k+1]
                    < s*mass[r-1]*mass[r+1]*x[k]**2)
            assert (k+1)*minor*floor.denominator > floor.numerator*x[k]**2
            seen += 1
            ties += minor == 0
            reversals += minor < 0
    return seen, ties, reversals


def check_words(limit=36):
    pairs = count = ties = reversals = 0
    weights = ((0, 1), (1, 3), (1, 2), (67, 72), (1, 1))
    for p in (*range(1, 7), 19, 20, 21):
        splits = range(1, p+2) if p <= 6 else (1, (p+2)//2, p+1)
        for base, start, i in product(("01", "10"), "01", splits):
            extra = start*i + str(1-int(start))*(p+2-i)
            hist = list(rows(base, extra, limit))
            for a, b in weights:
                c, t, r = test_words(base, extra, hist, a, b)
                count += c
                ties += t
                reversals += r
            pairs += 1
    assert ties == 2 and reversals == 2*(2*limit-17)
    print(f"Literal checks passed for {pairs} pairs and {count:,} supported centers, "
          f"including {ties} exact ties and {reversals} strict reversals.")


if __name__ == "__main__":
    check_strip()
    check_words()
