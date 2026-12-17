"""Independent exact checks of the odd-column test and its finite reversal."""

from fractions import Fraction as F
from itertools import product
from math import comb

from eventual_bound import (closed, determinant, eventual, first_odd_tie, first_open,
                            interval, odd_at_tie, row_interval)
from verify_envelope_minimum import atoms, count, limit


def mass_sign(p, j, z):
    """Sign of the limiting gap, using unnormalized integer masses."""
    a, b = z.numerator, z.denominator
    left, right = 1, b*p
    for _ in range(j):
        left, right = right, b*(p*right+a*left)
    return left*left-(j+1)*(a*b)**j


def moment(i, t):
    """Expected number of dominoes, evaluated without differentiating roots."""
    a, b = t.numerator, t.denominator
    v = [comb(i-h, h)*a**h*b**(i//2-h) for h in range(i//2+1)]
    return F(sum(h*x for h, x in enumerate(v)), sum(v))


def bend(p, j, lo, hi):
    # Each moment increases. Its log-weight derivative is a variance.
    return (p+2+2*(j+1)*moment(j, lo)
            - j*moment(j-1, hi) - (j+2)*moment(j+1, hi))


def check_thresholds():
    switches = (19, 109, 757, 5521, 40707, 300671, 2221551, 16415019,
                121291329, 896228245)
    for p, s in enumerate(switches, 1):
        assert first_open(p) == s
        assert closed(p, s-2) and not closed(p, s-1) and not closed(p, s)
    tests = 0
    for j in range(1, 122, 2):
        a, b = interval(1, j)
        assert (a == b == F(1, 2)) if j == 1 else (a < b and b-a == F(1, 10**14))
        for p in (1, 2, 3):
            lo, hi = interval(p, j)
            assert a*p*p <= lo <= hi <= b*p*p
            left, right = mass_sign(p, j, lo), mass_sign(p, j, hi)
            assert left == right == 0 if j == 1 else left > 0 > right
            assert (closed(p, j) == (j < switches[p-1]))
            if closed(p, j):
                assert bend(p, j, a, b) > 0
            else:
                assert bend(p, j, b, a) < 0
            for k in {max(j-1, 1), j}:
                assert interval(p, k) == (lo, hi)
                assert closed(p, k) == closed(p, j)
                for z in (F(0), lo, hi, F((j+2)**2, 7), F(9, 2), p*p*17):
                    assert eventual(p, k, z) == (mass_sign(p, j, z) >= 0)
                    tests += 1
    assert eventual(1, 17, 17) and eventual(1, 19, "20.40578531350523")
    assert not eventual(1, 19, "20.40578531350524")
    assert eventual(2, 107, 1264)
    print(f"{tests:,} rational tests, 183 exact moment enclosures, 10 switches.")


def evaluate(c, x):
    v = 0
    for y in reversed(c):
        v = v*x+y
    return v


def suffix_counts(pattern, n, top, weight):
    """Read literal bits and retain the longest relevant suffix length."""
    length = len(pattern)-1
    table = {"": [1]+[0]*top}
    for i in range(n):
        nxt = {}
        for suffix, row in table.items():
            for bit in ("1" if i+1 == n else "01"):
                word = suffix+bit
                extra = word.endswith(pattern)
                delta = int(word.endswith("10")) + int(extra)
                mult = weight if extra else 1
                out = nxt.setdefault(word[-length:], [0]*(top+1))
                for j in range(top+1-delta):
                    out[j+delta] += row[j]*mult
        table = nxt
    return [sum(row[k] for row in table.values()) for k in range(top+1)]


def check_finite():
    tested = 0
    for p in range(1, 5):
        for left in range(1, p+2):
            pattern = "1"*left+"0"*(p+2-left)
            for n, z in product((5, 12, 23, 41), (0, 1, 2, 17)):
                b = suffix_counts(pattern, n, 14, z)
                for j in range(1, 14, 2):
                    value = b[j]**2-b[j-1]*b[j+1]
                    assert evaluate(determinant(p, j, n), z) == value
                    tested += 1
    for pattern in ("100", "110"):
        row = suffix_counts(pattern, 35, 18, 17)
        assert row[16:19] == [110719561043033334, 123291672486411123, 139556271423828090]
        assert row[17]**2-row[16]*row[18] == -250772608352197199513647177430931
    for pattern in ("1000", "1100", "1110"):
        row = suffix_counts(pattern, 1000, 108, 1264)
        assert 0 < row[107]**2 < row[106]*row[108]
    print(f"{tested:,} determinants from literal suffixes and five finite reversals.")


def check_rows():
    for p, j in ((1, 1), (1, 17), (1, 19), (2, 107), (2, 109)):
        lo, hi = interval(p, j)
        n = 10**7
        a, b = row_interval(p, j, n)
        c, d = row_interval(p, j, 2*n)
        assert (hi < c < d < a < b) if closed(p, j) else (a < b < c < d < lo)
        for x, low, high in ((n, a, b), (2*n, c, d)):
            poly = determinant(p, j, x)
            assert evaluate(poly, low) > 0 > evaluate(poly, high)
        # Verify the scale and the sign of the motion independently.
        t = lo/(p*p)
        predicted = (j+2)*lo*bend(p, j, t, t)/(j-2*moment(j, t))
        # Cancel the second-order term using the roots at n and 2n.
        estimate = 4*n*(c-lo)-n*(a-lo)
        assert abs(estimate/predicted-1) < F(1, 10**6)
    assert row_interval(1, 1, 4) == (F(9, 4),)*2
    assert row_interval(1, 17, 35)[1] < 17
    assert row_interval(2, 107, 1000)[1] < 1264
    assert row_interval(1, 19, 10000)[1] < interval(1, 19)[0]
    print("Row roots on both sides, shifts of order 1/n and the exact score-one tie.")


def check_rates():
    checked = 0
    for p, j, z in product((1, 2, 5), range(1, 18, 2), (F(0), F(1, 2), F(17), F(71, 3))):
        t = z/(p*p)
        g = limit("IV", p, j, z)
        target = (j+1-g)*bend(p, j, t, t)
        n = 10**8
        a, b, c = (count(atoms("IV", p, k, z), n) for k in (j-1, j, j+1))
        assert b > 0
        exact = (j+1)*(1-F(a*c, b*b))
        assert abs(n*(exact-g)-target) < F(1, 100)
        checked += 1
    print(f"{checked} exact first-order comparisons with independent binomial counts.")


def check_ties():
    # Work in t directly, without the dyadic hyperbolic parameter.
    # Compare the 1/n coefficients of the two columns at their tied limit.
    table = (6, 6, 8, 10, 10, 12, 12, 14, 16, 16)
    for p, k in enumerate(table, 1):
        assert first_odd_tie(p) == k
    assert first_odd_tie(100) == 110
    assert first_odd_tie(1000) == 1014
    assert first_odd_tie(10**18) == 10**18+64
    checked = 0
    for k in range(2, 82, 2):
        j, m = k+1, k+2
        lo, hi = F(0), F(m*m)
        for _ in range(56):
            t = (lo+hi)/2
            v = sum(comb(j-i, i)*t**i for i in range(j//2+1))
            if v*v > m**3*t**j:
                lo = t
            else:
                hi = t
        q = F(k+1, k+2)
        assert limit("IV", 1, j, lo) > q > limit("IV", 1, j, hi)
        for p in (*range(1, 11), max(1, k-7), max(1, k-6), k):
            even = (k+1-q)*(p+2)
            odd = odd_at_tie(p, k)
            if odd:
                assert (m-q)*bend(p, j, hi, lo) < even
            else:
                assert (m-q)*bend(p, j, lo, hi) > even
            if p <= len(table):
                assert odd == (k >= table[p-1])
            checked += 1
    print(f"{checked} independent comparisons at tied limits and 13 even switches.")


def check_targets():
    def gap(j, n, z):
        a, b, c = (count(atoms("IV", 1, k, z), n) for k in (j-1, j, j+1))
        return (j+1)*(1-F(a*c, b*b))

    # Positive target, algebraic boundary here rational: B_3(3/2)=1/8.
    u, q = F(3, 2), F(1, 8)
    assert limit("IV", 1, 3, u) == q
    d = u*(4-q)*bend(1, 3, u, u)/((F(4, 5)-q)*(3-2*moment(3, u)))
    for n in (10**6, 10**9):
        assert gap(3, n, u+F(999, 1000)*d/n) > q
        assert gap(3, n, u+F(1001, 1000)*d/n) < q
    # At the exact scale Q_j the root collapses toward zero.
    for j in (1, 3, 5):
        n, q = 3*10000**j, F(j+1, j+2)
        assert gap(j, n, F(99, 10**6)) > q
        assert gap(j, n, F(101, 10**6)) < q
    print("Positive and scale-level target roots checked at five lengths.")


if __name__ == "__main__":
    check_thresholds()
    check_finite()
    check_rates()
    check_rows()
    check_ties()
    check_targets()
