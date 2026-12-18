"""Exact log-concavity certificate for the tiling series, p >= 2.

The local comparisons and the interpolation degree are derived in the
accompanying proof. Only Python's standard library is required.
"""

from itertools import product
from math import comb


def corner(h, p, t, bits):
    """Return both endpoint rows at one parameter corner, at t-2,t-1,t."""
    c = 4 * bits[0]
    d = 4 * bits[-1]

    def at(index):
        def z(a, b):
            # [x^index] U^a V^b / (1-x)^h
            return sum(
                (-1)**i * comb(a, i) *
                comb(index - (b+i)*p + h-1, h+a-1)
                for i in range(min(a, index//p - b) + 1)
            )
        if h == 3:
            common = z(3, 0) + c*z(1, 1) + z(2, 0)
            return common, common + c*z(0, 1)
        common = z(4, 0) + (c+d)*z(2, 1) + c*d*z(0, 2) + z(3, 0)
        return common + d*z(1, 1), common + c*z(1, 1)

    return tuple(zip(*(at(i) for i in range(t-2, t+1))))


def bernstein(h, p, t):
    """All four ordered pairs. Positive binomial scaling is retained."""
    corners = {bits: corner(h, p, t, bits)
               for bits in product(range(2), repeat=h-2)}
    result = []
    for f, g in product(range(2), repeat=2):
        coeff = [0] * 3**(h-2)
        for a, rows_a in corners.items():
            for b, rows_b in corners.items():
                pos = sum((i+j)*3**r for r, (i, j) in enumerate(zip(a, b)))
                left, center, _ = rows_a[f]
                _, middle, right = rows_b[g]
                coeff[pos] += center*middle - left*right
        result.extend(coeff)
    return result


def differences(values):
    while values:
        yield values[0]
        values = [b-a for a, b in zip(values, values[1:])]


def region(h, q, offset):
    degree = 4*h-2
    grid = range(degree+1)
    rows = []
    for x in grid:
        values = []
        for y in grid:
            if q < h:
                p = 2+x+y
                t = q*p+x+offset
            else:
                p = 2+y
                t = h*p+x
            values.append(bernstein(h, p, t))
        rows.append([list(differences(list(v))) for v in zip(*values)])

    positive = total = 0
    for a in range(len(rows[0])):
        for j in grid:
            column = [r[a][j] for r in rows]
            for i, coefficient in enumerate(differences(column)):
                if coefficient < 0 or (i+j > degree and coefficient != 0):
                    raise AssertionError((h, q, offset, a, i, j, coefficient))
                total += 1
                positive += coefficient > 0
    return total, positive


def single_factor_check():
    """Expand U^2+cV and U^2+cV+U before summing coefficients twice."""
    from itertools import accumulate
    from fractions import Fraction

    def twice(v):
        return list(accumulate(accumulate(v)))

    count = 0
    for p, c in product(range(2, 31), (0, Fraction(1, 2), 1, 2, 3, 4)):
        u = [0] + [1]*p + [0]*(p+10)
        r = [0]*len(u)
        for i, j in product(range(1, p+1), repeat=2):
            r[i+j] += 1
        r[p] += c
        a, b = twice(r), twice([x+y for x, y in zip(r, u)])
        assert a[p-1]*b[p-1] - a[p]*b[p-2] == -c*comb(p, 3)
        if p == 2:
            for t in range(1, len(u)-1):
                m = 4+c
                first = {1: 1+c, 2: 7+c}.get(t, m+8)
                second = {1: 0, 2: c*(3+c), 3: 4+6*c+c*c}.get(t, m*m+m-8)
                assert b[t]*a[t+1] - b[t+1]*a[t] == first >= 0
                assert a[t]*b[t] - a[t+1]*b[t-1] == second >= 0
        count += 1
    print(f"Single-factor synchronization: {count} parameter pairs checked.")


def verify():
    for h in (3, 4):
        regions = [(q, r) for q in range(h) for r in (0, 1)] + [(h, 0)]
        total, positive = map(sum, zip(*(region(h, q, r) for q, r in regions)))
        print(f"h={h}  regions={len(regions)}  coefficients={total}  "
              f"positive={positive}  zero={total-positive}  negative=0")


if __name__ == "__main__":
    single_factor_check()
    verify()
