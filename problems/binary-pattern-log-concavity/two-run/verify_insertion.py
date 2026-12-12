"""Exact comparison of size-biased scores for h=3,4.

Only standard Python integers are used. The proof explains the offset
regions, degree bounds, convex reductions and the +1 shift.
"""

from math import comb


def kernels(h):
    """Each term (multiplier, u, v, w) means multiplier * M^u D^v L^w."""
    for c in (0, 4):
        if h == 3:
            for z in (0, c):
                yield [(1, 3, 0, 0), (c, 1, 1, 0), (1, 2, 0, 1), (z, 0, 1, 1)]
        else:
            for d in (0, 4):
                pair = [(1, 4, 0, 0), (c+d, 2, 1, 0), (c*d, 0, 2, 0)]
                yield pair
                for z in (c, d):
                    yield pair + [(1, 3, 0, 1), (z, 1, 1, 1)]


def coefficient(terms, p, n, extra=0):
    """[x^n] Y L^extra, using L=x/(1-x)."""
    total = 0
    for value, u, v, w in terms:
        order = 2*u + 2*v + w + extra
        for j in range(u+1):
            top = n - 1 - (v+j)*p
            if top >= 0:
                total += value * (-1)**j * comb(u, j) * comb(top, order-1)
    return total


def tests(h, p, t):
    base = [(1, h, 0, 0)]
    a = coefficient(base, p, t+1)
    up = coefficient(base, p, t+2)
    la = coefficient(base, p, t+1, 1)
    for terms in kernels(h):
        y = coefficient(terms, p, t)
        yp = coefficient(terms, p, t+1)
        ly = coefficient(terms, p, t, 1)
        # M^h precedes xY. Compare at positions t+1, t+2.
        yield a * yp - up * y
        # (F_Y(t)-h/2)/t <= (F_A(t+1)-h/3)/(t+1).
        yield 3 * (t+1) * a * (y + 2*ly) - 2 * t * y * (a + 3*la)


def differences(values):
    while values:
        yield values[0]
        values = [b-a for a, b in zip(values, values[1:])]


def verify_region(h, q, r):
    degree = 4*h
    grid = range(degree + 1)
    rows = []
    for x in grid:
        line = []
        for y in grid:
            if q < h:
                p = 3 + x + y
                t = 1 + q*p + x + r
            else:
                p = 3 + y
                t = 1 + h*p + x
            line.append(tuple(tests(h, p, t)))
        rows.append([list(differences(list(seq))) for seq in zip(*line)])
    total = positive = 0
    for pos, table in enumerate(zip(*rows)):
        for j, column in enumerate(zip(*table)):
            for i, value in enumerate(differences(list(column))):
                if value < 0 or (i+j > degree and value != 0):
                    raise AssertionError((h, q, r, pos, i, j, value))
                total += 1
                positive += value > 0
    return total, positive


if __name__ == "__main__":
    for h in (3, 4):
        regions = [(q, r) for q in range(h) for r in range(3)] + [(h, 0)]
        total, positive = map(sum, zip(*(verify_region(h, q, r) for q, r in regions)))
        print(f"h={h}, regions={len(regions)}, total={total}, positive={positive}, "
              f"zero={total-positive}, negative=0")
