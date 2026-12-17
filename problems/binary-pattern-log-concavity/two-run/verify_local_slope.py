"""Integer certificates for the three- and four-factor local mixtures.

Run with python verify_local_slope.py.  The bivariate Newton expansion and
the reduction to finitely many endpoint pairs are explained in the note.
No third-party packages or floating-point arithmetic are used.
"""

from itertools import combinations_with_replacement
from math import comb


def coefficients(h, p, t, boundary, extra=0):
    """Return the coefficients of x^t after multiplication by L^extra."""
    def term(m, d, ell):
        # M^m D^d L^(ell+extra), with M=x^2(1-x^p)/(1-x)^2.
        degree = 2 * m + 2 * d + ell + extra - 1
        return sum((-1)**i * comb(m, i) * comb(t - p * (i + d) - 1, degree)
                   for i in range(m + 1) if t - p * (i + d) - 1 >= 0)

    base = term(h, 0, 0)
    marked = term(h - 2, 1, 0)
    if boundary:
        base += term(h - 1, 0, 1)
    corners = [base, base + 4 * marked]
    mixed = 4 * term(h - 3, 1, 1) if boundary else 0
    if boundary:
        corners.append(base + 4 * marked + mixed)
    if h == 4:
        corners.append(base + 8 * marked + mixed + 16 * term(0, 2, 0))
    return corners, term(h - 1, 0, 0), term(h, 0, 0)


def determinants(h, boundary, p, t):
    """Polarized slope and concavity inequalities, then two order tests."""
    y, low, high = coefficients(h, p, t, boundary)
    z, next_low, next_high = coefficients(h, p, t + 1, boundary)
    w, _, _ = coefficients(h, p, t + 2, boundary)
    ly, _, _ = coefficients(h, p, t, boundary, extra=1)
    lz, _, _ = coefficients(h, p, t + 1, boundary, extra=1)
    a = [u + 2 * v for u, v in zip(y, ly)]
    b = [u + 2 * v for u, v in zip(z, lz)]
    for i, j in combinations_with_replacement(range(len(y)), 2):
        yield (t * (y[i] * b[j] + y[j] * b[i])
               - (t + 1) * (z[i] * a[j] + z[j] * a[i]))
        yield 2 * z[i] * z[j] - y[i] * w[j] - y[j] * w[i]
    for u, v in zip(y, z):
        yield low * v - next_low * u
        if boundary:
            yield u * next_high - v * high


def differences(values):
    """Coefficients in the basis binom(x, r) are forward differences at 0."""
    row = tuple(values)
    while row:
        yield row[0]
        row = tuple(b - a for a, b in zip(row, row[1:]))


def parameters(h, q, shift, u, v):
    if q == h:
        p = 3 + u
        return p, h * p + 1 + v
    p = 3 + u + v
    return p, q * p + 1 + u + shift


def verify(h, boundary):
    degree = 4 * h
    indices = range(degree + 1)
    polynomials = checked = 0
    for q in range(h + 1):
        for shift in (range(3) if q < h else (0,)):
            grid = [[tuple(determinants(h, boundary, *parameters(h, q, shift, u, v)))
                     for u in indices] for v in indices]
            for number in range(len(grid[0][0])):
                polynomials += 1
                rows = [tuple(differences(entry[number] for entry in row))
                        for row in grid]
                for i, column in enumerate(zip(*rows)):
                    for j, value in enumerate(differences(column)):
                        if value < 0 or (i + j > degree and value != 0):
                            raise ArithmeticError((h, q, shift, number, i, j, value))
                        checked += 1
    print(f"h={h}, boundary={boundary}: {polynomials} polynomials, {checked:,} Newton coefficients passed")


if __name__ == "__main__":
    for size in (3, 4):
        verify(size, boundary=True)
        verify(size, boundary=False)
