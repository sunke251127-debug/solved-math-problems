"""Exact open sign intervals of univariate integer polynomials.

Coefficients are in increasing order. Endpoints are fractions or isolated
simple roots. Subdivision uses Descartes' rule after a fractional linear
change of variable. Intersections compare roots via a polynomial gcd, so
equal algebraic endpoints never have to be separated numerically.
"""

from fractions import Fraction
from functools import total_ordering
from math import gcd


def trim(poly):
    result = list(poly)
    while result and result[-1] == 0:
        result.pop()
    return tuple(result)


def primitive(poly):
    poly = trim(poly)
    if not poly:
        return ()
    factor = gcd(*poly)
    if poly[-1] < 0:
        factor = -factor
    return tuple(c // factor for c in poly)


def poly_gcd(a, b):
    """Euclidean algorithm over Q, removing contents during pseudo-division."""
    a, b = primitive(a), primitive(b)
    while b:
        while len(a) >= len(b):
            d = len(a) - len(b)
            x, y = a[-1], b[-1]
            g = gcd(x, y)
            x, y = x // g, y // g
            rem = [v * y for v in a]
            for i, c in enumerate(b):
                rem[d + i] -= x * c
            a = primitive(rem)
        a, b = b, a
    return a


def exact_quotient(a, b):
    rem = list(a)
    q = [0] * (len(a) - len(b) + 1)
    for d in reversed(range(len(q))):
        x, r = divmod(rem[d + len(b) - 1], b[-1])
        if r:
            raise ArithmeticError("non-integral quotient")
        q[d] = x
        for j, c in enumerate(b):
            rem[d + j] -= x * c
    if any(rem):
        raise ArithmeticError("inexact polynomial division")
    return trim(q)


def square_free(poly):
    derivative = tuple(i * c for i, c in enumerate(poly) if i)
    return exact_quotient(poly, poly_gcd(poly, derivative))


def sign(poly, x):
    """Sign at a rational x, clearing denominators in Horner's rule."""
    num, den = x.numerator, x.denominator
    result, power = 0, 1
    for c in reversed(poly):
        result = result * num + c * power
        power *= den
    return (result > 0) - (result < 0)


def linear(poly, a, b):
    return ([a * poly[0]]
            + [a * y + b * x for x, y in zip(poly, poly[1:])]
            + [b * poly[-1]])


def transform(poly, lo, hi):
    """Clear the denominator after x = (lo.num + hi.num*t)/(lo.den + hi.den*t)."""
    a, b = lo.numerator, hi.numerator
    c, d = lo.denominator, hi.denominator
    out, scale = [poly[-1]], [1]
    for u in reversed(poly[:-1]):
        out = linear(out, a, b)
        scale = linear(scale, c, d)
        if u:
            out = [v + u * s for v, s in zip(out, scale)]
    return out


def variations(coeffs):
    last, changes = 0, 0
    for c in coeffs:
        if c:
            changes += last * c < 0
            last = c
    return changes


@total_ordering
class Root:
    """One isolated root in an open interval, with opposite nonzero signs."""

    def __init__(self, poly, lo, hi):
        self.poly = poly
        self.lo = lo
        self.hi = hi
        self.left_sign = sign(poly, lo)
        if not lo < hi or not self.left_sign or self.left_sign != -sign(poly, hi):
            raise ArithmeticError("invalid isolating bracket")

    def refine(self):
        mid = (self.lo + self.hi) / 2
        s = sign(self.poly, mid)
        if not s:
            self.lo = self.hi = mid
        elif s == self.left_sign:
            self.lo = mid
        else:
            self.hi = mid

    def compare_rational(self, x):
        if self.lo == self.hi:
            return (self.lo > x) - (self.lo < x)
        if x <= self.lo:
            return 1
        if x >= self.hi:
            return -1
        return self.left_sign * sign(self.poly, x)

    def compare(self, other):
        if self is other:
            return 0
        if isinstance(other, (int, Fraction)):
            return self.compare_rational(other)
        if not isinstance(other, Root):
            return NotImplemented
        # Most broad initial brackets separate after a few bisections.
        # Keep an exact gcd fallback for coincident or very close cuts.
        for _ in range(12):
            if self.lo == self.hi or other.lo == other.hi:
                break
            if self.hi <= other.lo:
                return -1
            if other.hi <= self.lo:
                return 1
            self.refine()
            other.refine()
        if self.lo == self.hi:
            return -other.compare_rational(self.lo)
        if other.lo == other.hi:
            return self.compare_rational(other.lo)
        lo, hi = max(self.lo, other.lo), min(self.hi, other.hi)
        if lo < hi:
            common = poly_gcd(self.poly, other.poly)
            # Any common zero here is the unique simple zero of each polynomial.
            if sign(common, lo) * sign(common, hi) < 0:
                return 0
        while self.hi > other.lo and other.hi > self.lo:
            self.refine()
            other.refine()
        return -1 if self.hi <= other.lo else 1

    def __eq__(self, other):
        cmp = self.compare(other)
        return NotImplemented if cmp is NotImplemented else cmp == 0

    def __lt__(self, other):
        cmp = self.compare(other)
        return NotImplemented if cmp is NotImplemented else cmp < 0


def between(left, right):
    """A rational strictly between two distinct ordered endpoints."""
    if not left < right:
        raise ValueError("empty open interval")
    while True:
        a = left.hi if isinstance(left, Root) else left
        b = right.lo if isinstance(right, Root) else right
        if a < b:
            return Fraction(a + b, 2)
        if isinstance(left, Root):
            left.refine()
        if isinstance(right, Root):
            right.refine()


def roots(poly, lo, hi):
    """Distinct real roots strictly between two rational endpoints."""
    poly = trim(poly)
    if not poly:
        raise ValueError("zero polynomial has no finite root list")
    lo, hi = Fraction(lo), Fraction(hi)
    if hi <= lo:
        return []
    count = variations(transform(poly, lo, hi))
    if not count:
        return []
    if count == 1 and sign(poly, lo) and sign(poly, hi):
        return [Root(poly, lo, hi)]
    poly = square_free(poly)
    for x in (lo, hi):
        if not sign(poly, x):
            poly = exact_quotient(poly, (-x.numerator, x.denominator))
    out, stack = [], [(lo, hi)]
    while stack:
        a, b = stack.pop()
        v = variations(transform(poly, a, b))
        if not v:
            continue
        if v == 1:
            out.append(Root(poly, a, b))
            continue
        mid = (a + b) / 2
        while not sign(poly, mid):
            mid = (a + mid) / 2
        stack.extend([(mid, b), (a, mid)])
    return out


def positive(poly, lo, hi):
    """Disjoint open intervals where poly > 0, restricted to (lo, hi)."""
    lo, hi = Fraction(lo), Fraction(hi)
    poly = trim(poly)
    if not poly or hi <= lo:
        return []
    if lo >= 0:
        if max(poly) <= 0:
            return []
        if min(poly) >= 0:
            return [(lo, hi)]
        if (lo > 0 or poly[0]) and variations(poly) == 1:
            l, r = sign(poly, lo), sign(poly, hi)
            if l * r < 0:
                root = Root(poly, lo, hi)
                return [(lo, root)] if l > 0 else [(root, hi)]
            return [(lo, hi)] if l > 0 or r > 0 else []
    coeffs = transform(poly, lo, hi)
    if max(coeffs) <= 0:
        return []
    if min(coeffs) >= 0:
        return [(lo, hi)]
    points = [lo, *roots(poly, lo, hi), hi]
    return [(a, b) for a, b in zip(points, points[1:]) if sign(poly, between(a, b)) > 0]


def intersect(left, right):
    """Intersect two sorted disjoint lists of open intervals."""
    i = j = 0
    while i < len(left) and j < len(right):
        a, b = left[i]
        c, d = right[j]
        u, v = max(a, c), min(b, d)
        if u < v:
            yield u, v
        if b <= d:
            i += 1
        if d <= b:
            j += 1
