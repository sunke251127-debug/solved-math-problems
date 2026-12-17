"""Exact signs for the sharp activity interval in envelope-endpoint.md.

Each grid represents a polynomial, including all its integer tails. The
finite word checks in verify_envelope_endpoint_words.py are separate.
Python 3.10+, standard library only. Run with assertions enabled.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb

from verify_envelope_low import positive_basis
from verify_envelope_steps import forward
from verify_kernel import mass_z, multiply, residual, row_z, transform
from verify_wide import TYPES


# First r proved analytically, by p. Entry 6 covers all p >= 6.
START = (0, 45, 25, 17, 15, 11, 9)


def dot(a, b):
    return sum(v*w for v, w in zip(a, b))


def triangle(degree, order, point, count=1):
    """All differences of total order <= degree, on 0 <= z <= 9/2.

    count consecutive blocks of order+1 entries encode separate polynomials.
    The change of activity basis is nonnegative, so we can skip multiplying
    when even the ordinary coefficients are nonnegative.
    """
    basis = positive_basis(order)
    width = order+1
    table = [transform([point(x, y) for x in range(degree+1-y)])
             for y in range(degree+1)]
    for i in range(degree+1):
        column = [line[i] for line in table[:degree+1-i]]
        for j, vector in enumerate(transform(column)):
            assert len(vector) == count*width
            if min(vector) >= 0:
                continue
            for offset in range(0, len(vector), width):
                coeff = vector[offset:offset+width]
                for a, row in enumerate(basis):
                    assert dot(row, coeff) >= 0, (point, i, j, a, offset)
    return comb(degree+2, 2)*width*count


def small_gap(r, s, edge, q):
    """Test s C_- C_+ B^2 - (s+1) C^2 B_- B_+ for all p >= 2."""
    end = positive_basis(2*r-1)[-1]

    def point(x, y):
        p = 1+x+y if q <= r else 2+y
        n = q*p+x
        value = residual(r, s, n, p, edge)
        if p >= 2 and n >= s+r-edge:
            assert value[0] > 0 and dot(end, value) > 0, (r, s, edge, n, p)
        return value

    return triangle(4*r+2*s, 2*r-1, point)


@lru_cache(maxsize=None)
def activity_rows(order, a, b):
    """Rows of the basis change z=(b+a*t)/(b+b*t), clearing (b+b*t)^order."""
    return [[sum(comb(j, w)*a**w*b**(order-w)*comb(order-j, i-w)
                 for w in range(max(0, i-order+j), min(j, i)+1))
             for j in range(order+1)] for i in range(order+1)]


def fixed_gap(p, r, s, edge):
    """For a fixed p the untruncated polynomial in N starts at p*(r+1)."""
    lo = s+((r+1-edge)//2 if p == 1 else r-edge)
    start = max(lo, p*(r+1))
    # For p=1, r=3, type IV the quartic proof takes over at 22/5.
    stop = (22, 5) if (p, r, s, edge) == (1, 3, 4, 0) else (9, 2)
    basis = activity_rows(2*r-1, *stop)
    d, e, f = [mass_z(r+i, p, edge) for i in (-1, 0, 1)]
    u, v = multiply(d, f), multiply(e, e)

    def at(n):
        a, b, c = [row_z(r+i, s+i, n, p, edge) for i in (-1, 0, 1)]
        left, right = multiply(u, multiply(b, b)), multiply(v, multiply(a, c))
        assert len(left) == len(right) == 2*r
        return [s*x-(s+1)*y for x, y in zip(left, right)]

    finite = [at(n) for n in range(lo, start)]
    tail = transform([at(n) for n in range(start, start+2*s+1)])
    for i, values in enumerate(finite+tail):
        for j, row in enumerate(basis):
            assert dot(row, values) >= int(i <= len(finite)), (p, r, s, edge, i, j)
    return (len(finite)+len(tail))*len(basis)


def check_scores():
    charts = cells = fixed = more = 0
    for _, _, edge, shift, extra in TYPES:
        for r in range(1+shift, START[6]):
            for q in range(r+2):
                cells += small_gap(r, r-shift+extra, edge, q)
                charts += 1
        for p in range(1, 6):
            for r in range(1+shift if p == 1 else START[6], START[p]):
                more += fixed_gap(p, r, r-shift+extra, edge)
                fixed += 1
    print(f"Per-column bounds: {charts} charts ({cells:,} coefficients) and "
          f"{fixed} fixed-length cases ({more:,} coefficients).", flush=True)


def short_row(r, edge, q):
    """Y=L^r W_r for r>=3. At r=2 only LC of L Y is required."""
    def point(x, y):
        p = 1+x+y if q < r else 3+y
        n = q*p+x
        s = r if r == 2 else r-1
        a, b, c = [row_z(r, s, n+i, p, edge) for i in range(3)]
        lc = [u-v for u, v in zip(multiply(b, b), multiply(a, c))]
        if r == 2:
            return lc
        # t=n+1, S=[x^t]L Y. The next left tail is S+a.
        tail = row_z(r, s+1, n, p, edge)
        left = [y+4*(z+x) for x, y, z in zip(a, b, tail)]
        right = [x+4*z for x, z in zip(a, tail)]
        return lc+[(n+1)*u-(n+2)*v for u, v in zip(multiply(a, left), multiply(b, right))]

    return triangle(4*r, 2*(r//2), point, 1 if r == 2 else 2)


def atom(p, n, legs, q, i):
    """[x^n] L^legs U^q V^i."""
    return sum((-1)**j*comb(q, j)*comb(n-1-(i+j)*p, legs+q-1)
               for j in range(q+1) if n > (i+j)*p)


def grid(degree, groups, minimum, cut, entries):
    """n=m*p+1+x. Split off x,y < cut before taking differences."""
    total = 0
    size = cut+degree+1
    assert cut >= minimum
    for m in range(groups+1):
        table = []
        for x in range(size):
            line = []
            for y in range(size):
                p = 1+x+y if m < groups else minimum+y
                values = entries(p, m*p+1+x)
                # Invalid corners are isolated, never used to form a difference.
                if p < minimum:
                    assert x < cut and y < cut
                    values = (0,)*len(values)
                line.append(values)
            table.append(line[:cut]+forward(line[cut:]))
        for y in range(size):
            column = [row[y] for row in table]
            for x, vector in enumerate(column[:cut]+forward(column[cut:])):
                assert min(vector) >= 0, (groups, m, x, y, vector)
                total += len(vector)
    return total


def vertices():
    """Key 2i+e represents V^i U^(h-2i-e), e records one replacement."""
    def poly(*pairs):
        return tuple(sorted((k, v) for k, v in pairs if v))

    def mul(a, b):
        out = {}
        for i, v in a:
            for j, w in b:
                assert not (i % 2 and j % 2)
                out[i+j] = out.get(i+j, 0)+v*w
        return tuple(sorted(out.items()))

    def times(a, b):
        return {mul(x, y) for x, y in product(a, b)}

    def plain(a, b):
        return poly((0, 1), (2, a), (4, b))

    def changed(a, b, c):
        return poly((0, 1), (1, 1), (2, a), (3, c), (4, b))

    u, um = {plain(0, 0)}, {changed(0, 0, 0)}
    r = {plain(z, 0) for z in (0, 9)}
    rm = {changed(z, 0, 0) for z in (0, 9)}
    p = {plain(0, 0), plain(18, 0), plain(18, 81)}
    pm = {changed(0, 0, 0)} | {changed(18, b, c) for b, c in product((0, 81), (0, 18))}
    yield 4, p
    yield 6, times(p, r)
    yield 5, times(pm, u) | times(p, um)
    yield 6, times(pm, r) | times(p, rm)
    yield 7, times(times(p, r), um) | times(times(p, rm), u)
    yield 8, times(pm, p)


def group_entries(h, points, p, n):
    data = []
    for key in range(h+1):
        q, i = h-key, key//2
        data.append([atom(p, t, l, q, i) for t, l in
                     [(n, h), (n+1, h), (n+2, h), (n, h+1)]])
    rows = []
    for vertex in points:
        a, b, c, s = (sum(data[i][j]*w for i, w in vertex) for j in range(4))
        rows.append((a, b, c, a+4*s, b+4*(s+a)))
    out = []
    for (a, b, c, u, v), (e, f, g, w, x) in combinations_with_replacement(rows, 2):
        out.extend([2*b*f-a*g-c*e, n*(a*x+e*v)-(n+1)*(b*w+f*u)])
    return tuple(out)


def check_regular():
    small = sum(short_row(r, edge, q) for r in range(2, 12)
                for edge in (0, 1) for q in range(r+1))
    large = 0
    for h, points in vertices():
        large += grid(4*h, h, 3, 5,
                      lambda p, n: group_entries(h, sorted(points), p, n))
    print(f"Length log-concavity and slope: {small:,} short-row and "
          f"{large:,} grouped coefficients.", flush=True)


def marks(p, h, n, a, b):
    """Marked surplus on L^h U^(h-2j) V^j, with B=bA+a A/x.

    u=[x^n](E B)Y. Clear 50 from h(EB+(11/50)W)Y - B(E Y).
    """
    def at(j):
        def term(t, extra):
            return atom(p, t, h+1+extra, h-2*j+1, j)

        def u(t):
            return (2*b*term(t, 0)+a*term(t+1, 0)
                    +2*(b*term(t, 1)+a*term(t+1, 1))
                    -p*(b*atom(p, t, h+2, h-2*j, j+1)
                        +a*atom(p, t+1, h+2, h-2*j, j+1)))

        c = u(n)
        return h*11*(u(n+1)-c)+50*((h+1)*c-n*(b*term(n, 0)+a*term(n+1, 0)))

    return [at(j) for j in range(h//2+1)]


def high_marks(h, p, n):
    values = marks(p, h, n, 9, 2*p*p)
    if h == 1:
        return tuple(values)
    return values[0], values[0]+18*values[1]


def low_marks(h, lo, n):
    # p=3, lo/2 <= z <= hi/2, lambda=hi/18.
    hi = lo+1
    v = marks(3, h, n, hi, 18)
    if h == 2:
        return 4*v[0]+3*lo*v[1], 2*v[0]+2*hi*v[1]
    return tuple(4*v[0]+2*c*v[1]+c*e*v[2]
                 for c, e in product((3*lo, 4*hi), (0, hi)))


def check_marked():
    high = sum(grid(2*h+5, h+1, 4, 6, lambda p, n: high_marks(h, p, n))
               for h in (1, 2))
    low = 0
    for h in (2, 4, 5):
        cut = 3*(h+1)+13
        for lo in range(2, 9):
            row = [low_marks(h, lo, n) for n in range(cut+2*h+6)]
            for i, vector in enumerate(row[:cut]+forward(row[cut:])):
                assert min(vector) >= 0, (h, lo, i, vector)
                low += len(vector)
    print(f"Marked comparison: {high:,} differences or values for p >= 4 "
          f"and {low:,} for p = 3.", flush=True)


def loss(i, t):
    a, b = 1, 1
    for _ in range(i):
        a, b = b, b+t*a
    return t**i/a**2


def check_tails():
    """Initial inequalities and two-step growth factors for the infinite tails."""
    for p in range(1, 7):
        start = START[p]
        t = Fraction(9, 2*p*p)
        delta = [None, 1, Fraction(1, 2)][p] if p < 3 else Fraction(3, 100*(p+1))
        for r in (start, start+1):
            upper = (p+6)*(loss(r, t) if p < 4 else t**r)
            assert (12*p*r*(r+1)+2)*upper < delta
        factor = t/(1+t) if p < 4 else t
        assert (start+2)*factor < start
        if p == 1:
            continue
        w = Fraction(9, p*(p-1))
        j = start
        upper = loss(j, w) if p < 6 else loss(5, w)*(w/(1+w))**(j-5)
        upper *= Fraction(p, 2*(p-1))+1/(4*w)
        assert 2*p*(j+1)*(j+2)*upper < Fraction(4, 5)*delta
        assert (j+2)*w/(1+w) < j
    # Clear denominators and expand the p=1 estimates at h=22.
    def margins(h):
        s = 2*h+3
        q = comb(h+2, 3)
        return ((h+1)**2-9*(s+1),
                (9*(s+2)*(h+1)+2*q)**2-18*s*(9*(s+2))**2,
                (9*(h+1)+q)**2-81*9*s*(4*h+5))

    for column in zip(*[margins(h) for h in range(22, 29)]):
        coeff = forward([(x,) for x in column])
        assert coeff[0][0] > 0 and min(x for x, in coeff) >= 0
    print("Short and long tails checked, including the three p=1 ranges.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_tails()
    check_marked()
    check_regular()
    check_scores()
