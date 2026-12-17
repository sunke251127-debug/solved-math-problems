"""Integer certificates for the low-target criterion in envelope-low.md.

The grid checks prove polynomial signs on entire infinite regions. The
suffix automaton is a separate, bounded cross-check on overlapping words.
Python 3.10+, standard library only.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb

from verify_dimer import rows, evaluate
from verify_envelope_steps import forward
from verify_kernel import row_z, mass_z, multiply, transform, bernstein_row
from verify_wide import TYPES


def slope_values(h, p, t):
    """L^legs sum_i v_i U^(h-2i) x^(pi) at the vertices in §3."""
    if h == 4:
        vertices = [(1, 0, 0), (1, 18, 0), (1, 18, 81)]
        legs = 4
    else:
        assert h == 6
        vertices = [(1, 0, 0, 0), (1, 18, 0, 0), (1, 18, 81, 0),
                    (1, 9, 0, 0), (1, 27, 162, 0), (1, 27, 243, 729)]
        legs = 7

    def atoms(n, l):
        for i in range(h//2+1):
            q = h-2*i
            yield sum((-1)**j*comb(q, j)*comb(n-1-(j+i)*p, l+q-1)
                      for j in range(q+1) if n > (j+i)*p)

    data = list(zip(atoms(t, legs), atoms(t+1, legs), atoms(t, legs+1)))
    values, bounds = [], []
    for v in vertices:
        x, y, u = (sum(a*b for a, b in zip(v, col)) for col in zip(*data))
        # X(t), X(t+1), (1+4L)X(t), (1+4L)X(t+1)
        values.append((x, y, x+4*u, y+4*u+4*x))
        bounds.append((h+legs)*(x+4*u)-t*x)
    for (x, y, a, b), (xx, yy, aa, bb) in combinations_with_replacement(values, 2):
        bounds.append(t*(x*bb+xx*b)-(t+1)*(y*aa+yy*a))
    return tuple(bounds)


def check_slopes():
    count, cut = 0, 6
    for h, legs in [(4, 4), (6, 7)]:
        size = cut+2*(h+legs)+1
        for m in range(h+1):
            grid = []
            for a in range(size):
                line = []
                for b in range(size):
                    p = 1+a+b if m < h else 2+b
                    # Checking p=1 at the single corner does not affect the tails.
                    line.append(slope_values(h, p, m*p+1+a))
                grid.append(line[:cut]+forward(line[cut:]))
            for b in range(size):
                line = [row[b] for row in grid]
                for a, values in enumerate(line[:cut]+forward(line[cut:])):
                    assert min(values) >= 0, (h, m, a, b, values)
                    count += len(values)
    print(f"{count:,} exact slope and growth coefficients checked.")


@lru_cache(maxsize=None)
def positive_basis(degree):
    """Coefficients after z=9t/(2+2t), multiplied by (2+2t)^degree."""
    return tuple(tuple(c*9**j*2**(degree-j)
                       for j, c in enumerate(bernstein_row(degree, i)))
                 for i in range(degree+1))


def gap_polynomial(k, r, s, edge, n, p):
    left, center, right = [row_z(r+i, s+i, n, p, edge) for i in (-1, 0, 1)]
    a, b = multiply(center, center), multiply(left, right)
    if k == 1:
        a, b = multiply(a, [p*p, 1]), multiply(b, [p*p])
        u, v = 2, 3
    else:
        u, v = 8*(k+1)-1, 8*(k+1)
    # Pad the shorter polynomial before subtracting.
    length = r+1+(k == 1)
    assert max(len(a), len(b)) <= length
    result = [u*x-v*y for x, y in zip(a+[0]*length, b+[0]*length)][:length]
    if p >= 2 and n >= r+s-edge:
        assert center[0] > 0 and result[0] > 0
        assert sum(c*v for c, v in zip(result, positive_basis(len(result)-1)[-1])) > 0
    return result


def check_chart(k, r, s, edge, q):
    degree = 2*(r+s)+2*(k == 1)
    order = r+(k == 1)
    basis = positive_basis(order)
    matrix = []
    for y in range(degree+1):
        line = []
        for x in range(degree+1-y):
            p = 1+x+y if q <= r else 2+y
            n = q*p+x
            line.append(gap_polynomial(k, r, s, edge, n, p))
        matrix.append(transform(line))
    for i in range(degree+1):
        column = [line[i] for line in matrix[:degree+1-i]]
        for j, coeff in enumerate(transform(column)):
            if min(coeff) >= 0:  # change of basis has nonnegative entries
                continue
            for l, vector in enumerate(basis):
                assert sum(a*b for a, b in zip(vector, coeff)) >= 0, (k, r, s, edge, q, i, j, l)
    return comb(degree+2, 2)*(order+1)


def check_small():
    for first in (True, False):
        count = charts = 0
        for _, _, edge, shift, extra in TYPES:
            for k in ([1] if first else range(2, 15-shift)):
                r, s = k+shift, k+extra
                for q in range(r+2):
                    count += check_chart(k, r, s, edge, q)
                    charts += 1
        label = "first column" if first else "columns with k >= 2 and r <= 14"
        print(f"{label}: {charts:,} charts and {count:,} coefficients checked.", flush=True)


def check_odd_column(k, d):
    """Types III and IV at p=1. The exceptional range has its own theorem."""
    s = k+d
    start = s+(k+1)//2
    order = 2*k if k <= 5 else k
    residuals = []
    for n in range(start, start+2*s+1):
        a, b, c = [row_z(k+i, s+i, n, 1, 0) for i in (-1, 0, 1)]
        left, right = multiply(b, b), multiply(a, c)
        if k <= 5:
            mass = mass_z(k, 1, 0)
            square = multiply(mass, mass)
            left, right = multiply(left, square+[1]), multiply(right, square)
            u, v = k+1, k+2
        else:
            u, v = 8*(k+1)-1, 8*(k+1)
        assert max(len(left), len(right)) <= order+1
        residuals.append([u*x-v*y for x, y in zip(left+[0]*(order+1), right+[0]*(order+1))][:order+1])

    # z=(b+a*t)/(b+b*t) parametrizes [1,a/b], including t=infinity.
    a, b = (22, 5) if (k, d) == (3, 1) else (9, 2)
    vectors = []
    for i in range(order+1):
        vectors.append([sum(comb(j, w)*a**w*b**(order-w)*comb(order-j, i-w)
                            for w in range(max(0, i-order+j), min(j, i)+1))
                        for j in range(order+1)])
    for j, row in enumerate(transform(residuals)):
        for i, col in enumerate(vectors):
            assert sum(x*y for x, y in zip(row, col)) >= int(j == 0), (k, d, j, i)
    return (2*s+1)*(order+1)


def check_constants():
    count = sum(check_odd_column(k, d) for k in range(1, 20, 2) for d in (0, 1))
    for z, factor in [(Fraction(9, 2), 8*17), (Fraction(9, 4), 8*17*33)]:
        a, b = 1, 1
        for _ in range(15):
            a, b = b, b+z*a
        assert factor*z**15 < a*a
    assert 19*37*9**2 < 17*33*11**2
    print(f"{count:,} three-letter coefficients and the two infinite-tail bounds checked.")


def check_words():
    size = 64
    weights = [Fraction(s) for s in ("1", "1.68", "1.69", "2", "3.17", "3.18",
                                     "4.4", "4.41343602383812", "4.5")]
    count = 0
    for base, bit, edge, shift, d in TYPES:
        for p in (1, 2, 3, 4, 5, 7, 12, 19, 55):
            extra = bit+str(1-int(bit))*(p+1)
            for hist in rows(base, extra, size):
                for z in weights:
                    a, b = z.numerator, z.denominator
                    row = evaluate(hist, size, a, b)
                    for k in range(1, size+1):
                        if not row[k]:
                            continue
                        l, m, r = row[k-1:k+2]
                        if k == 1:
                            assert 2*(p*p*b+a)*m*m > 3*b*p*p*l*r
                        elif p == 1 and not edge and k in (3, 5):
                            if d and k == 3 and z > Fraction(22, 5):
                                continue  # independently checked by verify_envelope_steps.py
                            mass = sum(comb(k-i, i)*a**i*b**(k-i) for i in range(k//2+1))
                            assert (k+1)*(mass**2+(a*b)**k)*m*m > (k+2)*mass**2*l*r
                        else:
                            assert (8*k+7)*m*m > 8*(k+1)*l*r
                        count += 1
    print(f"{count:,} further comparisons from the overlapping-word automaton.")


def check_calculator():
    from sharp_bound import threshold, strict, sharp
    from verify_envelope import exact

    def residual(p, k, target, z):
        j = k+1-k % 2
        mass = sum(comb(j-i, i)*p**(j-2*i)*z**i for i in range(j//2+1))
        return ((j+1)-(j+2)*target)*mass**2-(j+1)**2*z**j

    count = 0
    for p in (1, 2, 3, 9):
        for k in range(1, 12):
            for eta in (Fraction(0), Fraction(1, 20), Fraction(1, 8)):
                lo, hi = threshold(p, k, eta)
                assert 0 <= hi-lo <= Fraction(1, 10**14)
                assert residual(p, k, eta, lo) >= 0 >= residual(p, k, eta, hi)
                assert (residual(p, k, eta, hi) == 0) == (lo == hi)
                for z in map(Fraction, ("0", "1/2", "1", "3/2", "2", "4.5")):
                    assert strict(p, k, z, eta) == (residual(p, k, eta, z) >= 0)
                    count += 1
                assert not strict(p, k, hi+Fraction(1, 10**20), eta)
    assert threshold(1, 1, "1/8") == (Fraction(13, 32),)*2
    assert threshold(1, 2, "1/8") == threshold(1, 3, "1/8") == (Fraction(3, 2),)*2
    for j, a, b in [(3, "1.6826150067", "1.5000000000"),
                    (5, "3.1701310487", "2.8886637120"),
                    (7, "4.9330174887", "4.5425501906")]:
        for eta, num in [(0, a), (Fraction(1, 8), b)]:
            q = Fraction(num)
            assert residual(1, j, eta, q) >= 0 > residual(1, j, eta, q+Fraction(1, 10**10))
    assert exact(1, Fraction(9, 2), 6) == Fraction(881431, 6372450)
    assert exact(2, Fraction(9, 2), 2) == Fraction(623, 1690)
    for p, k, z in [(1, 2, "3/2"), (1, 3, "2"), (1, 4, "4.42"),
                    (1, 5, "4.5"), (2, 1, "2"), (3, 1, "4.5")]:
        target = exact(p, Fraction(z), k)
        assert sharp(p, k, z) == (target, []) and strict(p, k, z, target)
    assert not strict(1, 2, "4.5", Fraction(-125649346850, 59373120667))
    for f, args in [(strict, (1, 7, "4.5", "0.13")), (strict, (1, 7, "4.6", 0)),
                    (threshold, (1, 2, "0.2")), (threshold, (1, 2, -1))]:
        try:
            f(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    print(f"{count:,} strict tests, exact endpoints and threshold enclosures checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_slopes()
    check_constants()
    check_calculator()
    check_words()
    check_small()
