"""Check the continuum row identities in 07-structure.md using exact integers."""
from fractions import Fraction as Q
from math import comb, factorial


def row(i, l, u, lam):
    """Return B, B_u, B_y, B_uy, and B_v (without a prefix), at v = 0."""
    a, b = u.numerator, u.denominator
    c, e = lam.numerator, lam.denominator
    n, m = i + l, i // 2
    scale = factorial(n) * b**n * e**m
    F = Fu = Fy = Fuy = Fv = 0
    for g in range(min(a // b, m) + 1):
        h = i - 2*g
        d = n - 2*g
        weight = comb(i-g, g) * c**g * e**(m-g) * b**(2*g)
        weight *= factorial(n) // factorial(d)
        for q in range(min(h, a // b - g) + 1):
            x = a - b*(g + q)
            term = (-1)**q * comb(h, q) * weight * x**(d-1)
            F += term*x
            Fu += term*d*b
            Fy += term*x*g
            Fuy += term*d*b*g
            Fv -= term*comb(d, 2)*b
    return tuple(Q(t, scale) for t in (F, Fu, Fy, Fuy, Fv))


def triple(r, s, eps, u, lam):
    rows = []
    for t in (-1, 0, 1):
        i, l = r+t, s+t
        F, Fu, Fy, Fuy, Fv = row(i, l, u, lam)
        P = row(i-1, l, u, lam)[0]
        H, _, Hy, _, _ = row(i-1, l, u-1, lam)
        assert F > 0
        assert 2*Fv == -(i + l - 1)*Fu + 2*Fuy
        assert u*Fu == (i+l)*F - 2*Fy + Fuy - i*H + Hy
        rows.append((F, Fu/F, Fy/F, (Fv+eps*P)/F, (i*H-Hy)/F, P/F))
    def diff(index):
        return rows[0][index] + rows[2][index] - 2*rows[1][index]
    R = rows[0][0]*rows[2][0]/rows[1][0]**2
    Gu = -R*diff(1)
    Gy = -R*diff(2)
    Gv = -R*diff(3)
    corr = rows[2][1] - rows[0][1] - diff(4) - eps*diff(5)
    assert Gv == 2*Gy + (u-Q(r+s-1, 2))*Gu + R*corr
    return 1-R, Gu, Gy, Gv


def reference_check():
    """Rational bounds for the density probe and the reference slope."""
    def exp_bounds(x):
        x = Q(x)
        terms = [x**j/factorial(j) for j in range(81)]
        s = sum(terms)
        return s, s + terms[-1]*x/(81-x)
    from math import isqrt

    def invsqrt(q, upper):
        grid = 10**15
        return Q(isqrt((grid**2 * q.denominator) // q.numerator) + upper, grid)

    P, h = 381289, Q(13173, 1000)
    exp_lo, exp_hi = exp_bounds(h)

    def piece(i):
        v0, v1 = Q(i, 32*P), Q(i+1, 32*P)
        x0, x1 = 1-h*v1, 1-h*v0
        r0 = (1-h*h*v1/(2*x0))/exp_hi
        r1 = 1/((1+h*h*v0/2)*exp_lo)
        assert 0 < r0 < r1 < 1
        a0, a1 = 1-h*r1/(1-r1), 1-h*r0/(1-r0)
        b0, b1 = h/2-a1, h/2-a0
        y0, y1 = r0/(1-r0)**2, r1/(1-r1)**2
        emin = invsqrt(1+800*h*h*y1/x0**2, 0)
        emax = invsqrt(1+800*Q(P,P+1)**2*h*h*y0/x1**2, 1)
        assert Q(3,5) < emin < emax < 1
        assert x0-h*h*y1 > 0 and b1 > b0 > 0 and a0 > 0
        mu = 1+a1+b1*(1-emin)
        var = x0+emin*(x0-h*h*y1)+b0**2*emax*(1-emax**2)
        assert var > 0
        return mu**2/var

    best = max(piece(i) for i in range(32))
    assert best < Q("0.891375")
    assert exp_bounds(Q("4.22"))[1] < Q("68.1")
    assert 4*118**2 > Q("68.1")**2*(Q("0.1086")*118-Q("0.8914"))
    assert 7**2*118 < exp_bounds(Q(117,25))[0]**2
    a = Q(118,119)-Q("0.8914")
    delta = Q("4.22")*(1-Q(1,1875))-Q(1,625)
    assert a*delta+Q("0.8914") > Q("1.313")
    print("density<0.891375; intercept>1.313; cells=32; rational_checks=passed")


def check():
    reference_check()
    total = 0
    cases = [(6, Q(1), Q(200)), (7, Q(7, 4), Q(1, 3)),
             (13, Q(4), Q(401, 2)), (19, Q(21, 2), Q(300)),
             (24, Q(22), Q(10001)), (37, Q(85), Q(20417, 11)),
             (116, Q(289, 12), Q(201)), (123, Q(25), Q(447, 2)),
             (124, Q(51, 2), Q(230)), (159, Q(125, 4), Q(750))]
    print("k u lambda orientations exact_checks")
    for k, u, lam in cases:
        for r, s, eps in [(k+1, k, 1), (k, k, 1), (k, k, 0), (k, k+1, 0)]:
            triple(r, s, eps, u, lam)
            total += 1
        print(k, u, lam, 4, "passed")
    print(f"exact triples={total}, rows={3*total}")


if __name__ == "__main__":
    check()
