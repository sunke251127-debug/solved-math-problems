"""Checks for the type IV minimum when the extra length is variable."""

from fractions import Fraction as F
from math import comb, factorial, prod


def pol(n, x):
    return sum(comb(n-i, i)*x**i for i in range(n//2+1))


def test(k, x):
    return (k+2)**3*x**(k+1) - pol(k+1, x)**2


def critical():
    # K, lower grid endpoint, bracket for the 1/n difference at P=1
    # in hundredths, largest P such that P^2 times the root is <= 9/2.
    cases = [
        (2, 3584592542, 145, 147, 3),
        (4, 6375200844, 19, 20, 2),
        (6, 9571504706, -125, -124, 2),
        (8, 13139214621, -280, -279, 1),
        (10, 17054255032, -444, -443, 1),
        (12, 21298337873, -613, -612, 1),
        (14, 25856858958, -786, -785, 1),
        (16, 30717755339, -963, -962, 1),
        (18, 35870816587, -1143, -1142, 1),
        (20, 41307237844, -1325, -1324, 1),
    ]
    ties = 0
    for k, a, lo, hi, pmax in cases:
        l, u = F(a, 10**10), F(a+1, 10**10)
        assert test(k, l) < 0 < test(k, u)
        assert F(1, 4) < l < u and (u < 1) == (k <= 6)
        assert pmax**2*u < F(9, 2) < (pmax+1)**2*l
        v = w = F(0)
        for j in range(1, k+2):
            q0, q1 = l*pol(j-1, l)/pol(j+1, u), u*pol(j-1, u)/pol(j+1, l)
            assert 0 <= q0 <= q1 <= 1
            r, s = q0*(1-w), q1*(1-v)
            d0 = 3-2*s+j*(v-s)
            d1 = 3-2*r+j*(w-r)
            v, w = r, s
        A = F((k+1)**2, k+2)
        assert F(lo, 100) < (A+1)*d0-3*A <= (A+1)*d1-3*A < F(hi, 100)
        for p in range(1, pmax+1):
            d_lo = (A+1)*(p-1+d0)-(p+2)*A
            d_hi = (A+1)*(p-1+d1)-(p+2)*A
            assert (0 < d_lo <= d_hi) if k <= 4 else (d_lo <= d_hi < 0)
            ties += 1
    assert test(8, F(1)) < 0 and test(22, F(9, 2)) < 0
    assert ties == 14
    print(f"{len(cases)} normalized switches, {ties} ties resolved through weight 9/2.")


def small(n, p):
    """Return numerator and positive denominator of the score-two gap."""
    def b(i, j):
        return comb(n-i*p, j) if i*p <= n else 0

    a = b(0, 3)-b(1, 3)
    c = b(0, 5)-2*b(1, 5)+b(2, 5)+b(1, 3)
    d = b(0, 7)-3*b(1, 7)+3*b(2, 7)-b(3, 7)+2*(b(1, 5)-b(2, 5))
    return 3*(c*c-a*d), c*c


def scan():
    checks = 0
    for n, j in [(1000, 5), (3000, 6), (10000, 8), (25000, 10), (100000, 13)]:
        top, bot = small(n, j)
        assert 4*top > 3*bot and 9*top < 7*bot
        for p in range(2, n+1):
            x, y = small(n, p)
            assert y > 0 and (p == j or x*bot > top*y)
            checks += 1
    assert 13**5 < 32*(4*3000) < 14**5
    return checks


def choose(x, j):
    return F(prod(x-i for i in range(j)), factorial(j))


def poly(n, p, k):
    """Literal column as a polynomial in z. Here n need not be integral."""
    assert n >= k*p+2*k+1
    return [comb(k-i, i)*sum((-1)**j*comb(k-2*i, j)
                             * choose(n-(i+j)*p, 2*k+1-2*i)
                             for j in range(k-2*i+1))
            for i in range(k//2+1)]


def gap(n, p, z, k):
    def entry(j):
        return sum(c*z**i for i, c in enumerate(poly(n, p, j)))
    return (k+1)*(1-entry(k-1)*entry(k+1)/entry(k)**2)


def rounding():
    checks = 0
    for k, l in [(2, F(1)), (2, F(5, 12)), (4, F(1, 2)), (6, F(2, 3))]:
        eta = F(2*(k*k-1), k*(2*k+1))*l-F(k+1, 12)
        for i in [100, 250, 500]:
            h = F(2*i+1, 2)
            x0 = h+eta/h+4*l/((2*k+1)*h*h)
            for sign in [-1, 1]:
                x = x0+sign*F(20, h**3)
                n = x**(2*k+1)/(2*k*l**k)
                assert sign*(gap(n, i, l, k)-gap(n, i+1, l, k)) > 0
                checks += 1
    return checks


def weight():
    checks = 0
    for p in [1, 2, 10]:
        for k in [2, 4, 6, 8]:
            t = F(1, 10**6)
            n = F(2, k*t**(k-1))

            def derivative(j, z):
                c = poly(n, p, j)
                a = sum(r*z**i for i, r in enumerate(c))
                b = sum(i*r*z**(i-1) for i, r in enumerate(c) if i)
                return b/a

            for sign in [-1, 1]:
                z = p*p*t*(1+F(sign, 100))
                assert 0 < z < 1
                assert sign*(2*derivative(k, z)-derivative(k-1, z)-derivative(k+1, z)) > 0
                checks += 1
    return checks


if __name__ == "__main__":
    critical()
    print(f"{scan():,} lengths, {rounding()} switch sides, "
          f"{weight()} derivative signs.")
