"""Independent checks for two transition counts. No Lean output is read.

The finite comparisons and the stationary point enclosures use integers.
The final large-cutoff diagnostics use Decimal and are not proof certificates.
"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, factorial

FLAGS = tuple(product(range(2), repeat=2))
BITS = 96
SCALE = 1 << BITS


def words(n):
    for bits in product("01", repeat=n-1):
        w = "".join(bits) + "1"
        yield w.count("01"), w.count("10")


def rows(n, u):
    return [comb(n, 2*i+u) for i in range((n-u)//2+1)]


def convolution(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def literal():
    tests = pairs = 0
    data = {n: list(words(n)) for n in range(1, 10)}
    for n, m in product(data, repeat=2):
        for u, v in FLAGS:
            hist = Counter(a[u]+b[v] for a in data[n] for b in data[m])
            c = convolution(rows(n, u), rows(m, v))
            assert hist == dict(enumerate(c))
            tests += 1
            pairs += sum(c)
    print(f"{pairs:,} literal pairs over {tests:,} choices of lengths and statistics.")


def root_sign(d, z):
    """Homogenized sign at z / SCALE."""
    a, b = SCALE**2, z*z
    s, t = SCALE**(d+2), z**(d+2)
    return (d+2)*(a-b)*(s-t) - 2*(a+b)*(s+t)


def bracket(d):
    if d == 0:
        assert root_sign(0, 0) == 0
        return F(0), F(0)
    a, b = 0, SCALE
    while a+1 < b:
        c = (a+b)//2
        if root_sign(d, c) >= 0:
            a = c
        else:
            b = c
    assert root_sign(d, a) >= 0 > root_sign(d, b)
    return F(a, SCALE), F(b, SCALE)


def boost(d, q):
    return q**d * (1-q*q)**2 / (1+q**(d+2))**2


def intervals(max_d):
    peaks, bounds = {}, {}
    for d in range(max_d+1):
        a, b = peaks[d] = bracket(d)
        lo = max(boost(d, a), boost(d, b))
        hi = b**d * (1-a*a)**2 / (1+a**(d+2))**2
        assert 0 < lo <= hi <= lo + F(1, 10**24)
        if d < 3:
            assert lo <= (F(1), F(1, 4), F(1, 8))[d] <= hi
        if d >= 2:
            assert (d+2)**2 * hi < d*d * bounds[d-2][0]
        bounds[d] = lo, hi
    return peaks, bounds


def cases(K, u, v, bounds):
    d = 2*K-2+u+v
    base = F((d+1)*(d+2), (d+3)*(d+4))
    lo, hi = (0, 0) if u and v else bounds[d]
    return base*(1+lo), base*(1+hi)


def finite(limit, bounds):
    least = {}
    for u, v in FLAGS:
        last = 1
        for K in range(1, limit+1):
            r0, r1 = cases(K, u, v, bounds)
            assert last < (K+1)*(1-r1)
            last = (K+1)*(1-r0)
            least[u, v, K] = r0
    tests = 0
    for n, m in product(range(1, limit+1), repeat=2):
        for u, v in FLAGS:
            c = convolution(rows(n, u), rows(m, v))
            for K in range(1, len(c)):
                r = least[u, v, K]
                upper = c[K+1] if K+1 < len(c) else 0
                assert r.denominator*c[K-1]*upper < r.numerator*c[K]**2
                tests += 1
    print(f"{tests:,} positive centers, {4*limit:,} cutoff comparisons with rational enclosures.")


def test_approx(peaks, bounds):
    tests = 0
    for K in (1, 2, 3, 6, 12, 30):
        for u, v in FLAGS:
            q = 0 if u and v else (-1)**u * peaks[2*K-2+u+v][0]
            x = F(1-q, 1+q)
            r0, r1 = cases(K, u, v, bounds)

            def ratio(c):
                return F(c[0]*c[2], c[1]**2)

            def limit(k):
                return sum(x**(2*i+u) / (factorial(2*i+u)*factorial(2*k-2*i+v))
                           for i in range(k+1))

            z = ratio(list(map(limit, range(K-1, K+2))))
            assert z <= r1 and r0-z < F(1, 10**24)
            for m in (10**7, 10**11):
                n = int(x*m)

                def count(k):
                    return sum(comb(n, 2*i+u)*comb(m, 2*k-2*i+v) for i in range(k+1))

                actual = ratio(list(map(count, range(K-1, K+2))))
                assert 0 < r0-actual < 1000*F(1, m)
                tests += 1
    print(f"{tests} rounded optimal lengths with exact finite and limiting ratios.")


def diagnostic():
    with localcontext() as ctx:
        ctx.prec = 55
        a, b = D(2), D(4)
        for _ in range(155):
            y = (a+b)/2
            if (y-2)*y.exp() < y+2:
                a = y
            else:
                b = y
        print(f"Large-cutoff root {y:.16f}, half-root {y/2:.16f}.")
        for K in (10**4, 10**6, 10**8):
            for u, v in FLAGS:
                d = 2*K-2+u+v
                t = d+2
                coef = 1+2*(u+v)
                M = 0
                if not u*v:
                    a, b = D(0), D(1)
                    for _ in range(155):
                        q = (a+b)/2
                        if t*(1-q*q)*(1-q**t) >= 2*(1+q*q)*(1+q**t):
                            a = q
                        else:
                            b = q
                    M = boost(d, q)
                    coef += (y*y-4)/2
                    assert abs(t*(1-q)/(1+q)-y/2) < D(10)/(t*t)
                    assert abs(t*t*M-(y*y-4)) < D(10)/(t*t)
                c = (K+1)*(1-D((d+1)*(d+2))/((d+3)*(d+4))*(1+M))
                assert abs(t*(2-c)-coef) < D(40)/t
        print("All four large-cutoff asymptotics checked numerically at 10^4, 10^6, 10^8.")


if __name__ == "__main__":
    literal()
    peaks, bounds = intervals(96)
    finite(48, bounds)
    test_approx(peaks, bounds)
    diagnostic()
