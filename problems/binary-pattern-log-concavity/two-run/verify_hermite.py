"""The three-step Hermite test and the first finite-length obstruction.

Run with Python 3.10+ and assertions enabled. All certificate arithmetic is
integral. The bisection and the illustrations of the intercept use Fractions.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod

from verify_kernel import row_z
from verify_wide import TYPES


def add(a, b):
    out = [0]*max(len(a), len(b))
    for xs in (a, b):
        for i, x in enumerate(xs):
            out[i] += x
    return out


def scale(c, a):
    return [c*x for x in a]


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return out


def at(f, x):
    v = 0
    for c in reversed(f):
        v = v*x+c
    return v


def translate(f):
    """Return the coefficients of 8^deg(f) f((3+X)/8)."""
    g = [0]
    for j, c in enumerate(reversed(f)):
        g = mul(g, [3, 1])
        g[0] += c*8**j
    return g[:-1]


@lru_cache(maxsize=None)
def hermite(m):
    # m! [t^m] exp(a t + t^2) in increasing powers of a.
    return [0 if (m-i) % 2 else factorial(m)//(factorial(i)*factorial((m-i)//2))
            for i in range(m+1)]


def mass(m, edge):
    if not edge:
        return hermite(m)
    prev = scale(m, hermite(m-1)) if m else []
    return add(prev, [0]+scale(2, hermite(m)))


def determinant(m, edge, step=3):
    b = mass(m, edge)
    c = mul(mass(m-step, edge), mass(m+step, edge))
    return add(scale(comb(m+step, step), mul(b, b)), scale(-comb(m, step), c))


def test_tail():
    # D_190, D_191 and f_191 < sqrt(191/2).
    t = hermite(191)
    u = hermite(190)
    for f in (determinant(190, 0, 1), determinant(191, 0, 1),
              add(mul(t, t), scale(-382, mul(u, u)))):
        g = translate(f)
        assert min(g) >= 0 and g[0] > 0
    print("Three exact tail certificates at a >= 3/8.")


def isolate(edge):
    worst = (7, 20)[edge]
    lo = (Q(496, 1000), Q(61, 160))[edge]
    hi = Q(1, 2)
    for m in range(3, 195):
        f = determinant(m, edge)
        assert f[-1] > 0 and min(f[1:]) >= 0, (m, edge)
        assert (at(f, lo) < 0 if m == worst else at(f, lo) > 0), (m, edge)
    f = determinant(worst, edge)
    assert at(f, hi) > 0
    for _ in range(88):
        mid = (lo+hi)/2
        if at(f, mid) > 0:
            hi = mid
        else:
            lo = mid
    assert at(f, lo) < 0 < at(f, hi)
    # Outward interval for the slope, width less than 10^-24.
    left, right = (1/(4*x*x) for x in (hi, lo))
    assert right-left < Q(1, 10**24)
    print(f"epsilon={edge}, 192 determinants. Unique worst m={worst}."
          f" Slope in ({left*10**18//1}, {right*10**18//1+1}) / 10^18.")
    return (lo+hi)/2


def normalized(edge, rho, d, m, h, a, q):
    """Return B_h(a,q), d_a B_h(a,0), d_q B_h(a,0)."""
    length = m-3*h
    u = edge+rho+h
    y = 4*a*a
    value = da = dq = 0
    for j in range(length % 2, length+1, 2):
        v = (length-j)//2
        base = a**j/factorial(j)/factorial(v)
        steps = [u+j-2*i for i in range(j)]+[d+h+i for i in range(1, v+1)]
        weight = (2*j+y*(1+(u-j)*q))/(1+(u+j)*q) if edge else 1
        value += base*weight*prod(1+s*q for s in steps)
        zero = 2*j+y if edge else 1
        da += base*(zero*j+2*y*edge)/a
        dq += base*(zero*sum(steps)-2*j*edge*(u+j+y))
    return value, da, dq


def intercept(edge, rho, d, a, target=0):
    m = (7, 20)[edge]
    x, y, z = [normalized(edge, rho, d, m, h, a, 0) for h in (-1, 0, 1)]
    da, dq = (2*y[0]*y[i]-x[0]*z[i]-x[i]*z[0] for i in (1, 2))
    assert da > 0
    return (dq-target*y[0]**2)/(2*a**3*da)


def test_finite(roots):
    checks = 0
    for base, bit, e, rho, d in TYPES:
        a0 = roots[e]
        mid = (7, 20)[e]
        slope = 1/(4*a0**2)
        offset = intercept(e, rho, d, a0)
        # Compare against the general binomial kernel, with no square roots.
        for k in (25-rho, 39-rho, 54-rho, 70-rho):
            for m in range(3, 22):
                if (m-k-e-rho) % 2:
                    continue
                n = (m+3*k+rho+e+2*d)//2
                for h in (-1, 0, 1):
                    f = row_z(k+h+rho, k+h+d, n-e, 1, e)
                    for a in (Q(1, 2), Q(1, 3), Q(2, 3)):
                        b = normalized(e, rho, d, m, h, a, Q(1, k))[0]
                        r = k+e+rho+h
                        # (k/(4*a^2))^(r/2) * k^((m-3h)/2-e).
                        scale_factor = k**((r+m-3*h)//2-e)/(2*a)**r
                        assert at(f, k/(4*a*a)) == b*scale_factor
                        checks += 1
        # A large example on either side of the local root, not a proof
        # of a numerical lower cutoff for the eventual theorem.
        k = 100001-rho
        for target in (0, Q(1, 2), Q(8, 9), Q(99, 100)):
            correction = intercept(e, rho, d, a0, target)
            for sign in (-1, 1):
                a = a0+Q(sign, 10**8)
                a -= a0*correction/(2*slope*k)
                x, y, z = [normalized(e, rho, d, mid, h, a, Q(1, k))[0]
                           for h in (-1, 0, 1)]
                assert sign*((k+1-target)*y*y-(k+1)*x*z) > 0
        print(f"Base {base}, extra starts in {bit}. Intercept ~ {float(offset):.10f}.")
    print(f"{checks:,} independent finite coefficient comparisons.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    test_tail()
    test_finite([isolate(0), isolate(1)])
