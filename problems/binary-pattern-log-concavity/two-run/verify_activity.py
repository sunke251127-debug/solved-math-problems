"""Check the two-root integral and critical activity predictions independently.

Only the integer computations certify finite inequalities. Numerical quadrature
checks the derivation, without being used in any of the analytic proofs.
"""
import cmath
from fractions import Fraction
from math import (atan2, cos, exp, fsum, log, log1p,
                  pi, sin, sqrt)

from verify_kernel import row_z
from verify_wide import TYPES, limits


def height(p, x):
    return (1+p*(1-x)/2)**2/x


def amplitude(p, x):
    return sum(x**(i-p/2) for i in range(1, p+1))


def central(p, k, target):
    """Maximize L at its zero, using only the limiting profile."""
    def ratio(x):
        return log(4*k/(height(p, x)-target))/amplitude(p, x)

    a, b = 1.e-6, 1.
    for _ in range(90):
        x, y = (2*a+b)/3, (a+2*b)/3
        if ratio(x) < ratio(y):
            a = x
        else:
            b = y
    x = (a+b)/2
    return x, ratio(x)


def log_ratio(p, k, n, z, edge, shift, extra, steps):
    """Midpoint quadrature of the exact signed pair of arcs."""
    x = 1-1/(n/k-p/2)
    assert 0 < x < 1
    v = x/(1-x)**2
    r = k+shift
    h = cmath.asinh(amplitude(p, x)/(2*sqrt(z))).real
    sums = [[], [], []]
    # The discarded tails have a Gaussian bound in the large-k regime.
    span = min(pi, 15/sqrt(k*v))
    for i in range(steps):
        phi = span*((i+0.5)/steps)
        w = x*complex(cos(phi), sin(phi))
        ang = atan2(w.imag, 1-w.real)
        phase = complex(-log1p(4*v*sin(phi/2)**2)/2, ang-x*phi/(1-x))
        u = (1-x)/(1-w)
        psi = cmath.exp(phase*k+1j*phi*(edge+extra+shift*p/2))*u**(extra+1)
        b = sqrt(z)*w**(p/2)
        hs = cmath.asinh(amplitude(p, w)/(2*sqrt(z)))
        dp = (cmath.exp(hs)+edge/b)/cmath.cosh(hs)
        dm = (cmath.exp(-hs)-edge/b)/cmath.cosh(hs)
        step = u*cmath.exp(1j*phi*(1+p/2))
        for j, values in zip((-1, 0, 1), sums):
            pos = dp*cmath.exp((r+j)*(hs-h))
            neg = dm*cmath.exp(-(r+j)*(hs+h))
            values.append((psi*step**j*(pos+(-1)**(r+j)*neg)).real)
    a, b, c = [fsum(s) for s in sums]
    assert min(a, b, c) > 0
    return log(a/b)+log(c/b)


def triple(p, k, n, e, r, d):
    return [row_z(i+r, i+d, n-e, p, e) for i in (k-1, k, k+1)]


def exact_ratio(tri, z):
    a, b, c = [sum(v*z**i for i, v in enumerate(poly)) for poly in tri]
    assert min(a, b, c) > 0
    return Fraction(a*c, b*b)


def density_threshold(p, eta):
    """Compute Z_p(eta) and its density for a sample with eta > h_p."""
    c = p/2-1

    def profile(x, e):
        t = x/(1-x)
        u = x**p/(1-x**p)
        m = t-p*u
        w = t*(1+t)-p*p*u*(1+u)
        y = 2+t+c*(1-e)+e*m
        v = t*(1+t)+e*w+(c-m)**2*e*(1-e*e)
        return y, y*y-eta*v

    def weight(e):
        if profile(0., e)[1] >= 0:
            return float("inf"), None, None, None
        a, b = 0., 1.
        for _ in range(55):
            x = (a+b)/2
            if profile(x, e)[1] < 0:
                a = x
            else:
                b = x
        return (1-e*e)*amplitude(p, x)**2/(4*e*e), profile(x, e)[0], x, e

    i = min(range(1, 1000), key=lambda i: weight(i/1000)[0])
    a, b = (i-1)/1000, (i+1)/1000
    for _ in range(50):
        e, f = (2*a+b)/3, (a+2*b)/3
        if weight(e)[0] < weight(f)[0]:
            b = f
        else:
            a = e
    return weight((a+b)/2)


def relative_shift(p, edge, shift, extra, eta, y, x, e):
    """c/Z from the finite-density formula."""
    t, q = x/(1-x), x**p/(1-x**p)
    w0, w1 = t*(1+t), q*(1+q)
    b = p/2-1-t+p*q
    f = e*(1-e*e)
    w = w0-p*p*w1
    j = w0*(1+2*t)-p**3*w1*(1+2*q)
    g = w0*(1+6*w0)-p**4*w1*(1+6*w1)
    v = w0+e*w+b*b*f
    d0 = 3*e*e-1
    fourth = (w0*(1+6*w0)+e*g-4*b*j*f+3*w*w*f-6*b*b*w*f*d0
              + b**4*f*(d0*d0-6*e*f))
    curv = (1-e)*e*w+b*b*f*(1-2*e)
    lam = t*(1-x**p)*(1+1/e)/2
    boundary = lam/(1+lam)*(v-w0+(y-1-t)**2/(1+lam))
    term = (1+extra)*w0+(shift-edge)*(v-w0)+curv+edge*boundary
    corr = eta-eta**2/2-2.5+eta*fourth/(2*v*v)-eta*term/v
    derivative = -2*y*b-eta*(w-b*b*d0)
    assert derivative > 0 and corr < 0
    return 2*corr*v/(f*derivative)


def check_reversal():
    p, z, n, cutoff = 2, 5220, 701, 256
    for _, _, edge, shift, extra in TYPES:
        k = cutoff+1-shift
        ordinary = limits(p, z, 1, edge, shift, extra, cutoff+3)[1]
        assert min(ordinary[cutoff:]) > Fraction(18, 100)
        tri = triple(p, k, n, edge, shift, extra)
        assert (k+1)*(1-exact_ratio(tri, z)) < Fraction(-7, 100)
    print("Four strict finite reversals with all column limits above 0.18.")


def check_exact():
    count = 0
    for p in (2, 3, 4, 5, 8, 14):
        for _, _, edge, shift, extra in TYPES:
            k = (81 if p < 14 else 49)-shift
            n = round(k*(1/(1-0.55)+p/2))
            x = 1-1/(n/k-p/2)
            t = log(4*k/height(p, x))/amplitude(p, x)
            tri = triple(p, k, n, edge, shift, extra)
            for fac in (1.5, 1., .65):
                z = round((k/(t*fac))**2)
                val = exact_ratio(tri, z)
                num = log_ratio(p, k, n, z, edge, shift, extra, 300)
                assert abs(log(float(val))-num) < 1.e-10
                gap = (k+1)*(1-val)
                if fac > 1:
                    assert gap > 1
                if fac < 1:
                    assert gap < 0
                count += 1
    print(f"{count} signed two-root integrals compared with exact finite ratios.")


def check_edge():
    count = 0
    for p in (2, 3, 4, 5, 7):
        for _, _, edge, shift, extra in TYPES:
            for k in (80, 81):
                for j in range(2, 15):
                    tri = triple(p, k, 2*k+shift+extra+j, edge, shift, extra)
                    for z in (1, k, k*k//19):
                        assert (k+1)*(1-exact_ratio(tri, z)) > 1
                        count += 1
    print(f"{count:,} exact high-score checks, including both parities at p=4.")


def check_growth():
    count = 0
    samples = ((2, 0.), (2, .8), (3, 0.), (3, .5), (4, 0.), (5, .25), (8, 0.))
    for p, target in samples:
        for _, _, edge, shift, extra in TYPES:
            k = 10**8+1-shift
            x, t = central(p, k, target)
            assert .05 < x < .99
            n = round(k*(1/(1-x)+p/2))
            for off in (-.03, 0., .03):
                tau = t+off/amplitude(p, x)
                z = (k/tau)**2
                for i in (0, 1):
                    col = k+i
                    val = log_ratio(p, col, n, z, edge, shift, extra, 200)
                    res = (log1p(-target/(col+1))-val)*col/(height(p, x)-target)
                    assert abs(res-(1-(-1)**i*exp(-off))) < 1.e-4, (p, i, res)
                    count += 1
    print(f"{count} numerical comparisons near k = 100 million on both parities.")


def check_finite_boundary():
    count = 0
    for p, target in ((24, Fraction(9, 10)), (32, Fraction(4, 5)),
                      (55, Fraction(9, 10)), (55, Fraction(19, 20))):
        z, y, x, e = density_threshold(p, float(target))
        k = 321
        n = round(k*y)
        for _, _, edge, shift, extra in TYPES:
            tri = triple(p, k, n, edge, shift, extra)
            c = relative_shift(p, edge, shift, extra, float(target), y, x, e)
            # Floating estimates only suggest the test arguments. Both signs
            # are checked using exact integers at the same finite center.
            lo, hi = [round(z*(1+f*c/k)) for f in (1.25, .75)]
            assert 0 < lo < hi
            assert (k+1)*(1-exact_ratio(tri, lo)) > target
            assert (k+1)*(1-exact_ratio(tri, hi)) < target
            count += 1
    print(f"{count} finite sign changes around the predicted 1/K correction.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_reversal()
    check_exact()
    check_edge()
    check_growth()
    check_finite_boundary()
