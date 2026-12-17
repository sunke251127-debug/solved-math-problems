"""Exact Taylor and rounding coefficients for the uniform activity bound.

Polynomial arithmetic below uses only rational numbers. The two symmetric
perturbations extract partial derivatives without differentiating a numerical
optimizer. Flat terms vanish from all Taylor coefficients in this test.
"""
from fractions import Fraction as Q


N = 8


class Series(tuple):
    """A polynomial modulo w**(N+1)."""

    def __new__(cls, *a):
        assert len(a) <= N + 1
        return super().__new__(cls, tuple(map(Q, a)) + (Q(0),) * (N + 1 - len(a)))

    def __add__(self, b):
        if not isinstance(b, Series):
            b = Series(b)
        return Series(*(x+y for x, y in zip(self, b)))

    __radd__ = __add__

    def __neg__(self):
        return Series(*(-x for x in self))

    def __sub__(self, b):
        return self+(-b)

    def __rsub__(self, b):
        return b+(-self)

    def __mul__(self, b):
        if not isinstance(b, Series):
            return Series(*(b*x for x in self))
        return Series(*(sum(self[i]*b[j-i] for i in range(j+1)) for j in range(N+1)))

    __rmul__ = __mul__

    def __truediv__(self, b):
        if not isinstance(b, Series):
            return self*(Q(1)/b)
        out = []
        for j in range(N+1):
            out.append((self[j]-sum(b[j-i]*out[i] for i in range(j)))/b[0])
        return Series(*out)

    def __rtruediv__(self, b):
        return Series(b)/self

    def __pow__(self, n):
        assert 0 <= n
        ans = Series(1)
        for _ in range(n):
            ans = ans*self
        return ans


def log1(x):
    """Differentiate the logarithm, divide series, and integrate back."""
    assert x[0] == 1
    derivative = Series(*(j*x[j] for j in range(1, N+1)))/x
    return Series(0, *(derivative[i-1]/i for i in range(1, N+1)))


w = Series(0, 1)


def contact(v, y):
    """Solve the exact level equation coefficient by coefficient.

    Put g = 2s/M and X = 1 - 1/T. Retain the normalized mean and variance
    themselves, independently of any rearrangement of their ratio.
    """
    g = Series(1)
    for j in range(1, N+1):
        x = 1-4*w*(g+2*w)/y
        u = 4*v*w/g
        # w * V/T^2, with terms divisible by X^p omitted.
        variance = (2-u)*(x*w + g*v*(1-u))
        mean = 2+2*v
        err = 8*variance - mean*mean
        assert not any(err[:j])
        g -= err[j]/16*w**j
    x = 1-4*w*(g+2*w)/y
    u = 4*v*w/g
    assert 8*(2-u)*(x*w+g*v*(1-u)) == (2+2*v)**2
    # w(log z - log(M/8)). The last term is -w * p * log(x).
    first = w*log1((v/g)*(1-u/2)/(1-u)**2 * (x*y/(g+2*w))**2)
    last = sum((g+2*w)**j*(4*w/y)**(j-1)/j for j in range(1, N+2))
    return first+last, y*(1+v)/(2*(g+2*w)), g



def finite(v, y):
    """Weighted cumulants in units T^i, including the type I amplitude."""
    _, _, g = contact(v, y)
    delta = 4*w*(g+2*w)/y
    x = 1-delta
    u = 4*v*w/g
    e = 1-u
    d0 = 3*e**2-1
    f0 = (4*v/g)*e*(1+e)  # f/w
    f = w*f0
    b = g/2  # w*B
    m = 2+2*v
    j = (1+e)*x*w + b*b*f0
    assert m*m == 8*j
    fourth = (w**3*((1+e)*x*(1+4*x+x*x)+3*x*x*f)
              -4*w*w*b*x*(1+x)*f-6*w*b*b*x*f*d0
              +b**4*f0*(d0*d0-6*e*f))
    inv = 2*delta*e/(2*delta*e+x*(1+e))  # 1/(1+lambda)
    ampl = (w*x+u*e*x*w+b*b*f0*(1-2*e)
            +(1-inv)*(j-w*x+w*(m-1)**2*inv))
    corr = 8*w-32*w**2-Q(5, 2)+4*fourth/j**2-8*w*ampl/j
    # H_ell/w from differentiating H in u at fixed x,p.
    grad = (2*m*b-8*(b*b*d0-w*w*x))*f0/(2*j)
    assert grad[0] == 0
    return corr, -corr/Series(*grad[1:])


def check_finite():
    v0 = Series(1, -16, 318)
    y0 = Series(1, Q(52, 3), Q(-67, 9))
    corr, shift = finite(v0, y0)
    assert corr[:2] == (Q(-1, 2), -14)
    assert shift[:2] == (Q(-1, 16), Q(-29, 16))
    # A unit change in length is a jump 4*w^2 in Y. Solve for v for
    # both offsets (using the partial derivative in v, with Y fixed).
    def solve(y):
        v = Series(1)
        for j in range(1, 5):
            a = contact(v+w**3, y)[0]
            b = contact(v-w**3, y)[0]
            v -= (a-b)[j+3]*w**j  # Hessian = 1/2
        return v

    for offset in (Q(0), Q(-1, 2), Q(2, 3)):
        a = y0+4*offset*w**2
        b = a+4*w**2
        diff = finite(solve(b), b)[1]-finite(solve(a), a)[1]
        assert diff[:4] == (0, 0, 0, 1), diff[:4]
    print("C_I, log-root shift and three adjacent finite differences verified.")


def check_series():
    v = Series(1, -16, 318)
    y = Series(1, Q(52, 3), Q(-67, 9))
    energy, mean, g = contact(v, y)
    # A displacement w^4 has no higher odd contribution below degree 12.
    h = w**4
    dv = (contact(v+h, y)[0]-contact(v-h, y)[0])/2
    dy = (contact(v, y+h)[0]-contact(v, y-h)[0])/2
    assert not any(dv[:7]) and not any(dy[:8])
    assert g[:3] == (1, 5, -50)
    assert mean[:3] == (1, Q(7, 3), Q(419, 9))
    assert energy[:6] == (1, 9, Q(-161, 3), Q(13735, 18),
                          Q(-6170834, 405), Q(560792471, 1620))
    for jump in (Q(1, 2), Q(-1, 2), -1, 1, 2, Q(-7, 5)):
        change = contact(v, y+4*jump*w**2)[0]-energy
        assert not any(change[:5])
        assert change[5] == 16*jump**2
    print("Two stationary equations, five log-weight terms and six rounding shifts verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_series()
    check_finite()
