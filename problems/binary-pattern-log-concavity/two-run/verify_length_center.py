"""Certify brackets for stationary points in length-growing.md with Taylor series."""

from math import factorial

from triple.rigorous import ONE, ZERO, S, Interval
from verify_length_shape import exprel
from verify_length_examples import bisect


def series(x, length=6):
    if isinstance(x, Series):
        return x
    return Series([x*ONE]+[ZERO]*(length-1))


class Series(list):
    """Enclose the first coefficients in the variable ds. Track available order."""

    def __add__(self, other):
        return Series(a+b for a, b in zip(self, series(other, len(self))))

    __radd__ = __add__

    def __neg__(self):
        return Series(-a for a in self)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        b = series(other, len(self))
        return Series(sum(self[i]*b[j-i] for i in range(j+1))
                      for j in range(min(len(self), len(b))))

    __rmul__ = __mul__

    def inverse(self):
        u = [1/self[0]]
        for j in range(1, len(self)):
            u.append(-u[0]*sum(self[i]*u[j-i] for i in range(1, j+1)))
        return Series(u)

    def __truediv__(self, other):
        return self*series(other, len(self)).inverse()

    def __rtruediv__(self, other):
        return self.inverse()*other

    def sqrt(self):
        u = [self[0].sqrt()]
        for j in range(1, len(self)):
            u.append((self[j]-sum(u[i]*u[j-i] for i in range(1, j)))/(2*u[0]))
        return Series(u)

    def prime(self):
        return Series(i*a for i, a in enumerate(self) if i)

    def logprime(self):
        return self.prime()/self


def expneg(s, p):
    """Taylor coefficients of exp(-(s+ds)/p)."""
    x = 1/(1+(s/p)*exprel(s/p))
    return Series(x*(-ONE/p)**i/factorial(i) for i in range(10))


def expansion(s, p, n, ori, z=1):
    x, xp = expneg(s, p), expneg(s, 1)
    v = x/(1-x)
    U = v*(1-xp)
    rad = (U*U+4*z*xp).sqrt()
    lam = (U+rad)/2
    A = (lam+int(ori in ('I', 'II')))/rad/(1-x)
    if ori in ('I', 'II'):
        A = A*x
    if ori == 'I':
        A = A*lam
    if ori == 'IV':
        A = A*v
    M = -(v*lam).logprime()     # mu / p
    V = -M.prime()               # variance / p**2
    k = n/(p*M)
    H = M*M/V
    ell = A.logprime()+(M.logprime()-V.logprime())/2  # derivative in s
    D1 = (M/V)*ell
    C = H-H*H/2-((M/V)*D1.prime()-D1)
    gap = H+C/k
    assert len(gap) == 6
    return gap, k[0]


def station(s, p, n, ori, z=1):
    gap, k = expansion(s, p, n, ori, z)
    return gap[1], k


def locate(p, n, ori, z=1):
    left, right = 31*S//8, 15*S
    r = bisect(lambda s: station(s, p, n, ori, z)[0], left, right, 43)
    assert station(r.lower(), p, n, ori, z)[0].b < 0
    assert station(r.upper(), p, n, ori, z)[0].a > 0
    # k(s) is increasing, so endpoints suffice.
    return Interval(station(r.lower(), p, n, ori, z)[1].a,
                    station(r.upper(), p, n, ori, z)[1].b)


def small_exception(l, r):
    """Enclose F'(k(s))*k'(s) by Taylor's theorem through degree four."""
    m = (l+r)//2
    try:
        mid, _ = expansion(Interval(m, m), 85, 420, 'IV')
        box, _ = expansion(Interval(l, r), 85, 420, 'IV')
        d = Interval(l-m, r-m)
        v = 5*box[5]
        for i in range(4, 0, -1):
            v = i*mid[i]+d*v
        if v.a > 0:
            return 1
    except ArithmeticError:  # denominator on a wide interval
        pass
    assert l < m < r
    return small_exception(l, m)+small_exception(m, r)


def verify():
    # Bracket a stationary point and compare with the exact full-row
    # minima independently verified in verify_length_examples.py.
    total = 0
    for p, n, expected in ((25, 6400, (501, 503, 503, 495)),
                           (85, 420, (12, 14, 14)), (50, 223, (9,))):
        for ori, j in zip(('I', 'II', 'III', 'IV'), expected):
            k = locate(p, n, ori)
            assert 2*k.a > (2*j-1)*S and 2*k.b < (2*j+1)*S
            assert k.b-k.a < S//(10**8)
            total += 1
    print(f"{total} rigorous stationary-point brackets agree with exact row minima.")
    # In the fourth orientation, the winner 11 is also unique for cutoff 10.
    # No q such that floor(q) or ceil(q) equals 11 can solve the equation.
    boxes = small_exception(31*S//8, 5*S)
    assert station(5*ONE, 85, 420, 'IV')[1].a > 12*S
    print(f"{boxes} intervals certify failure of the asymptotic list at cutoff 10.")


if __name__ == "__main__":
    verify()
