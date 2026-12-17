"""Quadratic field identities in the Fibonacci switch formula."""

from fractions import Fraction
from verify_fibonacci_rows import fib, parts, switch


class Quadratic:
    """An element a + b sqrt(5)."""

    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, y):
        y = field(y)
        return Quadratic(self.a+y.a, self.b+y.b)

    __radd__ = __add__

    def __neg__(self):
        return Quadratic(-self.a, -self.b)

    def __sub__(self, y):
        return self+(-y)

    def __rsub__(self, y):
        return (-self)+y

    def __mul__(self, y):
        y = field(y)
        return Quadratic(self.a*y.a+5*self.b*y.b, self.a*y.b+self.b*y.a)

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = field(y)
        t = self*Quadratic(y.a, -y.b)
        d = y.a*y.a-5*y.b*y.b
        return Quadratic(t.a/d, t.b/d)

    def __rtruediv__(self, y):
        return field(y)/self

    def __pow__(self, n):
        if n == 0:
            return Quadratic(1)
        if n < 0:
            return (1/self)**(-n)
        a = self**(n//2)
        return a*a*self if n % 2 else a*a

    def __eq__(self, y):
        y = field(y)
        return self.a == y.a and self.b == y.b


def field(t):
    return t if isinstance(t, Quadratic) else Quadratic(t)


s = Quadratic(0, 1)
q = (s-3)/2
c = 2+1/s


def second(f, j):
    return f(j-1)+f(j+1)-2*f(j)


def mean(j):
    return (j+3)*(1+1/s)/2-Fraction(3, 5)


def baseline(j):
    return j*mean(j)+Fraction(j*(j-1), 2)


def m0(j):
    v = (j+3)/(5*s)-Fraction(2, 25)
    t = mean(j)
    return (j*(j-1)*v-j*t*t-j*(j-1)*t-Fraction(j*(j-1)*(2*j-1), 6))/2


def v0(j):
    return -j*(second(m0, j)+c*c/2)


def e(j):
    return ((j-1)*(j+2)/q-2*j*(j+3)+(j+1)*(j+4)*q)/s


def algebra(k):
    assert second(baseline, k) == c
    d, b, r = parts(k)
    D = 5*((k+1)*q-k)
    E = 10*((k+1)*q*q-k)
    F = (k+1)*q*(5*c+e(k+1))-k*(5*c+e(k))
    G = v0(k+1)-v0(k)
    assert 50*d*c == (-(11*k+7)*5-(15*k+13)*s)*D
    assert 475*d**2*(F*D*c-c*c*E+G*D**2) == (5*b-r*s)*c*D**2


def moments():
    from math import comb
    for k in range(1, 101):
        r = k+2
        a = [comb(r-i, i) for i in range(r//2+1)]
        total = sum(a)
        m = Fraction(sum((r-i)*x for i, x in enumerate(a)), total)
        v = Fraction(sum((r-i)**2*x for i, x in enumerate(a)), total)-m*m
        y = q**(r+1)
        h = y/(1-y)
        assert mean(k)+(k+3)*h/s == m
        assert (k+3)/(5*s)-Fraction(2, 25)+2*(k+3)*h/(5*s)-(k+3)**2*h*(1+h)/5 == v
        assert 1+5*y/(1-y)**2 == Fraction(fib(k+2)*fib(k+4), fib(k+3)**2)


def bounds():
    k = 200
    # Dominates all the exponential remainder conditions. The ratio
    # between consecutive majorants is strictly below 1.
    assert 10**22*k**21*2**(k+3) < 5**(k+3)
    assert 2*(k+1)**21 < 5*k**21
    assert [switch(j) for j in range(2, 16, 2)] == [26, 77, 329, 1690, 9339, 53643, 316300]


if __name__ == "__main__":
    # Cleared polynomial identities of degree at most eight.
    for index in range(9):
        algebra(index)
    moments()
    bounds()
    print("Quadratic identities, 100 moment triples and uniform error bounds checked.")
