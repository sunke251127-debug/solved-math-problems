"""Exact formal series for the unequal-length optimum. Standard library only.

The coefficient ring is Q[r,x,x^-1,p], where r=M-1 and
p=eta/(exp(x)+eta). Specialize p=1/2-1/x only AFTER differentiating.
"""
from fractions import Fraction as Q
from functools import cache
from math import prod

from verify_sum_expansion import add, multiply


class Poly(dict):
    """Sparse polynomials in (r,x,p) with negative x powers allowed."""

    def __init__(self, v):
        if isinstance(v, dict):
            super().__init__((k, c) for k, c in v.items() if c)
        else:
            super().__init__({(0, 0, 0): Q(v)} if v else {})

    def __add__(self, other):
        return Poly(add((1, self), (1, Poly(other))))

    __radd__ = __add__

    def __neg__(self):
        return self*(-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        return Poly(multiply(self, Poly(other)))

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self*Q(1, n)

    def __pow__(self, n):
        assert n >= 0
        return prod([self]*n, start=Poly(1))

    def deriv(self):
        # d/dx = partial_x - p(1-p) partial_p.
        return sum((c*Poly({(i, j-1, h): j, (i, j, h): -h, (i, j, h+1): h})
                    for (i, j, h), c in self.items()), Poly(0))

    def peak(self):
        return sum((Poly({(i, j, 0): c})*(Q(1, 2)-inv_x)**h
                    for (i, j, h), c in self.items()), Poly(0))


r = Poly({(1, 0, 0): 1})
x = Poly({(0, 1, 0): 1})
inv_x = Poly({(0, -1, 0): 1})
p = Poly({(0, 0, 1): 1})


@cache
def moment(n):
    """Binomial(r,p) raw moment from the differentiated probability mass."""
    if n == 0:
        return Poly(1)
    prev = moment(n-1)
    return r*p*prev-prev.deriv()


def terms():
    # For L binomial, g=(1-h*x*L)^(1/h)*exp(x*L).
    # Each list consists of the coefficients in h up to degree two.
    eg = [Poly(1), -x**2*moment(2)/2,
          x**4*moment(4)/8-x**3*moment(3)/3]

    def tilted(j):
        # E[L^j * g / (1-h*x*L)]
        return [moment(j), x*moment(j+1)-x**2*moment(j+2)/2,
                x**2*moment(j+2)-5*x**3*moment(j+3)/6+x**4*moment(j+4)/8]

    f, g, h = [tilted(j) for j in range(3)]
    den, coeff = [], []
    for i in range(3):
        den.append(sum(eg[j]*eg[i-j] for j in range(i+1)))
        num = x**2*sum(f[j]*h[i-j]-g[j]*g[i-j] for j in range(i+1))
        coeff.append(num-sum(den[i-j]*coeff[j] for j in range(i)))
    assert den[0] == Poly(1)
    return coeff


def main():
    d0, d1, d2 = terms()
    e = x**2/4-1
    velocity = -x*(r*x-2*r+2)/2
    assert d0 == r*x**2*p*(1-p)
    assert d0.peak() == r*e and not d0.deriv().peak()
    assert d0.deriv().deriv().peak() == -r*e/2
    assert d1.peak() == -r*(r-1)*e**2
    assert d1.deriv().peak() == r*e*velocity/2
    optimum = d2.peak()+velocity*d1.deriv().peak()/2
    assert optimum == r*e*(1+(4-3*r)*e+3*(r-1)*(r-2)*e**2)/3
    assert -velocity*inv_x**2 == (Q(1, 2)+(r-1)*p).peak()
    print("Verified the stationary displacement and cubic term symbolically for all M.")


if __name__ == "__main__":
    main()
