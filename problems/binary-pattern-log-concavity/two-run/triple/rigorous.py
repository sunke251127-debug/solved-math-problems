"""Outward-rounded fixed point intervals with integer endpoints."""

from math import isqrt

S = 1 << 68


class Interval:
    __slots__ = "a", "b"

    def __init__(self, a, b):
        if a > b:
            raise ArithmeticError((a, b))
        self.a, self.b = a, b

    def __repr__(self):
        return f"[{self.a}, {self.b}]/{S}"

    def __neg__(self):
        return Interval(-self.b, -self.a)

    def __add__(self, z):
        if type(z) is int:
            return Interval(self.a+z*S, self.b+z*S)
        if type(z) is Interval:
            return Interval(self.a+z.a, self.b+z.b)
        return NotImplemented

    __radd__ = __add__

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return -self + z

    def __mul__(self, z):
        if type(z) is int:
            return Interval(z*self.a, z*self.b) if z >= 0 else Interval(z*self.b, z*self.a)
        if type(z) is not Interval:
            return NotImplemented
        a, b, c, d = self.a, self.b, z.a, z.b
        if a >= 0 and c >= 0:
            return Interval(a*c//S, -(-b*d//S))
        vals = a*c, a*d, b*c, b*d
        return Interval(min(vals)//S, -(-max(vals)//S))

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 0:
            return ONE
        if n == 2:
            a, b = self.a, self.b
            lo = 0 if a <= 0 <= b else min(a*a, b*b)//S
            return Interval(lo, -(-max(a*a, b*b)//S))
        if n < 0:
            return self.inv()**(-n)
        return self**(n-1)*self

    def inv(self):
        if self.a <= 0 <= self.b:
            raise ArithmeticError("denominator interval meets zero")
        return Interval(S*S//self.b, -(-S*S//self.a))

    def __truediv__(self, z):
        if type(z) is int and z > 0:
            return Interval(self.a//z, -(-self.b//z))
        if type(z) is Interval:
            return self*z.inv()
        return NotImplemented

    def __rtruediv__(self, z):
        return self.inv()*z

    def sqrt(self):
        if self.a < 0:
            raise ArithmeticError("negative square root")
        return Interval(isqrt(self.a*S), isqrt(self.b*S)+1)

    def absolute(self):
        return Interval(0 if self.a <= 0 <= self.b else min(abs(self.a), abs(self.b)),
                        max(abs(self.a), abs(self.b)))

    def upper(self):
        return Interval(self.b, self.b)

    def lower(self):
        return Interval(self.a, self.a)


ONE = Interval(S, S)
ZERO = Interval(0, 0)
