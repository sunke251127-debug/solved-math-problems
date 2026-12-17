"""Rational box certificate for the real-length minimum.

All intervals have integer endpoints in units of 2**(-68). Every rejection
tests a necessary condition. The coordinate derivatives are with respect to
log r, v and log t in this order, except for the explicitly scaled tangent.
"""
from collections import Counter

from triple.rigorous import Interval as I, ONE, S, ZERO
from verify_density import box


class Deriv:
    """A scalar enclosure and enclosures of its first three partials."""
    __slots__ = "x", "r", "v", "t"

    def __init__(self, x, r=ZERO, v=ZERO, t=ZERO):
        self.x, self.r, self.v, self.t = x, r, v, t

    def __neg__(self):
        return Deriv(-self.x, -self.r, -self.v, -self.t)

    def __add__(self, z):
        if type(z) is not Deriv:
            return Deriv(self.x+z, self.r, self.v, self.t)
        return Deriv(self.x+z.x, self.r+z.r, self.v+z.v, self.t+z.t)

    __radd__ = __add__

    def __sub__(self, z):
        return self+(-z)

    def __rsub__(self, z):
        return z+(-self)

    def __mul__(self, z):
        if type(z) is not Deriv:
            return Deriv(self.x*z, self.r*z, self.v*z, self.t*z)
        return Deriv(self.x*z.x, self.x*z.r+self.r*z.x,
                     self.x*z.v+self.v*z.x, self.x*z.t+self.t*z.x)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n != 2:
            raise ValueError("expected square")
        return Deriv(self.x**2, 2*self.x*self.r, 2*self.x*self.v, 2*self.x*self.t)

    def inv(self):
        z = 1/self.x
        h = -(z**2)
        return Deriv(z, h*self.r, h*self.v, h*self.t)

    def __truediv__(self, z):
        return self*z.inv() if type(z) is Deriv else self*(ONE/z)

    def __rtruediv__(self, z):
        return self.inv()*z


def exp_tail(r, t):
    """Enclose R/r**3 with the lower Taylor polynomial for exp minus 1."""
    a = r.upper()
    h = 2/a+2+2*(1+a)*t.lower()
    s = ZERO
    for i in range(26, 0, -1):
        s = (1+s)*h/i
    return I(0, (1/(a**2*a*s)).b)


def functions(delta):
    """L=-log(1-delta)/delta, E=(1/(1-delta)-L)/delta, delta*E'."""
    z = 1/(1-delta)
    a, b, c = I(0, z.b), I(0, z.b), I(0, (12*z+delta*z**2).b)
    for i in range(11, -1, -1):
        a = a*delta+ONE/(i+1)
        b = b*delta+(i+1)*ONE/(i+2)
        c = c*delta+(i*(i+1))*ONE/(i+2)
    return a, b, c


def gradients(r, v, t, second=False):
    """Return d, D, beta, d_v, d_lambda/r, T and U of envelope-shape.md.

    b_i = R/r^i. yl = S_lambda. Local names p, a, c, f, j represent
    r*B, sigma*R, r*c, f/r, r*j. The scaled forms include r=0 by continuity.
    """
    delta = 2*r*t
    L, E, e1 = functions(delta)
    b3 = exp_tail(r, t)
    b2, b1, b0 = r*b3, (r**2)*b3, (r**2)*r*b3
    yl = 4*(1+r)*t*E
    if second:
        # S_rho = -2*L/r + yl and dR/dS = -R*(1+R).
        def lift(i, z, prev):
            return Deriv(z, (1+b0)*(2*L*prev-yl*z)-i*z, ZERO, -(1+b0)*yl*z)
        b2 = lift(2, b2, b3)
        b1 = lift(1, b1, b2.x)
        r, v, t = Deriv(r, r), Deriv(v, ZERO, ONE), Deriv(t, ZERO, ZERO, t)
        L = Deriv(L, delta*E, ZERO, delta*E)
        E = Deriv(E, e1, ZERO, e1)
        delta = 2*r*t
        yl = 4*(1+r)*t*E
    x = 1-delta
    R = r*b1
    e = 1-2*r*v
    p = 1+2*(1+r)*R
    a = 2*(1+r)*b1
    c = 4*(1+r)**2*b1*(1+R)
    f = 4*v*(1-r*v)*e
    m = 2+2*v-e*a
    j = r*(1+e)*x+f*p**2-e*c
    d = 8*j/m**2

    def tangent(dr, dv, dx, db):
        """Differential of d in the independent variables r, v, x, b1."""
        de = -2*(dr*v+r*dv)
        dR = dr*b1+r*db
        dp = 2*(dr*R+(1+r)*dR)
        da = 2*(dr*b1+(1+r)*db)
        dc = 8*(1+r)*dr*b1*(1+R)+4*(1+r)**2*(db*(1+R)+b1*dR)
        df = 4*dv*(1-r*v)*e+2*v*de*(1+2*e)
        dm = 2*dv-de*a-e*da
        dj = ((dr*(1+e)+r*de)*x+r*(1+e)*dx+df*p**2+2*f*p*dp-de*c-e*dc)
        return 8*(dj-2*j*dm/m)/m**2

    # rho=log(r), lambda=log(t). ql = d_lambda/r extends to r=0.
    qr = tangent(r, ZERO, -delta, (1+R)*(2*L*b2-yl*b1)-b1)
    qv = tangent(ZERO, ONE, ZERO, ZERO)
    ql = tangent(ZERO, ZERO, -2*t, -yl*(1+R)*b2)
    C = d-qr
    g = 1/(v*(1-r*v)*e)
    beta = yl*(1+2*R)-2/x
    alpha = -2*L*(1+2*R)+r*(beta+v*g)
    a0 = 2-r/(1+r)
    D = C+a0*r*ql
    T = (alpha-a0*r*beta)*qv+r*g*D
    U = C*beta+alpha*ql
    return d, D, beta, qv, ql, T, U


def away(x):
    return x.a > 0 or x.b < 0


def certify(phase, r, v, t):
    if (2*r*v).a > box(28, 28, 100).b:
        return "u"
    d, D, _, dv, dl, T, U = gradients(r, v, t)
    if d.b < 8*r.a:
        return "level"
    if away(T):
        return "T"
    if phase == 0:
        if away(U):
            return "U"
        return ""
    if D.a <= 0:
        return ""
    _, DD, _, _, _, P, Q = gradients(r, v, t, True)
    J = -Q/DD
    a = 2-r/(1+r)
    R = P.r-a*P.t
    E = D*P.v+dv*R
    if E.a <= 0:
        return ""
    h = -r*dl*P.v+dv*P.t
    score = 1 + a*h/E
    if score.absolute().b >= 2*S:
        return ""
    J0 = J.r-a*J.t
    j1 = J0*P.v-J.v*R
    if j1.a <= 0:
        return ""
    i = r*dl*R+D*P.t
    j2 = -J.t*E+J0*h+J.v*i
    if j2.a <= 0:
        return ""
    return "tube"


def check():
    hist = Counter()
    stack = [(i, (box(0, 22, 100), box(1, 10, 10), t))
             for i, t in enumerate((box(0, 45, 100), box(4, 11, 10)))]
    while stack:
        phase, args = stack.pop()
        why = certify(phase, *args)
        if why:
            hist[why] += 1
            continue
        lengths = [(u.b-u.a)*j for u, j in zip(args, (4, 1, 1))]
        i = lengths.index(max(lengths))
        u = args[i]
        if u.b-u.a < S//10**5:
            raise ArithmeticError(f"Unresolved phase {phase} at {args!r}")
        mid = (u.a+u.b)//2
        for half in I(u.a, mid), I(mid, u.b):
            stack.append((phase, (*args[:i], half, *args[i+1:])))
    print(f"Real length: {sum(hist.values())} boxes, {hist['tube']} derivative tests passed.")
    return hist


if __name__ == "__main__":
    check()
