"""09-long-moment.md。下降幂核的全局四次包围与倾斜前四阶矩。"""
from fractions import Fraction as Q
from functools import cache
from two_derivative_middle import down, up, lo_sqrt, hi_sqrt, hyper
from mid_finite_small import ex, geom


class Box:
    """四则运算使用有理端点；偶次幂单独处理跨零。"""

    __slots__ = ("l", "u")

    def __init__(self, l, u=None):
        self.l = l if isinstance(l, Q) else Q(l)
        self.u = self.l if u is None else (u if isinstance(u, Q) else Q(u))
        assert self.l <= self.u

    def __add__(self, other):
        if isinstance(other, Box):
            return Box(self.l+other.l, self.u+other.u)
        return Box(self.l+other, self.u+other)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.u, -self.l)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if isinstance(other, Box):
            p = (self.l*other.l, self.l*other.u, self.u*other.l, self.u*other.u)
            return Box(min(p), max(p))
        a, b = self.l*other, self.u*other
        return Box(min(a, b), max(a, b))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, Box):
            assert other.l > 0
            return self*Box(1/other.u, 1/other.l)
        assert other > 0
        return Box(self.l/other, self.u/other)

    def __rtruediv__(self, other):
        return Box(other)/self

    def __pow__(self, n):
        if n % 2:
            return Box(self.l**n, self.u**n)
        l, u = self.l**n, self.u**n
        return Box(0 if self.l <= 0 <= self.u else min(l, u), max(l, u))

    def round(self):
        return Box(down(self.l), up(self.u))


LIMITS = {
    0: (Box(0, ".093"), Box(".994", "1.003"), Box(".991", "1.01")),
    -1: (Box(".999", "1.195"), Box(".958", "1.003"), Box(".95", "1.01")),
    1: (Box("-1.01", -1), Box(".994", "1.04"), Box(".99", "1.052")),
}


@cache
def coeff(d):
    u, c, z = LIMITS[d]
    q = Box(0, Q(1, 34))
    A = (u**2*q-c)/2
    B = (u**3*q-3*u*c-2*z)/6
    F = Q(".17") if d else Q("-.01")
    return u, c, A, B, F


def common():
    H = Q(".184")
    g, gu, o, _ = geom(H)
    G = gu+H
    J = 1+H**2/12
    ep = H*H/(6*34*g**3)
    assert 1/G > Q(".91") and 1/g < Q("1.10")
    assert H/(2*o) < Q(".093")
    assert 1-ep > Q(".999") and H/(2*o)+1/g < Q("1.195")
    assert J/o+ep < Q("1.01")
    assert 1-1/(68*g**2)+1/(68*G**2) > Q(".994") and 1/o < Q("1.003")
    assert 1-1/(68*g**3)+1/(68*G**3) > Q(".991") and J/o**2 < Q("1.01")
    assert Q(".994")-1/(34*g*g) > Q(".958")
    assert Q("1.003")+1/(34*g*g) < Q("1.04")
    assert Q(".991")-1/(34*g**3) > Q(".95")
    assert Q("1.01")+1/(34*g**3) < Q("1.052")
    t, q = Box(".91", "1.1"), Box(0, Q(1, 34))
    for d in (-1, 0, 1):
        u, c, A, B, F = coeff(d)
        p = 4*F-u*B*q+c*(A+(u*t+t**2)*q)
        w = -(4*F-u*B*q)*t-u*F+c*B
        z = (c+u*q*t)*F
        gap = 4*p*z-q*w**2
        assert gap.l > Q(".006") and z.l*F > 0
        if d:
            assert u.l >= Q("-1.01") and A.l >= Q("-.52") and B.l > Q("-.936")
        else:
            assert A.u < Q("-.496") and B.u < 0
        print("kernel", d, "discriminant margin floor *10^6", gap.l*10**6//1)
    t0 = Q(".91")
    assert 34*Q(".17")*t0**2-Q(".936")*t0-Q(".52")-Q("1.01")/(34*t0) > 0
    assert 1/(34*t0**2)+Q(".093")/(34*t0) < Q(".496")
    # K_0 统一上界。
    cv = Q(33, 34)/(G+Q(4, 34))**2
    assert Q(".093") < 4*cv
    assert ex(Q(".093")**2/(68*cv))[1] < Q("1.001")
    # x=r sigma 与 y=re。
    e = Q("2.5")/34
    assert Q("2.5")*(1+e**2/(3*(1-e**2))) < Q("2.51")
    assert lo_sqrt(1-e*e) > Q(".99")
    assert Q(".997")**2*(1-e*e)/(4*e*e) > 45
    A = ex(Q("2.3"))[1]/25
    assert A*hyper(Q("2.3"))[1]+A*A < 2
    # 最短模式 F<1 处的成本。
    assert Q(35, 34)*Q("2.51")/Q(".997") < Q("2.60")
    dp = 2*Q("1.52")/625
    assert ex(dp)[1]-1 < Q(5, 625)
    assert ex(dp*Q("3.60"))[1] < Q("1.02")
    assert Q("1.02")*Q("1.009")*Q("1.010")*dp*27 < Q(".14")
    assert Q("1.009")+Q(".009")/(4*45) < Q("1.010")
    assert Q(37, 36)*5/625 < Q(".009")
    assert Q(".65")*Q(".36")/Q("1.001") > Q(".23")


@cache
def vals(t):
    if t == 0:
        return Box(1), Box(0), Box(1), Box(1)
    fl, fu, bl, bu = hyper(t)
    co = Box(1+bl, 1+bu)
    return (co, (t*t/co).round(), (1/Box(fl, fu)).round(), (co*Box(fl, fu)).round())


@cache
def singles(X, h0, h1, i, parity):
    x = Box(*X)
    h = Box(h0, h1)
    t = x*(1+(i+1)*h)
    sig = x*h
    R = Box(1-sig.u**2/3, 1)
    z = (sig*R)**2
    al, bl, cl, dl = vals(t.l)
    au, bu, cu, du = vals(t.u)
    if (parity+i) % 2:
        mu = R*Box(al.l, au.u)-z
        mu = Box(max(1, mu.l), mu.u)
        nu = (1-z)*(mu-z)-(R*Box(cu.l, cl.u))**2
    else:
        mu = R*Box(bl.l, bu.u)-z
        mu = Box(max(0, mu.l), mu.u)
        nu = (1-z)*(mu-z)+(R*t/Box(dl.l, du.u))**2
    nu = Box(max(0, nu.l), min(nu.u, 2*mu.u))
    k3 = (3-2*mu-5*z)*nu+2*(1-z)*mu*(mu-1)
    k3 = Box(max(k3.l, -2*nu.u), min(k3.u, 2*nu.u))
    k4 = (3-2*mu-5*z)*k3-2*nu**2+(1-z)*(4*mu-2-10*z)*nu-4*z*(1-z)*mu*(mu-1)
    k4 = Box(max(k4.l, -2*nu.u), min(k4.u, 4*nu.u))
    return mu.round(), nu.round(), k3.round(), k4.round()


@cache
def cell(A, V):
    a, v = Box(*A), Box(*V)
    H = 2*a*v
    gl, _, ol, _ = geom(H.u)
    _, gu, _, ou = geom(H.l)
    g = Box(gl, gu)
    G = Box(geom(H.l)[0]+H.l, geom(H.u)[1]+H.u)
    o = Box(ol, ou)
    f = Box(hyper(a.l)[0], hyper(a.u)[1])
    h = Box(1+hyper(a.l)[2], 1+hyper(a.u)[3])
    b = h-G
    c = o-1/f**2
    k3 = o*(G+g)-2*h/f**2
    k4 = o*(G**2+4*o+g**2)-(4*a**2+6/f**2)/f**2
    pref = up(2*(ex(H.u)[1]-1)/(Q(".99")*(1-ex(-2*a.u)[1])))
    return b.round(), c.round(), k3.round(), k4.round(), pref


def check(A, X, R, V, parity):
    a = Box(*A)
    h = Box(*R)
    b, c, c3, c4, pre = cell(A, V)
    q = Box(0, min(Q(1, 34), h.u/(1-h.u)))
    pref = up(pre*(1+X[1])*h.u)
    assert pref < 1
    mu0 = singles(X, *R, 0, parity)[0]
    raw = {}
    for i in (-2, -1, 0, 1):
        mu, nu, k3, k4 = singles(X, *R, i, parity)
        m = (i*a+b*(mu0-mu)).round() if i else Box(0)
        var = (c*mu+b**2*nu).round()
        th = (c3*mu-3*b*c*nu-b**3*k3).round()
        fo = (c4*mu+(3*c**2-4*b*c3)*nu+6*b**2*c*k3+b**4*k4+3*var**2).round()
        s2 = m**2+var
        s3 = m**3+3*m*var+th
        s4 = m**4+6*m**2*var+4*m*th+fo
        raw[i] = m, s2.round(), s3.round(), s4.round()

    def value(d, i):
        u, _, A0, B0, F0 = coeff(d)
        m, s2, s3, s4 = raw[i]
        res = u*m+A0*s2+q*(B0*s3+F0*s4)
        return res.u if d else res.l

    bounds = []
    for d in (-1, 0, 1):
        z, z1 = value(d, d), value(d, d-1)
        bounds.append(z+pref*((max if d else min)(0, z1-z)))
    return down((2*bounds[1]-bounds[0]-bounds[2])/(2*a.u))


def main():
    common()
    counts = [0]*7
    best = [Q(10), Q(10)]

    def visit(box, parity, j=0):
        val = check(*box, parity)
        low = int(box[0][0] < Q(".25"))
        if val > (Q(".65") if low else Q(".07")):
            counts[j] += 1
            best[low] = min(best[low], val)
            return
        assert j < 6, (box, parity, val)
        k = (2, 3, 1, 0, 2, 3)[j]
        l, u = box[k]
        mid = (l+u)/2
        for part in ((l, mid), (mid, u)):
            visit(box[:k]+(part,)+box[k+1:], parity, j+1)

    for i in range(53):
        A = (Q(9+2*i, 50), Q(11+2*i, 50))
        for j in range(51):
            X = (Q(j, 20), min(Q(j+1, 20), Q("2.51")))
            box = (A, X, (Q(0), Q(1, 34)), (Q(0), Q(".04")))
            for parity in (0, 1):
                visit(box, parity)
    print("leaves by depth", *counts, "total", sum(counts))
    print("margin floors *10^6 other / low a", *(v*10**6//1 for v in best))


if __name__ == "__main__":
    main()
