"""Integer and interval certificates for the shape of the finite-row profile.

There is no numerical assumption on the starting column of an eventual
theorem. All decimal bounds are checked with integer endpoints.
"""

from fractions import Fraction as Q
from math import comb
from functools import cache
from triple.rigorous import Interval, S, ONE, ZERO


def polynomial(z):
    """Ascending coefficients of R_z(u)."""
    return [z*z+z**3, 2*z+10*z*z, 24*z+61*z*z-2*z**3,
            -2+90*z+140*z*z, -5+193*z+122*z*z, 4+288*z+32*z*z,
            21+258*z, 20+96*z, 6]


def charts(z, c):
    r = polynomial(z)
    plus = [sum(r[i]*comb(i, j)*c**(i-j) for i in range(j, 9)) for j in range(9)]
    minus = [sum(r[i]*comb(8-i, j)*c**i for i in range(9-j)) for j in range(9)]
    return minus, plus


def enclose(l, h):
    return Interval(l*S//1, -((-h*S)//1))


def critical():
    zl = Q(8793740607228051313864880245325324499712, 10**42)
    zh = zl+Q(1, 10**42)
    u = Q(250863083806734251805, 10**21)
    d = Q(1, 10**19)
    assert charts(zl, u)[0][0] < 0
    for c in charts(zh, u):
        assert min(c[2:]) > 0 and 4*c[0]*c[2] > c[1]**2
    assert min(charts(zl, u-d)[0]) > 0
    assert min(charts(zl, u+d)[1]) > 0
    return enclose(zl, zh), enclose(u-d, u+d)


# Bivariate Taylor arithmetic around (u,z). The first variable
# ranges through degree 7 and the second through degree 2. Tail
# coefficients discarded by differentiation are never read.
INDEX = [(i, j) for i in range(8) for j in range(3)]
DECOMP = {k: [(v, (k[0]-v[0], k[1]-v[1])) for v in INDEX
              if v[0] <= k[0] and v[1] <= k[1]] for k in INDEX}
ORIGIN = (0, 0)


class Jet:
    def __init__(self, c):
        self.c = {k: c.get(k, ZERO) for k in INDEX}

    def __add__(self, other):
        c = jet(other).c
        return Jet({k: x+c[k] for k, x in self.c.items()})

    __radd__ = __add__

    def __neg__(self):
        return Jet({k: -x for k, x in self.c.items()})

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        c = jet(other).c
        return Jet({k: sum(self.c[i]*c[j] for i, j in v) for k, v in DECOMP.items()})

    __rmul__ = __mul__

    def __truediv__(self, other):
        c = jet(other).c
        out = {}
        for k, v in DECOMP.items():
            out[k] = (self.c[k]-sum(out[i]*c[j] for i, j in v if j != ORIGIN))/c[ORIGIN]
        return Jet(out)

    def __rtruediv__(self, other):
        return jet(other)/self

    def __pow__(self, p):
        assert p >= 0
        return self**(p-1)*self if p else jet(1)

    def du(self):
        return Jet({(i-1, j): x*i for (i, j), x in self.c.items() if i})

    def dz(self):
        return Jet({(i, j-1): x*j for (i, j), x in self.c.items() if j})


def jet(t):
    if isinstance(t, Jet):
        return t
    return Jet({ORIGIN: ONE*t if isinstance(t, int) else t})


def critical_terms(z0, u0):
    z = Jet({ORIGIN: z0, (0, 1): ONE})
    u = Jet({ORIGIN: u0, (1, 0): ONE})
    f = u*u+u-z
    d = 3*u*u+2*u-z
    w = u*u*(u+1)**2+z*(8*u**3+10*u*u+4*u+1)+z*z
    beta = (2*u+1)*f/((u+1)*d)
    variance = u*f*w/((u+1)**2*d**3)
    profile = beta/variance
    v = variance*(d/(u*(1+2*u)))**2

    def D(y):
        return y.du()/beta.du()

    def Z(y):
        return y.dz()-D(y)*beta.dz()

    def L(y):
        return y.du()*f/(1+2*u)

    def at(y):
        return y.c[ORIGIN]

    def check(y):
        x = at(y)
        assert x.a <= 0 <= x.b and x.b-x.a < S//100

    f1 = f/(u*(1+u))
    t1 = d/(u*(1+2*u))
    f2, t2 = L(f1), L(t1)
    v3, v4 = L(f2)-beta*L(t2), L(L(f2))-beta*L(L(t2))
    check(f1-beta*t1)
    check(f2-beta*t2-v)
    check(profile.du()-d*sum(c*u**i for i, c in enumerate(polynomial(z)))/(u*w)**2)
    mixed = at(Z(D(profile)))
    third = at(D(D(D(profile))))
    fourth = at(D(D(D(D(profile)))))
    e = at(Z(D(D(profile))))
    zz = at(Z(Z(D(profile))))
    assert mixed.a > 0 and third.a > 0
    yield "critical", [at(beta), at(profile), third, mixed, third/(2*mixed)]
    for name, a, b, c in (("I", 2, 0, 1), ("II", 1, 0, 1),
                          ("III", 0, 0, z), ("IV", 0, 1, z)):
        amplitude = (1+c*u/z)/(1+2*u)/(u/z)**a/(f/z)**b
        dlog = D(amplitude)/amplitude-D(v)/(2*v)
        l2 = D(dlog)
        inv = 1/variance
        correction = inv-beta*(l2+inv**2/2)
        saddle = (-L(L(amplitude))/(2*amplitude*v)+L(amplitude)*v3/(2*amplitude*v**2)
                  +v4/(8*v**2)-5*v3**2/(24*v**3))
        second = -l2-inv**2/2-beta*(D(D(saddle))-D(D(inv))/12-inv*l2-inv**3/6)
        b1 = at(D(correction))
        b2 = at(D(D(correction)))
        assert b1.b < 0
        rho = (-2*b1/third).sqrt()
        shift = -(fourth*rho**2/6+b2)/third
        tau = -b1/mixed
        move = -(e*tau+b2)/third
        offset = (third*move**2/2-zz*tau**2/2-at(Z(D(correction)))*tau
                  -at(D(second))-third/24)/mixed
        yield name, [b1, rho, shift, tau, move, offset]


def bound(v, text):
    x = Q(text)
    assert v.a > S*x and v.b < S*(x+Q(1, 10**len(text.split(".")[1]))), (v, text)


def check_constants():
    expected = {
        "critical": "0.53711982361 28.33759334 286800.80125 20122.10705 7.12651017",
        "I": "-1118.66395 0.08832316 -0.79554161 0.05559377 -0.77899007 -2.22073637",
        "II": "-857.24561 0.07731743 -0.32403816 0.04260217 -0.31135451 -2.13109688",
        "III": "-1399.63635 0.09879442 -0.25383149 0.06955714 -0.23312273 -2.15585737",
        "IV": "-1039.99335 0.08516087 -0.78549970 0.05168411 -0.77011214 -2.19413830",
    }
    for name, terms in critical_terms(*critical()):
        for val, text in zip(terms, expected[name].split(), strict=True):
            bound(val, text)
        print(name, "lower endpoints:", expected[name])


SHAPES = {"I": (2, 0), "II": (1, 0), "III": (0, 0), "IV": (0, 1)}


@cache
def weighted(n, k, shape, z):
    """Return den(z)^r B_k. This tilt cancels from the scaled gap."""
    a, b = SHAPES[shape]
    r, s = k+a, k+b
    p, q = z.numerator, z.denominator
    total = 0
    for i in range(max(0, r+s-n), r//2+1):
        t = comb(r-i, i)*p**i
        if a and i:
            t += (q-p)*comb(r-i-1, i-1)*p**(i-1)
        total += t*q**(r-i)*comb(n-r+i, s)
    return total


def finite(n, k, shape, z):
    a, b, c = (weighted(n, j, shape, z) for j in (k-1, k, k+1))
    return (k+1)*Q(b*b-a*c, b*b)


def check_lags():
    z, u = critical()
    terms = dict(critical_terms(z, u))
    beta, _, _, _, kap = terms["critical"]
    for name in ("I", "II", "III", "IV"):
        tau = terms[name][3]
        lags = []
        for h in range(1, 43):
            y = h*beta
            assert y.a//S == y.b//S
            q = y-y.a//S
            width = kap*q*(1-q)
            net = width-h*tau
            assert net.a > 0 or net.b < 0
            if net.a > 0:
                lags.append(h)
        assert kap.b < 4*43*tau.a
        rise = (ONE-tau/(kap*beta*(1-beta)))/2
        early, late, prob = {
            "I": (10, [12, 14, 16, 18, 19, 20, 21, 23, 25, 27, 29], "0.48431156"),
            "II": (12, [14, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 29, 31, 33, 36, 38, 40],
                   "0.48797776"),
            "III": (10, [12, 14, 16, 18, 23, 25], "0.48037113"),
            "IV": (12, [14, 16, 18, 19, 20, 21, 23, 25, 27, 29, 31], "0.48541486"),
        }[name]
        assert lags == list(range(1, early+1))+late
        bound(rise, prob)
        print(name, "last rising lag:", lags[-1], "density above", prob)


def example():
    count = 0
    for shape, (a, b) in SHAPES.items():
        for n, z, start, best in ((100, Q(1, 1000), 48, [56, 56, 57, 56]),
                                  (200, Q(1, 1000), 96, [113]*4),
                                  (200, Q(11, 1250), 106, [108]*4)):
            j = best[list(SHAPES).index(shape)]
            for k in range(start, (2*n-a-2*b)//3+1):
                if k != j:
                    assert finite(n, j, shape, z) < finite(n, k, shape, z)
                    count += 1
    print(f"Whole-row checks: {count} strict gap comparisons.")


def lattice():
    # Compare a predicted root and two direct integer signs. This is
    # a cross-check. The theorem does not specify an effective threshold.
    z, u = critical()
    terms = dict(critical_terms(z, u))
    beta, _, _, _, scale = terms["critical"]
    for shape in SHAPES:
        _, _, _, tau, move, offset = terms[shape]
        for n in (500, 1000):
            x = n*beta+move-ONE/2
            k = (x.a+S//2)//S
            assert (x.b+S//2)//S == k
            prediction = z+tau/n+(offset-scale*(x-k)**2)/(n*n)
            r = Q(prediction.a, S)
            for sign in (-1, 1):
                weight = Q(round((r+Q(sign, n*n))*10**12), 10**12)
                diff = finite(n, k+1, shape, weight)-finite(n, k, shape, weight)
                assert sign*diff > 0, (n, shape, k, sign)
    print("Checked 16 rational weights around the predicted finite thresholds.")


if __name__ == "__main__":
    check_constants()
    check_lags()
    example()
    lattice()
