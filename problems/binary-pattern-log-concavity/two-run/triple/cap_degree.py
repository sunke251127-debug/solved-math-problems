"""Certify the algebraic degrees of the cap-four weight and density.

Ascending univariate lists. Exact integers for the discriminant,
then arithmetic over F_73 and its degree-36 extension.
"""

from math import factorial, gcd
from pathlib import Path
import sys

from chains import differences
from edges import require
from weighted_cap import Jet, parts, locate, window, u, z, ONE, ZERO, Q

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_row_degree import determinant


def elimination():
    a, b = parts(4)
    p = 1+u+u**2+u**3
    raw = a**2-(p**2+4*z*u**2)*b**2
    h = [[0]*6 for _ in range(20)]
    for (i, j, k), v in raw.items():
        require(1 <= i <= 20 and 3 <= j <= 8 and k == 0)
        require(int(v) == v and int(v) % 64 == 0)
        h[i-1][j-3] = int(v)//64
    return h, a, b, p


def result_at(h, t):
    a = [sum(c*t**j for j, c in enumerate(row)) for row in h]
    b = [i*v for i, v in enumerate(a) if i]
    return determinant([[0]*i+v[::-1]+[0]*(n-1-i)
                        for v, n in ((a, 18), (b, 19)) for i in range(n)])


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def primitive(a):
    if not trim(a):
        return []
    g = gcd(*a)
    return [x//g for x in a]


def poly_gcd(a, b):
    while b:
        c = a.copy()
        while len(c) >= len(b):
            d, w = len(c)-len(b), c[-1]
            c = [x*b[-1] for x in c]
            for i, y in enumerate(b):
                c[i+d] -= w*y
            c = primitive(c)
        a, b = b, c
    return primitive(a)


def quotient(a, b):
    c = a.copy()
    q = [0]*(len(a)-len(b)+1)
    while len(c) >= len(b):
        d = len(c)-len(b)
        q[d], t = divmod(c[-1], b[-1])
        require(t == 0)
        for i, y in enumerate(b):
            c[i+d] -= q[d]*y
        trim(c)
    require(not c)
    return q


def critical(h):
    # The 37 by 37 determinant has degree at most 185.
    diffs = differences([result_at(h, t) for t in range(186)])
    r, fall = [0]*186, [1]
    for i, v in enumerate(diffs):
        w, t = divmod(v, factorial(i))
        require(t == 0)
        for j, c in enumerate(fall):
            r[j] += c*w
        fall = [x-i*y for x, y in zip([0]+fall, fall+[0])]
    r = primitive(r)
    d = poly_gcd(r, [i*c for i, c in enumerate(r) if i])
    f = quotient(r, d)
    singles = quotient(f, poly_gcd(f, d))
    g = quotient(singles, [-1, 1])
    require(len(g) == 37)
    # The other factors are separated from the certified weight interval.
    y = locate()[1]
    v = ZERO
    for c in reversed(quotient(r, g)):
        v = v*y+c
    require(v.a > 0 or v.b < 0, v)
    return g


P = 73


def rem(a, b):
    c = a[:]
    inv = pow(b[-1], -1, P)
    while len(c) >= len(b):
        d, scale = len(c)-len(b), c[-1]*inv % P
        for i, y in enumerate(b):
            c[i+d] = (c[i+d]-y*scale) % P
        trim(c)
    return c


def plus(a, b):
    c = [0]*max(len(a), len(b))
    for v in (a, b):
        for i, x in enumerate(v):
            c[i] = (c[i]+x) % P
    return trim(c)


def degree_check(g):
    m = [x % P for x in g]
    require(m[-1])

    def mul(a, b):
        if not a or not b:
            return []
        c = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return rem(trim([v % P for v in c]), m)

    def power(a, n):
        b = [1]
        while n:
            if n % 2:
                b = mul(a, b)
            a = mul(a, a)
            n //= 2
        return b

    def frobenius(a, full):
        w = a
        for i in range(1, 37):
            w = power(w, P)
            if i in (12, 18):
                v = plus(w, mul(a, [P-1]))
                if full:
                    t = m
                    while v:
                        t, v = v, rem(t, v)
                    require(len(t) == 1)
                else:
                    require(v)
        require(w == a)

    frobenius([0, 1], True)
    return mul, power, frobenius


def density(h, a, b, p, g):
    mul, power, frobenius = degree_check(g)

    def sub(x, y):
        return plus(x, mul(y, [P-1]))

    def div(x, y):
        require(y)
        return mul(x, power(y, P**36-2))

    # The common u-root of H and H_u in the residue field is unique.
    m = [trim([c % P for c in row]) for row in h]
    n = [mul([i], row) for i, row in enumerate(m) if i]
    require(m[-1] and n[-1])
    while n:
        r = m[:]
        while len(r) >= len(n):
            d, scale = len(r)-len(n), r[-1]
            r = [mul(x, n[-1]) for x in r]
            for i, y in enumerate(n):
                r[i+d] = sub(r[i+d], mul(y, scale))
            while r and not r[-1]:
                r.pop()
        m, n = n, r
    require(len(m) == 2)
    t, y = div(sub([], m[0]), m[1]), [0, 1]

    def val(f):
        v = []
        for (i, j, k), c in f.items():
            require(k == 0 and int(c) == c)
            v = plus(v, mul([int(c) % P], mul(power(t, i), power(y, j))))
        return v

    w = div(sub([], val(a)), val(b))
    r = p**2+4*z*u**2
    require(w and mul(w, w) == val(r))
    # alpha = Y / (w X + Y) in the notation of triple-phase.md.
    x = plus(mul([2], y), mul(t, plus(val(p), w)))
    v = plus(mul(plus(val(p+p.euler()), w), w), mul([37], val(r.euler())))
    v = mul(t, v)
    alpha = div(v, plus(mul(w, x), v))
    frobenius(alpha, False)
    print("Cap 4: 186 determinants. Weight and density both have degree 36 (mod 73).")


def mod_widths(p, x, z0, w):
    """Truncated series at u=x+h over F_p through h^4."""
    def inv(v):
        return pow(v, -1, p)

    class J:
        def __init__(self, src):
            if isinstance(src, J):
                self.c = src.c
            else:
                self.c = [(src if i == 0 else 0) % p for i in range(5)] \
                    if isinstance(src, int) else [a % p for a in src]

        def __neg__(self):
            return J([-a for a in self.c])

        def __add__(self, other):
            return J([a+b for a, b in zip(self.c, J(other).c)])

        __radd__ = __add__

        def __sub__(self, other):
            return self+(-other)

        def __mul__(self, other):
            b = J(other).c
            return J([sum(self.c[j]*b[i-j] for j in range(i+1)) for i in range(5)])

        __rmul__ = __mul__

        def __pow__(self, n):
            return self*self**(n-1) if n else J(1)

        def __truediv__(self, other):
            b = J(other).c
            r = []
            for i in range(5):
                r.append((self.c[i]-sum(r[j]*b[i-j] for j in range(i)))*inv(b[0]) % p)
            return J(r)

        def __rtruediv__(self, other):
            return J(other)/self

        def diff(self):
            return J([i*x for i, x in enumerate(self.c) if i]+[0])

    x = J([x, 1, 0, 0, 0])
    y = 1+x+x**2+x**3
    f = y**2+4*z0*x**2
    root = J(w)
    require((root*root-f).c[0] == 0)
    for i in range(1, 5):
        root.c[i] = (f-root*root).c[i]*inv(2*w) % p
    H = x*(y+root)/(2*z0)
    h = x*H.diff()/(1+H)
    a = h/(1+h)
    v = x*a.diff()/(1+h)

    def da(y):
        return y.diff()/a.diff()

    g = a/v
    require(g.c[:2] == [1, 0])
    g2 = da(da(g)).c[0]
    ell = 1/H
    tilt = x*(1+H)/z0
    wx = sum(ell*x**i/z0*(1+ell+i) for i in range(1, 5))+ell**2*x**4/z0*(6+2*ell)
    out = []
    for j, c in enumerate((ell+1/tilt, ell*(1+tilt*ell), 1+ell, (1+ell)*ell)):
        amp = c/wx
        m2 = da(da(amp)/amp-da(v)/(2*v))
        b = (1+int(j == 3))/v-a*(m2+1/(2*v**2))
        out.append(-2*b.c[0]*inv(g2) % p)
    return out


def independent(h, a, b, g):
    """For each squared width find a prime where only that one is a nonsquare."""
    for j, (p, t, y, w) in enumerate(((139, 126, 67, 14), (29, 27, 9, 16),
                                      (41, 7, 3, 27), (71, 41, 21, 25))):
        def ev(f, s):
            return sum(v*s**i for i, v in enumerate(f)) % p

        def diff(f):
            return [i*c for i, c in enumerate(f) if i]

        def val(f):
            return sum(int(c)*t**i*y**l for (i, l, _), c in f.items()) % p

        require(g[-1] % p and not ev(g, y) and ev(diff(g), y))
        m = [ev(row, y) for row in h]
        n = [v % p for v in diff(m)]
        require(m[-1] and n[-1])
        while n:
            r = m[:]
            while len(r) >= len(n):
                d, scale = len(r)-len(n), r[-1]*pow(n[-1], -1, p)
                for i, c in enumerate(n):
                    r[i+d] = (r[i+d]-scale*c) % p
                trim(r)
            m, n = n, r
        require(len(m) == 2 and not ev(m, t))
        require(val(b) and (val(a)+w*val(b)) % p == 0)
        ds = mod_widths(p, t, y, w)
        require((ds[0]+ds[3]-ds[1]-ds[2]) % p == 0)
        require(all(pow(x, (p-1)//2, p) == (-1 if j == i else 1) % p
                    for i, x in enumerate(ds)), p, ds)
    print("Four independent square classes at primes 139, 29, 41 and 71.")



def conjugate(g):
    """A second *real* root makes exact ties at the physical weight impossible."""
    a, b = "-0.165986590105733", "-0.165986590105732"

    def sign(y):
        v = sum(c*Q(y)**i for i, c in enumerate(g))
        require(v)
        return v > 0

    require(sign(a) != sign(b))
    z0 = window(a, b)
    lo, hi = "-0.01008654", "-0.01008652"

    def data(x):
        v = Jet({(0, 0): x, (1, 0): ONE})
        y = Jet(z0)
        p = 1+v+v**2+v**3
        R = p**2+4*y*v**2
        H = v*(p+R.solve(True))/(2*y)
        h = v*H.du()/(1+H)
        alpha = h/(1+h)
        V = v*alpha.du()/(1+h)
        gamma = alpha/V
        return (alpha.val, V.val, gamma.val, (gamma.du()/alpha.du()).val,
                (1/(1+H)).val, (v*(1+H)/y).val)

    require(data(window(lo))[0].a > window("0.053188905405216").b)
    require(data(window(hi))[0].b < window("0.053188905405214").a)
    vals = data(window(lo, hi))
    for val, ll, uu in zip(vals[1:], ("0.04", "1.2", "4", "0.94", "0.064"),
                           ("0.05", "1.22", "5", "0.95", "0.065"), strict=True):
        require(window(ll).b < val.a <= val.b < window(uu).a, val)
    print("Negative conjugate: positive saddle and nonzero limiting slope confirmed.")


if __name__ == "__main__":
    h, a, b, p = elimination()
    g = critical(h)
    density(h, a, b, p, g)
    independent(h, a, b, g)
    conjugate(g)
