"""Verify the change of shape at length 27 for every weight in [0,1].

The short-pattern check uses x. The long-pattern check uses s = -p log x
and t = 1/p. The proof and the two unbounded ends are in length-shape.md.
Only integer endpoints are used.
"""

from functools import lru_cache

from triple.rigorous import Interval, ONE, ZERO, S


def split(x):
    m = (x.a+x.b)//2
    assert x.a < m < x.b
    return Interval(x.a, m), Interval(m, x.b)


@lru_cache(None)
def polynomials(p):
    """S, S' and the numerators of the variance and third cumulant divided by x."""
    var = [0]*(2*p-3)
    for i in range(p):
        for j in range(i+1, p):
            var[i+j-1] += (j-i)**2
    third = [0]*(3*p-3)
    for i, c in enumerate(var):
        for j in range(p):
            third[i+j] += c*(i+1-2*j)
    return [1]*p, list(range(1, p)), var, third


def evaluate(coef, x):
    a = ZERO
    for c in reversed(coef):
        a = a*x+c
    return a


def short_pattern(p, x, z):
    """Return D or D/(x(1-x)) with removable factors cancelled at the ends."""
    y = 1-x
    coef, a0, b0, c0 = polynomials(p)
    v = evaluate(coef, x)
    h = 4*z*x**(p-2)/v**2
    q = 1/(1+h).sqrt()
    r = q**3*h
    if x.b*4 <= S or y.b*p < S//2:
        a = x*evaluate(a0, x)/v+1-ONE*p/2
        b = evaluate(b0, x)/v**2
        c = evaluate(c0, x)/v**3
        # f = r*a^2/x, evaluated continuously at x=0.
        if x.b*4 <= S:
            f = 4*z*q**3/v**2*(x**(p-3)*a**2 if p >= 3 else x/v**2)
            correction = f*(1-3*q**2)*a
        else:
            f = r*a**2/x
            correction = r*(1-3*q**2)*a**3/x
        m = ONE*p/2+q*a
        l = y*(q*b+f)
        g = y**2*(q*c+3*r*a*b+correction)
        return -1+4*x*l+2*x*y*l**2-g-m*(1+x+y*g)
    j = x**p
    t = p/v
    a = 1-p*y/2-t*j
    b = x-t**2*j
    c = x*(1+x)-t**3*j*(1+j)
    M = 1+p*y/2+q*a
    V = x+q*b+r*a**2
    W = x*(1+x)+q*c+3*r*a*b+r*(1-3*q**2)*a**3
    return 2*V**2-M*W


def cover(p, x, z, depth=0):
    if short_pattern(p, x, z).b < 0:
        return 1
    assert depth < 40, (p, x, z)
    if (x.b-x.a)*p**3 >= z.b-z.a:
        return sum(cover(p, i, z, depth+1) for i in split(x))
    return sum(cover(p, x, i, depth+1) for i in split(z))


@lru_cache(None)
def rel(x):
    """Enclose (exp(u)-1)/u at u=x/S, including u=0."""
    assert 0 <= x <= 20*S
    a = Interval(x, x)/32
    # The remainder starting at degree 18 is positive and below 2^-64.
    v = ONE
    for i in range(17, 0, -1):
        v = 1+v*a/(i+1)
    v = v+Interval(0, 64)
    for _ in range(5):
        v = v*(1+a*v/2)
        a = a*2
    return v


def exprel(s):
    return Interval(rel(s.a).a, rel(s.b).b)


def small_s(s, t, z):
    """D in the region 1/8 <= s <= 19/8."""
    e = exprel(t*s)
    x = 1/(1+t*s*e)
    L = s*x*e
    A = exprel(s)
    j = 1+s*A
    U = x*e/A
    h = 4*z*t**2*j*(e/A)**2
    q = 1/(1+h).sqrt()
    r = q**3*h
    a = 1-L/2-U
    b = x-j*U**2
    c = x*(1+x)-j*(1+j)*U**3
    M = 1+L/2+q*a
    V = x+q*b+r*a**2
    W = x*(1+x)+q*c+3*r*a*b+r*(1-3*q**2)*a**3
    return 2*V**2-M*W


def scaled(x, i, B, r, U2, z, ratio):
    """F and J, where i=1/L, r=BL, U2=BL^2 and ratio=(1-x)/x."""
    g = 4*z*ratio**2*(1+B)
    q = 1/(1+g*B).sqrt()
    h = g*q*q/(1+q)
    u = g*q**3
    j = 1-3*q*q
    a = i-ONE/2-B
    b = x*i**2-B*(1+B)
    c = x*(1+x)*i**3-B*(1+B)*(1+2*B)
    d = x*(1+4*x+x*x)*i**4-B*(1+B)*(1+6*B+6*B*B)
    m = -1-h*a
    v = -(1+B)-h*b+u*a*a
    w = -(1+B)*(1+2*B)-h*c+u*(3*a*b+j*a**3)
    y = (-(1+B)*(1+6*B+6*B*B)-h*d
         +u*(4*a*c+3*b*b+6*j*a*a*b+(1-12*q*q+15*q**4)*a**4))
    M = 2+r*m
    V = 2*x+U2*v
    F = 8*x*i*v+2*r*v**2-2*x*(1+x)*i*i*m-M*w
    J = (M*y-((1+2*x)*M+3*V)*i*w+2*x*x*(1-x)*i**3*m
         +2*x*(1+5*x)*i*i*v+2*B*(1+2*x)*v**2)
    return F, J


def large_s(s, t, z):
    """D/L and the normalized derivative at any zero of D."""
    y = t*s
    e = exprel(y)
    x = 1/(1+y*e)
    # L increases with s and decreases with t.
    lo, hi = t.upper()*s.lower(), t.lower()*s.upper()
    L = Interval((s.lower()*exprel(lo)/(1+lo*exprel(lo))).a,
                 (s.upper()*exprel(hi)/(1+hi*exprel(hi))).b)
    B = 1/(s*exprel(s))
    U2 = B*L**2
    f, j = scaled(x, 1/L, B, B*L, U2, z, y*e)
    return -4*t*x+U2*f, j


def test(s, t, z, side):
    if side == -2:
        return small_s(s, t, z).b < 0
    d, j = large_s(s, t, z)
    if side == 0:
        return d.a > 0
    return d.a > 0 or d.b < 0 or (j*side).a > 0


def walk(s, t, z, side, depth=0):
    if test(s, t, z, side):
        return 1
    assert depth < 51, (side, s, t, z)
    a, b, c = s.b-s.a, 100*(t.b-t.a), (z.b-z.a)//20
    if a >= max(b, c):
        return sum(walk(h, t, z, side, depth+1) for h in split(s))
    if b >= c:
        return sum(walk(s, h, z, side, depth+1) for h in split(t))
    return sum(walk(s, t, h, side, depth+1) for h in split(z))


def verify():
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    z = Interval(0, S)
    t = Interval(0, (S+24)//25)
    short = sum(cover(p, z, z) for p in range(2, 25))
    print(f"2 <= p <= 24: {short:,} boxes of negative sign.", flush=True)
    total = 0
    for lo, hi, side in ((1, 19, -2), (31, 31, 0), (19, 31, 1), (31, 44, -1),
                         (44, 64, -1), (64, 160, -1)):
        n = walk(Interval(S*lo//8, S*hi//8), t, z, side)
        total += n
        print(f"{lo}/8 <= s <= {hi}/8: {n:,} boxes.", flush=True)

    def unit(a, b):
        return Interval(a*S//1000, -(-b*S//1000))

    tiny = unit(0, 1)
    f, j = scaled(unit(778, 1000), unit(0, 57), tiny, tiny, tiny, z, unit(0, 285))
    assert f.a > S and j.b < -S
    print(f"p >= 25: {total+1:,} boxes including the final unbounded range.")


if __name__ == "__main__":
    verify()
