"""Rational bounds for the continuum small-length exclusion (07-short.md)."""
from fractions import Fraction as Q
from recovery_bounds import f, expl


def small_rows():
    t, k = Q(64), Q(124)
    r = 128*t**3
    tiny = 1/expl(t)
    assert t*t*tiny/(1-tiny)**2 < f(1e-23)
    assert 100*r*r*t**3*tiny/(1-tiny)**2 < f(.00001)
    assert f(2.00001)/t < Q(1, 31)
    assert (2-5/k)/f(2.00001) > f(.977)
    assert (2-1/k)/f(2.00001) > f(.99)
    assert 2 - Q(2, 31) - 3/k > f(1.9)
    assert (1 + 4/(f(1.9)*k))**4*(f(2.00001)/(2-2/k))**2 < f(1.3)
    assert (1 + 2/(f(1.9)*k))**2 < f(1.3)
    assert Q(31, 29) + 4/f(1.9) < 4
    a = 130*r**3*t*t/expl(f(.977)*t)
    assert a < 15
    assert 34*a*(1+a)*r/(f(1.9999)*r/t)**2 < f(.23)
    assert r**2/expl(f(.99)*t) < f(1e-12)
    assert (1+f(.23)/k)/(1-f(1e-12)/k) < 1+f(.24)/k
    assert (1+f(.24)/k)**2 < 1+f(.49)/k
    assert (8-2/k)/(2+3/k)**2 > f(1.9)
    print("PASS 124<=r<=128 t^3, A<15 and r times excess <0.23")


def disk():
    t = Q(64)
    w = Q(1, 128)
    tiny = f(1e-23)
    # Q is the characteristic function of a truncated exponential, D the radicand.
    q2 = 1/(1+w*w)
    d = q2*(1-Q(1, 32))
    assert d > f(.968)
    assert f(1.02)**2*d > 1 and f(1.055)**2*d**3 > 1
    assert 2/d < f(2.1)
    assert 1+(w+tiny)/(t/2-1) < f(1.001)
    assert f(1.001)**2*f(1.055) < f(1.11)
    assert f(1.02)*(1+tiny) < f(1.11)*(1-tiny)
    assert f(1.055)*f(1.001)/2 < f(.53)
    # Three contributions to Psi''': ordinary, f b, f b^3.
    assert 2*(1+f(1.02)) + tiny < t*f(.07)
    pair = f(1.001)*f(1.055)
    cubic = 3*pair*(1+tiny)/((t/2-1)*t) + f(1.001)**3*f(1.055)*f(2.1)/2
    assert cubic < f(1.4)
    assert f(1.4)/6 < f(.24)
    assert f(.53)*f(.385)+2/t < f(.25)
    assert 2*f(1.02) + f(1.055)*f(.385)*(1+tiny) < 3
    assert 4*(1-f(.53)/2) > Q(2, 3)*(1+f(1.02))**2
    assert 1+f(1.02)*(1+tiny) < f(1.02)*f(1.9999)
    # The linear combination 1+1.02e + 0.53 t f plus tiny errors is <=1.10 V.
    assert f(.53)*t < f(1.10)*(t/2-1)**2
    assert (1+f(1.02)*tiny)+f(1e-20) < f(1.10)
    assert f(1.02) < f(1.10)*(1-tiny)
    print("PASS tilted characteristic function, analytic derivatives and secondary root")


def hyperbolic():
    # Taylor remainders on |Psi|<=0.34. Each series tail has ratio <=x^2/20.
    x = f(.34)
    assert Q(1, 12)/(1-x*x/20) < f(.085)
    assert Q(1, 6)/(1-x*x/20) < f(.17)
    assert f(1.28)*f(.52) < f(.67)
    assert f(.56)*f(2.28) + f(1.28)**2*f(.085)*f(.67)**2/2 < f(1.4)
    assert f(.56) + f(1.28)*f(.17)*f(.67)**2/2 < f(.65)
    assert (1+x*x*(1+f(.085)*x*x)/2)*f(1.02) < f(1.1)
    print("PASS central difference and first difference estimates")



def negative_slope(m, n, padding):
    """Relative derivative when the value is low, using the same moments."""
    t, h = Q(64), Q(1, 180)
    assert f(.8914)/f(.89) < f(1.002)
    assert f(1.9999)**2/f(1.002) > f(3.99)
    assert 128*t*f(3.99)*h**2 > 1
    assert f(1.002)/f(1.9999) < f(.502)
    assert f(.502) < f(.503)*(1-f(1e-23))
    assert 1+2/31 < f(1.07)
    assert f(1.055)*((1+f(1e-23))/31**2+f(1.001)**2*f(2.1)) < f(2.24)
    assert f(1.06)/31+f(1.12) < f(2.12)
    assert f(2.12)*f(.516) < f(1.10)
    assert f(2.1)/t+f(.53)/4 < f(.17)*(1-f(1e-23))
    assert 2*(f(.65)*(1+f(.17)/2)+f(.17)) < f(1.76)
    assert (1+f(.17)/2)*(1+f(.34)**2*(1+f(.085)*f(.34)**2)/2) < f(1.16)
    assert 3*f(.516) < f(1.6)
    assert 1+f(.53)*f(.385)/2 < f(1.11)
    assert f(1.10)*f(1.11)+f(1.07)/4 < f(1.6)
    err = [h*(n[i+1]+n[i+3])/4 for i in range(4)]
    x = [m[i]+err[i] for i in range(4)]
    rem = [h*(f(1.6)*n[i+1]+f(1.6)*n[i+3]+f(.27)*n[i+5]) for i in range(4)]
    y = [rem[i]+f(1.07)*m[i+2] for i in range(4)]
    assert err[0]+padding < f(.006)
    assert err[2]+f(1.4)*h*x[3]+padding < f(.038)
    assert err[1]+f(.65)*h*x[2]+padding < f(.015)
    assert rem[0]+padding < f(.057)
    assert rem[2]+f(1.4)*h*y[3]+2*err[2]+f(1.76)*h*x[3]+padding < f(.46)
    assert y[1]+f(.65)*h*y[2]+f(1.16)*x[1]+padding < f(2.8)
    assert f(.044)/f(.994) < f(.045) and f(.015)/f(.994) < f(.016)
    db = 2*f(.503)-2+f(.46)+f(1.07)*f(.045)+f(1.045)*f(.057)
    assert db/f(1.006) < -f(.41)
    assert (f(2.8)+f(.016)*(f(1.07)+f(.057)))/f(.994) < f(2.84)
    assert f(.41)*f(.999)-2*f(.016)*f(2.84) > f(.31)
    print("PASS low values: scaled derivative of Z0 below -0.31 A/M")


def integral():
    # Gaussian absolute moments at exponents 1/2 and 0.38.
    m = [Q(1), f(.8)]
    n = [f(1.15), f(1.06)]
    assert Q(2, 1)/f(3.14) < m[1]**2
    assert n[0]**2*f(.76) > 1 and n[1]*f(.76) > m[1]
    for i in range(2, 9):
        m.append((i-1)*m[i-2])
        n.append((i-1)*n[i-2]/f(.76))
    h = Q(1, 90)
    err = [h*(n[i+1]+n[i+3])/4 for i in range(6)]
    u = [m[i]+err[i] for i in range(6)]
    v = [f(1.10)*u[i+2]+f(.05)*h*n[i+1] for i in range(4)]
    padding = f(.0001)
    assert err[0]+padding < f(.02)
    assert err[2]+f(1.4)*h*u[3]+padding < f(.09)
    assert err[1]+f(.65)*h*u[2]+padding < f(.04)
    assert v[0]+padding < f(1.2)
    assert v[2]+f(1.4)*h*v[3]+f(2.04)*(u[2]+f(.65)*h*u[3])+padding < f(6.2)
    assert v[1]+f(.65)*h*v[2]+f(1.1)*u[1]+padding < 3
    j = f(.98)
    a, b = f(1.09)/j, f(.04)/j
    da, db = (f(6.2)+a*f(1.2))/j, (3+b*f(1.2))/j
    assert f(.91)/f(1.02) - (f(.52)*h*a)**2/4 > f(.89)
    assert da+2*b*db < f(8.2) < 10*f(.89)
    assert 10*f(.8914)/64 < f(.14)
    negative_slope(m, n, padding)
    print("PASS three moment enclosures, three derivatives, logarithmic slope <10")


def tails():
    # R=r/t^2 >=128t.  log r <=R/400, hence r^8 exp(-R/9) is negligible.
    t = Q(64)
    r = 128*t**3
    assert r < expl(128*t/400) and 128*t > 8100
    assert (1-3/r)*(1-1/(8*t*t))/8 > Q(1, 9)
    assert (Q(1, 9)-Q(8, 400))*128*t > 200
    assert expl(Q(100)) > 10**40
    assert 45**2/4 > 100
    print("PASS exterior arc, secondary root and Gaussian tails")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    small_rows()
    disk()
    hyperbolic()
    tails()
    integral()
