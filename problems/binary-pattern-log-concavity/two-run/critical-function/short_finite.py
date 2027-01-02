"""Rational constants for the finite-grid short-word estimates in 08-short.md."""
from fractions import Fraction as Q
from recovery_bounds import expl, f
from two_derivative import exp_bounds

T = Q(64)
R = Q(124)


def small(t, h, upper, decay):
    """The two subranges start at t=64 and t=100 respectively."""
    r = 64*t**3
    beta = 1-h/2
    gt = 1+h/2+h*h/12
    zeta = 1/expl(t)
    eta = t*t*zeta/(1-zeta)**2
    assert beta > 0 and 100*r*r*t*eta < (upper-2*gt)*beta**2
    assert 2-eta-h/R > f(1.998)
    assert (1-Q(4, 10000))*(2-5/R)/upper > decay
    assert upper/t < Q(1, 30)
    assert (2+3/R)*h/f(1.998) < f(.11)
    assert 2-2*upper/t-3/R > f(1.9)
    ratio = (1+4/(f(1.9)*R))*Q(10000, 9996)
    assert ratio**4*(upper/(2-2/R))**2 < f(1.5)
    assert ratio**2 < f(1.5)
    assert 2*upper/(2*R-5) < 1
    assert f(2.1)/(1-2*upper/t) < f(2.3)
    assert Q(2, 1)/f(.39) < f(5.2)
    assert exp_bounds(f(2.6))[1] < 14
    assert 14*f(5.2)**2/2+2 < 192
    a = 150*r**3*t*t/expl(t*decay)
    assert a < f(2.46)
    assert 192*a*(1+a)*t*t < f(.101)*f(1.998)**2*r
    assert f(1.04)*2*(2+1/R)*h/f(1.998)*a < f(.053)
    assert f(2.08)*a*(1+a)*t/(f(1.998)*r) < f(.0001)
    assert r*r/expl(t*decay) < f(1e-10)
    assert (1+f(.101)/R)/(1-f(.054)/R) < 1+f(.156)/R
    assert (1+f(.156)/R)**2 < 1+f(.32)/R
    assert 8-2/R > f(1.9)*(2+3/R)**2
    print("PASS short rows, left boundary", t, "H <=", h, "ratio excess < .32/r")


def analytic():
    tiny = f(1e-23)
    assert T*T*expl(T)/(expl(T)-1)**2 < tiny
    b = T/2-f(1.051)
    assert b > f(30.94)
    assert 1+Q(1, 20)+Q(1, 1200) < f(1.051)
    assert f(1.051)+T/2 < f(.52)*T
    assert 1-Q(1, 100)/12 > f(.999)
    assert Q(31, 32) > f(.968)*(1+Q(1, 128)**2)
    assert f(.968)*f(1.02)**2 > 1 and f(.968)**3*f(1.055)**2 > 1
    assert Q(2, 1)/f(.968) < f(2.1)
    assert 1+(Q(1, 128)+tiny)/b < f(1.001)
    assert 2*f(1.051)*(1+f(1.02))+f(1e-19) < T*f(.07)*f(.999)
    assert f(1.001)**2*f(1.055) < f(1.11)
    assert f(1.055)*f(1.001)/2 < f(.53)
    assert 3*f(1.001)*f(1.055)*(1+tiny)/(b*T) + f(1.001)**3*f(1.055)*f(2.1)/2 < f(1.4)
    assert f(1.051)*f(1.02) < f(1.11)*f(.999)
    assert f(.53)*T < f(1.11)*b*b
    assert (f(.1)/f(.95))/(1-tiny) < f(.106)
    assert 1 < f(.27)*(2*f(.968))**2
    assert 1 < 4*f(.968)**3*f(.53)**2
    assert f(.53)*(f(.385)+f(.106)) + 2*f(1.051)/T < f(.31)
    assert f(1.051)*f(.106) < f(.112)
    assert (2*f(1.02)+f(1.055)*f(.385)*(1+tiny)+f(.106)*f(1.1))/T + f(.112)*f(.53)*f(1.385) < f(.14)
    print("PASS disk, amplitude, tilt derivative and phase bounds")


def tails():
    assert 4*f(.999) > f(.4)*f(3.142)**2
    r = 64*T**3
    assert expl(64*T/240) > r
    assert (Q(1, 21)-Q(8, 240))*64*T > 50
    assert expl(Q(50)) > 10**20
    assert f(.999)*64*T*f(.016)**2 > 1
    assert (1-7/r)*(1-1/(20*T*T))/20 > Q(1, 21)
    assert 100*T/(f(.4)*(r-7)) < 1
    print("PASS 64 t^3, secondary root, exterior arc and Gaussian tail")


def moments():
    m, n = [Q(1), f(.8)], [f(1.15), f(1.06)]
    for i in range(2, 10):
        m.append((i-1)*m[i-2])
        n.append((i-1)*n[i-2]/f(.76))
    h = f(.016)
    err = [h*(f(.31)*n[i+1]+f(.25)*n[i+3]) for i in range(7)]
    x = [m[i]+err[i] for i in range(7)]
    y = [f(1.11)*x[i+2]+f(.14)*h*n[i+1] for i in range(4)]
    losses = [
        err[0], err[2]+f(1.4)*h*x[3], err[1]+f(.65)*h*x[2],
        y[0], y[2]+f(1.4)*h*y[3]+f(2.04)*(x[2]+f(.65)*h*x[3]),
        y[1]+f(.65)*h*y[2]+f(1.1)*x[1],
    ]
    caps = tuple(map(f, (.02,.12,.05,1.2,6.4,3)))
    assert all(a+f(.0001)<b for a,b in zip(losses,caps))
    for i, bounds in enumerate(((.84,1.88,1.10),(1.08,3.73,1.84)), 1):
        values = (x[i], x[i+2]+f(1.4)*h*x[i+3], x[i+1]+f(.65)*h*x[i+2])
        assert all(a+f(.0001)<f(b) for a,b in zip(values,bounds))
    assert f(.1)**2 < 64*T**3*f(.999)*f(.000025)**2
    j = f(.979)
    a,d = f(1.121)/j,f(.051)/j
    assert f(.88)/f(1.02)-(f(.52)*h*a)**2/4 > f(.85)
    assert (f(6.4)+a*f(1.2)+2*d*(3+d*f(1.2)))/j < 10*f(.85)
    da,dd = (f(1.88)+a*f(.84))/j, (f(1.10)+d*f(.84))/j
    dda = (f(3.73)+a*f(1.08)+2*da*f(.84))/j
    ddd = (f(1.84)+d*f(1.08)+2*dd*f(.84))/j
    assert dda+(f(.52)*h*da)**2/2+2*d*ddd+2*dd**2 < 20
    assert (10+20*f(.1)/(2*f(.85)))*f(.8914)/(2*f(30.94)) < f(.17)
    print("PASS scaled integral errors, derivatives and one-step lower bound > -.17")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    small(T, f(.01), f(2.0101), f(.974))
    small(Q(100), f(.1), f(2.102), f(.925))
    analytic()
    tails()
    moments()
