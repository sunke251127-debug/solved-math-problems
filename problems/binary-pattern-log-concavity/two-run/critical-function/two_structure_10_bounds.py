"""Rational constants for the p >= 55 proof in 10-integral.md."""
from fractions import Fraction as Q
from two_structure_integral import exp_bounds

H = Q(64, 55)
G = 1+H/2+H*H/12
OM = 1-H*H/12
T = Q(7, 2)
B = Q("2.92")


def lo(x):
    return exp_bounds(x)[0]


def hi(x):
    return exp_bounds(x)[1]


def eta(x):
    return x*x*hi(x)/(lo(x)-1)**2


def parameters():
    assert T/2-1+T/(lo(T)-1) < 1
    assert G < Q("1.70") and OM > Q(".887")
    h = Q(8, 55)
    assert 4-(1+h/2+h*h/12) > B
    assert eta(T) < Q(".394") and eta(8) < Q(".022")
    for u, w, var, sigma in ((h, T, Q("1.60"), Q(".08")),
                             (H, Q(8), Q("1.752"), Q(".075"))):
        assert 2*(1-u*u/12)-eta(w) > var
        assert Q("1.1")**2 < 124*var*sigma*sigma
    assert (1-h*h/12)*(1-(Q("1.35")*h)**2/6)**2 > Q(".98")
    assert 1/(1-1/lo(T)) < Q("1.04")
    assert Q("1.04")*G/55 < Q(".033")
    assert 400/(1-H/2)**2 < 2300
    assert 124 > 13*(9+20/(lo(20)-1))
    assert 124**2 > 13**2*(1+2300*124**2*eta(20))
    assert 32*13/lo(24) < Q("1e-7")
    assert Q("1.02")-Q(".51")**2/124 > 1
    assert 3*(1+Q(2,124)) < Q("3.049")
    assert hi(Q("3.049"))**2/4 < 112
    print("PASS p >= 55, variance, prefix, half weight and lambda >= k^2/36")


def variations():
    y = (".1", ".5", "1", "1.5", "2", "2.68")
    rad = ("1.005", "1.12", "1.42", "1.81", "2.25", "2.9")
    caps = (".008", ".01", ".015", ".026", ".053", ".25")
    base = Q("6.28")
    for y0, r, c in zip(map(Q,y), map(Q,rad), map(Q,caps)):
        assert 1+y0*y0 < r*r
        ratio = Q(14,5)*(H*r/base)**2
        assert ratio < 1
        assert r/180+80*H**2*r**3/base**6/(1-ratio) < c
    assert Q("1.08")**2+Q("2.68")**2 < Q("2.9")**2
    assert Q(".08")**2+Q("2.68")**2 < Q("2.69")**2
    assert H*Q("2.68") < Q("3.14")
    beta = (1+1/B)/8
    tau = (1+G/B)/8
    assert beta < Q(".168") and tau < Q(".20")
    assert tau+1/(2*B) < Q(".372")
    z = H/55*(2+1/B)/12 + H**3/55*Q("2.69")/4
    assert z < Q(".024")
    assert beta/Q(".925")+z < Q(".21")
    a = 1/(lo(8)-1)
    ex = hi(Q(".075")*8)
    assert a*ex < Q(".001")
    assert a*((1+a)*32+8)*ex/Q(".999") < Q(".026")
    assert 1/Q(".925")+64*a*(1+a)*ex/Q(".999") < Q("1.13")
    assert Q(".026")+Q(".168")*Q("1.13")+z < Q(".25")
    assert Q(".46")*Q(125,124)+Q(".92")/124 < Q(".5")
    assert Q(".372")+2*Q(".20")+1/(2*B) < Q("1.1")
    assert Q(1,2)/T**2+Q(1,8) < Q(1,4)
    print("PASS six log-sinh variations and centered derivatives")


def strip():
    om = 1-(Q("1.08")*H)**2/12
    assert 4*om/Q("3.142")**2 > Q(".351")
    assert Q("1.08")**2*124/Q(".35") < 415
    assert Q(124)/Q(".35") < 355
    h = Q(8,55)
    assert 1+h/2+h*h/12 < Q("1.08")
    assert 1-h*h/12-Q(".394") > Q(".60")
    assert G/B+1 < Q("1.59")
    for s, c, m, u in ((Q(".08"), Q("2.08"), Q(".60"), Q("2.1")),
                       (Q(".075"), Q("1.59"), Q(".865"), Q("1.5"))):
        assert max((1+c*s)**2, 1/m)/(1-s)**2 < u
    assert OM-Q(".022") > Q(".865")
    z = Q("4.8")
    assert Q("1.1")**2*Q("1.5")*(hi(z)-1-z)/z**2 < 10
    assert Q("1.1")**2*Q("2.1")*hi(Q(".64"))/2 < 10
    w = H*Q("1.08")
    assert hi((1+w/2+w*w/12)*Q(".08")/Q(".92")) < Q("1.17")
    assert Q("1.17")*hi(Q("32.7")*Q(".08")) < 17
    assert 2*17*Q("1.17")**2*hi(10+Q("32.7")*Q(".08")+Q(10,124)) < 2*10**7
    assert (Q("1.70")*hi(Q(".064"))+32)*hi(Q(".032")) < 35
    assert hi(Q(".09")*H) < Q("1.12")
    assert 2*10**7*2*10**6*4 < 10**15
    assert 2*10**7*10*4000*4 < 10**15
    print("PASS shifted variance, positive masses and combined Fourier bound")


def quadrature():
    p = Q(415)
    assert 16*(1+p/120+p**3/(60*59*58)) < 5700
    horizontal = 4*5700*10**15/(lo(Q("62.8"))-1)
    vertical = 4*10**15*30**4/(1+29**2/p)**61
    tail = 10**15*Q(30,29)**4*p**3/(58*58)*(1+29**2/p)**-58
    assert horizontal+vertical+tail < Q("1e-7")
    p = Q(355)
    large = 10**4*Q(30,29)**6*p**4/(58*57)*(1+29**2/p)**-57
    edge = 10**4*29*30**6/(1+29**2/p)**61
    assert large+edge < Q("1e-12")
    print("PASS truncation at 29, quadrature and finite endpoints")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    parameters()
    variations()
    strip()
    quadrature()
