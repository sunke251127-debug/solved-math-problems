"""Rational checks for the finite-row estimates in 11-integral.md."""
from fractions import Fraction as Q
from two_structure_10_bounds import eta, hi, lo

H = Q(36, 55)
G = 1+H/2+H*H/12
B = Q("2.92")
R = 34
U = 124


def direct():
    assert 100*U*U*36**3/lo(53*H)/(1-1/lo(36))**2/2 < Q(".0001")
    for r0, r1, c in ((34, 87, Q(".899")), (88, 124, Q(".959"))):
        A = (1-Q(5, 2*r0))/Q("1.0001")
        assert 36*A*(1-H/2) > 22
        assert 1-A*(1-1/lo(H)) < 1/hi(c*H)
        assert r1*(r1+1)*100*r1*r1*38**2/lo(c*53*H) < Q(".25")
        assert r1*r1/lo(36*c) < Q("1e-9")
    for r in range(R,U+1):
        base = Q((2*r+1)*2*r,(2*r+2)*(2*r+3))
        assert r*(1-base) > Q("1.9")
        assert hi(Q(1, 2*r))/(1-Q("1e-9")/r)**2 < 1+Q(".51")/r
    print("PASS t >= 36, G > 1 from neighboring binomial ratios")


def contacts():
    for j, x, cap in ((20, Q("2.37"), 0), (10, Q("1.68"), -2)):
        assert j*Q(36, 68)**2 < x*x
        assert Q(35,36)*(1-35*4/hi(2*x)) < cap
    assert Q("1.02")-Q(".51")**2/R > 1
    print("PASS D_k < 0 and D_k < -2 on the two high-weight intervals")


def frequency():
    L = Q("4.65")
    radius = Q("4.8")
    sigma = Q(".068")
    assert G < Q("1.37") and 1-H*H/12 > Q(".964")
    assert 2*(1-H*H/12)-eta(8) > Q("1.90")
    for a, v in ((sigma, Q("1.60")), (Q(".063"), Q("1.90"))):
        assert 4*R*v*a*a > 1
    assert (1+sigma)**2+L*L < radius**2
    assert sigma**2+L*L < Q("4.66")**2
    assert H*L < Q("3.14")
    assert Q("26.7")**2 < R*L**2
    ratio = Q(14,5)*(H*radius/Q("6.28"))**2
    assert ratio < 1
    assert radius/180+80*H**2*radius**3/Q("6.28")**6/(1-ratio) < Q(".25")
    z = H/55*(2+1/B)/12+H**3/55*Q("4.66")/4
    assert z < Q(".0083")
    assert Q(".168")/(1-sigma)+z < Q(".19")
    assert Q(".026")+Q(".168")*Q("1.13")+z < Q(".225")
    assert Q(".415")*Q(35,34)+Q(".84")/R < Q(".5")
    assert Q(".5")+Q("1.1")*Q(".172")+Q(".066") < Q(".8")
    assert Q(".172")**2*R > 1
    h = Q(8,55)
    assert (1-h*h/12)*(1-(h*L)**2/24)**2 > Q(".95")
    print("PASS bounded frequency, analytic remainder, three row bounds")


def strip():
    sigma = Q(".068")
    v = Q("2.268")
    assert Q(1,4)*Q("1.5")*(hi(v)-1-v)/v**2 < Q(".48")
    assert Q(1,4)*Q("2.1")*hi(8*sigma)/2 < Q(".48")
    w = H*(1+sigma)
    assert hi((1+w/2+w*w/12)*sigma/(1-sigma)) < Q("1.11")
    assert Q("1.11")*hi(Q("18.4")*sigma) < Q("3.9")
    assert 2*Q("3.9")*Q("1.11")**2*hi(Q(".48")*Q(35,34)+Q("18.4")*sigma) < 56
    assert 4*(1-w*w/12)/Q("3.142")**2 > Q(".388")
    assert 4*(1-H*H/12)/Q("3.142")**2 > Q(".39")
    assert R*(1+sigma)**2/Q(".388") < 101
    assert Q(R)/Q(".39") < 88
    assert hi(H*sigma) < Q("1.05")
    assert 2*U*56*Q("1.05") < 20000
    print("PASS shifted strip mass, real and complex frequency decay")


def real_tail():
    assert G/4 < Q(".343")
    assert G/(8*B) < Q(".059")
    a = 1/(lo(8)-1)
    assert 2*a*(1+a) < Q(".001") and a/B < Q(".001")
    assert (2+Q(4,R))*Q(".343")+Q(35,34)*Q(".001") < Q(".74")
    assert (2+Q(4,R))*Q(".059")+Q(35,34)*(Q(".001")+1/(2*B))+Q(".372") < Q(".68")
    y = Q("2.37")
    assert U*y*y < Q("26.5")**2 and Q(".74")+Q(".68")*y < y*y/2
    print("PASS large-frequency real derivative and endpoint bound")


def quadrature():
    h = Q("26.5")
    p = Q(101)
    assert 4*(1+p/30+p*p/(2*15*14)) < 115
    horizontal = 4*115*20000/(lo(Q("31.4"))-1)
    vertical = 4*20000*(1+h)**2*(1+h*h/p)**-16
    p = Q(88)
    tail = 1000*(1+1/h)**2/h*p*p/(2*14)*(1+h*h/p)**-14
    edge = 1000*h*(1+h)**2*(1+h*h/p)**-16
    assert horizontal+vertical+tail+edge < Q("1e-6")
    print("PASS truncation at 26.5, quadrature and finite endpoints")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    direct()
    contacts()
    frequency()
    strip()
    real_tail()
    quadrature()
