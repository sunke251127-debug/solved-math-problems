"""Exact scalar checks for 09-integral.md. All displayed decimals are rational."""
from fractions import Fraction as Q
from two_structure_integral import exp_bounds


def lo(x):
    return exp_bounds(x)[0]


def hi(x):
    return exp_bounds(x)[1]


def parameters():
    h = Q(64, 250)
    t = Q(7, 2)
    eta = lambda x: x*x*hi(x)/(lo(x)-1)**2
    omega = 1-h*h/12
    g = 1-h/2
    g0 = 1+h/2+h*h/12
    assert g0 < Q("1.134")
    assert 1/((1-1/lo(t))*g) < Q("1.19")
    assert t/2-1+t/(lo(t)-1) < 1
    assert eta(t) < Q(".394")
    assert eta(8) < Q(".022")
    assert 2*omega-Q(".394") > Q("1.59")
    assert 2*omega-Q(".022") > Q("1.967")
    h8 = Q(8, 250)
    assert 4-(1+h8/2+h8*h8/12) > Q("2.98")
    assert Q("1.1")**2 < 124*Q("1.59")*Q(".08")**2
    assert Q("1.1")**2 < 124*Q("1.967")*Q(".071")**2
    assert Q(".071")*64 < Q("4.55")
    assert 400/g**2 < 528
    assert Q(124) > 13*(9+20/(lo(20)-1))
    assert Q(124)**2 > 13**2*(1+528*124**2*eta(20))
    assert 32*13/lo(24) < Q("1e-7")
    assert Q("1.02")-Q(".51")**2/124 > 1
    print("PASS p >= 250, short tilt, variance, half weight and row thresholds")


def series():
    # Taylor coefficients of phi and its first three derivatives.
    x = Q("1.28")
    h = Q(".256")
    assert 5*h == x
    a = x*x/24/(1-x*x/80)
    b = x/12/(1-x*x/40)
    c = Q(1, 12)/(1-3*x*x/40)
    d = x/80/(1-5*x*x/168)
    assert a < Q(".07")
    assert c/(1-a)+(b/(1-a))**2 < Q(".13")
    assert d/(1-a)+3*c*b/(1-a)**2+2*(b/(1-a))**3 < Q(".08")
    assert Q(".13")+Q(".04")*5*h < Q(".2")
    m = Q(".5")+h/12+4*h*Q(".065")
    assert 4*h*m < Q(".604")
    assert Q(".065")+m*m*hi(Q(".604"))/2 < Q(".4")
    print("PASS log-sinh derivatives and the three finite-mesh remainders")


def strip():
    h = Q(".256")
    b = Q("2.98")
    k = Q(".9429")
    assert (1-(h*Q("1.08"))**2/12)*(1-(3*h)**2/24)**2 > Q(".945")
    assert Q("1.08")**2/k < Q("1.24")
    assert 4*(1-h*h/12)/Q("3.142")**2 > Q(".4")
    # Comparison of the tilted variance along the real displacement.
    for s, c, m, u in ((Q(".08"), Q("2.14"), Q(".600"), Q("2.1")),
                       (Q(".071"), Q("1.39"), Q(".972"), Q("1.5"))):
        assert max((1+c*s)**2, 1/m)/(1-s)**2 < u
    y = Q("4.55")
    assert Q("1.1")**2*Q("1.5")*(hi(y)-1-y)/y**2 < 8
    assert Q("1.1")**2*Q("2.1")*hi(Q(".64"))/2 < 8
    assert hi(Q(".134")*Q(".08")+Q(".065")*h*h*Q(".08")**2)/Q(".92") < Q("1.1")
    assert Q("1.1")*hi(Q("32.14")*Q(".08")) < 15
    assert 1+14*Q("1.19")*h < Q("5.3")
    assert 2*Q("5.3")*Q("1.1")**2*hi(8+Q("32.14")*Q(".08")+Q(8,124)) < 600000
    assert Q("1.134")*hi(Q(".064")) < Q("1.22")
    assert Q("33.22")*hi(Q(".032")) < 35
    assert hi(Q(".09")*h) < Q("1.024")
    assert (1+1/b)/8 < Q(".167")
    assert (1+Q("1.134")/b)/8 < Q(".173")
    assert Q(".173")+1/(2*b) < Q(".342")
    r = Q(".2")*h*h/8
    assert Q(".167")/Q(".929")+r < Q(".19")
    assert Q(".026")+Q(".167")*Q("1.13")+r < Q(".25")
    assert Q("1.19")*Q("1.134")/250 < Q(".0055")
    assert Q(".44")*Q(125,124)+Q(".88")/124 < Q(".5")
    assert Q(".342")+2*Q(".173")+1/(2*b) < Q("1.1")
    assert Q(1,2)/Q("3.5")**2+Q(1,8) < Q(1,4)
    print("PASS shifted Fourier estimates, real-axis bounds and derivatives")


def quadrature():
    p = Q("1.24")*124
    moment = 64*(1+p/120+3*p**4/(60*59*58*57))
    assert moment < 9400
    horizontal = 4*9400*10**16/(lo(Q("62.8"))-1)
    vertical = 4*10**16*23**6/(1+22**2/p)**61
    tail = 10**16*Q(23,22)**6*p**4/(44*57)*(1+22**2/p)**-57
    assert horizontal + vertical + tail < Q("5e-7")
    p = Q(310)
    large = 10**4*Q(34,33)**6*p**4/(66*57)*(1+33**2/p)**-57
    edge = 10**4*33*34**6/(1+33**2/p)**61
    assert large+edge < Q("1e-12")
    print("PASS strip quadrature, both truncations and endpoint correction")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    parameters()
    series()
    strip()
    quadrature()
