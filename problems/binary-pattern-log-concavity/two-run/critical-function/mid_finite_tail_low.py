"""09-tail.md 的有理常数。只用 Fraction 与整数指数包围。"""
from fractions import Fraction as Q
from two_derivative_middle import exp_box, lo_sqrt, hi_sqrt


def lo(a):
    return exp_box(a)[0]


def hi(a):
    return exp_box(a)[1]


def main():
    k = Q(34)
    p = Q(25)
    v = 1/p
    m = k+2
    # 对称单格与权重位移。
    assert (1-v*v)*(1-1/k)/24 > Q(".0403")
    c = Q(".576")
    assert (k+1)*(1+v)/(2*k)+v < c
    z = Q(".0403")
    assert 0 < c < 3 and z > 0
    assert 2*z*(1-c/3) > (1+z/9)*(v*c+Q(".0515")*(1-c/3))
    assert 1 < 4*Q(".0515")*Q("4.86")
    assert hi(Q("4.86")*v*v)*Q("4.86") < 5
    assert 5*v < 2
    assert (1+1/m)*5*v**2 < Q(".009")
    # lambda <= 50，sigma > .07；sT < 4。
    sig = Q(".07")
    assert (hi(sig)-lo(-sig))**2*50*(1+5*v*v) < 1
    assert m*m*(hi(2*sig)-lo(-2*sig))/(lo(2*m*sig)-hi(-2*m*sig)) < 4
    assert 4*v < Q(".268")
    print("symmetric single-step improvement and shifts OK")

    # 极大权重时的参照，t=48, 实际 p' >= 2500000。
    t = Q(48)
    a = t/(lo(t)-1)
    gu = Q("1.00001")
    gl = Q(".99999")
    H = t/(p*10**5)
    assert 1+H/2+H**2/12 < gu and 1-H/2 > gl
    assert 1-H**2/12 > Q(".999999")
    assert (1+1/(p*10**5))**-2 > Q(".999999")
    etal = t*t/hi(t)
    etah = a*(t+a)
    el = 1/hi_sqrt(1+4*10**16*etah/gl**2)
    eh = 1/lo_sqrt(1+4*10**16*Q(".999999")*etal)
    M = gu+t/2-(t/2-gu)*el
    V = Q(".999999")+el*(Q(".999999")-etah)+(t/2-gu)**2*el*(1-eh**2)
    assert 0 < el < eh < 1 and M*M/V < Q(".192")
    print("density upper ceiling *10^6", -(-(M*M/V)*10**6//1))

    # 奇行号比较，J 用 (y tanh y)' 的上界。
    sig = Q(".071")
    assert 1/lo_sqrt(200) < sig
    assert 1-sig*sig/3 > Q(".998")
    assert (Q("1.21")-1)*hi(Q("2.42")) > Q("1.21")+1
    assert Q("1.21")*sig < Q(".086")
    assert 2*p/5-1/p > Q("9.95")
    y = Q("1.75")
    assert 4/(hi(y)+hi(-y))**2 > Q(".113")
    assert Q(".113")*Q("9.95") > 1+2/p
    assert 1-sig/m > Q(".998")
    assert 1+1/Q(".998") < Q("2.01")
    th = (lo(2*y)-1)/(lo(2*y)+1)
    assert 2*(1-sig**2)*th > Q("1.86")
    assert Q("2.01")/y-Q("1.86") < Q("-.70")
    assert 2*(1+sig)*hi(2*sig) < 3
    assert 3*(1/m+sig) < Q(".70")*Q(".998")
    print("odd-index transfer OK")

    # mu_r <= 1.45 p，另一支 sT < 1。
    assert 1-Q(".2")*(1+1/m) > Q(".794")
    mu = (1+Q("1.086")/p)*(1/Q(".794")+1/m)
    assert mu < Q("1.35")
    assert Q("1.009")*(Q("1.35")+sig**2/p)/Q(".998")+1/p < Q("1.45")
    assert (Q("1.45")*p-1)*(1-Q("4.86")/(2*p*p)) > 35
    assert 2*hi_sqrt(1+5*v*v)*Q("1.01") < 3
    assert 4/(1-sig**2)/(1-hi(-35)**2)**2 < 5
    assert 15*10**13*35*36*hi(-35)**2 < Q(".001")
    print("mean or negligible sensitivity OK")

    # 均值与方差。
    assert (2-v)*(k+1)/(3*k+4) > Q(".64")
    a = Q("1.57")
    assert 1/Q(".64") < a
    c = a/3
    var2 = (hi(c)+hi(-c))/12+v*v*hi(c)
    assert var2 < Q(".194")
    assert Q(".097")/(1-Q(".097")*(1+2/k)*c*c/2) < Q(".1")
    assert Q(".1")*(1+2/k)/Q(".64")**2 < Q(".26")
    assert a*hi(c*(1+v))/6+Q(".26")/3 < Q(".54")
    assert a*v+Q(".54")*hi(c) < 1
    assert Q(".086")+Q(".26")/3+Q(".1")/Q(".64") < Q(".33")
    assert v/(Q(".58")*(1+lo_sqrt(201))/2) < Q(".01")
    assert 2*v < Q(".5")
    print("interpolated variance and weighted means OK")

    # 对数增量与严格比较。
    d = Q(".29")
    assert Q("1.45")*Q("4.86")/p < d
    assert hi(d)-1-d < Q(".56")*d*d
    assert Q(".0515")-Q(".56")*Q("1.45")/p > Q(".019")
    assert Q(".8")-1+Q(".33")/3+Q(".01") < 0
    assert Q(".8")/Q("1.45") > Q(".54")
    assert Q(".01")/Q(".27") < Q(".038")
    assert Q(".019")*Q(".8")*p-Q(".33")-Q(".038") > Q(".01")
    print("strict diagonal comparison and second-order slack OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    main()
