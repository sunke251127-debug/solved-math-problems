"""Rational checks for 08-integral-tail.md, including absolute moments."""
from fractions import Fraction as Q


def exp_lower(x):
    x = Q(x)
    assert x >= 0
    term = s = Q(1)
    for i in range(1, 201):
        term *= x/i
        s += term
    return s


def short_rows():
    t = 1000
    assert 200*t**3 * 10**6 < exp_lower(100)
    assert 1-Q(3, 2*124) > Q(".987")*(1+Q(".000001")/2)
    assert exp_lower(6) > 400
    assert (2+Q(".000001"))/(1-Q(1,400)) < Q("2.01")
    assert 1800*t**2 < exp_lower(22)
    assert Q(1,2)-Q(1,10000)-Q(2,t) > Q(".49")
    assert exp_lower(8) > 2
    assert exp_lower(60) > 100
    # 1.9*(2r+2)*(2r+3) < r*(8r+6) for r>=124.
    assert Q(".4") > Q(13,124)+Q("11.4")/124**2
    print("PASS unrestricted binomial, support and weight bounds")


def analytic():
    assert Q(".5")-Q(1,1000)-Q(1,10000) > Q(".498")
    assert exp_lower(100) > 10**40
    assert exp_lower(Q("49.95")) > 10**21
    assert exp_lower(10) > 1000
    assert exp_lower(Q("29.9")) > 200000
    assert 12*100 + 100 < exp_lower(50)
    # On the disk |zeta|<=1/(8t), bound exp(1/8)-1 by its series.
    assert Q(1,8)+Q(1,128)/(1-Q(1,24)) < Q(".14")
    assert Q(1, 8000)*Q("1.001") < Q(".00013")
    assert Q("1.001")*(Q(1,1000)+Q(1,10000))/8 < Q(".00014")
    assert Q("1.002")*(Q(1,1000)+Q(1,10000))/8 < Q(".00014")
    assert Q("1.01")*(Q(1,1000)+Q(1,10000))/8 < Q(".00014")
    assert Q(1,1)-Q(".14") > Q(".92")**2
    assert Q("1.00014")/Q(".92") < Q("1.1")
    assert Q("1.14")/Q(".86") < Q("1.33")
    assert Q("1.1")*Q("1.33") < Q("1.47")
    assert Q("1.47")*Q("1.01")/2 < Q(".75")
    assert 4*8/(6*Q(".92")) < 8
    assert Q("1.1")+Q("1.1")*Q("1.2")+1/(Q(".498")**2*1000) < 3
    assert (60/Q(1000)+560/Q(10000))/Q(".996") < Q(".12")
    print("PASS root, derivative, and tail constants")


def moments():
    nu = list(map(Q, ("1.1", ".96", "1.31", "2.3", "4.7", "11")))
    assert nu[0]**2*Q(".84") > 1
    assert nu[1]**2*Q(".84")**2*2*Q("3.14") > 4
    for i in range(2,6):
        assert nu[i] >= (i-1)/Q(".84")*nu[i-2]

    # Moments of the errors and the derivatives, in order J, B, L.
    a, b = Q("1.05"), Q("1.1")
    for j in (0,2,1):
        error = b*(5*nu[j+1]+8*nu[j+3])+10*nu[j+1]
        assert error < 150
        assert a*b*max(nu[j+1:j+3]) < 6
    assert nu[0]+4*nu[2] < 10
    assert b*(nu[2]+4*nu[4])+6*a*nu[2] < 40
    assert b*(nu[1]+4*nu[3])+3*a*nu[1] < 20

    den = Q(".998")
    b0, l0 = Q("1.02"), Q(".003")
    assert Q("1.01")/den < b0 and Q(".002")/den < l0
    assert Q(".999")/Q("1.001")-Q("1e-20") > Q(".995")
    bdot = (40+10*b0)/den
    ldot = (20+10*l0)/den
    assert (1+Q("1e-20"))*bdot+2*l0*ldot < 60
    b1, l1 = Q(22), Q(11)
    assert (10+10*b0)/den < b1 and (10+10*l0)/den < l1
    b2, l2 = Q(500), Q(250)
    assert (10+10*b0+20*b1)/den < b2
    assert (10+10*l0+20*l1)/den < l2
    assert (1+Q("1e-20"))*b2+Q("1e-20")*b1*b1+2*l1*l1+2*l0*l2 < 1000
    print("PASS Gaussian moments, normalized ratios and curvature")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires assertions")
    short_rows()
    analytic()
    moments()
