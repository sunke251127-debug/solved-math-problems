"""Rational bounds on the two half circles for actual mode four."""
from fractions import Fraction as Q
from two_outer_limits import low, high
from two_cone_limits import sqrt_up


pi=Q(22,7)
x=Q(".136")


def half():
    assert 2/(1-x)**2<Q("2.7")
    assert 2*x/(1-x)**2+Q(".385")<Q(".75")
    assert Q(".3")**2*18*Q(".842")**2>1
    assert Q(".69")*Q("1.69")*Q(".842")**2>Q(".5")
    assert Q(".99")*Q(".842")**2*Q(".6")>Q(".42")
    assert 4*192*Q(".42")*Q(".30")**4>1
    # Central interval and the secondary root.
    A=Q(".108")
    assert 80*(12**2+1/A)<Q(".001")*24*A*low(144*A)
    assert 40*Q(".188")*192*pi*6<Q(".001")*low(Q("19.1"))
    assert high(Q("5.854"))*Q(".55")<192
    assert Q(".994")*(1+x)/(4*x)>Q("2.07")
    assert Q("2.07")*Q("2.927")>6 and Q("2.07")*Q(".97")>2
    assert Q(".994")*Q("2.927")/4>Q(".725")
    assert Q(".39")*192*Q(".725")>Q("7.36")**2
    assert Q("1.474")*x<Q(".201") and Q("1.474")/Q(".39")+1<Q("4.8")
    a=Q(".201")*Q(".55")*high(Q(".97")*6)+6
    b=Q("4.8")*Q("7.36")
    for v,t in ((a,Q("11.8")),(b,Q("7.36")-Q(".2")+Q(".392")*Q("7.25"))):
        assert Q("4.05")*pi*sqrt_up(v**3)<2*Q("8.41")*Q(".01")*low(t)
    print("PASS first half, tail and secondary root")


def constants():
    # p=4, u <= .6.
    assert 1-Q(".6")**2/2+Q(".6")**4/24-Q(".6")**6/720>Q(".825")
    assert 1-Q("1.2")**2/2+Q("1.2")**4/24-Q("1.2")**6/720>Q(".362")
    assert Q(190,192)/(1+x*x)>Q(".97")
    assert Q(".97")*Q("1.825")>Q("1.77")
    assert Q(190,384)>Q(".494") and Q(".494")*Q(".94")**2>Q(".435")
    assert Q(".825")-2*x>Q(".55")
    for X,k,l,c in ((Q(1,32),".83",".68","1.2"),(x,".52",".21","1.7")):
        assert Q(".825")-4*X>Q(k)**2
        assert (Q(".825")+Q(".362"))/2-4*X>Q(l)**2
        assert 2/(1+Q(l))<Q(c)
    assert Q(".6")/Q(".52")*12**3<Q(".0001")*low(Q("1.55")*Q(".1")*191)
    assert (Q(".6")/Q(".52")*sqrt_up((Q("2.7")*Q("7.25")+6)**3)
            <Q(".0001")*low(Q("1.77")*Q("7.25")+Q("1.55")*Q("5.9")))
    assert 2/(1-Q(1,32))**2<Q("2.14")
    assert (1-Q(1,31))**2>Q(".936")
    for d,m,j in ((3,34,".20"),(4,25,".151"),(6,17,".101")):
        j=Q(j)
        assert (1+Q(8,3)*d*d)*j**2<=1
        assert j*(1-j*j)<=Q(".68")*(1-Q(".68")**2)
        assert 192*j*(1-j*j)*Q(".936")>m
        assert (45-Q("2.065")*d)*Q(".68")*Q("1.68")*Q(".936")>m
    print("PASS root separation, secondary root and B lower bounds")


def gaussian(t,A,g):
    return sqrt_up(pi/t)/2*(A*A/(8*t)+g*g/4+Q(".19"))+A*g/(4*t)


def endpoint():
    for a,b,m in ((2,3,34),(3,4,25),(4,6,17)):
        t=Q(".435")/(1+Q("2.14")*b/m)
        v=gaussian(t,Q("3.2"),Q("4.2")*b/16)/Q(".83")
        assert v<Q(".26")*low(Q("1.77")*a)
    a=6
    v=gaussian(Q(".435")/Q("3.7"),Q("3.7"),Q("4.7")*a/16)/Q(".52")
    h=Q(".6")*sqrt_up(Q("3.7")*a)
    w=h/Q(".52")*(Q(".19")+(Q("3.7")*h+Q("4.7")*a/16)**2/4)
    assert max(v,w)<Q(".006")*low(Q("1.77")*a)
    print("PASS endpoint, bounds .26 and .006")


def middle():
    for a,m in ((2,34),(3,25),(4,17),(6,0)):
        total=0
        for j in range(6,16):
            l,h=Q(j,10),min(pi/2,Q(j+1,10))
            beta=Q(".494")*(l-l**3/6)**2
            D=Q(".97")*(1+max(0,1-h*h/2+h**4/24-h**6/720))
            B=max(m,Q("1.5")/beta-Q("2.7")*a)
            total+=5*(h-l)*sqrt_up((Q("2.7")*a+B)**3)/low(D*a+beta*B)
        assert total<Q(".04" if a<6 else ".24")
        print("PASS middle, d from",a,"upper ppm",int(total*10**6)+1)


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    half()
    constants()
    endpoint()
    middle()
