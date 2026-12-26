"""Rational endpoints for modes 25 through 54, see 22-tail.md and 22-integral.md."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from two_structure_integral import exp_bounds


@lru_cache(None)
def exponent(x):
    # Reduce the operand before taking powers. Round outwards.
    d=10**60
    a,b=exp_bounds(Q(x)/4)
    return Q(int(a**4*d),d),Q(int(b**4*d)+1,d)


def low(x):
    return exponent(x)[0]


def high(x):
    return exponent(x)[1]


def small():
    for p in range(25,55):
        for t in (50,64):
            x=1/low(Q(t,p))
            if t==50:
                ma=1600
                lam=100*ma**2
                rows=[192,ma]
            else:
                ma=40*t*p**2*(1-x)**2/x
                lam=ma**2/4
                rows=[192,2000/x]
            assert ma>=1600
            assert p*(1-x)>21 and Q(200001,100000)/(p*(1-x))<Q(".094")
            assert Q("1.001")*p**3*lam*x**(p-3)<Q(".00001")
            for r in rows:
                q=Q("1.00001")*x+Q("2.51")/r
                assert 110*r**4*p*p*q**(p-2)<Q(".01")
                assert r*r*q**p<Q(".0001")
            if t==50: continue
            assert ma>16000
            B=Q(".30")*ma**3*p**2*(1-x)**2*x**(p-2)
            assert B<Q(".024")
            assert 40*(B+B**2)*high(Q(".024"))*t*t<Q(".01")*Q("1.99")**2*ma*x*x
            assert ma**2*(Q("1.0013")*x)**p<Q(".0001")
    assert Q("1.1")*Q("1.0013")**52< Q("1.2")
    assert Q("1.12")*Q(".024")*high(Q(".024"))<Q(".03")
    assert Q(3,64)+Q(8,21)+Q(5,25)<1
    print("PASS binomial rows and support losses, 25..54")


def gaussian():
    t=64
    assert (1-1/low(Q(t,25)))*25*Q(".044")>1
    assert Q(2*t**3,1)<Q("1e-19")*low(t-Q(t,25))
    assert Q("1.28")*Q(".545")<Q(".70")
    assert Q(".56")*Q("2.28")+Q(".085")*Q("1.28")**4*Q(".545")**2/2<Q("1.4")
    assert Q(1,128)<Q(".001")*Q(".455")*t
    assert (3*Q("1.001")**2*Q("1.055")/(Q(".455")*t*t)
            +Q("1.001")**3*Q("1.055")*Q("2.1")/2)<Q("1.4")
    assert Q("1.001")**2*Q("1.055")<Q("1.11")
    mu,nu=[Q(1),Q(".8")],[Q("1.15"),Q("1.06")]
    for i in range(2,7):
        mu.append((i-1)*mu[i-2])
        nu.append((i-1)*nu[i-2]/Q(".76"))
    x=[mu[i]+Q(".02")*(Q(".62")*nu[i+1]+nu[i+3]/4) for i in range(4)]
    assert x[0]+Q(".0001")<Q("1.028")
    assert x[2]+Q("1.4")*Q(".02")*x[3]+Q(".0001")<Q("1.161")
    assert Q(".839")/Q("1.028")-(Q(".545")*Q(".02")*Q("1.161")/Q(".972"))**2/4>Q(".81")
    assert 40*t**3*high(Q(t,25))<low(Q("0.30")*t)
    assert Q(".121")*40-9*Q(".30")>2
    print("PASS Gaussian comparison, relative lower factor .81")


def density():
    for l,u,z,p,s,b in (
        (64,67,5*10**22,682,"50.5",".191"),
        (67,72,7*10**23,752,"53.08",".182"),
        (72,80,6*10**25,876,"57.45",".170"),
        (80,96,8*10**28,1095,"64.52",".150"),
        (96,0,10**35,1608,"78.35",".120"),
    ):
        s,b=Q(s),Q(b)
        assert Q("5.9")*low(Q(".92")*l)>z*l*l
        a=Q("1.999")/(27*(1-1/high(Q(u,54)) if u else 1)-1+Q(".001"))
        # Upward-opening quadratic positive on the real line.
        c=Q(".81")
        assert (c*a-b)**2<(c+2*b)*(c*a*a-2*b/(Q(".455")*l)**2)
        # Density at an integer mode and radius exp(-s/p).
        h=s/p
        g=h/(high(h)-1)
        G=h/(1-1/low(h))
        eta=s*s*high(s)/(low(s)-1)**2
        d=1+4*Q(z,p*p)*eta/g**2
        den=10**20
        e=Q(isqrt(int(den**2/d)),den)
        assert 1>e>Q(".85")
        # e is a lower bound. To bound e(1-e^2) from below also need an upper bound.
        up=1/(1+4*Q(z,p*p)*s*s*low(s)/(high(s)-1)**2/(h/(low(h)-1))**2)
        M=G+s/2-(s/2-G)*e
        V=(g+h)*g*(1+e)-eta+(s/2-G)**2*e*(1-up)
        assert s/2>G and M*M<b*V
    print("PASS five density witnesses for t >= 64")


def quadrature():
    for r,A,C,D in ((192,12,Q(".50"),Q(".29")),(1600,24,Q(".12"),Q(".12"))):
        n=(r-1)//2
        z=1+C*A*A/r
        tail=2*10**6*(1+Q(1,A*A))/A*r*r*z**(1-n)/(2*C*C*(n-2))*(z-1+1/Q(n-1))
        tail+=Q("4.1")*r*(isqrt(r)+1)/((r-3)*D)*(1+D)**(-((r-3)//2))
        # M <= 36 and V >= .35 in both panels, at least .72 in the first.
        rate=Q(".36") if r==192 else Q(".175")
        tail+=700*(1+rate*A*A)/(2*rate**2*A*low(rate*A*A))
        rho=Q("1.085")
        tail+=4*A*10**25*rho**(-1023)/(rho-1)
        assert tail<Q(".000008")
    assert Q("4.1")<2*10**6*Q(".0015")**2
    assert high(Q(".0015")*64)-1<Q(".102")
    assert 10**25>Q("4.1")*10**6*25**2*high(32)
    print("PASS quadrature tails and Gauss errors < .000008")


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    small()
    gaussian()
    density()
    quadrature()
