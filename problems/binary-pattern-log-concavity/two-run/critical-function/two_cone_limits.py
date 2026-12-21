"""Rational bounds for the short-string certificates in 24-support.md and 24-error.md."""
from fractions import Fraction as Q
from math import isqrt
from two_outer_limits import low, high


def sqrt_up(a):
    return Q(1+isqrt(int(a*10**40)),10**20)


def upper_weights():
    assert high(Q("5.257"))<192<low(Q("5.258"))
    # For 18 <= m <= r+2 check the small and large endpoints.
    a=Q("3.14")
    v=36*a/192
    assert Q(".999")*18*2*v>16*(high(v)-1/high(v))
    assert Q(".999")*4*192*3>Q("5.35")*high(Q(6*194,192))
    assert Q(".999")*4*192*Q("2.45")>13*high(Q("4.90")*194/192)
    assert Q(".999")*4*192*Q("2.19")>19*high(Q("4.384")*194/192)
    assert Q("2.45")**2>6
    for c,a,b,limit in ((".36","3.139","3.14","4.2"),(".55","2.927","2.928","6")):
        c,a,b=map(Q,(c,a,b))
        assert high(2*a)*c<192<low(2*b)*c
        assert Q(".999")*4*c*a>Q(limit)*high(4*b/192)
    print("PASS long-string constraints for p=3..7")


def density():
    for z,p,s,B in ((10**7,71,"16.0016",".84"),(10**9,114,"20.2648",".61"),
                    (10**12,197,"26.7113",".42"),(10**15,303,"33.2199",".32")):
        s=Q(s)
        h=s/p
        g=h/(high(h)-1)
        G=h/(1-1/low(h))
        eta=s*s*high(s)/(low(s)-1)**2
        d=1+4*Q(z,p*p)*eta/g**2
        den=10**20
        e=Q(isqrt(int(den**2/d)),den)
        up=1/(1+4*Q(z,p*p)*s*s*low(s)/(high(s)-1)**2/(h/(low(h)-1))**2)
        M=G+s/2-(s/2-G)*e
        V=(g+h)*g*(1+e)-eta+(s/2-G)**2*e*(1-up)
        assert s/2>G and 0<e<1 and M*M<(Q(B)-Q("1e-12"))*V
    print("PASS four density witnesses at integer modes")


def scale():
    x=Q(".136")
    assert low(2)*x>1
    assert x/(1-x)<Q(".158") and Q("1.1")/(1-x)**2<Q("1.474")
    assert Q(".385")*11**2+2*x/(1-x)**2<47
    for p in range(5,25):
        L=Q(p*p,6 if p<8 else 1)
        c=Q(p-2,2)
        assert c**2*L*x**(p-5)<160
        f2=1/(p*p*x**(p-2))
        if p<=7:
            assert f2>Q("3.98")**2 and 6*Q(".99")*f2>Q("9.7")**2
            assert Q(".99")*f2>(Q("2.4")*Q("1.64"))**2
            assert (Q("1.474")*x+c*c/10)<Q(".074")*(2+Q(".9")*c)**2
        else:
            assert Q(".99")*f2>49**2
        assert Q(".69")*Q("1.69")*(c-Q(".158"))**2>Q(".4")*c
    assert Q(".41")**2*9*Q(".99")*Q("1.34")**2>1
    print("PASS compact charts and variance bounds for p=5..24")


def secondary():
    pi=Q(22,7)
    r=192
    assert 8*r*12*(r+2)*Q(".75")**(r-2)*22*14<Q("1e-12")
    assert Q(".83")*high(Q(".137"))<1
    assert 40*r*12*22*14<Q(".001")*low(Q(".137")*(r-1))
    assert (1-Q(1,r))*2/(pi*pi*(1+Q(".136")**2))>Q(".196")
    assert pi<4*Q(".196")*Q("2.31")**2
    assert Q("4.05")**2*Q(".98")>16
    for y,i,R,p,b,j in ((Q("9.7"),Q(".074"),high(Q("9.7")/Q("1.64")),7,Q("2.43"),2),
                        (Q(49),12,49*10**19,24,Q(".99"),1)):
        B=1
        while B**3<(p*y/b)**j:
            B+=1
        A=Q("1.48")+B*Q(".625" if p==7 else "12.1")
        assert Q("4.05")*i*R*Q("2.31")*sqrt_up(A)<Q(".002")*low(Q("1.37")*(y-Q(".1")))
    assert 4*(1+1/low(Q("9.7")))<Q("4.05")
    print("PASS secondary-root and coalescence budgets")


def three():
    x=Q(".136")
    b=Q(".342")
    r=192
    pi=Q(22,7)
    assert Q(".994")**2*(1+x)**2>9*x
    assert 2*x/(1-x)**2+Q(".385")/4<Q(".47")
    assert Q(".72")**2*18*b*b>1
    assert Q(".69")*Q("1.69")*b*b>Q(".1")
    assert 2*(1-x)**4/pi**2>Q(".11")
    assert Q(".11")*(r-2)/r>Q(".108")
    A=Q(".108")
    assert 45*(12**2+1/A)<Q(".001")*24*A*low(144*A)
    assert 40*r*Q(".12")*pi*10<Q(".001")*low(Q("19.1"))
    assert Q(".125")+x*x<Q(".144")
    assert Q(".144")*Q(".7")+Q(".095")<=Q(".196")
    assert Q("1.65")*x<Q(".038")*Q("2.45")**2
    assert Q("4.05")*Q(".038")*Q(".36")*high(Q(".2"))*sqrt_up(
        pi*Q("1.65")/(4*Q(".095")))<Q(".26")
    for ratio,T,y,f,B in ((".7","2.4","5.1",2,".006"),("1.36","1.34","6.35",1,".12")):
        ratio,T,y,B=map(Q,(ratio,T,y,B))
        assert Q("1.474")/ratio+Q(".25")<T and y**3<Q(".99")*r*ratio
        assert Q("4.05")*pi*sqrt_up((T*y)**3)<6*B*low(f*y-Q(".2"))
    print("PASS p=3 angular bound, omitted root and tails")


def tails():
    pi=Q(22,7)
    assert low(117)*Q("2e-51")>1
    D=1200*24**2
    assert pi*sqrt_up(D*(3+160*D**2))<2**36
    assert 5*pi*(D*(3+160*D**2))**2<low(180)*Q("1e-30")
    A=Q(".28")
    B=12
    assert 10**6*(1+B*B+1/A)<Q("1e-9")*2*A*B*low(A*B*B)
    print("PASS outer and small-angle tails")


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    upper_weights()
    density()
    scale()
    secondary()
    three()
    tails()
