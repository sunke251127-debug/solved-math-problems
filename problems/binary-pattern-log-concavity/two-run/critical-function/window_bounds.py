"""Rational side bounds for both Gauss-Legendre certificates."""
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
from tail_bounds import expneg,sqrt_upper,atan
from check_window_direct import high
from check_window_wide import limit

@lru_cache(None)
def E(t):
    # exp(t) upper bound
    t=F(t)
    assert 0<=t<=50
    h=t/64
    s=sum(h**i/factorial(i) for i in range(19))+2*h**19/factorial(19)
    # keep following rational operations small
    L=10**17
    return F(-(-s*L//1),L)**64

def g(h):return h/(E(h)-1)
def eta(t):
    x=expneg(t)
    return t*t*x/(1-x)**2
def omega(h):return (h+g(h))*g(h)
def fallback():
    # Start point, parameter constraints, choice of AM-GM factor
    t=F(".35")
    assert 1-t*expneg(t)/(1-expneg(t))>F(".16")
    assert F("1.16")-F(3,96)>t*(3+F(5,96))
    for i in range(300):
        assert ((1+F(i,100)**2/24)*(1-F(i+1,1600)))**2*F("1.06")>1
    assert -1+F(2,8)+F(2,3)<0
    for p in range(8,2625):
        cap=high(p)/p**2
        assert cap<1006 and (p<251 or cap<97)
        assert 1+4*cap*F(106,100)<min(F(limit(p),5)**2,F(1000,15)**2)
    assert high(8)<4330 and high(9)<101*81
    # M/H <= 2/(1-exp(-H)) + (1-e)t/(2H).
    for H,p,lam,k,ratio in [(F(2),8,68,160,'2.6'),(F(2),9,101,160,'2.6'),
                           (F(2),10,1006,160,'2.6'),(F(4),8,1006,800,'2.04')]:
        t=p*H
        z=2/(1-expneg(H))+lam*t*eta(t)/(H*g(H)**2)
        assert z*F(k+1,k)<F(ratio)
    # at t=64 the upper bound for M/H decreases with H in the
    # first term, use H>=64/29 and g(H)>=g(4) in the second term
    H=F(64,29)
    assert F(801,800)*(2/(1-expneg(H))+1006*64*eta(64)/(H*g(F(4))**2))<F("2.26")
    H=F(".26")
    assert F(64,251)<H
    assert F(97,96)*(2*H/(1-expneg(H))+97*64*eta(64)/g(H)**2)+F(1,384)<F(64,17)
    for h,i in [(F(".119"),0),(F(".609"),1)]:
        assert F(1,4)-2*h-h/96+(F(96,97) if i else 0)>0
    print('PASS saddles, tilts, column ranges, comparison factors')
def strip():
    u=F(".103")
    assert u*u*96>1 and 4*(1+u)<F("4.5")
    assert g(F("4.5"))>F(".05")
    assert F("4.5")/(1-expneg(F("4.5")))<F("4.57")
    assert F("4.57")+11<16 and 2+F(".385")*121<49
    b = F(4*1006*eta(22), F(".05")**2)
    assert 2*F("4.57")+b*22/4<16 and 2+b*121<49
    assert 49/(1-u)**2<61
    assert 16*u/(1-u)<F("1.85")
    assert 2*F("4.57")*u/(1-u)<F("1.05")
    assert F("30.5")+2*F("1.85")+F("1.05")+3*u<F("35.6")
    assert 41000*10**1*21**2*E(F("35.6"))<F(8)*10**24
    assert (128*21**2+1)*E(F("24.5"))<10**20
    # small complex argument, including the real-axis r-independent bound
    h=F(".005")
    assert E(F("4.57")*h/(1-h))-1<F(".024")
    assert E(32*h)-1<F(".174")
    assert 4*1006*eta(32)*E(32*h) < F(".000014")*F(".07")**2
    assert F(".024")*F("2.024")+F(".000014")*32*h<F(".175")
    assert (1-F(".092"))**2<1-F(".175")
    assert F("1.024")*F("1.092")-1<24*h
    assert 4*F(".015")*(F(".908")*F(".976")-F(".092")*F(".024"))/(F("1.092")+F("1.024"))**2>1-F(".995")**2
    assert F("1.092")/F(".908")<F("1.25")
    assert F("1.01")*24**2 < 340*2*F(".88")
    assert F("1.25")*(341+4*200)<2000
    assert 10000*(1+21**2)*E(F("35.6"))<10**24
    # t>=64: small alpha, eta, 1-e, Taylor remainders
    assert g(F(4))>F(".07")
    assert eta(64)<F(1,10**19)
    b = F(4*1006*eta(64), F(".07")**2)
    assert b<F(1,10**13) and b*64**4<F(1,10**6)
    assert b*64+eta(64)<F(1,10**12) and 2*b*64**2+eta(64)<F(1,10**10)
    print('PASS complex strip, cancellation and large t enclosures')
def arcs():
    # default small disc
    assert (1-F(5,9))*F("2.25") == 1
    assert F("2.25")+4==F("6.25")
    assert E(F("2.5"))<13
    assert F("1.31")**2*F(".59")>1
    assert (F("6.25")+8+F("1.31")*(8+F("8.5")))*F(5,9)<60
    # use t R<=2.5, so t/2 in the preceding inequality costs at most 1.25
    assert (F("6.25")+F("1.31")*F("8.5"))*F(5,9)+F("1.25")*F("2.31")<60
    assert 13*5*F("1.31")*E(F("14.5")*F(5,9))<10**6
    # extended disc, R<=1/2
    assert 1/F(".6")<F("1.3")**2
    assert (6+32+F("1.3")*(32+8))/2<60
    assert F("1.3")/F(".84")*E(F(4)+7)<10**6
    # default narrow chart, R=1/6
    assert F(".65")/(1-expneg(F(".65")*5/6))<F("1.6")
    assert 9*expneg(F("7.5"))/(1-expneg(F("7.5")))<F(".006")
    assert F(14,6)+F("1.6")**2/36+F(".012")/6<F("2.5")
    assert (F("1.6")+8+(8+F("1.606"))*F("1.31"))/6<5
    assert 2*F("1.31")*E(F("1.606")/6+F("5.2")/6)<9
    assert 9*(1+E(5)/2+F(1,2))*36<40000
    # bridge chart R<=1/3 and (t-1.5)*R<=2.55
    assert F(".27")/(1-expneg(F(".18")))<F("1.8")
    a=8*expneg(F(16,3))/(1-expneg(F(16,3)))
    assert a<F(".04")
    assert F("2.55")-F(".42")/3+F("1.8")**2/9<F("2.8")
    assert F("1.8")**2*F(".33")>1
    assert (F("1.8")+8+(8+F("1.84"))*F("1.8"))/3<10
    assert F("1.8")/F(".4")*E(F("1.84")/3+F("5.6")/3)<100
    assert 100*(1+E(10))*36<10**8
    def sin(x):return sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(10))
    def cos(x):return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(10))
    assert sin(F("2.5"))>F(".59") and sin(F("2.8"))>F(".33") and cos(F("1.25"))>F(".2")
    print('PASS Taylor discs, amplitude bounds')
def total(A,n,rho,r,H,c,b,goal):
    # Certified errors, using lower estimates for omega and exponents.
    assert A*(rho-1/rho)/2<1 and A*(rho+1/rho)/2<21
    assert A*A*H**2<9*r
    assert (F("1.25331413")**2 <
        (16*atan(F(1,5))[0]-4*atan(F(1,239))[1])/2)
    assert (F("1.25331415")**2 >
        (16*atan(F(1,5))[1]-4*atan(F(1,239))[0])/2)
    gl=4*A*10**25/(rho-1)*rho**(1-2*n)
    w=omega(H)
    assert w>F(".30")
    assert 4*w/F(22,7)**2>b
    if H<4:assert w*(1-H**2/24)**2>c
    # remaining real-line integrals
    u=1+c*A*A/r
    a=F(r-1,2)
    # replace a by floor(a) to take an upper bound
    a=F(a.numerator//a.denominator)
    j=r*r/(2*c*c)*u**(1-int(a))*(u-1+1/(a-1))/(a-2)
    small=250000*(1+F(1,A*A))*j/A
    big=F("4.1")*r*sqrt_upper(r)*(1+b)**(-((r-3)//2))/((r-3)*b)
    g=F(".30")/2
    gauss=129*expneg(g*A*A)*(A*A+1/g)/(2*g*A)
    assert gl+small+big+gauss<goal,(gl,small,big,gauss)
    print('PASS',n,'nodes; individual upper bounds in units 1e-10',
          *(-(-v*10**10//1) for v in (gl,small,big,gauss)))
def main():
    fallback()
    strip()
    arcs()
    total(12,512,F("1.085"),160,F(2),F(".5"),F(".29"),F(".000008"))
    total(20,848,F("1.05"),800,F(4),F(".12"),F(".12"),F(".10"))
    total(12,512,F("1.085"),96,F(".26"),F(".9"),F(".39"),F(".00004"))
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main()
