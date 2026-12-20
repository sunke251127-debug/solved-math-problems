"""Integer and rational bounds for the high columns of the single-cutoff recovery theorem."""
from math import comb
from fractions import Fraction as F
from functools import lru_cache
def f(s):return F(str(s))
@lru_cache(None)
def expl(t):
    assert 0<=t<=200
    s=u=F(1)
    for i in range(1,401):
        u=u*t/i
        s+=u
    return s
def alpha(t):
    return t/(expl(t)-1)
def eta(t):
    q=alpha(t)
    return q*(t+q)
@lru_cache(None)
def c(z):
    a,b=1,1
    for _ in range(2,116):a,b=b,b+z*a
    return F(116,117)*(F(116*z**114,b*b)-F(1,z))
def linear():
    # D115 < 683/500 - lambda/400. Clear 117*2000*C115^2.
    v=[comb(115-i,i) for i in range(58)]
    w=[0]*115
    for i,x in enumerate(v):
        for j,y in enumerate(v):w[i+j]+=x*y
    p=[(4*683*117-116*2000)*x for x in w]+[2000*116**2]
    for j,x in enumerate(w):p[j+1]-=5*117*x
    h=[sum(x*comb(i,j)*200**(i-j) for i,x in enumerate(p) if i>=j) for j in range(116)]
    assert min(h)>0
    assert c(400)>f(.001026) and c(5000)*5000>100 and c(2400000)>f(.033)
    assert F(241,240)*(F(127,10**4)+f(4.001)/240)<f(.03)
    # B=1-32/r, B^2(1+100/(r+1))>=1.
    assert F(240-32,240)**2*(1+F(100,241))>1
    assert 100*F(208,240)**2*F(240,241)>64
    print("PASS reference chord, 116 positive coefficients after translation, three c checks")
def tilted():
    # r e<=4 OR r e^2<=1/16.
    t=f(13.1)
    p=381288
    assert eta(t)/(1-t/p)**2 < (1-F(1,3600))*F(15,40000)
    assert (1-F(1,3600))*(1-t/p)**2>f(.9996)
    assert t/p<f(.000035)
    assert (1-t/p)*p/(t+alpha(t))>29000
    assert (1+F(1,29000))**2*f(1.0012)<f(1.0015)
    assert F(2,239)/f(1.23)<f(.083)**2
    assert f(1.23)*(1-f(.000035)-f(.083))**2>1
    assert f(1.23)*f(1.001)**2/2<f(.62)
    # m_- m_+ / m_0^2 <=s/(s+1)/(1-.62/(s-1))^2.
    # 1 - (s+1)^(-1) over 1 - 1.24/(s-1) <= 1.0012 for s>=240.
    assert (f(1.24)-F(239,241))/(239-f(1.24))<f(.0012)
    a=f(.35)
    count=0
    worst=F(100)
    while a<t:
        b=min(t,a+F(1,2))
        # Round once outwards to avoid unwieldy fractions in the tests.
        d=10**10
        L=F((f(.9996)/(4*eta(a))*d).__floor__(),d)
        B=F(((b/2-1+alpha(b))*d).__ceil__(),d)
        E=f(1.23)*((f(.752)+f(1.017)*B)**2+(1+2*B**2)*f(5.017))/478
        assert E<1
        C=f(1.0015)/(1-E)**2
        for Y0,Y1 in ((0,4),(4,16)):
            z=L*57600//Y1
            assert z>=400
            A=c(z)*L*57600/241
            for Y in [Y0,Y1]:
                bound=(C-1)*Y+C*f(1.001)/(1+F(Y,6))**2
                assert A>bound,(a,b,Y,A,bound)
                worst=min(worst,A/bound)
                count+=1
        a=b
    print("PASS conditional kernel, exact rational endpoint checks",count,
          "minimum ratio >",worst*10**6//1,"/ 10^6")
def large():
    p=381288
    assert 4*F(p,p-2)**2<f(4.00005)
    assert (f(.26)*239)**15/1307674368000>10**12*240
    assert 72*16000<F(1,10**5)*10**12
    assert (1+2/F(239))*54<55 and (1+2/F(240))**2*4<f(4.1)
    assert F((p-3)**4,p**4)*(1+F((p-4)*239,5*(p-2)*61))>f(1.77)
    assert f(4.1)*(1+f(.751)*24/f(1.77))<47
    # Uniform trellis of the complex integration rule.
    rad=f(1.085)
    for width,t in [(12,22),(6,40),(3,80),(F(3,2),128)]:
        h=width*(rad-1/rad)/2
        assert h<1
        m=f(1.001)/f(.93)+t/2
        V=F(2)/f(.93)**2+f(.385)*t*t/4
        assert h*h*V/2<24
        assert h*m<=15
    assert 3*62000/expl(F(62)-1)<f(1e-17)
    A,r,mu,C,C1=12,240,119,f(.95),f(.39)
    z=1+C*A*A/r
    t1=5000000*(1+F(1,A*A))/A*r*r*z**(1-mu)/(2*C*C*(mu-2))*(z-1+F(1,mu-1))
    t2=f(4.1)*r*16/((r-3)*C1)*(1+C1)**(-118)
    gauss=2200*(A*A+F(20,9))/f(.9)/A/expl(f(.45)*A*A)
    quad=4*A*10**24*rad**(-1023)/(rad-1)
    assert t1+t2+gauss+quad<f(.000008)
    assert expl(f(51.2)-F(128,p))>10**18*128**2
    assert 16*128**6/expl(f(.5)*128)<f(1e-6)
    assert 128**3/expl(f(.5)*128)<f(1e-16)
    print("PASS pair factors, Fourier tails, ellipses, very large t")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    linear();tilted();large()
