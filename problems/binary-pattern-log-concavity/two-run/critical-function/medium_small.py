"""Rational side conditions in the large-tilt estimate and long-strip proof."""
from fractions import Fraction as Q
from math import factorial
from envelope_tails import sqrt_upper

def expneg(x):
    x=Q(x)
    return 1/sum(x**j/factorial(j) for j in range(281))
def expup(x):
    x=Q(x)
    assert 0<=x<=1
    return sum(x**j/factorial(j) for j in range(10))+Q(2,factorial(10))*x**10
def short():
    p,k,T=2623,100,10**20
    assert (Q(208,100)*(k+1)+Q(1,4))*94<200*k
    assert (2-Q(2,k))*94>=186
    # small perturbations throughout |tau|<=1/10, h>=180
    m=Q(9,10)-Q(4,p)
    assert 180*m>2 and expneg(180*m)<Q(1,10**65)
    assert 73*180**2*expneg(180*m)*(Q(112,100)/(1-Q(1,10**60)))**2<Q(1,10**60)
    assert expup(Q(1,10))-1<Q(12,100)
    assert 2*Q(12,88)+Q(1,10**48)<Q(4,10)
    # three counts increasing from the boundary
    assert 73*186**2*expneg((1-Q(5,p))*186)<Q(1,10**73)
    assert 2*2*T<Q(10**73,2)
    assert Q(56,10**73)*(2*T)**2*sqrt_upper(Q(2*T))<Q(1,10**20)
    # 1-R0 >= (8k+6)/((2k+2)(2k+3))
    assert (8*k+6)*k>Q(195,100)*(2*k+2)*(2*k+3)
    assert 8>Q(195,100)*4 and 16*k+6>Q(195,100)*(8*k+10)
    # near the true critical point
    a=Q(1,10**4)
    u=Q(24,10**10)
    assert Q(400)/(1-10*a)<500
    assert 1-Q(1,10**39)-500*a>Q(94,100)
    assert 10/(Q(1,10)-a)<101
    assert expup(Q(500*24**3,10**10)+Q(24**2,10**40))-1<Q(8,10000)
    assert 101*u < Q(1,10**6)
    # bound for cosh(L)-1+2*tau^2 after division by tau^2
    c=Q(21,10)
    assert 2+Q(1,10**40)+a+500*a*a<c
    delta=(2+c)*(Q(1,10**40)+u*Q(11,10))/2 + c**4*u*u
    assert delta+(delta+2)/T<Q(1,10**6)
    assert Q(1,1000)*3+Q(2,10**6)<Q(1,100)
    # integral tails, using exp(-q a^2)/(2qa), and integration by parts
    q=Q(94,100);b=24
    A=expneg(q*b*b)
    J=A/(2*q*b)
    assert 10*(J+10*(b*A+J)/(2*q))<Q(1,10**10)
    # for omega>a*sqrt(K) the bound decreases, use e^x>=x^8/8!
    t=Q(T,10**8)
    assert 18*10**20*Q(factorial(8),10**6)/(Q(18,100)*t)**8<Q(1,10**10)
    print("PASS short: p>=2623, k>=100, n/k<=p/94, K split at 10^20")
def middle():
    # binomial approximation k=12..239, n/k <= p/17
    h=Q(22*17,12)
    assert h>31
    q=73*h*h*expneg(h*(1-Q(2,2623)))
    assert q<Q(3,10**9)
    assert 8*27*2*241*q<Q(4,10**4)
    assert 241*expneg(h)<Q(4,10**4)
    assert (1-Q(17,10*239))*(1+Q(4,10**4))**2/(1-Q(4,10**4))**2<Q(240,241)
    for k in range(12,240):
        assert Q((2*k+1)*2*k,(2*k+2)*(2*k+3))<1-Q(17,10*k)
        assert Q(k,18)+Q(k+1,2623)<Q(k,17)
    for d in range(6,482):
        a=[1,0,0,0]
        for i in range(1+d%2,d,2):
            for j in range(3,0,-1):a[j]+=a[j-1]*i*i
        assert Q(a[3]*factorial(d-6),64*factorial(d))<Q(d+1,24)**3
    print("PASS middle: sparse-score edge and sixth derivative coefficients")
def long():
    v=Q(1,2623)
    c=Q(1399,1000)
    e=expup(Q(3,4))
    ch=sum(Q(3,4)**j/factorial(j) for j in range(0,10,2))+2*Q(3,4)**10/factorial(10)
    assert ch/6+v*v*e<Q(2,9) and ch/12<Q(1,9)
    assert 1/c<Q(3,4) and Q(1,9)/(1-1/(18*c*c))<Q(1,8)
    assert 1/(8*c*c)<Q(2,25)
    assert Q(23,25)/2/e>Q(21,100) and Q(21,100)/(1+3*v)-Q(1,10)>Q(1,10)
    assert (1+v)*e<3 and 3*v*e*e<Q(6,1000)
    assert (Q(1,2)+Q(3,2)*v)*Q(2,5)<1-Q(10,13)
    C=Q(3,4)
    delta=Q(23,25)*(Q(1,2)-C/3+C*C/8-C**3/30)
    assert delta/(1+3*v)-Q(1,10)>Q(17,100)
    assert Q(13,10)*4*73*v*expup(Q(52,100)*200*v)<Q(17,100)
    assert 73<Q(89,100)/(1-Q(89,100))**2
    assert (1+Q(89,100))/(1-Q(89,100)**201)<2
    assert Q(89,100)*expup(Q(52,100)*v)<Q(9,10)
    assert Q(13,10)*200*201*v*4*Q(9,10)**200<Q(17,100)
    print("PASS long: p>=2623, lambda<=73, u>=5r/2+4")
if __name__=="__main__":short();middle();long()
