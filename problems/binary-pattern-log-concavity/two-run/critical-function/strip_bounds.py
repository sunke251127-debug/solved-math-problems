"""Rational side conditions in the large-tilt estimate and long-strip proof."""
from fractions import Fraction as Q
from math import factorial
from tail_bounds import sqrt_upper

def expneg(x):
    x=Q(x)
    return 1/sum(x**j/factorial(j) for j in range(281))
def expup(x):
    x=Q(x)
    assert 0<=x<=1
    return sum(x**j/factorial(j) for j in range(10))+Q(2,factorial(10))*x**10

def short_bounds(p, upper, scale, width, height, precision):
    # p is the minimum, width is the denominator of the narrow strip.
    k, T = 100, 10**20
    assert 0 < width and 0 < height and 0 < precision
    assert (scale*(k+1)+Q(1,4))*width<200*k
    assert (2-Q(2,k))*width>=height
    # small perturbations throughout |tau|<=1/10, h>=180
    m=Q(9,10)-Q(4,p)
    assert 180*m>2 and expneg(180*m)<Q(1,10**65)
    slack = 1-Q(1,10**60)
    assert slack > 0
    assert upper*180**2*expneg(180*m)*Q(112,100)**2 < Q(1,10**60)*slack**2
    assert expup(Q(1,10))-1<Q(12,100)
    assert 2*Q(12,88)+Q(1,10**48)<Q(4,10)
    # three counts increasing from the boundary
    assert upper*height**2*expneg((1-Q(5,p))*height)<Q(1,10**precision)
    assert 2*2*T<Q(10**precision,2)
    assert Q(56,10**precision)*(2*T)**2*sqrt_upper(Q(2*T))<Q(1,10**20)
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
    assert q > 0 and b > 0
    J = Q(A, 2*q*b)
    # Compare after multiplying by the positive factor 2*q.
    assert 10*(2*q*J + 10*(b*A+J)) < 2*q*Q(1,10**10)
    # for omega>a*sqrt(K) the bound decreases, use e^x>=x^8/8!
    t=Q(T,10**8)
    assert 18*10**20*Q(factorial(8),10**6) < Q(1,10**10)*(Q(18,100)*t)**8

def long_bounds(v, error):
    c=Q(1399,1000)
    e=expup(Q(3,4))
    ch=sum(Q(3,4)**j/factorial(j) for j in range(0,10,2))+2*Q(3,4)**10/factorial(10)
    assert ch/6+v*v*e<Q(2,9) and ch/12<Q(1,9)
    assert 1/c<Q(3,4) and Q(1,9)/(1-1/(18*c*c))<Q(1,8)
    assert 1/(8*c*c)<Q(2,25)
    assert Q(23,25)/2/e>Q(21,100) and Q(21,100)/(1+3*v)-Q(1,10)>Q(1,10)
    assert (1+v)*e<3 and 3*v*e*e<error
    assert (Q(1,2)+Q(3,2)*v)*Q(2,5)<1-Q(10,13)
