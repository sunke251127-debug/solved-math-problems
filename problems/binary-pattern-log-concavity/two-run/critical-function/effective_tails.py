"""Rational verification of constants and all four tail losses for the finite lattice, r>=240."""
from fractions import Fraction as Q
from math import factorial

def expneg(x):
    """Strict upper bound by reciprocating the first 121 positive Taylor terms."""
    x=Q(x)
    return 1/sum(x**k/factorial(k) for k in range(121))
def sqrt_upper(x,k=10000000):
    from math import isqrt
    return Q(isqrt(int(x*k*k))+1,k)
def atan(x):
    s=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(16))
    return s,s+x**33/33
def main():
    a=Q(3,10)
    H=Q(53,100000)
    omega=1-H**2
    assert Q(200,381288)<H
    c0=Q(99998,100000)
    assert omega*(1-(5*H)**2/6)**2>c0
    assert 4*omega/Q(22,7)**2>Q(2,5)
    drift=H/((1-H/2)*(1-expneg(Q(2,5))))
    assert drift<Q(2,1000)
    assert (Q(91,100)+drift/Q(34,100))/(1-drift/Q(34,100))<Q(93,100)
    assert Q(93,100)*Q(91,100)**(240-1)<Q(911,1000)**240
    b=Q(23,5)
    r=240
    assert b*b<r*a*a
    assert Q(12533,10000)**2 < (16*atan(Q(1,5))[0]-4*atan(Q(1,239))[1])/2
    assert Q(12534,10000)**2 > (16*atan(Q(1,5))[1]-4*atan(Q(1,239))[0])/2
    assert Q(1,4)-2*Q(119,1000)-Q(119,1000)/r>0
    assert Q(1,4)-2*Q(609,1000)-Q(609,1000)/r+Q(r,r+1)>0
    # log(1+a^2)/(2a^2) >= 1/(2+a^2)
    assert c0/(2+c0*a*a)+Q(294,1000)>Q(76,100)
    assert c0/(2+c0*a*a)>Q(47,100)
    t=10
    z=Q(73)
    Y=expneg(t)/(1-expneg(t))**2
    assert t*t*Y<Q(5,1000)
    assert 4*z*t*t*Y/(1-H/2)**2<Q(133,100)
    assert Q(654,1000)**2*(1+Q(133,100))<1
    assert Q(654,1000)*Q(45,100)>Q(294,1000)
    assert omega+Q(654,1000)*(omega-Q(5,1000))>Q(165,100)
    assert 2*(1+H)+z*t**3*Y/(1-H/2)**2<6
    assert (c0-Q(5,1000))/(2*(1+a*a))>Q(45,100)
    # Small-arc and far-field constants
    assert 15*(1+Q(1,2*r))<Q(1504,100)
    assert (1+Q(5,1000)*10**2)/(1+Q(2,5)*10**2)<(1-Q(45,100)*a**2)**2
    def gaussian(p,A,B):
        exp=expneg(p*b*b)
        j=exp/(2*b*p)
        return A*j+B*(b*exp+j)/(2*p)
    for fast in (False,True):
        p=Q(76 if fast else 47,100)
        # int_0^infty e^(-p x^2) dx < 1.3
        assert Q(12534,10000)**2 < 2*p*Q(13,10)**2
        e1=3*r*(1+Q(101,100)*(1+sqrt_upper(Q(100,12)))/2)*Q(911,1000)**r*Q(13,10)
        e2=3*gaussian(p,Q(1,2),Q(1504,100))
        # outer arc: first integrate y from .3 to 10, then use the global sine bound
        e3=2*(2*r+Q(1,2))*sqrt_upper(Q(r))/(r-3)*(
            sqrt_upper((1+c0*a*a)**(3-r),10**15)/(a*c0)
            +sqrt_upper(Q(41)**(3-r),10**50)/4)
        if fast:e3*=expneg(Q(294,1000)*a*a*(r-2))
        e4=gaussian(Q(165,200) if fast else c0/2,Q(1,2),Q(187,10))
        values=e1,e2,e3,e4
        bounds=([1,15,15,3] if fast else [1,11140,7750,2350])
        print("actual upper bounds in micro-units",[int(x*10**6)+1 for x in values]);assert all(x<Q(y,10**6) for x,y in zip(values,bounds))
        assert sum(bounds)<(50 if fast else 25000)
        print("t>=10" if fast else "t<10","micro-units",bounds,sum(bounds))
    print("PASS all constants")
if __name__=="__main__":main()
