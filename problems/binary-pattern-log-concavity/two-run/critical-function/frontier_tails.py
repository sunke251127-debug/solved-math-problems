"""Rational verification of constants and all four tail losses for r>=240."""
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
    b=Q(23,5)
    r=240
    assert b*b<r*a*a
    assert Q(12533,10000)**2 < (16*atan(Q(1,5))[0]-4*atan(Q(1,239))[1])/2
    assert Q(12534,10000)**2 > (16*atan(Q(1,5))[1]-4*atan(Q(1,239))[0])/2
    assert Q(1,4)-2*Q(119,1000)-Q(119,1000)/r>0
    assert Q(1,4)-2*Q(609,1000)-Q(609,1000)/r+Q(r,r+1)>0
    # log(1+a^2)/(2a^2) >= 1/(2+a^2)
    assert 1/(2+a*a)+Q(294,1000)>Q(76,100)
    assert 1/(2+a*a)>Q(47,100)
    t=10
    z=Q(729,10)
    Y=expneg(t)/(1-expneg(t))**2
    assert t*t*Y<Q(5,1000)
    assert 4*z*t*t*Y<Q(133,100)
    assert Q(654,1000)**2*(1+Q(133,100))<1
    assert 1+Q(654,1000)*Q(995,1000)>Q(165,100)
    assert 2+z*t**3*Y<6
    assert Q(654,1000)*Q(45,100)>Q(294,1000)
    assert Q(995,1000)/(2*(1+a*a))>Q(45,100)
    # Small-arc and far-field constants
    assert 15*(1+Q(1,2*r))<Q(1504,100)
    t=48
    Y=expneg(t)/(1-expneg(t))**2
    assert max(4*z,1)*t*t*Y < Q(1,10**12)
    for i in range(5):
        assert 4*z*t**(i+2)*Y/factorial(i)<Q(1,10**8)
        assert t**i*Y/factorial(i)<Q(1,10**8)
    assert 2*z*t**2*Y< Q(1,10**12)
    assert t*Y+z*t**3*Y < Q(1,10**6)
    assert t*t*Y*(1+2*z)+z*t**4*Y < Q(1,10**6)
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
        e3=2*(2*r+Q(1,2))*sqrt_upper(Q(r))/((r-3)*a)*sqrt_upper((1+a*a)**(3-r),10**15)
        if fast:e3*=expneg(Q(294,1000)*a*a*(r-1))
        e4=gaussian(Q(165 if fast else 100,200),Q(1,2),18)
        values=e1,e2,e3,e4
        bounds=([1,15,15,2] if fast else [1,11140,7690,2210])
        assert all(x<Q(y,10**6) for x,y in zip(values,bounds))
        assert sum(bounds)<(50 if fast else 25000)
        print("t>=10" if fast else "t<10","micro-units",bounds,sum(bounds))
    print("PASS all constants")
if __name__=="__main__":main()
