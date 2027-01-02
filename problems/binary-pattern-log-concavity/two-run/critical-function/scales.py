"""Rational intervals for the constants of the odd-column envelope."""
from fractions import Fraction as F
from math import factorial, isqrt

class Interval:
    def __init__(self,l,r=None):
        self.l=F(l)
        self.r=self.l if r is None else F(r)
        assert self.l<=self.r
    def __neg__(self):
        return Interval(-self.r,-self.l)
    def __add__(self,y):
        y=convert(y)
        return Interval(self.l+y.l,self.r+y.r)
    __radd__=__add__
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return y+(-self)
    def __mul__(self,y):
        y=convert(y)
        products=[x*t for x in (self.l,self.r) for t in (y.l,y.r)]
        return Interval(min(products),max(products))
    __rmul__=__mul__
    def inverse(self):
        assert self.l*self.r>0
        return Interval(1/self.r,1/self.l)
    def __truediv__(self,y):return self*convert(y).inverse()
    def __rtruediv__(self,y):return convert(y)*self.inverse()
    def __pow__(self,n):
        assert n>=0 and isinstance(n,int)
        return Interval(1) if n==0 else self*(self**(n-1))
    def sqrt(self,d=10**34):
        assert self.l>=0
        return Interval(F(isqrt(int(self.l*d*d)),d),F(1+isqrt(int(self.r*d*d)),d))
    def bounds(self,digits=15):
        scale=10**digits
        return (self.l*scale).__floor__(),(self.r*scale).__ceil__()

def convert(y):
    return y if isinstance(y,Interval) else Interval(y)

def exp_bound(x,m=68):
    assert 0<=x<=4
    lo=sum(x**j/factorial(j) for j in range(m+1))
    tail=x**(m+1)/factorial(m+1)/(1-x/(m+2))
    return Interval(lo,lo+tail)

def constants():
    n=957504024077268740676501530502
    den=10**30
    l,r=F(n,den),F(n+1,den)
    assert (exp_bound(4*l)*(1-l)-(1+l)).l>0
    assert (exp_bound(4*r)*(1-r)-(1+r)).r<0
    u=Interval(l,r)
    v=(1-u*u).sqrt()
    T=u/(1+v)
    A=2*u*v
    a2=A*(2/u**2-4)
    a3=A*(16/u-12/u**3)
    b=A*(T*T-F(1,3))-2*u*(1-T*T)-T
    b1=(2*A*T-3+4*u*T)*(1-T*T)
    c0=-b/(2*A)-F(1,12)
    c2=-a2/(4*A)
    B=A*A*(b+a2/2)
    J=-(a2*u*B+A**3*(b1+a3/6))/(2*A**3)
    return dict(u=u,A=A,rho=u/A,leading=1/(4*A*A),c0=c0,c2=c2,threshold=J/(2*c2))

if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    for k,x in constants().items():
        print(k,x.bounds(),'units of 1e-15')
