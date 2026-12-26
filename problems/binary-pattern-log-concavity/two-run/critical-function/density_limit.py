"""Interval jets at the limiting density contact. Integer endpoints, scale 10^80."""
from math import factorial, isqrt
from itertools import product
from fractions import Fraction as Q
W=10**80
D=2
class I:
    __slots__="l","h"
    def __init__(self,a,b=None):
        if b is None:
            if isinstance(a,I):self.l,self.h=a.l,a.h
            else:self.l,self.h=(W*a)//1,-((-W*a)//1)
        else:self.l,self.h=a,b
        assert self.l<=self.h
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,g):
        if isinstance(g,J):return NotImplemented
        g=I(g)
        return I(self.l+g.l,self.h+g.h)
    __radd__=__add__
    def __sub__(self,g):return self+(-g)
    def __rsub__(self,g):return -self+g
    def __mul__(self,g):
        if isinstance(g,J):return NotImplemented
        g=I(g)
        a=[x*y for x in (self.l,self.h) for y in (g.l,g.h)]
        return I(min(a)//W,-((-max(a))//W))
    __rmul__=__mul__
    def inverse(self):
        assert self.l*self.h>0
        return I(W*W//self.h,-((-W*W)//self.l))
    def __truediv__(self,g):return self*I(g).inverse()
    def __rtruediv__(self,g):return g*self.inverse()
    def sqrt(self):
        assert self.l>0
        return I(isqrt(self.l*W),isqrt(self.h*W)+1)
    def __pow__(self,n):
        if n<0:return self.inverse()**(-n)
        if not n:return I(1)
        q=self**(n//2)
        return q*q*(self if n%2 else 1)
    def __abs__(self):return I(0,max(self.h,-self.l))
    def expminus(self):
        assert self.l>0 and self.h<13*W
        # Tail of exp(x) bounded by twice term 171.
        s=I(1)
        for i in range(170,0,-1):s=1+self*s/i
        t=2*13**171*W//factorial(171)+1
        return (s+I(0,t)).inverse()
    def check(self,name,d=20):
        w=10**(80-d)
        l=self.l//w;h=-((-self.h)//w)
        assert h-l<=3
        print(name,l,h,"units 1e-%d"%d)
O=(0,0,0)
H=(1,0,0)
L=(0,1,0)
V=(0,0,1)
class J:
    def __init__(self,a,axis=None):
        if isinstance(a,dict):self.c=a
        elif isinstance(a,J):self.c=a.c
        else:self.c={O:I(a)}
        if axis:self.c[axis]=I(1)
    def __getitem__(self,t):return self.c.get(t,I(0))
    def __add__(self,g):
        g=J(g)
        return J({k:self[k]+g[k] for k in self.c.keys()|g.c.keys()})
    __radd__=__add__
    def __neg__(self):return J({k:-x for k,x in self.c.items()})
    def __sub__(self,g):return self+(-g)
    def __rsub__(self,g):return -self+g
    def __mul__(self,g):
        g=J(g);d={}
        for a,u in self.c.items():
            for b,v in g.c.items():
                c=tuple(x+y for x,y in zip(a,b))
                if sum(c)<=D:d[c]=d.get(c,I(0))+u*v
        return J(d)
    __rmul__=__mul__
    def nil(self):return J({k:c for k,c in self.c.items() if k!=O})
    def inverse(self):
        b=self[O].inverse()
        h=-self.nil()*b
        return sum((h**i for i in range(D+1)),J(0))*b
    def __truediv__(self,g):
        if not isinstance(g,J):return self*I(g).inverse()
        return self*g.inverse()
    def __rtruediv__(self,g):return g*self.inverse()
    def __pow__(self,n):
        if n==0:return J(1)
        if n==1:return self
        a=self**(n//2)
        return a*a*(self if n%2 else 1)
    def invsqrt(self):
        a=self[O]
        h=self.nil()/a
        s=J(1);b=Q(1)
        for i in range(1,D+1):
            b*=Q(1-2*i,2*i);s=s+h**i*b
        return s/a.sqrt()
    def expminus(self):
        h=-self.nil()
        return sum((h**i/factorial(i) for i in range(D+1)),J(0))*self[O].expminus()

def profile(y,z):
    h,b,v=J(y,H),J(z,L),J(0,V)
    x=1-h*v
    R=sum((h**(i+1)*v**i/(i+1) for i in range(D+1)),J(0)).expminus()
    Y=R/(1-R)**2
    a=1-h*R/(1-R)
    B=h/2-a
    e=(1+4*b*h**2*Y/x**2).invsqrt()
    M=1+a+B*(1-e)
    N=x+e*(x-h**2*Y)+B**2*e*(1-e**2)
    return M**2-N,M/h,N/h**2,e

def contact():
    x=I(Q("12.01131067514473986481647942176261722231215583525988980307189754058"))
    y=I(Q("72.86858424092458557360661830273047619246051648371927488273452688067"))
    h=x+I(-10**41,10**41);z=y+I(-10**32,10**32)
    f,m,w,e=profile(h,z)
    assert f[2,0,0].l>0 and f[L].h<0
    assert profile(I(h.l,h.l),z)[0][H].h<0
    assert profile(I(h.h,h.h),z)[0][H].l>0
    g=profile(x,I(z.l,z.l))[0]
    assert (g[O]-abs(g[H])*abs(h-x)).l>0
    assert profile(x,I(z.h,z.h))[0][O].h<0
    A=-f[V]/f[L]
    B=-(f[1,0,1]+f[1,1,0]*A)/(2*f[2,0,0])
    C=-(f[0,0,2]+A*f[0,1,1]+A**2*f[0,2,0]-f[2,0,0]*B**2)/f[L]
    h.check("h0",35);z.check("lambda",44)
    A.check("linear");B.check("h1");C.check("constant")
    m[O].check("normalized mean")
    e[O].check("spectral ratio parameter")
    return h,z,f,m,w,e

def large_cutoff():
    h,z,f,m,w,e=contact()
    a=(1+e)/2
    g=2*a[2,0,0]/a[O]-(a[H]/a[O])**2
    N=w[O]*h**2
    C=-(f[2,0,0]/N+g)/w[O]
    t=f[L]/N
    tail=(1+C)/t
    slope=-f[V]/f[L]
    second=-(f[0,0,2]+slope*f[0,1,1]+slope**2*f[0,2,0]
             -(f[1,0,1]+f[1,1,0]*slope)**2/(4*f[2,0,0]))/f[L]
    for name,x in [("C1",C),("C2=C3",C+1-1/N),("C4",C+1-2/N),
                   ("H_lambda",t),("tail",tail),("k_over_p",tail/slope),
                   ("k_over_p2",tail/second),("H_yy/2",f[2,0,0]/N/w[O]**2)]:
        x.check(name,20)
    assert C.h < -W and (C+1-2/N).l > -W and t.h<0 and tail.l>0

if __name__=="__main__":large_cutoff()
