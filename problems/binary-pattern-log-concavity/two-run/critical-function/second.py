"""Outward-rounded fixed point arithmetic for the second critical coefficient.
Works with integer m, even when writing down the column polynomial is infeasible.
"""
from dataclasses import dataclass
from sys import argv

D=10**155

def up(a,b):return -((-a)//b)

@dataclass(frozen=True,slots=True)
class Box:
    lo:int
    hi:int
    def __post_init__(self):
        assert type(self.lo)==type(self.hi)==int and self.lo<=self.hi
    def __neg__(self):return Box(-self.hi,-self.lo)
    def __add__(self,b):
        b=box(b)
        return Box(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return b+(-self)
    def __mul__(self,b):
        if type(b)==int:
            return Box(self.lo*b,self.hi*b) if b>=0 else Box(self.hi*b,self.lo*b)
        a,c=self.lo,self.hi
        d,f=b.lo,b.hi
        v=(a*d,a*f,c*d,c*f)
        return Box(min(v)//D,up(max(v),D))
    __rmul__=__mul__
    def __truediv__(self,b):
        if type(b)==int and b>0:return Box(self.lo//b,up(self.hi,b))
        b=box(b)
        assert b.lo>0
        return self*Box(D*D//b.hi,up(D*D,b.lo))
    def __rtruediv__(self,b):return box(b)/self
    def __pow__(self,n):
        assert type(n)==int and n>=0
        a,p=self,box(1)
        while n:
            if n&1:p=p*a
            n//=2
            if n:a=a*a
        return p

def box(x):
    if type(x)==int:return Box(x*D,x*D)
    assert isinstance(x,Box)
    return x

def terms(p,m,x,with_second=False):
    assert m%2==0 and m>p+1
    r=(1-x)/(1+x)
    y=r**(m-1)
    d=box(p+1)
    coeff=box(0)
    for l,w in [(m-1,-1),(m,2),(m+1,-1)]:
        q=(1-y)/(1+y) if l%2 else (1+y)/(1-y)
        M=l*x*q-x*x
        d-=w*l*M/2
        if with_second:
            dM=l*x*(1-x*x)*q+l*l*x*x*(1-q*q)-2*x*x*(1-x*x)
            v=(p*p-1)*M/12+dM/4
            b=(l*(l-1)*v-l*((l-1)*(p+1)+M)**2/4-box(l*(l*l-1))/12)/2
            coeff+=w*b
        y=y*r
    return d,coeff

def certify(p,m):
    # d is strictly increasing in x. The initial left endpoint is read as a limit.
    a,b=0,D//4
    assert terms(p,m,Box(b,b))[0].lo>0
    for _ in range(310):
        t=(a+b)//2
        v=terms(p,m,Box(t,t))[0]
        if v.lo>0:b=t
        elif v.hi<0:a=t
        else:break
    assert a>0 and terms(p,m,Box(a,a))[0].hi<0
    assert terms(p,m,Box(b,b))[0].lo>0
    v,c=terms(p,m,Box(a,b),True)
    assert v.lo<=0<=v.hi
    assert c.lo>0 or c.hi<0,(p,m,'increase D')
    return c

def change(p):
    """Find adjacent opposite signs. No global monotonicity assumption needed."""
    a=(p+1)//2+1
    assert certify(p,2*a).lo>0
    b=2*a
    while certify(p,2*b).lo>0:a,b=b,2*b
    while a+1<b:
        c=(a+b)//2
        if certify(p,2*c).lo>0:a=c
        else:b=c
    assert b==a+1
    return 2*a,2*b

def display(p,a,b):
    c=certify(p,a);d=certify(p,b)
    assert a+2==b and c.lo>0 and d.hi<0
    print(p,a-1,b-1,(c.lo*10**6//D,up(c.hi*10**6,D)),(d.lo*10**6//D,up(d.hi*10**6,D)),flush=True)

PAIRS=[(1,10),(2,58),(3,690),(4,16316),(5,763870),(6,70853396),(7,12989809344),
       (8,4695489495450),(9,3339767870837686),(10,4666665800444690744)]

if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    if len(argv)>1:
        for p in map(int,argv[1:]):display(p,*change(p))
    else:
        for p,a in PAIRS:display(p,a,a+2)
