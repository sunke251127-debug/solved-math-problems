"""An interval proof that the normalized second correction crosses at most once.
Uses only integer products, divisions with outward rounding and the chain rule.
See 06-second.md for the definitions and the infinite last box.
"""
from dataclasses import dataclass
from second import Box,box,D
from math import factorial
from functools import lru_cache

ONE=box(1)
ZERO=box(0)
def hull(a,b):
    return Box(box(a).lo,box(b).hi)

def positive(x):return x.lo>0

# A Laurent enclosure stores a box times v^n. On the finite panels v=1.
# On the unbounded panel 0<v<=1/10 stands for 1/u. A negative exponent is
# allowed in intermediate results. The two final bounds are regular at 0.
V=ONE
@dataclass(slots=True)
class Laurent:
    b:Box
    n:int=0
    def __neg__(self): return Laurent(-self.b,self.n)
    def __add__(self,v):
        v=lift(v)
        if self.b==ZERO:return v
        if v.b==ZERO:return self
        if v.n<self.n:return v+self
        return Laurent(self.b+v.b*(V**(v.n-self.n)),self.n)
    __radd__=__add__
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return v+(-self)
    def __mul__(self,v):
        v=lift(v)
        return Laurent(self.b*v.b,self.n+v.n)
    __rmul__=__mul__
    def __truediv__(self,v):
        v=lift(v)
        return Laurent(self.b/v.b,self.n-v.n)
    def bound(self):
        assert self.n>=0
        return self.b*(V**self.n)

def lift(a):
    return a if isinstance(a,Laurent) else Laurent(box(a))

@dataclass(slots=True)
class Jet:
    f:Laurent
    u:Laurent
    w:Laurent
    def __neg__(self):return Jet(-self.f,-self.u,-self.w)
    def __add__(self,b):
        b=const(b)
        return Jet(self.f+b.f,self.u+b.u,self.w+b.w)
    __radd__=__add__
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return b+(-self)
    def __mul__(self,b):
        b=const(b)
        return Jet(self.f*b.f,self.u*b.f+self.f*b.u,self.w*b.f+self.f*b.w)
    __rmul__=__mul__
    def __truediv__(self,b):
        b=const(b)
        v=self.f/b.f
        return Jet(v,(self.u-v*b.u)/b.f,(self.w-v*b.w)/b.f)
    def __pow__(self,n):
        assert n>=1
        return self if n==1 else self*(self**(n-1))

def const(y):
    return y if isinstance(y,Jet) else Jet(lift(y),lift(0),lift(0))

def evaluate(w0,c0,cw,T0,H0,a0):
    a=const(a0)
    w=Jet(w0,lift(0),lift(1))
    c=Jet(c0,1-(w0*c0)*(w0*c0),cw)
    T=Jet(T0,H0,lift(0))
    H=Jet(H0,-2*T0*H0,lift(0))
    X=w*c
    A=1-X**2
    g=1-X**2*T**2
    M=c/T-X**2
    E=c*(H*(1-2*w*X*T)-w**2*T**2*A)/(T*g)
    d=2*X**2-(4*c*T*A+2*(1+w**2)*c**2*H)/g
    R=c*(T*A+c*H)/g
    def h(v):
        z=1+v*X*T
        r=(1+v*w)*c
        return r*(T+v*X)*A/z+r**2*H*A/(z**2)-2*X**2*A
    dh=(1-w)*h(-1)-(1+w)*h(1)
    K=(M/2-E/2-a*w/4-(E-8*w)*d/24-a*dh/8-a*w*(1-w**2)*R**2/4)/(1-w)+3*X**2/4+3*a*w*c**2/4
    den=1-a.f*E.w
    if not positive(den.bound()):return den.bound(),ZERO
    slope=K.u+K.w*a.f*E.u/den
    return den.bound(),slope.bound()

@lru_cache(None)
def tanh_interval(i,d):
    # e^(2i/d)=(e^(i/(16d)))^32. Argument in [0,1] on the finite panels.
    t=box(i)/(16*d)
    assert t.hi<=D
    a=ONE
    v=ONE
    for j in range(1,42):
        v=v*t/j
        a=a+v
    # The omitted positive tail is below twice the first omitted term.
    a=Box(a.lo,(a+v*t*2/42).hi)**32
    return (a-1)/(a+1)

def panel(i,d):
    global V
    V=ONE
    u=hull(box(i)/d,box(i+1)/d)
    T=hull(tanh_interval(i,d),tanh_interval(i+1,d))
    H=1-T*T
    # At a root L*w=E, L>=2, X<1/4 and T>=tanh(2)>0.96.
    # Thus w<=0.6*u*H and also w<=1/32.
    w=Box(0,min((ONE/32).hi,(3*u*H/5).hi))
    c=hull(u*(1-(u*w)**2/3),u)
    cw=hull(-2*w*u**3/3,0)
    return evaluate(lift(w),lift(c),lift(cw),lift(T),lift(H),hull(0,ONE/2))

def tail():
    global V
    V=hull(0,ONE/10)
    # 4 u^4 exp(-2u) < 1/10000 at u>=10.
    assert sum(20**k*(factorial(40)//factorial(k))
               for k in range(41))>400000000*factorial(40)
    H=Laurent(hull(0,ONE/10000),4)
    T=lift(hull(ONE-ONE/10**8,ONE))
    w=Laurent(hull(0,3*ONE/50000),3)
    c=Laurent(hull(ONE-ONE/10**10,ONE),-1)
    cw=lift(hull(-ONE/25000,0))
    return evaluate(w,c,cw,T,H,hull(0,ONE/2))

def certify(i,d):
    b,j=panel(i,d)
    if b.lo>0 and j.lo>0:return 1,b.lo,j.lo
    assert d<512,('panel',i,d,b.lo/D,j.lo/D)
    x,y=certify(2*i,2*d),certify(2*i+1,2*d)
    return x[0]+y[0],min(x[1],y[1]),min(x[2],y[2])

if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    p,q=tail()
    print('tail lower bounds x 1000',1000*p.lo//D,1000*q.lo//D,flush=True)
    assert p.lo>0 and q.lo>0
    checks=[certify(i,1) for i in range(2,10)]
    print('finite panels',sum(t[0] for t in checks),'lower bounds x 1000',
          1000*min(t[1] for t in checks)//D,1000*min(t[2] for t in checks)//D)
