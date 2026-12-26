"""Ramification witnesses modulo 521. Taylor coefficients through order 2."""
from math import comb
from functools import lru_cache
from column_value import pmul

Q=521
class T:
    def __init__(self,a,b=0,c=0):self.v=(a%Q,b%Q,c%Q)
    def __add__(self,y):
        if type(y)==int:y=T(y)
        return T(*(a+b for a,b in zip(self.v,y.v)))
    __radd__=__add__
    def __mul__(self,y):
        a,b,c=self.v
        if type(y)==int:return T(a*y,b*y,c*y)
        d,e,f=y.v
        return T(a*d,b*d+a*e,c*d+b*e+a*f)
    __rmul__=__mul__
    def __neg__(self):return -1*self
    def __sub__(self,y):return self+(-y)
    def __pow__(self,n):
        if not n:return T(1)
        a=self**(n//2)
        return a*a*self if n%2 else a*a

def evaluate(k,p,N,z,h=(0,0,0)):
    cap=1 if k==3 else 24
    p,N,z=map(T,(p,N,z),h)
    @lru_cache(None)
    def choose(t,r):
        if not r:return T(1)
        return choose(t,r-1)*(N-t*p-(r-1))*pow(r,-1,Q)
    def A(i):
        return [sum(comb(i-b-g,g)*p**(i-b-2*g) for b in range(2 if k==3 else 1)
                     if i-b>=2*g) for g in range(i//2+1)]
    def B(i):
        return [sum(comb(i-b-g,g)*(-1)**a*comb(i-b-2*g,a)*choose(a+g,2*i-1-b-2*g)
                    for b in range(2) for a in range(cap-g+1)) for g in range(cap+1)]
    x,y,w=map(B,range(k,k+3))
    a=pmul(A(k+1),A(k+1))
    if k==3:
        m=pmul([3],A(3),A(5),y,y)
        t=pmul([4],a,x,w)
    else:
        c=(k+1)*(k+3)
        m=pmul([(c-k-2)*v for v in a]+[T((k+2)**2)],y,y)
        t=pmul([c],a,x,w)
    f=[(m[i] if i<len(m) else T(0))-(t[i] if i<len(t) else T(0))
       for i in range(max(len(m),len(t)))]
    u=T(0)
    for a in reversed(f):u=u*z+a
    return [b.v[0] for b in f],u.v

def gcd(a,b):
    while b:
        while len(a)>=len(b):
            c=a[-1]*pow(b[-1],-1,Q)%Q
            off=len(a)-len(b)
            for i,x in enumerate(b):a[off+i]=(a[off+i]-c*x)%Q
            while a and not a[-1]:a.pop()
        a,b=b,a
    return a
def check(k,p,N,z):
    f,jet=evaluate(k,p,N,z,(0,0,1))
    assert len(f)==(7 if k==3 else k+50) and f[-1]
    assert jet[:2]==(0,0)
    fzz=2*jet[2]%Q
    assert fzz
    g=gcd(f[:],[i*x%Q for i,x in enumerate(f)][1:])
    assert len(g)==2 and (g[0]+z*g[1])%Q==0
    def J(a,b,c):
        t,j=evaluate(k,p,N,z,(a,b,c))
        assert f==t and j[0]==0
        return j[1],2*j[2]%Q
    fp,fpp=J(1,0,0)
    fn,fnn=J(0,1,0)
    assert fn
    a=-fp*pow(fn,-1,Q)%Q
    fzp=(J(1,0,1)[1]-fpp-fzz)*pow(2,-1,Q)%Q
    fzn=(J(0,1,1)[1]-fnn-fzz)*pow(2,-1,Q)%Q
    b=-(fzp+a*fzn)*pow(fzz,-1,Q)%Q
    e,h=J(1,a,b)
    assert e==0 and h
    print('k,p,N,z',k,p,N,z,'Fp,FN,Fzz,Fzp,FzN',fp,fn,fzz,fzp,fzn,
          'a,b,H',a,b,h,'Nsecond',-h*pow(fn,-1,Q)%Q)
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    check(3,306,116,12)
    check(114,51,501,307)
    check(116,278,108,450)
    print('PASS simple double roots with nonzero branch curvature over F_521')
