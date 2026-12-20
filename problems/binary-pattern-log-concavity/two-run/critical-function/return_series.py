"""Formal expansion at the optimum of the Ronova interior density.
Only rational arithmetic. Exponentially small terms vanish to every order.
The roles of H and Y are described in 03-density-optimal.md."""
from fractions import Fraction as F
from math import factorial
N=10
class S:
    """Power series in u, truncated after degree N."""
    __slots__=('c',)
    def __init__(self,x):
        self.c=tuple(x) if isinstance(x,(list,tuple)) else (F(x),)+(F(0),)*N
        assert len(self.c)==N+1
    def __getitem__(self,i):return self.c[i]
    def __add__(self,x):
        if isinstance(x,D):return NotImplemented
        b=series(x)
        return S([u+v for u,v in zip(self.c,b.c)])
    __radd__=__add__
    def __neg__(self):return S([-u for u in self.c])
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        if isinstance(x,D):return NotImplemented
        b=series(x)
        q=[F(0)]*(N+1)
        for i,h in enumerate(self.c):
            if h:
                for j in range(N+1-i):
                    if b[j]:q[i+j]+=h*b[j]
        return S(q)
    __rmul__=__mul__
    def inv(self):
        q=[1/self[0]]
        for i in range(1,N+1):
            q.append(-sum(self[j]*q[i-j] for j in range(1,i+1))/self[0])
        return S(q)
    def __truediv__(self,x):
        if isinstance(x,D):return NotImplemented
        return self*series(x).inv()
    def __rtruediv__(self,x):return self.inv()*x
    def shift(self):
        assert self[0]==0
        return S(self.c[1:]+(F(0),))
    def log(self):
        assert self[0]==1
        d=S([(i+1)*self[i+1] for i in range(N)]+[F(0)])/self
        return S([F(0)]+[d[i-1]/i for i in range(1,N+1)])
    def sub(self,x):
        assert x[0]==0
        y=S(0)
        for a in self.c[::-1]:y=y*x+a
        return y
    def add(self,i,x):
        t=list(self.c);t[i]+=x
        return S(t)
def series(x):return x if isinstance(x,S) else S(x)
class D:
    """Value and three partial derivatives, over a power series ring."""
    __slots__=('a','u','y','q')
    def __init__(self,a,u=0,y=0,q=0):
        self.a=series(a);self.u=series(u);self.y=series(y);self.q=series(q)
    def __add__(self,x):
        b=dual(x);return D(self.a+b.a,self.u+b.u,self.y+b.y,self.q+b.q)
    __radd__=__add__
    def __neg__(self):return D(-self.a,-self.u,-self.y,-self.q)
    def __sub__(self,x):return self+(-x)
    def __rsub__(self,x):return -self+x
    def __mul__(self,x):
        b=dual(x);a=self.a
        return D(a*b.a,a*b.u+self.u*b.a,a*b.y+self.y*b.a,a*b.q+self.q*b.a)
    __rmul__=__mul__
    def inv(self):
        u=self.a.inv();r=-u*u
        return D(u,self.u*r,self.y*r,self.q*r)
    def __truediv__(self,x):return self*dual(x).inv()
    def __rtruediv__(self,x):return self.inv()*x
def dual(x):return x if isinstance(x,D) else D(x)
u=S(0).add(1,F(1))
def eval_eq(Y,Q):
    v=D(u,u=1);y=D(Y,y=1);q=D(Q,q=1)
    h=q*v
    a=D(0)
    for i in range(N+1,-1,-1):a=h*a+F(1,factorial(i+1))
    g=1/a;G=g+h;b=F(1,2)-v*G
    j=v*y/b
    M=2*G+y
    W=(2-j)*(v*G*g+b*y*(1-j))
    A=M*M/W
    R=8*g*g*y*(2-j)/(4*b*(1-j)*(1-j)*q*q)
    # Stationarity at fixed log(z)=1/u-log(8u)+log R.
    p=1+u-u*u*R.u/R.a
    t=(A.a+u*A.u)/R.a
    return p*A.y+u*t*R.y,p*A.q.shift()+t*R.q,A.a,R.a
def vec(s,i=0,j=None):
    return ' '.join(str(v) for v in s.c[i:j or N-1])
def opt():
    Y=S(2);Q=S(4)
    for i in range(1,N):
        a,b,_,_=eval_eq(Y,Q)
        assert not any(a.c[:i]) and not any(b.c[:i])
        Y=Y.add(i,-a[i])
        Q=Q.add(i,-a[i]-b[i])
    a,b,A,R=eval_eq(Y,Q)
    assert not any(a.c[:N]) and not any(b.c[:N])
    assert A[0]==8 and A[1]==72 and R[0]==1
    return Y,Q,A,R
def run():
    Y,Q,A,R=opt()
    print('As t grows, coefficients in u=1/t')
    for label,s in [('Y',Y),('theta',Q),('p/t^2',1/Q),('t gamma',A),('log(8 z exp(-t)/t)',R.log())]:
        print(label,vec(s))
    # Invert gamma=8/N. Use d=1/N in the same ring.
    g=u*A/8;u0=u
    for i in range(2,N+1):u0=u0.add(i,-g.sub(u0)[i])
    assert g.sub(u0).c==u.c
    dT=u0.shift().inv()
    tau=(dT-1).shift()
    p=dT*dT/Q.sub(u0)
    Z=tau+dT.log()+R.log().sub(u0)-9
    print('As T=8/gamma grows, coefficients in 1/T')
    print('t-T',vec(tau,0,N-2))
    print('p/T^2',vec(p))
    print('log(z gamma)-T-9',vec(Z,0,N-2))
    assert tau.c[:3]==(9,F(-154,3),F(6500,9))
    assert p.c[:4]==(F(1,4),F(13,3),F(-67,36),F(21301,135))
    assert Z.c[:4]==(0,F(-161,3),F(13735,18),F(-6170834,405))
    assert Y.c[:3]==(2,-28,F(868,3)) and Q.c[:3]==(4,F(8,3),F(-712,9))
    assert A.c[:3]==(8,72,F(712,3)) and R.log()[1]==F(-34,3)
    print('PASS stationary equations up to degree',N-1,'and exact inverse residual')
if __name__=='__main__':
    if not __debug__:raise SystemExit('requires assertions')
    run()
