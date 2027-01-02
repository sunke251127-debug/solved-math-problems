"""Absolute forward errors for the short saddle sums in two_saddle_sample.hpp."""
from decimal import Decimal as D, localcontext
from math import factorial

u=D(2)**(-64) * D("1.000001")
def bb(a):
    return a if isinstance(a,B) else B(a)
class B:
    def __init__(self,x,r=0):
        self.x=abs(D(x))
        self.r=D(r)
    def __repr__(self):return '%.3g(%.5g)'%(self.x,self.r)
    def cap(self,y):
        return B(min(y,self.x),self.r)
    def __add__(a,b):
        b=bb(b)
        r=a.r+b.r
        return B(a.x+b.x,r+u*(a.x+b.x+r))
    __sub__=__rsub__=__radd__=__add__
    def __neg__(a):return a
    def __mul__(a,b):
        real=not isinstance(b,B)
        b=bb(b)
        r=a.r*(b.x+b.r)+a.x*b.r
        return B(a.x*b.x,r+(2 if real else 6)*u*(a.x*b.x+r))
    __rmul__=__mul__
    def __truediv__(a,b):
        assert b>=1
        return B(a.x/b,(a.r+u*(a.x+a.r))/b)
    def inv(a,d):
        assert 10000*a.r<d
        return B(D(1)/d,(a.r/d+15*u)*D("1.001")/d)
    def sq(a):
        return a*a

def exp2(x,T):
    # |x|<=14 and exp(Re x)<=T
    assert x.x<14
    v=x/32
    w=B(D(1)/factorial(19),25*u/factorial(19))
    for j in range(16,-1,-1):
        z=D(1)/factorial(j+2)
        w=w*v+B(z,25*u*z)
    w=B(D(".5")*T,w.r+2*(x.x/32)**18/factorial(20))
    for i in range(5):
        c=(1+v*w).cap(T)
        w=(D(".5")*w+D(".25")*c.sq()).cap(D(".5")*T)
        v=2*v
    return w

def expz(x,amp):
    n=1
    while x.x>D(".34")*n:n*=2
    assert n<=16384
    # relative error in evaluating exp at the rounded x
    return B(amp,amp*(D("1.002")*x.r+280*n*u))

def ell(x,m): # |x/(2+x)|<=m
    a=(2+x).inv(2-x.x)
    w=(x*a).cap(m);b=2*w*a.sq()
    y=w.sq()
    s=B(D(1)/43,u/43)
    for i in range(19,-1,-1):
        s=B(D(1)/(2*i+3),u/(2*i+3))+y*s
    v=a-b*s
    return B(v.x,v.r+D("1e-19"))

def point(h,j):
    t,H,e,q=B(D("16.25")),B(D(".30")),B(D(".95")),B(D(".107")*j/16)
    h=B(h,u*h)
    hh=h.sq()
    d=expz(t,D(".000017"))
    al=(t*d*(1-d).inv(D(".9999"))).cap(D(".000184"))
    a=[]
    p=B(1);G=1+H/2
    for i in range(1,11):
        p=p*H.sq()
        x=4/(2*i*D("6.28")**(2*i))
        a.append(p*B(x,5*u*x))
        G=G+2*i*a[-1]
    G=B(D("1.16"),G.r+D("1e-27"))
    b=(t/2-G+al).cap(D("7.13"))
    w=2*H*((G-H)*(1-d)).inv(D(".85"))
    z=q*h
    assert z.x<D(".616")
    B0=ell(z,z.x/2)
    W=U=B(0)
    for i in range(1,21):
        W=W+U
        U=1+(1-z).cap(D("1.18"))*U
        if i%2==0:B0=B0-a[i//2-1]*W
    B0=B(D(".51"),B0.r+D("1e-22"))
    Tlog1=G+z*B0
    T1=(Tlog1*(1+z*Tlog1*exp2(z*Tlog1,1))).cap(D("1.16"))
    T=(1+z*T1).cap(1)
    y=t*z
    E=exp2(y,1)
    c1=(al*(1+y*E)).cap(D(".000184"))
    C0=(1+z*c1).cap(D("1.00012"))
    C=(-al*t*E-c1.sq()*ell(z*c1,D(".001"))).cap(D(".0016"))
    Qinv=(T*C0).inv(D(".85"))
    Z1=(b-z*(B0+C)).cap(D("7.5"))
    Y2=4*Z1.sq()*exp2(2*z*Z1,1+z.x**2)-2*(B0+C)
    Y1=(2*b+z*Y2).cap(21 if j==1 else min(21,D("2.39")*j/(z.x*(j-1))))
    Y=(z*Y1).cap(D("2.39"))
    f=(1-e*e).cap(D(".36"))
    a=1+f*Y
    r=(1-D(".36")*Y.x).sqrt()
    S=B(a.x.sqrt(),a.r/(D("1.99")*r)+30*u)
    V=(1+S).inv(1+r)
    B1=(1-e).cap(D(".2"))*Y1*V
    L=(1-e).cap(D(".2"))*(Y2-b*f*Y1*V)*V-B1.sq()*ell((z*B1).cap(D(".35")),D(".23"))
    Phi=2*B0+C+L
    phi=hh*Phi
    amp=(-D("1.07" if z.x<D(".18") else ".70")*h.x**2).exp()
    P=expz(phi,amp)*S.inv(r)
    alpha=(1+z*B1).cap(D("1.35"))
    d=T1*(1+T)+T.sq()*(c1+C0*B1)
    Rinv=(1+z*d).inv(D(".85")**2*(D(".8")+r)/D("1.95"))
    c=(hh*D(".5"))*d.sq()*Rinv
    l=h*D(".5")*d*(1+Rinv)
    un=P*alpha
    de=(w*e*(1+e+w*e).inv(D("1.8"))).cap(D(".3"))
    mark=P*(alpha+de*(Qinv-alpha))
    A=mark*T
    A=B(max(A.x,(un*T.sq()).x),max(A.r,(un*T.sq()).r))

    return (A,A*c,A*l)
def model():
    s=[B(D(".5")),B(0),B(0)]
    for j in range(1,70):
        values=[point(D(j)/12,i) for i in range(1,17)]
        s=[a+B(max(x.x for x in col),max(x.r for x in col))
           for a,col in zip(s,zip(*values),strict=True)]
    limits=[D("1e-14"),D("5e-13"),D("1e-13")]
    for name,z,goal in zip("ICS",s,limits,strict=True):
        assert (z/12).r+D("1e-16") < goal
        print("PASS",name,"node absolute error <",goal)


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    with localcontext() as ctx:
        ctx.prec=50
        model()
