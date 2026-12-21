"""Real-variable error budgets for the inner saddle box in 21-model.md."""
from decimal import Decimal as D, localcontext
from math import prod
from two_saddle_round import B, u, expz, exp2, ell

def point(h,j):
    t,H,e,q=B(D("21")),B(D(".62")),B(D(".965")),B(D(".073")*j/16)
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
    G=B(D("1.35"),G.r+D("1e-20"))
    b=(t/2-G+al).cap(D("9.4"))
    w=2*H*((G-H)*(1-d)).inv(D(".72"))
    z=q*h
    assert z.x<D(".420")
    B0=ell(z,z.x/2)
    W=U=B(0)
    for i in range(1,21):
        W=W+U
        U=1+(1-z).cap(D("1.086"))*U
        if i%2==0:B0=B0-a[i//2-1]*W
    B0=B(D(".53"),B0.r+D("4e-18"))
    Tlog1=G+z*B0
    T1=(Tlog1*(1+z*Tlog1*exp2(z*Tlog1,1))).cap(D("1.35"))
    T=(1+z*T1).cap(1)
    y=t*z
    E=exp2(y,1)
    c1=(al*(1+y*E)).cap(D(".000184"))
    C0=(1+z*c1).cap(D("1.00012"))
    C=(-al*t*E-c1.sq()*ell(z*c1,D(".001"))).cap(D(".0016"))
    Qinv=(T*C0).inv(D(".85"))
    Z1=(b-z*(B0+C)).cap(D("9.7"))
    Y2=4*Z1.sq()*exp2(2*z*Z1,1+z.x**2)-2*(B0+C)
    Y1=(2*b+z*Y2).cap(24 if j==1 else min(24,D("2.18")*j/(z.x*(j-1))))
    Y=(z*Y1).cap(D("2.18"))
    f=(1-e*e).cap(D(".345"))
    a=1+f*Y
    r=(1-D(".345")*Y.x).sqrt()
    S=B(a.x.sqrt(),a.r/(D("1.99")*r)+30*u)
    V=(1+S).inv(1+r)
    B1=(1-e).cap(D(".19"))*Y1*V
    L=(1-e).cap(D(".19"))*(Y2-b*f*Y1*V)*V-B1.sq()*ell((z*B1).cap(D(".35")),D(".23"))
    Phi=2*B0+C+L
    phi=hh*Phi
    amp=(-D(".75")*h.x**2).exp()
    P=expz(phi,amp)*S.inv(r)
    alpha=(1+z*B1).cap(D("1.35"))
    d=T1*(1+T)+T.sq()*(c1+C0*B1)
    Rinv=(1+z*d).inv(D(".85")**2*(D(".8")+r)/D("1.97"))
    c=(hh*D(".5"))*d.sq()*Rinv
    l=h*D(".5")*d*(1+Rinv)
    un=P*alpha
    de=(w*e*(1+e+w*e).inv(D("1.8"))).cap(D(".87"))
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
    limits=[D("1e-13"),D("4e-12"),D("1e-12")]
    for name,z,goal in zip("ICS",s,limits,strict=True):
        assert (z/12).r+D("1e-16") < goal
        print("PASS",name,"node absolute error <",goal)


def vec(s):
    return list(map(D,s.split()))


def grid():
    rho=vec("3.25 1.4 1.1236 1.5")
    n=[40,142,412,135]
    wg=vec("4 3 3 80000")
    L=vec("4.4 5.2 5.9 5.2")
    assert all(2+D(".64")*D(t).ln()<l for t,l in zip(n,L))
    R=prod(L)*D("2e-11")
    U=prod(L)*D("1.1e-7")
    z=D(1)
    for j in [2,3,0,1]:
        c=vec(".1 .1 .05 -.125")[j]
        h=[D(i)/12 for i in range(70)]
        f=[sum((x**i if i else 1)*(-c*x**2).exp()*80/12 for x in h) for i in range(3)]
        a,b,d=f[0],f[2]*120,f[1]*50
        m=wg[j]*a*a+D("1.02")*(2*a*b+D(".006")*b*b+d*d)
        r=rho[j]
        fac=4*r**(1-n[j])/(r-1)
        R+=fac*m*z
        U+=fac*(a+1)*z
        z*=L[j]
        scale=r.sqrt() if j==2 else r
        N=2*n[j] if j==2 else n[j]
        err=2*max(b,d)*scale**(-(N//2))/(scale-1)
        assert err<D(".0004")
    assert R<D("1.8e-8") and U<D(".00009")
    print("PASS interpolation errors 1.8e-8 .00009")


def tails():
    groups=[vec(s) for s in (
        ".96 .79 .18 .32", ".95 .77 .32 .52", ".94 .72 .52 .8",
        ".91 .62 .8 1.3", ".81 0 1.3 2.2", ".39 0 2.2 4")]
    total=[D(0)]*3
    for j in range(70,361):
        h=D(j)/12
        peaks=[D(0)]*3
        for c,s,a,b in groups:
            L=max(D(192),(h/b)**2)
            U=(h/a)**2
            while L<U:
                R=min(L*D("1.02"),U)
                pow0=int((L-1+s*(L-2))/2)
                base=D("1.12")/(1+c*h*h/L)**pow0
                peaks=list(map(max,peaks,[base,2*R*base,R.sqrt()*base]))
                L=R
        t=4*(-D(".83")*h*h).exp()
        p=[t,45*t*h*h,15*t*h]
        peaks=list(map(max,peaks,p))
        total=[x+b/12 for x,b in zip(total,peaks)]
    upper=vec("2e-12 2e-9 1e-10")
    for j,lim in enumerate(upper):
        assert total[j]+D("1e-14")<lim
    print("PASS integral errors",*upper)


if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    with localcontext() as ctx:
        ctx.prec=50
        model()
        grid()
        tails()
