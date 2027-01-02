"""Real tail, interpolation and propagation budgets for the contact model."""
from decimal import Decimal as D, localcontext
from math import prod

def vec(s):
    return list(map(D,s.split()))

def finite_tail():
    # For y>=.18, split r in strips with ratio at most 1.04.
    groups=[vec(s) for s in (
        ".98 .785 .18 .32", ".98 .75 .32 .52", ".98 .72 .52 .8",
        ".96 .62 .8 1.3", ".92 0 1.3 2.2", ".4 0 2.2 4")]
    total=[D(0)]*6
    for j in range(70,361):
        h=D(j)/12
        peaks=[D(0)]*6
        for c,s,a,b in groups:
            L=max(D(88),(h/b)**2)
            U=(h/a)**2
            while L<U:
                R=min(L*D("1.04"),U)
                # The exponential uses a rounded-down integer power.
                pow0=int((L-1+s*(L-2))/2)
                base=D("1.12")/(1+c*h*h/L)**pow0
                p=[base,2*R*base,R.sqrt()*base]
                vals=p+[x*D("2.25")*R*(1+min(b,D(".107")*h)) for x in p]
                peaks=list(map(max,peaks,vals))
                L=R
        # Real h and y<=.18. Cauchy radii in each parameter separately.
        t=80*(-D("1.08")*h*h).exp()
        p=[t,120*t*h*h,50*t*h]
        peaks=list(map(max,peaks,p+[x*200 for x in p]))
        total=[x+b/12 for x,b in zip(total,peaks)]
    upper=vec("1.1e-11 1.9e-9 1e-10 4e-9 6.4e-7 3.4e-8")
    for j,lim in enumerate(upper):
        assert total[j]+(D("1e-14") if j<3 else D("3e-10"))<lim
    print("PASS integral errors",*upper)
    return total

def grid():
    rho=vec("6 1.62 1.1236 2.05")
    n=[30,108,460,115]
    wg=vec("4 3 2 5000000")
    wi=vec("1 1 1 1.3")
    L=vec("4.2 5 6 5.1")
    assert all(2+D(".64")*D(t).ln()<l for t,l in zip(n,L))
    # weighted estimates for R=PI^2-kappa*(2IC-q²C²+S²) and U=I-I0
    u,v=[],[]
    for j in range(4):
        c=D("-.35" if j==3 else ".25")
        h=[D(i)/12 for i in range(70)]
        f=[sum((x**i if i else 1)*(-c*x**2).exp()*80/12 for x in h) for i in range(3)]
        a,b,d=f[0],f[2]*120,f[1]*50
        m=wg[j]*a*a+D("1.02")*(2*a*b+D(".012")*b*b+d*d)
        r=rho[j]
        fac=4*r**(1-n[j])/(r-1)
        v.append(fac*m)
        u.append(fac*(a+wi[j]))
        # Coarser approximation for C and S. q has twice the node count.
        scale=(r.sqrt() if j==2 else r)
        N=(2*n[j] if j==2 else n[j])
        err=2*max(b,d)*scale**(-(N//2))/(scale-1)
        assert err<D(".000004")
    for a,base in [(u,D("2e-6")),(v,D("1e-12"))]:
        bounds=[]
        for j in range(4):
            order=[j]+[i for i in (2,1,0,3) if i!=j]
            total=base*prod(L)
            l=1
            for i in order:
                total+=a[i]*l*(1+2/((rho[j]-1)*n[j]))**(2*(i==j))
                l*=L[i]
            bounds.append(total)
        assert max(bounds)<(D(".0013") if a is u else D("6.5e-10"))
    print("PASS interpolation errors .0013 6.5e-10")
    return v

def transfer():
    # constants for derivatives in the interior t,e box
    z=vec(".024 1.3 .041")
    d=6000*z[0]+108*z[1]/(D("2.625")*D(".42"))+115*z[2]/(D(".075")*D(".49"))
    assert d<410
    floor=D(".29")
    errI=D("1.1e-11")
    errp=D("4e-9")
    imax=D(".67")
    assert D("1.3e-3")*d+z[0]*D(".011")/D(".15")+z[1]*D(".13")/D("2.625")+z[2]*D(".27")/D(".075")<1
    # c,l on the grid model. positivity G is not needed here.
    cmax=D("4.1")/floor
    lmax=(D("1.9")+2*cmax+D(".012")*cmax*cmax).sqrt()
    assert cmax<15 and lmax<6
    gap=D("6.5e-10")/floor**2
    gapD=gap*(d+2/floor)
    def ratio(a,x,y):
        b=(x+a*errI)/floor
        deriv=(D("1700")+a)/floor
        db=(y+deriv*errI+a*errp+2*b)/floor
        return b,db,deriv
    dc,dcD,dca=ratio(15,D("1.9e-9"),D("6.4e-7"))
    ds,dsD,dsa=ratio(6,D("1e-10"),D("3.4e-8"))
    val=gap+D("2.03")*(D("1.2")*dc+7*ds)
    der=gapD+D("2.03")*(D("1.2")*dcD+D(".012")*dca*dc+7*dsD+dsa*ds)
    assert val<D("3.4e-8") and der<D("2.5e-5")
    print("PASS G abs < 3.4e-8, interior log-weight derivative abs < 2.5e-5")

if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    with localcontext() as ctx:
        ctx.prec=42
        grid()
        finite_tail()
        transfer()
