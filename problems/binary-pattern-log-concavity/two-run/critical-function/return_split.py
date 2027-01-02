"""Local sign brackets in the p=55 row for the predicted odd splitting.
Every reported pair of signs is checked with integers. The selected centers
are test cases, not global certificates at these particular cutoffs.
"""
from decimal import Decimal as D, localcontext
from return_audit import coefficients
from return_model import density, solve

def data():
    def eq(t,l):
        a=density(55,l.exp(),t)
        return [a["H"]-1,a["Ht"]]
    t,l=solve(eq,[D("14"),D("14")],65)
    def at(l):
        t0,=solve(lambda t:[density(55,l.exp(),t)["Ht"]],[t],75)
        return density(55,l.exp(),t0,full=True)
    h=D("1e-26")
    u,v,d=at(l+h),at(l-h),at(l)
    g=(u["H"]-v["H"])/(2*h)
    a=(1+d["C"])/g
    shift=55*(d["dy"]-a*(u["y"]-v["y"])/(2*h))
    b=(2-a*a*(u["H"]+v["H"]-2*d["H"])/(2*h*h)
       +a*(u["C"]-v["C"])/(2*h)-d["E"])/g
    A=d["Hyy"]/(2*55**2)
    assert d["C"]+1+A/4<0
    return l.exp(),g,a,55*d["y"],shift,b,A

def values(rows,z):
    v=[]
    for row in rows:
        S=D(0)
        for c in reversed(row):
            S=S*z+c
        v.append(S)
    return v

def ref_pair(j,p,z,den):
    a,b=1,p
    for i in range(j-1):
        a,b=b,p*(den if i%2==0 else 1)*b+z*a
    return z**j,den*b*b

def sign(k,p,rows,z,den):
    # Equality means either Q_k, or O_k when k is odd and p is specified.
    # The integer row value is scaled to the same degree in all three rows.
    j=k+int(k%2==0)
    if p:
        T,U=ref_pair(j,p,z,den)
        if k%2==0:
            assert (j+1)**3*T<U  # even reference is Q_k
    if not p or k%2==0:
        T,U=0,1
    vals=[]
    for row in rows:
        S=0
        d=1
        for c in reversed(row):
            S=S*z+c*d
            d*=den
        vals.append(S)
    x,y,w=vals
    assert min(x,y,w)>0
    diff=(k+1)*(U+T)*y*y-(k+2)*U*x*w
    return (diff>0)-(diff<0)

def root(k,p,rows,z0):
    def f(z):
        x,y,w=values(rows,z)
        q=(k+1)-(k+2)*x*w/(y*y)
        if k%2 and p:
            t=D(p)/(2*z.sqrt())
            r=(t+(1+t*t).sqrt()).ln()
            v=(-(k+1)*2*r).exp()
            q+=(k+1)*4*v*(1+t*t)/(1-v)**2
        return q
    q=z0
    r=q+D("0.001")
    s=f(q)
    for _ in range(12):
        t=f(r)
        if abs(t)<D("1e-94"):
            break
        q,r,s=r,r-t*(r-q)/(t-s),t
    else:
        raise ArithmeticError((k,p,t))
    den=10**70
    a=int(r*den)
    assert sign(k,p,rows,a,den)==1
    assert sign(k,p,rows,a+1,den)==-1
    return r

def test():
    Z,g,a,y,shift,b,A=data()
    print("p=55",*(f"{u:.13f}" for u in (Z,g,a,y,shift,b,A)),flush=True)
    for k in (700,701,1401,2101):
        center=y*k+shift
        n=int(center.to_integral_value())
        rows=[coefficients(55,n,k+i,1) for i in (-1,0,1)]
        d=max(map(len,rows))
        for row in rows:
            row.extend([0]*(d-len(row)))
        pred=-a/k+(b-A/g*(n-center)**2)/k**2
        bar=root(k,0,rows,Z*pred.exp())
        err=((bar/Z).ln()-pred)*k**3
        assert abs(err)<200
        print(f"k={k} n={n} reference root near {bar:.14f} "
              f"third order residual={err:.8f}",flush=True)
        prior=None
        if k==700:
            # Check both sides of the Q/O change; do not extrapolate in K.
            for p0 in (1,32,33):
                for z0 in (1173181,1173182):
                    w,v=ref_pair(701,p0,z0,1)
                    assert (702**3*w<v)==(p0>=33)
            print("    P<=32 has odd reference, P>=33 uses Q at this bracket",flush=True)
        for p in ([35,45,55] if k%2 else [33,35,55]):
            r=root(k,p,rows,bar)
            if k%2:
                assert bar<r and (prior is None or prior>r)
                prior=r
                x=D(p)/(2*Z.sqrt())
                c=(1+x*x).sqrt()
                sig=(x+c).ln()
                expterm=(-2*(k+1)*sig-a*x/c).exp()
                ratio=(r/bar).ln()/(-4*(k+1)*c*c*expterm/g)
                assert abs(ratio-1)<D(50)/k
                print(f"    P={p} log gap={(r/bar).ln():.12E} "
                      f"ratio={ratio:.10f}")
            else:
                assert int(r*10**70)==int(bar*10**70)  # same exact rational bracket
    print("PASS 32 exact integer signs at rational bracket endpoints; local tests only.")

if __name__=="__main__":
    with localcontext() as c:
        c.prec=115
        test()
