"""Decimal checks of the large-cutoff formulas, not interval bounds.

The equations use derivatives of the logarithm of the generating-function
root.  Neither the asymptotic expansion of H nor the rational stationary
series is used for function evaluation.  See 03-return-integer.md.
"""
from decimal import Decimal as D, getcontext, localcontext
from math import factorial

ZERO = D(0)
ONE = D(1)


class Jet:
    """Ordinary Taylor coefficients in the tilt, starting at degree zero."""

    def __init__(self, a):
        self.a = list(a)

    def __getitem__(self, i):
        return self.a[i] if i < len(self.a) else ZERO

    def __add__(self, b):
        if isinstance(b, Jet):
            return Jet(x+y for x,y in zip(self.a,b.a))
        return Jet([self.a[0]+b] + self.a[1:])

    __radd__ = __add__

    def __neg__(self):
        return Jet(-x for x in self.a)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        if not isinstance(b, Jet):
            return Jet(x*b for x in self.a)
        return Jet(sum(self[i-j]*b[j] for j in range(i+1))
                   for i in range(min(len(self.a),len(b.a))))

    __rmul__ = __mul__

    def __truediv__(self,b):
        if not isinstance(b,Jet):
            return Jet(x/b for x in self.a)
        a = []
        for i in range(min(len(self.a),len(b.a))):
            a.append((self[i]-sum(a[i-j]*b[j] for j in range(1,i+1)))/b[0])
        return Jet(a)

    def __rtruediv__(self,b):
        return (self*0+b)/self

    def diff(self):
        if len(self.a)<2:
            raise ArithmeticError("no derivatives left")
        return Jet(i*x for i,x in enumerate(self.a) if i)

    def exp(self):
        a = [self[0].exp()]
        for i in range(1,len(self.a)):
            a.append(sum(j*self[j]*a[i-j] for j in range(1,i+1))/i)
        return Jet(a)

    def sqrt(self):
        a = [self[0].sqrt()]
        for i in range(1,len(self.a)):
            a.append((self[i]-sum(a[j]*a[i-j] for j in range(1,i)))/(2*a[0]))
        return Jet(a)

    def ln(self):
        return Jet([self[0].ln()]+[u/i for i,u in enumerate((self.diff()/self).a,1)])


def density(p,z,t,direction=1,full=False):
    """Value, tilt and log-p derivatives at fixed z. Also C,E if full."""
    p,z,t = D(p),D(z),D(t)
    v=1/p
    x=Jet([t,ONE]+[ZERO]*(5 if full else 2))
    L=v/((v*x).exp()-1)
    a=(-x).exp()
    U=L*(1-a)
    root=(U*U+4*z*v*v*a).sqrt()
    xi=(root+U)/2
    e=U/root
    R=L*xi
    y=-R.diff()/R
    w=-y.diff()
    H=y*y/w
    Rq=(1+e)*x*(v+L)-2  # d log(R) / d log(p) at fixed t,z
    yq=-Rq.diff()
    wq=-yq.diff()
    Hq=2*y*yq/w-H*wq/w
    ans=dict(H=H[0],Ht=H[1],Hq=Hq[0],y=y[0],w=w[0])
    if not full:
        return ans
    A=L*(xi+v)*(1+e)/2
    if direction==2:
        A=A/xi
    if direction in (3,4):
        A=A*(v*x).exp()/(xi+v)
    if direction==4:
        A=A*L
    ell=A.ln()-(w/y).ln()/2
    def op(f,a):
        return y/w*f.diff()-f*a
    B=op(op(ell,0),1)
    C=H-H*H/2-B
    J=(-A.diff().diff()/(2*A*w)+w.diff()*A.diff()/(2*A*w*w)
       +w.diff().diff()/(8*w*w)-5*w.diff()*w.diff()/(24*w*w*w))
    U2=op(op(J-H/12,1),2)
    E=(H-1)*B-H*H/2+H*H*H/6-U2
    ans.update(Htt=2*H[2],C=C[0],Ct=C[1],E0=E[0],
               E=E[0]-C[1]*C[1]/(4*H[2]),dy=w[0]*C[1]/(2*H[2]),
               Hyy=2*H[2]/(w[0]*w[0]),logAtt=2*A.ln()[2])
    return ans


def long(P,L,u):
    """d_j, odd reference, physical weight, m for h=L+u, m=exp(L)/4."""
    h=L+u
    m=L.exp()/4
    sig=h/(2*m)
    # sinh(sig) without loss when sig is exponentially small
    sh=sig
    term=sig
    i=1
    while True:
        term=term*sig*sig/((i+1)*(i+2))
        if sh+term==sh:
            break
        sh+=term
        i+=2
    x=sh/(1+sh*sh).sqrt()
    q=(-h).exp()
    T=(1-q)/(1+q)
    a=(1-q)*(1-q)/(4*q)
    J=x*(T*(1-x*x)+m*x*4*q/(1+q)**2)/(1-T*T*x*x)
    crit=D(P+1)-m*x*(m/T-x)/(1+(1-x*x)*a)+J
    d=m/(m+1)*(1-m*(1+sh*sh)/a)
    return crit,d,D(P)**2/(4*sh*sh),m


def linear(rows):
    """Pivoting elimination on an augmented square system."""
    n=len(rows)
    for i in range(n):
        j=max(range(i,n),key=lambda k:abs(rows[k][i]))
        rows[i],rows[j]=rows[j],rows[i]
        rows[i]=[x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if j!=i:
                rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    return [r[-1] for r in rows]


def solve(f, x, digits=30):
    """Numerical Newton iteration. Always check the residual separately."""
    eps=ONE.scaleb(-min(24,(getcontext().prec-8)//3))
    tol=ONE.scaleb(-digits)
    for _ in range(20):
        b=f(*x)
        if max(map(abs,b))<tol:
            return x
        jac=[]
        for i in range(len(x)):
            l=x.copy()
            r=x.copy()
            l[i]-=eps
            r[i]+=eps
            jac.append([(a-c)/(2*eps) for a,c in zip(f(*r),f(*l))])
        dx=linear([list(row) for row in zip(*jac,b)])
        x=[a-d for a,d in zip(x,dx)]
    raise ArithmeticError((x,b))


def crossing(P, mode=None, start=None, a=0, digits=32):
    """Real stationary density crossing, or fixed integer p. Optional B_a root."""
    if start is None:
        D0=D(4*P+4)
        T=D0-(8*D0).ln()-1
        L=D(2*P+6)+(D(32*P).ln()+7)/P
        t=T+9
        p=T*T/4+13*T/3
        u=D(4)/L
        x=[L,u,t,p]
    else:
        x=[start[s] for s in ("L","u","t","p")]
    if mode is not None:
        x.pop()
    else:
        assert not a

    def eq(L,u,t,p=mode):
        dlong,d,z,m=long(P,L,u)
        j=density(p,z,t,full=bool(a))
        value=j["H"]-d
        if a:
            value+=j["C"]/(m-a)+j["E"]/(m-a)**2
        res=[dlong,L*value,L*j["Ht"]]
        if mode is None:
            res.append(L*L*j["Hq"])
        return res

    sol=solve(eq,x,digits)
    L,u,t=sol[:3]
    p=D(mode) if mode is not None else sol[3]
    dlong,d,z,m=long(P,L,u)
    j=density(p,z,t,full=True)
    assert max(map(abs,eq(*sol)))<ONE.scaleb(-digits)
    assert j["Htt"]>0 and j["w"]>0 and d>0
    assert abs(j["C"]-(j["H"]-j["H"]**2/2+ONE/2
              -j["H"]*j["logAtt"]/j["w"]-j["Htt"]/(2*j["w"])))<ONE.scaleb(4-digits)
    return dict(L=L,u=u,h=L+u,t=t,p=p,m=m,d=d,z=z,**j)


def check(P, absolute):
    a=crossing(P)
    p,L=a["p"],a["L"]
    ix=int(p)
    f=lambda i: crossing(P,i,a)
    left,lo,hi,right=map(f,range(ix-1,ix+3))
    assert left["L"]>lo["L"]>L and right["L"]>hi["L"]>L
    win=min((lo,hi),key=lambda q:q["L"])
    offset=(win["L"]-L)*L**5
    dist=min(p-ix,ix+1-p)
    approx=2*dist**2
    assert abs(offset-approx)<D(20)/P
    lc=D(2*P+6)+(D(32*P).ln()+7)/P
    err=(L-lc)*P**2/D(P).ln()**2
    assert abs(err)<10
    assert abs(a["C"]+ONE/2)<D(15)/P
    T=8/a["d"]
    assert abs((a["z"]*a["d"]).ln()-T-9+D(161)/(3*T)-D(13735)/(18*T**2)
               +D(6170834)/(405*T**3))<D(5*10**5)/T**4
    assert abs(p-(T*T/4+13*T/3-D(67)/36+D(21301)/(135*T)))<D(4000)/T**2
    print(f"P={P} L={L:.15f} real_p={p:.10f} integer_p={win['p']} "
          f"L^5*gap={offset:.9f} predicted={approx:.9f} C={a['C']:.9f}")
    if absolute:
        digs=int(2*L/D(10).ln())+12
        assert getcontext().prec>=digs+12
        r1,r2=[min((crossing(P,i,a,r,digs) for i in (ix,ix+1)),
                    key=lambda q:q["L"]) for r in (1,2)]
        delta=r1["m"]-r2["m"]
        ratio=2*delta*r1["m"]/r1["L"]
        assert ratio>0 and abs(ratio-1)<D(40)/P
        print(f"  proxy B_a only: M1-M2={delta:.10E} ratio={ratio:.10f} "
              f"nearest even m to M1={int((r1['m']/2).to_integral_value())*2}")


if __name__=="__main__":
    with localcontext() as ctx:
        for P in (30,50,100,200,500,1000,5000,10000):
            ctx.prec=2*P+44 if P<=100 else 74
            check(P,P<=100)
    print("PASS numerical residuals, neighboring modes, corrections. No finite K_sw asserted.")
