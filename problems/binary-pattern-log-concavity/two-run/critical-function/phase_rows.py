"""Checks for the long branch with original positive integer polynomials.

This file does not use the asymptotic formula to compute a row.  All signs
of row or adjacent-length comparisons are computed exactly.  Decimal is used
only to report accuracy of approximations.  No effective P0,K0 is asserted.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import comb

def tilings(b,p,z):
    """H_i(x) for i=b-3,...,b, using a sliding sum for (x+...+x^p)."""
    older,old=[],[1]
    out={}
    for i in range(1,b+1):
        v=[0]*(p*i+1)
        acc=0
        for j in range(1,len(v)):
            if j<=len(old):
                acc+=old[j-1]
            if j>p:
                acc-=old[j-1-p]
            v[j]=acc
        for j,c in enumerate(older):
            v[j+p]+=z*c
        older,old=old,v
        if i>=b-3:
            out[i]=v
    return out

def row(W,r,s,N,e):
    """[X^N] (H_r + e H_{r-1}) X^s / (1-X)^(s+1)."""
    a=W[r]
    b=W[r-1] if e else ()
    x=N-r
    assert x>=s
    top=comb(x,s)
    acc=0
    for j in range(r,len(a)):
        # prefix has support starting at r-1, accounted for below
        acc+=(a[j]+(b[j] if j<len(b) else 0))*top
        if x==s:
            break
        top=top*(x-s)//x
        x-=1
    if e:
        acc+=b[r-1]*comb(N-r+1,s)
    return acc

directions=((1,1,2),(1,0,1),(0,0,1),(0,0,0))

def ratio(W,b,n,i):
    e,rho,c=directions[i-1]
    a,v,w=[row(W,b-1+j,b-c+j,n-e,e) for j in (-1,0,1)]
    return Q(a*w,v*v)

def terms(p,d,t):
    v=D(1)/p
    x=1-v*t
    tau=-x.ln()*p
    norm=first=second=D(0)
    for i in range(1,p+1):
        a=D('0.5')-i*v
        w=(a*tau).exp()*v
        norm+=w
        first+=w*a
        second+=w*a*a
    H=d*norm
    w=(-H).exp()
    T=2*H*w/(1-w*w)
    E=4*w/(1-w)**2
    B=-(1+t/2)**2/x + t*t*T*(second+v*first)/(x*norm)
    return (1+E).ln(),B,-4*v*(tau/2).exp()*T/norm

def cross(p,d,inv,b):
    assert p%2==0 and b%2==0 and p*b%d==0
    t=D(1)/inv
    J,B,pre=terms(p,d,t)
    W=tilings(b,p,(p*b//d)**2)
    vals=[]
    gs=[]
    for i,(e,rho,c) in enumerate(directions,1):
        n=p*(b-c)*inv+p*(b-1)//2+e
        r=ratio(W,b,n,i)
        g=(b-rho)*(1-r)
        gs.append(g)
        l=(D(r.numerator)/r.denominator).ln()
        vals.append(l)
    assert gs[3]<min(gs[:3])
    i,ii,iii,iv=vals
    # Each line tends to zero for fixed p,d,t as b increases.
    return ((iv-J)*b-B, (ii-iii)*b-pre, (i-ii)*b*b-B, (iii-iv)*b*b-B)

def audit():
    for p,d,inv in ((8,1,10),(16,4,8),(24,8,12)):
        hist=[]
        for b in (32,64,128,256):
            err=cross(p,d,inv,b)
            hist.append(err)
            print("p,d,1/t,b",p,d,inv,b,"beta, prefix, two second-order errors",
                  *(f"{e:.7f}" for e in err),flush=True)
        for col in zip(*hist):
            # No monotonicity is implied by an expansion. Two terms can cancel.
            assert max(b*abs(y) for b,y in zip((32,64,128,256),col))<3
            assert max(b*b*abs(2*v-u) for b,u,v in zip((64,128,256),col,col[1:]))<32
            assert abs(2*col[-1]-col[-2])<D("0.00025")
    print("PASS original tilings, direction IV comparisons and expansion residuals")

if __name__=="__main__":
    with localcontext() as c:
        c.prec=50
        audit()
