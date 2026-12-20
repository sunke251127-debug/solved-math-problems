"""Geometric bidegrees and uniqueness of the eliminated length in two adjacent charts."""
from math import comb
from column_value import pmul
from zeta_branch import Q,gcd,evaluate
from functools import lru_cache
def trim(a):
    while a and not a[-1]:a.pop()
    return a
def common(a,b):
    return gcd(a[:],b[:])
def value(a,x):
    t=0
    for u in reversed(a):t=(t*x+u)%Q
    return t
@lru_cache(None)
def rows(k,p,h):
    # Polynomial variable T. The rows at (p,T+h) as arrays ordered by z and T.
    cap=1 if k==3 else 24
    out=[[[0]*(2*i) for g in range(cap+1)] for i in range(k,k+3)]
    for t in range(cap+1):
        a=[1]
        for r in range(1,2*k+4):
            a=[x*pow(r,-1,Q)%Q for x in pmul(a,[(h-t*p+1-r)%Q,1])]
            for i in range(k,k+3):
                b=(2*i-1-r)%2
                g=(2*i-1-b-r)//2
                if not 0<=g<=t:continue
                m=comb(i-b-g,g)*comb(i-b-2*g,t-g)*(-1)**(t-g)%Q
                u=out[i-k][g]
                for j,x in enumerate(a):u[j]=(u[j]+m*x)%Q
    return out
def form(k,p,h,z):
    def A(i):
        return sum(comb(i-b-g,g)*pow(p,i-b-2*g,Q)*pow(z,g,Q)
             for b in range(2 if k==3 else 1) for g in range((i-b)//2+1))%Q
    x,y,w=([value(c,z) for c in zip(*r)] for r in rows(k,p,h))
    if k==3:
        u=3*A(3)*A(5)
        v=4*A(4)**2
    else:
        c=(k+1)*(k+3)
        u=(c-k-2)*A(k+1)**2+(k+2)**2*pow(z,k+1,Q)
        v=c*A(k+1)**2
    return trim([(u*s-v*t)%Q for s,t in zip(pmul(y,y),pmul(x,w))])
def run(k,p,cases):
    E=4*k+2
    for P in (p,p+1):
        f=form(k,P,0,0)
        g=form(k,P,0,1)
        print('content test',k,P,'degrees',len(f)-1,len(g)-1,'gcd',len(common(f,g))-1)
        assert max(len(f),len(g))==E+1 and len(common(f,g))==1
    for h,(n,z,w) in cases.items():
        x=form(k,p,0,z)
        y=form(k,p+1,h,w)
        j,=set(cases)-{h}
        t=form(k,p+1,j,w)
        assert len(x)==len(y)==len(t)==E+1
        assert value(x,n)==value(y,n)==0
        leads=[evaluate(k,P,N,Z)[0][-1] for P,N,Z in [(p,n,z),(p+1,n+h,w)]]
        assert all(leads)
        g=common(x,y);b=common(x,t)
        print('k,p,N,h,z,w',k,p,n,h,z,w,'leads',leads,'gcd degrees',len(g)-1,len(b)-1,flush=True)
        assert len(g)==2 and len(b)==1 and value(g,n)==0
    d=6 if k==3 else k+49
    print('d,e,de,2de',d,E,d*E,2*d*E)
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    run(3,51,{1:(252,312,275),2:(252,312,455)})
    run(114,51,{24:(370,287,279),25:(370,287,274)})
    run(116,51,{24:(367,496,123),25:(369,143,343)})
    print('PASS full length degree, no content, birational recovery, two distinct branches')
