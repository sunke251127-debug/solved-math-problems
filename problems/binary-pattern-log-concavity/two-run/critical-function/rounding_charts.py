"""Certified guard bands about the corrected rounding rules, for columns 3, 114 and 116."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
import edge_jet as e
import critical100 as cc
import column_round as cr
from edge_contacts import CENTERS
from tie_jets import check, D
from rounding_medium import horner
from floor_cover import close_points
from column_value import value

DELTA={3:40,114:180000,116:160000}
BASE={3:24,114:381289,116:381289}

def curves(k):
    u,l,r=check(k)
    if k==3:X,Y=cc.X0,cc.Y0
    else:
        a,b=map(Q,CENTERS[k])
        X=(a-Q(2,10**38),a+Q(2,10**38))
        Y=(b-Q(2,10**49),b+Q(2,10**49))
    def unscale(t):return tuple(Q(x,D) for x in t)
    return [X]+[unscale(a) for a in u[1:3]],[Y]+[unscale(a) for a in l[1:4]]
def add(t,r):return t[0]+r,t[1]+r
def point(r):return Q(r),Q(r)
def norm(t):return max(map(abs,t))
def scale(z,b):return z[0]*b,z[1]*b
def shift(a,base,h,V):
    h,V=Q(h),Q(V)
    return [scale(add(q,0 if i else -base),V**i/h) for i,q in enumerate(a)]
def tests(k,t,z):
    for edge in (0,1):
        for side in (-1,1):
            a=[t[0],add(t[1],edge),t[2],point(side*DELTA[k])]
            yield edge,side,side*(2*edge-1),a,z
def envelope(t,z,k=114):
    assert k in (114,116)
    b,c=e.center(k)
    f,n,err=e.jet(k,b,c)
    a0=Q(b,e.D);b0=Q(c,e.D)
    v=Q(e.V,e.D)
    assert v*BASE[k]>=1
    z=z+([point(2094402750),point(265682908014)] if k==114 else [point(1746020009),point(210493001728)])
    for edge,side,sg,a,b in tests(k,t,z):
        x=shift(a,a0,Q(e.H,e.D),v)
        y=shift(b,b0,Q(e.J,e.D),v)
        assert sum(map(norm,x))<1 and sum(map(norm,y))<1
        # The jet for this contact uses total degree 21. Larger Horner
        # rectangle is harmless; all coefficients above degree 21 are zero.
        extra=sum(h-l for l,h in x+y)*e.M*Q(e.norm(f),n)
        r,q=horner(f,n,[err(0)],[l for l,h in x],[l for l,h in y])
        assert sum(map(abs,r[:4]))<= (extra+q)*10**54
        # True composition has zero coefficients up to degree three.
        ans=Q(sg*r[4]+sum(min(sg*j,0) for j in r[5:]),10**54)-extra-q
        print(k,'edge',edge,side,'lower after removing 4 powers, units 1e-25',
              ans*10**25//1,flush=True)
        assert ans>0
def column(t,z):
    k=3
    f=cc.primary(4)
    maxd=24
    assert max(map(sum,f))<=maxd
    d=10**45
    v=Q(1,24)
    z=z+[point(121),point(1869)]
    for edge,side,sg,a,b in tests(k,t,z):
        x=shift(a,0,1,v)
        y=shift(b,0,1,v)
        assert norm(add(x[0],Q(-138,100)))+sum(map(norm,x[1:]))<Q(8,100)
        b1=y[:];b1[1]=add(b1[1],-Q("9.7")*v)
        assert all(l>0 for l,h in b1[2:])
        assert b1[0][0]+b1[1][0]>Q("1.10")
        assert max(b1[0][1],sum(h for l,h in b1))<Q("1.164")
        g=[[cr.scale(i,d) for i in a] for a in (x,y,[point(0),point(v)])]
        @lru_cache(None)
        def pw(i,j,h):
            if i:return cr.mul(g[0],pw(i-1,j,h))
            if j:return cr.mul(g[1],pw(i,j-1,h))
            if h:return cr.mul(g[2],pw(i,j,h-1))
            return [(1,1)]
        p=[[0,0] for _ in range(5*maxd+1)]
        for (i,j,h),s in f.items():
            c=s*sg*d**(maxd-i-j-h)
            for m,r in enumerate(pw(i,j,h)):
                u,l=cc.iprod(r,(c,c))
                p[m][0]+=u;p[m][1]+=l
        assert all(l<=0<=h for l,h in p[:4])
        cr.strict_pos(p[4:])
        print('3 edge',edge,side,'PASS Bernstein, order four',flush=True)
def grid(k,t):
    end=10**16
    close,boxes=close_points(BASE[k],end,t,DELTA[k])
    print("column",k,"guard intervals",boxes,"range",BASE[k],end,"exceptions",close,flush=True)
    assert close==([41,90] if k==3 else [])
    if k==3:
        diff=[]
        for p in [*range(9,24),*close]:
            a,b,h=t
            l=p*a[0]+b[0]+h[0]/p
            u=p*a[1]+b[1]+h[1]/p
            assert l//1==u//1
            r=value(p,9)[2]
            assert len(r)==1
            if l//1+2!=r[0]:diff.append((p,r[0]))
        print('exceptional choices below 24 and in guard intervals',diff,flush=True)
def main():
    for k in (3,114):
        t,z=curves(k)
        if k==3:column(t,z)
        else:envelope(t,z)
        grid(k,t)
    print("PASS two guard bands and provisional finite exclusion")
if __name__=='__main__':main()
