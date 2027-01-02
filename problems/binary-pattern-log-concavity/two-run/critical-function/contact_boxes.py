"""Interval Newton refinement of the two nondegenerate limiting contacts."""
from functools import lru_cache
from fractions import Fraction as F
import critical100 as cc
import edge_contacts as ec

def small_jet(k,X,Y,dims):
    # All partial derivatives with a common scale W^24
    f=cc.primary(4)
    h={}
    for t in dims:
        q=f
        for a,m in enumerate(t):
            for _ in range(m):q=cc.diff(q,a)
        lo=hi=0
        for (x,y,v),b in q.items():
            if v:continue
            c=b*ec.W**(24-x-y)
            l,r=ec.scale(c,(X[0]**x*Y[0]**y,X[1]**x*Y[1]**y))
            lo+=l;hi+=r
        h[t]=lo,hi
    return h

def ratbox(a,b,d):
    # floor/ceiling of d*a/b, even with a negative interval denominator
    assert b[0]*b[1]>0
    return min(x*d//y for x in a for y in b),max(-(-x*d//y) for x in a for y in b)

@lru_cache(None)
def refine(precision,k=114):
    # Refine the known box about F=Fu=0 by the integral Jacobian.
    # Restores edge_contacts.W even on error. No floats are used.
    if k in ec.CENTERS:
        unit=10**52
        x,y=(int(F(s)*unit) for s in ec.CENTERS[k])
        X=(x-10**14,x+10**14);Y=(y-1000,y+1000)
        jet=ec.jet
    elif k==3:
        unit=cc.SCALE
        X=tuple(int(x*unit) for x in cc.X0)
        Y=tuple(int(y*unit) for y in cc.Y0)
        jet=small_jet
    else:raise ValueError(k)
    a=(1,0,0);b=(0,1,0);c=(2,0,0);d=(1,1,0);v=(0,0,1)
    old=ec.W
    def sub(q,r):return ec.add(q,ec.scale(-1,r))
    try:
        while max(X[1]-X[0],Y[1]-Y[0])*10**precision>unit:
            ec.W=unit
            m=(X[1]+X[0])//2;n=(Y[1]+Y[0])//2
            h=jet(k,ec.point(m),ec.point(n),[ec.Z,a])
            f=jet(k,X,Y,[ec.Z,a,b,c,d])
            determinant=sub(ec.mul(f[a],f[d]),ec.mul(f[b],f[c]))
            q=ec.mul
            new=min(unit*unit,10**(precision+18))
            dx=ratbox(sub(q(h[ec.Z],f[d]),q(h[a],f[b])),determinant,new)
            dy=ratbox(sub(q(h[a],f[a]),q(h[ec.Z],f[c])),determinant,new)
            B=m*(new//unit)-dx[1],m*(new//unit)-dx[0]
            T=n*(new//unit)-dy[1],n*(new//unit)-dy[0]
            assert B[0]<=B[1] and T[0]<=T[1]
            assert max(B[1]-B[0],T[1]-T[0])<(new//unit)*max(X[1]-X[0],Y[1]-Y[0])//2
            X,Y,unit=B,T,new
        ec.W=unit
        j=jet(k,X,Y,[ec.Z,a,b,c,d,v,(1,0,1)])
        a1=ratbox(ec.scale(-1,j[v]),j[b],unit)
        beta=ratbox(sub(ec.mul(j[d],j[v]),ec.mul(j[1,0,1],j[b])),ec.mul(j[c],j[b]),unit)
        beta=tuple(t-unit//2 for t in beta)
        return tuple(tuple(F(t,unit) for t in u) for u in (X,Y,a1,beta))
    finally:ec.W=old
