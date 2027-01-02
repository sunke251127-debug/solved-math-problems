"""Exact intervals for the direction-I speed, curvature and onset coefficients."""
from tie_jets import (equation,tprod,O,ONE,add,Z,scale,quotient,times,D,show,M)
from edge_contacts import W,CENTERS,point
from fractions import Fraction as Q

def ratio(num,den):
    assert den[O][0]>0
    R={}
    for j in range(3):
        for h in range(j+1):
            for b in range(j-h+1):
                t=j-h-b,b,h
                v=num.get(t,Z)
                for a,c in R.items():
                    r=tuple(x-y for x,y in zip(t,a))
                    if r in den:v=add(v,scale(-1,times(c,den[r])))
                R[t]=quotient(v,den[O])
    return R

def constants(k):
    a,b,c,l,r=equation(k,True)
    V=ratio(tprod(a,c),tprod(b,b))
    T=ratio(l,r)
    G={t:scale(-k-1,v) for t,v in V.items()}
    R={t:scale(-k-1,v) for t,v in T.items()}
    for f in G,R:f[O]=add(f[O],scale(k+1,ONE))
    assert add(G[O],scale(-1,R[O]))[0]<=0<=add(G[O],scale(-1,R[O]))[1]
    assert G[1,0,0][0]<=0<=G[1,0,0][1]
    A=add(R[0,1,0],scale(-1,G[0,1,0]))
    B=scale(-1,G[0,1,0])
    cur=G[2,0,0]
    assert min(A[0],cur[0])>0
    L=quotient(cur,A)
    du=quotient(scale(-1,G[1,1,0]),scale(2,cur))
    print("Column",k)
    for x,val in [("G",G[O]),("A",A),("B",B),("curvature",L),("dU/dlambda",du)]:
        show(x,val)
    if k!=3:
        y=int(Q(CENTERS[k][1])*W)
        Y=((y-1000)*D//W,-(-(y+1000)*D//W))
        sigma=quotient(times(scale(2,Y),B),A)
        assert sigma[0]>2*Y[1]>0 and B[0]>A[1] and du[1]<0
        show("layer spacing",sigma)
        other=quotient(times(scale(2,Y),add(B,scale(-1,A))),A)
        show("excess over 2lambda",other)
    return G,R
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    for k in [3,114,116]:constants(k)
    print("PASS local motion coefficients")
