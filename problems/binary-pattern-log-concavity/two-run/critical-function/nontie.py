"""Exhaust the even m<1024 using exact intervals. Floats select rational trials only."""
from math import tanh, atanh
from concurrent.futures import ProcessPoolExecutor
from sys import argv
import second as S

def estimate(m,L):
    # Use 0<X=tanh(s)<1/4. Evaluate d=L-D(l R_l)/2.
    a,b=0.0,0.25
    for _ in range(50):
        X=(a+b)/2
        T=tanh(m*atanh(X))
        d=L+X/T-(1-T*T)/(1-X*X*T*T)*X/T*(m*m+1-2*m*X*T)
        if d>0:b=X
        else:a=X
    return (a+b)/2

def primary(m,L):
    # The final sign decisions always use integer interval arithmetic.
    p=L-1
    x=round(estimate(m,L)*S.D)
    for rad in [S.D//10**13,S.D//10**11,S.D//10**9]:
        a,b=max(1,x-rad),min(S.D//4,x+rad)
        if a>=b:continue
        if S.terms(p,m,S.Box(a,a))[0].hi>=0:continue
        if S.terms(p,m,S.Box(b,b))[0].lo<=0:continue
        for _ in range(12):
            X=S.Box(a,b)
            c=S.terms(p,m,X,True)[1]
            d=S.terms(p,m+2,X)[0]
            if (c.hi<0 or c.lo>0) and (d.hi<0 or d.lo>0):
                return int(c.hi<0),int(d.hi<0)
            mid=(a+b)//2
            e=S.terms(p,m,S.Box(mid,mid))[0]
            if e.hi<0:a=mid
            elif e.lo>0:b=mid
            else:break
    raise AssertionError((m,L,"increase precision"))

def job(m):
    S.D=10**42
    a=b=0
    for L in range(2,m):
        v,w=primary(m,L)
        a+=v;b+=w
    if m%64==0:print("progress",m,m-2,"pairs",a,b,flush=True)
    return (m-2,a,b)

def main(workers):
    with ProcessPoolExecutor(max_workers=workers) as pool:
        results=list(pool.map(job,range(4,1024,2)))
    tot,neg,ord_neg=map(sum,zip(*results))
    assert tot==510*511
    assert neg==sum((1022-i)//2 for i in [10,58,690])
    print("PASS first/second coefficient nondegeneracy, even m=4..1022,",tot,
          "pairs, negative second",neg,"negative next d",ord_neg)

if __name__=="__main__":
    if not __debug__:raise SystemExit('use assertions')
    main(int(argv[1]) if len(argv)>1 else 1)
