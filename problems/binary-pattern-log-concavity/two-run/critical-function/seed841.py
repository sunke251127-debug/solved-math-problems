"""Starting the shortened-length induction. Equal smoothing for both sides."""
from itertools import accumulate
from regular import poly,add,scale
from finite import diff
from params841 import CAP,span,start,params

def seed(p,h,w):
    T=[0]+[1]*span(p)
    U=[0]+[1]*p
    W=add(U,[1])
    V=[0]*p+[1]
    W2=add(poly(U,W),scale(V,w))
    # Rows stripped of their common factor x^h.
    t0=3*p
    N=t0+2*h+1
    def smooth(W):
        assert len(W)<=t0+1
        a=W+[0]*(N-len(W))
        for _ in range(h):a=list(accumulate(a))
        return a
    a,b=smooth(poly(T,W2)),smooth(poly(V,W))
    det=[a[t]*b[t+1]-a[t+1]*b[t] for t in range(N-1)]
    u=diff(det[t0:])
    assert not any(u[2*h-1:])
    assert min(det[:t0]+u)>=0,(p,h,w,next(i for i,x in enumerate(det[:t0]+u) if x<0))
    return len(det)

def main():
    count=0
    for p in range(7,110):
        assert 1<=span(p)<=p-2 and -100<=params(p)[2]<=100
        for z in [0,CAP]:count+=seed(p,start(p),z)
    print("PASS",CAP,"shortened comparison at p=7..109",count)
if __name__=="__main__":
    if not __debug__:raise SystemExit('use assertions')
    main()
