"""Newton order-ideal blocks at cap 435, for p=6..179."""
import order354 as R
from params435 import CAP,CUTOFF,init,params,start
from concurrent.futures import ProcessPoolExecutor
import sys
def job(p):
    init()
    R.D=4*CAP
    H,B,a=params(p)
    assert R.R.C==1000 and 2*H<=start(p)-2 and 0<=a<=100 and H>=3 and B>=4 and B%2==0
    for m in range(H,2*H+H%2):
        f=R.test(p,m,2*CAP,a)
        if f:return p,"regular",m,f
    print("regular",p,H,flush=True)
    for m in [B,B+1]:
        bound=2*CAP+(4*CAP+m-3)//(m-2)
        for odd in (0,1):
            f=R.test(p,m,bound,a,odd,True)
            if f:return p,"marked",m,odd,f
    print("pass",p,H,B,a,flush=True)
def verified(p):
    v=job(p)
    if v:print("FAIL",v,flush=True)
    return v
if __name__=="__main__":
    if not __debug__:raise SystemExit('use assertions')
    ps=list(map(int,sys.argv[2:])) if len(sys.argv)>2 else list(range(6,CUTOFF))
    with ProcessPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:
        ans=[t for t in pool.map(verified,ps) if t]
    if ans:raise AssertionError(ans)
    print("PASS 435 blocks",len(ps))
