"""Unbounded-column blocks for the weight cap 131. See 02-third.md."""
import regular as reg
from smooth95 import derivative
from range131 import init,start,CAP
BASE={
    3:(1,56,10),
    5:(11,11,15),6:(8,8,15),7:(7,7,14),8:(6,6,12),
    9:(6,6,9),10:(6,6,5),11:(5,5,2),
    **{p:(5,5,0) for p in range(12,15)},
    15:(4,5,0),
    **{p:(4,4,0) for p in range(16,28)},
    **{p:(3,4,0) for p in range(28,31)},
    **{p:(3,3,0) for p in range(31,64)}
}
def configure():
    init()
    reg.CAP=CAP
    reg.block.cache_clear()
def verify(p):
    configure()
    H,M,a=BASE[p]
    R=start(p)
    b=20
    assert 2*H<=R-2 and 0<=a<=b and 2<=M
    count=0
    for m in range(H,2*H):
        count+=reg.tensor(p,m,0,False,a,b)
        for l in range(m+1):derivative(p,m,l,a,b)
    for odd in (0,1):
        count+=reg.tensor(p,M,odd,True,a,b)
        print("marked",p,M,odd,count,flush=True)
    total=0
    for i in range(2,2*(H+M)):
        for e in (0,1):
            if not e and i>=2*H:continue
            total+=reg.single(p,i,e,max(i,R-1),a,b,i>=R-1)
    print("verified",p,"tensor",count,"direct",total,flush=True)
    return count,total
def main(n=1):
    assert set(BASE)==set(range(3,64))-{4}
    if n==1:counts=list(map(verify,BASE))
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=n) as pool:counts=list(pool.map(verify,BASE))
    print("PASS tensor",sum(c for c,x in counts),"direct",sum(x for c,x in counts))
if __name__=="__main__":
    import sys
    if not __debug__:raise SystemExit("use assertions")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 1)
