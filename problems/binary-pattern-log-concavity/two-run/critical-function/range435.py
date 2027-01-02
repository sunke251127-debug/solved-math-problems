"""Low rows p>=6 at 435. Exact integers. See 02-sixth.md."""
from params435 import init,start,CAP,CUTOFF,core
from range354 import root,strict,margin
from range131 import Poly,base,rows,fast,direct,positive
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor
from sys import argv

E6=[-691815168,-149382144,-10776096,-281952,-1467,5]
CENTERS={14:(4,3,1,20,"370.76513232353255662469"),15:(4,3,1,21,"408.68352152758237924900")}

def extra(key):
    p,r,s,e,n=key
    assert 6<=p<=15
    v=margin(*key,p)
    if key==(6,4,4,0,11):
        w=[-53460*x for x in E6]
        assert v==w+[0]*(len(v)-len(w))
    else:assert strict(v,435),('margin',key)
    if p in CENTERS:
        v=base.residual(r,s,n,p,e)
        i,j,f,t,x=CENTERS[p]
        if key==(p,i,j,f,t):root(v,x)
        else:assert strict(v,int(Q(x))+1),('earlier',key)

def worker(args):
    init()
    p,index=args
    e,sh,d=base.CASES[index]
    lo=max(1+sh,1 if p<=15 else 9)
    last=start(p)-1
    assert lo<=last
    if Poly:
        it=rows(p,e,sh,d,last+1)
        for i in range(lo-1):next(it)
        a,b=next(it),next(it)
    total=0;ex=[]
    for r in range(lo,last+1):
        s=r-sh+d
        if Poly:
            c=next(it)
            u,v=fast(p,r,s,e,a,b,c)
            a,b=b,c
        else:u,v=direct(p,r,s,e)
        assert len(v)==2*s+1 and not any(v[-1])
        for j,f in enumerate(u):
            if not positive(f,2*r-1,True):
                key=(p,r,s,e,r+s-e+j)
                extra(key);ex.append(key)
        for j,f in enumerate(v):assert positive(f,2*r-1,j==0),('tail',p,r,s,e,j)
        if r%40==0:print('progress',p,index,r,flush=True)
        total+=2*r*(len(u)+len(v))
    print("pass",p,index,lo,last,total,len(ex),flush=True)
    return total,ex

def main(jobs):
    init()
    assert CAP==435 and CUTOFF==180 and base.CAP==435
    tasks=[(p,j) for p in range(6,CUTOFF) if start(p)>9 or p<16 for j in range(4)]
    print("arithmetic","FLINT" if Poly else "Python",flush=True)
    with ProcessPoolExecutor(max_workers=jobs) as pool:out=list(pool.map(worker,tasks))
    ex=sorted(u for _,t in out for u in t)
    assert (6,4,4,0,11) in ex
    for p,(r,s,e,N,x) in CENTERS.items():assert (p,r,s,e,N) in ex
    for p in range(6,16):print("exceptions",p,sum(t[0]==p for t in ex))
    print("PASS 435 fixed positions",sum(t for t,_ in out),"extra comparisons",len(ex))
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    main(int(argv[1]) if len(argv)>1 else 1)
