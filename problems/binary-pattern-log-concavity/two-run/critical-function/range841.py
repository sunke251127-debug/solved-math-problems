"""Low rows p>=7 at 841. Exact integers. See 02-seventh.md."""
from params841 import init,start,CAP,CUTOFF,core
from range354 import root,strict,margin
from range131 import Poly,base,rows,fast,direct,positive
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor
from sys import argv

E7=[-8510696777121,-1349954979772,-71525650742,-1373794576,-5219529,8280]
CENTERS={p:(4,3,1,t,z) for p,t,z in [
 (16,22,"457.16134731164559305968"),(17,24,"502.19931050029816711154"),
 (18,25,"549.24121780265657863791"),(19,26,"605.76202679396792038512"),
 (20,28,"654.97709316036456902005"),(21,29,"710.74495648415193311295"),
 (22,31,"773.52220630876922387027"),(23,32,"828.90322371089701219392")]}

def extra(key):
    p,r,s,e,n=key
    assert 7<=p<=23
    v=margin(*key,p)
    if key==(7,4,4,0,12):
        w=[-165*x for x in E7]
        assert v==w+[0]*(len(v)-len(w))
    else:assert strict(v,841),('margin',key)
    if p in CENTERS:
        v=base.residual(r,s,n,p,e)
        i,j,f,t,x=CENTERS[p]
        if key==(p,i,j,f,t):root(v,x)
        else:assert strict(v,int(Q(x))+1),('earlier',key)

def worker(args):
    init()
    p,index=args
    e,sh,d=base.CASES[index]
    lo=max(1+sh,1 if p<=23 else 9)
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
    assert CAP==841 and CUTOFF==240 and base.CAP==841
    tasks=[(p,j) for p in range(7,CUTOFF) if start(p)>9 or p<24 for j in range(4)]
    print("arithmetic","FLINT" if Poly else "Python",flush=True)
    with ProcessPoolExecutor(max_workers=jobs) as pool:out=list(pool.map(worker,tasks))
    ex=sorted(u for _,t in out for u in t)
    assert (7,4,4,0,12) in ex
    for p,(r,s,e,N,x) in CENTERS.items():assert (p,r,s,e,N) in ex
    for p in range(7,24):print("exceptions",p,sum(t[0]==p for t in ex))
    print("PASS 841 fixed positions",sum(t for t,_ in out),"extra comparisons",len(ex))
if __name__=="__main__":
    if not __debug__:raise SystemExit("use assertions")
    main(int(argv[1]) if len(argv)>1 else 1)
