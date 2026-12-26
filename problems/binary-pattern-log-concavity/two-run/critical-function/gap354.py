"""p=4 rows 157..184, prior to the p=4 smoothing cutoff 185."""
from range354 import init,base,Poly,rows,fast,direct,positive,start
def verify(i):
    init()
    e,sh,d=base.CASES[i]
    lo=start(4)
    upper=184
    assert lo==157
    if Poly:
        it=rows(4,e,sh,d,upper+1)
        for j in range(lo-1):next(it)
        a,b=next(it),next(it)
    total=0
    for r in range(lo,upper+1):
        s=r-sh+d
        if Poly:
            c=next(it)
            raw,tail=fast(4,r,s,e,a,b,c)
            a,b=b,c
        else:raw,tail=direct(4,r,s,e)
        assert len(tail)==2*s+1 and not any(tail[-1])
        for j,v in enumerate(raw+tail):
            assert positive(v,2*r-1,j<=len(raw)),(i,r,s,j)
        total+=2*r*(len(raw)+len(tail))
        if r%7==0:print("progress",i,r,flush=True)
    print("PASS",i,total,flush=True)
    return total
if __name__=="__main__":
    from concurrent.futures import ProcessPoolExecutor
    import sys
    if not __debug__:raise SystemExit("use assertions")
    print("arithmetic","FLINT" if Poly else "Python",flush=True)
    with ProcessPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:
        print("PASS all p4 157..184",sum(pool.map(verify,range(4))))
