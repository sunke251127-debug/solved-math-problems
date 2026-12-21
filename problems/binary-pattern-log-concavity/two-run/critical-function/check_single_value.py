"""Independent binomial coefficients and sign checks for both contacts."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from sys import argv
from check_cutoff_value import alternate
from cutoff_value import solve as prior,Root
from single_value import solve,Band
from zeta_value import scaled,cv,interval

def one(t):
    p,k=t
    left,right=solve(p,k,7)
    ch=Band(p,k)
    for a,s in ((left,1),(right,-1)):
        assert len(a.lengths)==1 and 0<a.hi-a.lo<Q(1,10**10)
        n=a.lengths[0]
        rows=ch.stencil(n)
        for i in range(3):
            for j in range(3):
                other=alternate(p,n+i-1,k+j-1)
                assert rows[i][j][:len(other)]==other and not any(rows[i][j][len(other):])
        expr=Root(ch,n,"O").poly()
        assert cv.poly_at(expr,a.lo)*s>0>cv.poly_at(expr,a.hi)*s
        for x in (a.lo,a.hi):
            b,c,d=ch.test(n,x.numerator,x.denominator)
            assert b[0]>0 and d[0]>0 and all(u[0]*c[1]>u[1]*c[0] for u in (b,d))
    assert Q(561,8)*p*p<left.lo<left.hi<Q(175,2)*p*p
    lo, hi = ch.window(-1)
    assert Q(lo,8)*p*p<right.lo<right.hi<Q(hi,8)*p*p
    if k in (114,115):
        r=prior(p,k,7,True)
        assert r.lengths==left.lengths and r.lo<=left.hi and r.hi>=left.lo
    return left,right
def main(jobs):
    p=381289
    for k in (1,86,87):assert solve(p,k)==(None,None)
    items=[(p,k) for k in range(88,116)]+[(10**6,k) for k in (88,92,114,115)]+[(10**18,89)]
    found={}
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for t,pair in zip(items,pool.map(one,items)):
            found[t]=pair
            digits=12
            print("P K",*t,*[v for a in pair for v in (*interval(a.lo/t[0]**2,a.hi/t[0]**2,digits),*a.lengths)],flush=True)
    for k in range(88,114):
        a,b=found[p,k];c,d=found[p,k+2]
        assert a.lo>c.hi and b.hi<d.lo
    for k in range(88,116,2):
        a,b=found[p,k];c,d=found[p,k+1]
        assert a.hi<c.lo and b.lo>d.hi
    for k in (124,141,384):
        a,b=solve(p,k,5)
        assert a==prior(p,k,5,True) and b is None
    for a,b in zip(solve(p,88,2,True),found[p,88]):
        assert a.lo<=b.hi and b.lo<=a.hi and a.lengths==b.lengths
    print("PASS interval count",len(items),"contacts",2*len(items),"original coefficients",18*len(items),"opposite sign, neighbor and bisection tests")
if __name__=="__main__":
    if not __debug__: raise SystemExit("requires assertions")
    main(int(argv[1]) if len(argv)>1 else 3)
