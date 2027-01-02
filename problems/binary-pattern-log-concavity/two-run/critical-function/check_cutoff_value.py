"""Separate combinatorial and integer checks of the arbitrary-cutoff calculator."""
from collections import defaultdict
from math import comb
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor
from sys import argv
from cutoff_value import solve,stencil,leader,Root,Chart
import zeta_value
def dp(p,n,k):
    # I, extra word 0^(p+1)1, every ending-1 string, literal suffix state.
    d={(0,0,0):1}
    expected=stencil(p,k,n);tests=0
    for length in range(1,n+2):
        a=defaultdict(int)
        for (r,t,g),v in d.items():
            a[min(p+1,r+1),t+int(r==0 and length>1),g]+=v
            h=int(r==p+1)
            a[0,t+h,g+h]+=v
        d=a
        if length>=n-1:
            for u in range(k-1,k+2):
                row=expected[length+1-n][u+1-k]
                for g in range(n+1):
                    assert d.get((0,u,g),0)==(row[g] if g<len(row) else 0)
                    tests+=1
    return tests
def alternate(p,n,k):
    N=n-1
    return [sum(comb(i-g,g)*sum((-1)**h*comb(i-2*g,h)*comb(N-(g+h)*p,i+k-2*g)
                  for h in range(min(i-2*g,N//p-g)+1)) for i in (k,k+1))
            for g in range(N//p+1)]
def test(p,k):
    a=solve(p,k,7,True)
    assert a.k==k and a.hi-a.lo<Q(1,10**8) and len(a.lengths)==1
    n=a.lengths[0]
    if k in (114,116):
        b=zeta_value.finite(p,6,k)
        assert b.lengths==a.lengths and a.lo<=b.hi and b.lo<=a.hi
    if k in (114,134,141,383,384):
        rows=stencil(p,k,n)
        for i in range(3):
            for j in range(3):
                t=alternate(p,n+i-1,k+j-1)
                assert rows[i][j][:len(t)]==t and not any(rows[i][j][len(t):])
    if k in (115,134):
        ch=Chart(p,k)
        for t in (a.lo,a.hi):
            ref=ch.ref(t.numerator,t.denominator)[-1]
            r=Root(ch,n,ref)
            assert (zeta_value.cv.poly_at(r.poly(),t)>0)==(t==a.lo)
    return a
def run(args):
    return test(*args)
def main(jobs):
    cases=[(13,50,13),(7,44,17),(20,103,27),(41,101,34)]
    print("PASS literal DP coefficient tests",sum(dp(*s) for s in cases),flush=True)
    p=381289
    ks=[114,115,116,117,118,132,133,134,139,140,141,142,383,384,385,500,768]
    args=[(p,k) for k in ks]+[(10**6,k) for k in (114,116,139,140,141,384)]+[(10**26,114)]
    out={}
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for t,res in zip(args,pool.map(run,args)):
            out[t]=res
            print("contact",*t,*res.data(7)["bracket"],*res.lengths,flush=True)
    for k in ks:
        a=out[p,k]
        if k+1 in ks:
            b=out[p,k+1]
            assert (a.lo>b.hi if leader(k)!=k else a.hi<b.lo)
        if (10**6,k) in out:assert out[10**6,k].lo>a.hi
    assert 10<out[p,116].lo-out[p,114].hi<11
    for K in (1,114,115,116,139,140,141):
        assert solve(p,K,7)==out[p,leader(K)]
    a=solve(p,114,1,True,True)
    b=out[p,114]
    assert a.lo<=b.hi and a.hi>=b.lo and a.lengths==b.lengths
    print("PASS wider bisection without prediction, adjacent signs, previous two-column calculator")
    print("PASS",len(args),"separate contacts")
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main(int(argv[1]) if len(argv)>1 else 3)
