"""Unbounded lambda>=200, first six columns, integer charts and finite differences."""
from math import comb
from functools import lru_cache
from concurrent.futures import ProcessPoolExecutor
from sys import argv
def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):v[i+j]+=x*y
    return v
def shift(f):
    return [sum(v*comb(j,i)*200**(j-i) for j,v in enumerate(f) if j>=i)
            for i in range(len(f))]
def sub(a,b):
    return [x-(b[i] if i<len(b) else 0) for i,x in enumerate(a)]
@lru_cache(None)
def weights(k):
    j=k+1-k%2
    A=[comb(j-g,g) for g in range(j//2+1)]
    c=mul(A,A)
    d=(k+1)*(j+2)
    return [(d-j-1)*x for x in c]+[(j+1)**2],[d*x for x in c]
def point(k,e,r,s,m,p,T):
    def row(i,l):
        out=[0]*(i//2+1)
        for b in range(e+1):
            for g in range(min(m,(i-b)//2)+1):
                h=i-b-2*g
                out[g]+=p**(2*g)*comb(i-b-g,g)*sum(
                    (-1)**u*comb(h,u)*comb((m-g-u)*p+T,h+l)
                    for u in range(min(h,m-g)+1))
        return out
    a,b,c=[row(r+i,s+i) for i in (-1,0,1)]
    u,v=weights(k)
    return shift(sub(mul(u,mul(b,b)),mul(v,mul(a,c))))
def diffs(a):
    while a:
        yield a[0]
        a=[[x-y for x,y in zip(b,c)] for b,c in zip(a[1:],a)]
def positive(a):
    assert a[0][0]>0
    return all(min(b)>=0 for b in diffs(a))
def verify(args):
    k,d=args
    e=int(d<=2);r=k+(d==1);s=k+(d==4)
    N=2*(r+s)+1
    count=0
    for m in range(1,3*r+4):
        def at(p,T):return point(k,e,r,s,m,p,T)
        a=20
        for i in range(a):
            assert positive([at(381288+h,i) for h in range(N)]),(k,d,m,i)
        # variables T-a and p-T. All differences nonnegative, base strictly positive.
        F=[[at(a+i+h,a+i) for h in range(N)] for i in range(N)]
        assert F[0][0][0]>0
        rows=[list(diffs(row)) for row in F]
        for i in range(N):
            assert all(min(w)>=0 for w in diffs([v[i] for v in rows])),(k,d,m,i,'large')
        count+=a+1
    return k,d,count
def main(jobs):
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        rows=list(pool.map(verify,[(k,d) for k in range(1,7) for d in range(1,5)]))
    for row in rows:print(*row)
    print("PASS first six columns, lambda>=200, charts",sum(t[2] for t in rows))
if __name__=="__main__":
    if not __debug__:raise SystemExit("requires assertions")
    main(int(argv[1]) if len(argv)>1 else 3)
