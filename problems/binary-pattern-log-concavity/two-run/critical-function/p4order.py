"""p=4 special block. Test order ideals through a finite analytic tail cutoff."""
from math import comb
from itertools import accumulate,combinations_with_replacement
from order354 import vertices,basis,poly
from regular import C

def short_data(p,r,W,T):
    V=W[:T-r+2]+[0]*max(0,T-r+2-len(W))
    for _ in range(r):V=list(accumulate(V))
    S=[0]+list(accumulate(V))
    return [(V[i-1] if i else 0,V[i],V[i+1],S[i]) for i in range(T-r+1)]

def compare(A,B,X):
    l,m,h,d=A
    u,v,w,e=B
    mm=2*m*v
    lc=mm-l*w-h*u
    sl=C*(X*(mm+m*e+v*d)-(X+1)*(h*e+w*d))-(h*v+m*w)
    return lc,sl

def check(a,b,t,X):
    # in-place minimum sums over all order ideals of (i+j,j), i<=j
    tip=max([i for i,z in enumerate(a) if any(z[t]) or any(b[i][t])],default=-1)
    if tip==-1:return
    d=[0]*(2*tip+1)
    f=[0]*(2*tip+1)
    for j in range(tip,-1,-1):
        s=w=v=y=0
        for h in range(j,2*tip+1):
            if h<=2*j:
                i=h-j
                c,g=compare(a[i][t],b[j][t],X)
                if i!=j:
                    if a is b:c*=2;g*=2
                    else:
                        p,q=compare(a[j][t],b[i][t],X)
                        c+=p;g+=q
                s+=c;w+=g
            v=min(v,s+d[h])
            y=min(y,w+f[h])
            d[h]=v;f[h]=y
    if d[-1]<0:return 'LC'
    if f[-1]<0:return 'S'

def short(m,M,odd=0,mark=False,span=None,part=None):
    r=2*m+odd
    free=m-2*mark
    start=r-int(mark)
    last=start+span if span is not None else 8*r
    gen=vertices(4,odd,mark)
    B=basis(4,free,M)
    data=[[short_data(4,r,poly(w,g),last+r) for w in B] for g in gen]
    for u,v in combinations_with_replacement(range(len(gen)),2):
        if part is not None and part!=(u,v):continue
        for t in range(start,last+1):
            ans=check(data[u],data[v],t,t)
            if ans:return (ans,u,v,t+r)
    return None

SIZES=[1,2,4,8,12,16,23,30,40,50,60,78,90,132]
def mean(m):
    x=2*m+1
    return (1000*x*4*m*(4*m+1)//(1000*(x+1)+4*m)-8*m*m-2*m)//m
def verify_one(m):
    d=mean(m)
    fail=short(m,d)
    if fail:raise AssertionError((m,d,fail))
    print("PASS ordinary",m,d,"checked up to",18*m,flush=True)
    return m
if __name__=="__main__":
    from concurrent.futures import ProcessPoolExecutor
    import sys
    if not __debug__:raise SystemExit("use assertions")
    with ProcessPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 1) as pool:
        passed=sorted(pool.map(verify_one,SIZES[::-1]))
    assert passed==SIZES
    print("PASS all p4 ordinary blocks")
