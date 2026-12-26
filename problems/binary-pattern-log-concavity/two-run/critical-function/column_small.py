"""Direct polynomial certificates for p>=24. The exceptional chart is settled separately."""
from math import comb,factorial
from functools import lru_cache
from itertools import product
from collections import defaultdict
from column_contact import positive
from bernstein_low import add,mul,split,bern
import sys

def power(q,n):
    a={(0,0,0):1}
    for i in range(n):a=mul(a,q)
    return a

@lru_cache(None)
def fall(a,d):
    if not d:return {(0,0,0):1}
    return mul(fall(a,d-1),{(0,0,0):24*a,(1,0,0):24,(0,0,1):1-d})

def scale(f,a):
    return {j:b*a for j,b in f.items() if b}
@lru_cache(None)
def theta(g):
    return power({(0,1,0):2736,(0,1,1):1025},g)
def chart(k,dir):
    ep=int(dir<=2);r=k+int(dir==1);s=k+int(dir==4)
    D=r+s+2;R=(r+1)//2
    def row(i,l,chart):
        out=defaultdict(int)
        for b in range(ep+1):
            for g in range((i-b)//2+1):
                c=comb(i-b-g,g)*2400**(R-g)
                if chart is None:
                    for (x,y,w),v in theta(g).items():out[x,y,w+b]+=v*c*24**(1-b)
                    continue
                if g>chart:continue
                h=i-b-2*g;d=h+l
                c*=24**(D-d-b)*(factorial(D)//factorial(d))
                for t in range(min(chart-g,h)+1):
                    a=c*(-1)**t*comb(h,t)
                    for (x,y,w),v in mul(fall(chart-g-t,d),theta(g)).items():out[x,y,w+b]+=v*a
        return {j:v for j,v in out.items() if v}
    def rows(a):return [row(r+j,s+j,a) for j in (-1,0,1)]
    x,y,z=rows(None)
    u=scale(mul(x,z),s)
    v=scale(mul(y,y),s+1)
    m=r+s
    def base(h):return {(0,0,0):24,(0,0,1):ep-m+h}
    count=positive(bern(add(((m+1)*(m+2),mul(u,mul(base(1),base(2)))),
                            (-m*(m-1),mul(v,mul(base(0),base(-1)))))))
    for c in range(1,r+2):
        if dir==1 and k==3 and c==1:continue
        a,b,d=rows(c)
        f=add((1,mul(u,mul(b,b))),(-1,mul(v,mul(a,d))))
        if c<=r:
            count+=positive(bern(f))
        else:
            # unbounded tail. Constant in the length variable must be positive.
            assert max(j for j,h,w in f)<=2*s-1
            p=defaultdict(dict)
            for (x,y,w),a in f.items():p[x][0,y,w]=a
            assert 0 in p
            for a in p.values():count+=positive(bern(a))
    print("PASS k",k,"type",dir,"charts, tail coefficients and subdivisions",count,flush=True)

if __name__=="__main__":
    a,b=(map(int,sys.argv[1:]) if len(sys.argv)==3 else (1,10))
    for k in range(a,b+1):
        for d in range(1,5):chart(k,d)
    print('PASS all other low columns',a,b,'p>=24')
