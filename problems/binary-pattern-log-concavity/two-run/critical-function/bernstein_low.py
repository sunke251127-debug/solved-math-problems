"""Tensor Bernstein proof shared by the four low-column certificates."""
from math import comb,factorial,prod
from collections import defaultdict
from itertools import product
from functools import lru_cache

def add(*args):
    out=defaultdict(int)
    for a,x in args:
        for t,h in x.items():out[t]+=a*h
    return {k:v for k,v in out.items() if v}
def mul(a,b):
    out=defaultdict(int)
    for (i,j,l),x in a.items():
        for (a0,b0,c0),y in b.items():
            out[i+a0,j+b0,l+c0]+=x*y
    return {k:v for k,v in out.items() if v}

@lru_cache(None)
def falling(a,n,P):
    u={(0,0,0):1}
    for m in range(n):
        u=mul(u,{(0,0,0):a*P,(1,0,0):P,(0,0,1):-m})
    return u
def rows(k,eps,r,s,chart,P,Z):
    # u=chart+x, lambda=Z*y, 1/p=w/P
    D=r+s+2
    def row(i,l):
        out=defaultdict(int)
        for b in range(eps+1):
            for g in range(min((i-b)//2,chart)+1):
                h=i-b-2*g
                d=h+l
                f=(factorial(D)//factorial(d))*P**(D-d-b)*comb(i-b-g,g)*Z**g
                for a in range(min(h,chart-g)+1):
                    c=f*(-1)**a*comb(h,a)
                    for (x,y,w),q in falling(chart-g-a,d,P).items():
                        out[x,y+g,w+b]+=q*c
        return out
    l,c,h=[row(r+i,s+i) for i in (-1,0,1)]
    left=mul(c,c);right=mul(l,h)
    j=k+1-k%2
    A={(0,g,0):comb(j-g,g)*Z**g for g in range(j//2+1)}
    X=mul(A,A)
    d=(k+1)*(j+2)
    ref=add((d-j-1,X),((j+1)**2,{(0,j,0):Z**j}))
    return [add((k+1,left),(-k-2,right)),
            add((1,mul(left,ref)),(-d,mul(right,X)))]

def bern(p):
    # multiplied by products of binomials. Homogeneous substitution.
    dims=tuple(max(a[j] for a in p) for j in range(3))
    for i,d in enumerate(dims):
        q=defaultdict(int)
        for a,x in p.items():
            for s in range(d-a[i]+1):
                b=a[:i]+(a[i]+s,)+a[i+1:]
                q[b]+=comb(d-a[i],s)*x
        p=q
    return dims,p

def split(row,i,side):
    dims,p=row
    d=dims[i]
    q=defaultdict(int)
    # half intervals, by x -> x/(2+x) on odds, mirror for right.
    # actual odds transform for x=t/(1+t): (t/2)/(1+t/2) uses odds t/(2+t)
    for a,x in p.items():
        n=a[i] if side==0 else d-a[i]
        for h in range(n,d+1):
            b=a[:i]+(h if side==0 else d-h,)+a[i+1:]
            q[b]+=x*comb(d-n,h-n)*2**(d-h)
    return dims,q

def certify(q,depth=0):
    for d,a in q:
        if all(x>=0 for x in a.values()) and all(a.get(i,0)>0 for i in product(*[(0,j) for j in d])):
            return 1,depth
    if depth>=34:raise AssertionError("indeterminate box")
    # x,y; w is very short, only split it if needed
    i=(0,1,1,0,1,2)[depth%6]
    l=certify([split(a,i,0) for a in q],depth+1)
    h=certify([split(a,i,1) for a in q],depth+1)
    return l[0]+h[0],max(l[1],h[1])
def verify(P, Z, max_k, stop):
    """Check every score up to max_k, using charts 1 through stop(r)-1."""
    total=0
    for k in range(1,max_k+1):
        for t in range(1,5):
            e=int(t<3)
            r=k+(t==1);s=k+(t==4)
            counts=[]
            for a in range(1,stop(r)):
                q=rows(k,e,r,s,a,P,Z)
                counts.append(certify([bern(b) for b in q]))
            z=sum(i for i,j in counts)
            total+=z
            print('k, direction',k,t,'charts',len(counts),'boxes',z,'depth',max(j for i,j in counts),flush=True)
    print(f"PASS p>={P}, k<={max_k}, all directions and 0<=lambda<={Z}, boxes", total)
