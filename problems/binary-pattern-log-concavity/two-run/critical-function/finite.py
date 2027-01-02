"""Integer certificates for the Ronova endpoint with p >= 2.
The default command runs all fixed-p cases and the small-score charts.
Uses just the Python standard library.
"""
from functools import lru_cache
from math import comb
from itertools import product
from fractions import Fraction as F

CASES = [(0,0,1),(0,0,0),(1,0,0),(1,1,0)]
R0 = [0,0,73,63,45,35,29,25,21,19,17,17,15,15,13,13,13,13]
CAP = 35
CRIT = [-65536,-188416,-215040,-123392,-37376,-5328,-120,9]

def poly(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return v

def horner(a,x):
    v=0
    for y in reversed(a):v=v*x+y
    return v

def diff(y):
    v=[]
    while y:
        v.append(y[0])
        y=[b-a for a,b in zip(y,y[1:])]
    return v

def transform(a):
    return list(zip(*(diff(x) for x in zip(*a))))

@lru_cache(None)
def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def mass(r,p,eps):
    return [choose(r-j,j)*p**(r-2*j)
            + (choose(r-1-j,j)*p**(r-1-2*j) if eps and 2*j<r else 0)
            for j in range(r//2+1)]

def row(r,s,N,p,eps):
    def term(v,j):
        return choose(v-j,j)*sum((-1)**l*choose(v-2*j,l)*choose(N-(j+l)*p,s+v-2*j)
                                 for l in range(min(v-2*j,N//p-j)+1))
    return [term(r,j)+(term(r-1,j) if eps and 2*j<r else 0) for j in range(r//2+1)]

@lru_cache(None)
def factors(r,p,e):
    u,v,w=[mass(r+i,p,e) for i in (-1,0,1)]
    return poly(u,w),poly(v,v)

def residual(r,s,N,p,e):
    a,b,c=[row(r+i,s+i,N,p,e) for i in (-1,0,1)]
    U,V=factors(r,p,e)
    l=poly(U,poly(b,b));t=poly(V,poly(a,c))
    assert len(l)==len(t)==2*r
    return [s*x-(s+1)*y for x,y in zip(l,t)]

@lru_cache(None)
def basis(d):
    return [[comb(d-i,j-i)*CAP**i for i in range(j+1)] for j in range(d+1)]

def sign(a):
    if min(a)>=0:return True
    return all(sum(v*c for v,c in zip(a,q))>=0 for q in basis(len(a)-1))

def fixed(p,r,s,e):
    lo=s+r-e
    T=max(lo,p*(r+1))
    finite=[residual(r,s,n,p,e) for n in range(lo,T)]
    tail=transform([residual(r,s,n,p,e) for n in range(T,T+2*s+1)])
    assert not any(tail[-1])
    for i,v in enumerate(finite+tail):
        if (p,r,s,e,i-len(finite))==(2,5,6,0,11):
            assert list(v)==[-1848*c for c in poly(poly([4,1],[4,3]),CRIT)]
        else:
            assert sign(v),(p,r,s,e,i-len(finite),v)
        if i<=len(finite):
            assert v[0]>0 and horner(v,CAP)>0,(p,r,s,e,i)
    return (len(finite)+len(tail))*2*r

def chart(r,s,e,q):
    d=4*r+2*s
    def at(x,y):
        p=x+y+1 if q<=r else 3+y
        n=p*q+x
        a=residual(r,s,n,p,e)
        if p>=3 and n>=r+s-e:
            assert a[0]>0 and horner(a,CAP)>0,(p,r,s,e,n)
        return a
    rows=[transform([at(x,y) for x in range(d+1-y)]) for y in range(d+1)]
    for i in range(d+1):
        for j,a in enumerate(transform([v[i] for v in rows[:d+1-i]])):
            assert sign(a),(r,s,e,q,i,j)
    return comb(d+2,2)*2*r

def main():
    assert __debug__
    x=F(3440365248857920037,10**17)
    assert horner(CRIT,x)<0<horner(CRIT,x+F(1,10**17))
    for p in range(2,len(R0)):
        total=0
        for r in range(1 if p==2 else 9,R0[p]):
            for e,sh,d in CASES:
                if r>sh:total+=fixed(p,r,r-sh+d,e)
            if r%10==0:print(p,r,total,flush=True)
        print('Fixed tables',p,R0[p],total,flush=True)
    counts=[chart(r,r-sh+d,e,q) for e,sh,d in CASES for r in range(1+sh,9) for q in range(r+2)]
    print('Infinite charts',len(counts),sum(counts))
    print('Fixed scores passed')
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main()
