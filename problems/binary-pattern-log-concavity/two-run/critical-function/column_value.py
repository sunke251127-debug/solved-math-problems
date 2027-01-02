"""Evaluate zeta_col(P) for integer P>=9 from at most two fixed-degree polynomials."""
from fractions import Fraction as Q
from math import gcd,comb
from functools import lru_cache
from itertools import product
import critical100 as cc
def poly_at(f,x):
    a,b=x.numerator,x.denominator
    q=1;s=0
    for c in reversed(f):
        s=s*a+c*q;q*=b
    return s
@lru_cache(None)
def slope_poly():
    from contextlib import redirect_stdout
    from io import StringIO
    with redirect_stdout(StringIO()):
        a=cc.full(cc.primitive(cc.atzero(cc.primary(4))),0)
    l,r=cc.X0
    assert poly_at(a,l)<0<poly_at(a,r)
    dx=[i*c for i,c in enumerate(a)][1:]
    # A single simple root in this interval. Bound the second derivative absolutely.
    assert Q(poly_at(dx,l),l.denominator**(len(dx)-1))>sum(i*abs(v)*r**i for i,v in enumerate(dx))*(r-l)
    return a
def candidates(p):
    assert p>=9
    a,b=cc.X0
    while (a*p)//1!=(b*p)//1 or (a*p+Q(1,7)*6)//1!=(b*p+Q(1,7)*6)//1:
        m=(a+b)/2
        if poly_at(slope_poly(),m)>0:b=m
        else:a=m
    N=int(a*p)
    return list(range(N+int(a*p-N>Q(1,7)),N+2))

def norm(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    if a:
        d=gcd(*a)
        a=[x//d for x in a]
    return a
def pmul(*arrays):
    t=[1]
    for a in arrays:
        b=[0]*(len(t)+len(a)-1)
        for i,x in enumerate(t):
            for j,y in enumerate(a):b[i+j]+=x*y
        t=b
    return t
def poly(p,N):
    # Direct finite rows in the ORIGINAL variable z, before scaling.
    assert p<N<2*p
    def A(i):return [sum(comb(i-b-j,j)*p**(i-b-2*j) for b in (0,1) if i-b>=2*j)
                    for j in range(i//2+1)]
    def M(i):return [sum(comb(i-b-j,j)*(-1)**a*comb(i-b-2*j,a)*
                   comb(N-(j+a)*p,2*i-1-b-2*j) for b in (0,1)
                   for a in range(2-j)) for j in (0,1)]
    h=pmul([3],A(3),A(5),M(4),M(4))
    g=pmul([4],A(4),A(4),M(3),M(5))
    a=norm([y-x for x,y in zip(g,h+[0])])
    assert 1<=len(a)-1<=6 and a[0]>0>a[-1]
    assert not any(c<0<d for i,c in enumerate(a) for d in a[i+1:])
    return a
def same(a,b):
    while b:
        while len(a)>=len(b):
            x=a[-1];h=b[-1];m=len(a)-len(b)
            a=norm([h*y-(x*b[i-m] if i>=m else 0) for i,y in enumerate(a)])
        a,b=b,a
    # Any positive root in either input is unique and simple.
    return a[0]*a[-1]<0
def value(p,digits=9):
    data=[(poly(p,N),N+1) for N in candidates(p)]
    if len(data)==2 and same(data[0][0],data[1][0]):tied=True
    else:tied=False
    lo=Q(0);hi=Q(5*p*p)
    while any(poly_at(f,hi)>=0 for f,n in data):hi*=2
    while (hi-lo)*10**digits>1 or (len(data)>1 and not tied):
        t=(lo+hi)/2
        win=[w for w in data if poly_at(w[0],t)<=0]
        if win:hi=t;data=win
        else:lo=t
    return lo,hi,[n for f,n in data]
def show(p,digits=9):
    lo,hi,ns=value(p,digits+2)
    a=int((lo*10**digits)//1)
    b=int(-((-hi*10**digits)//1))
    def fmt(n):return str(n//10**digits)+"."+str(n%10**digits).zfill(digits)
    print(p,"n",*ns,"z_col in",fmt(a),fmt(b))
def check():
    slope_poly()
    ns=[14,15,17,18,19,21,22,23,25,26,27,29,30,32,33]
    import lattice100 as base
    prev=Q(0)
    found=False
    for p in list(range(9,251))+[10**3,10**6,10**12,10**72]:
        lo,hi,n=value(p,12)
        if p<=23:assert n==[ns[p-9]]
        assert lo>prev;prev=hi
        for i in n:
            assert base.gap(p,i,lo)>0>=base.gap(p,i,hi)
        if p<=250:
            if p>9:assert all(l-m in (1,2) for l,m in product(n,last))
            last=n
            found|=(len(candidates(p))==2 and n==[candidates(p)[0]+1])
        if p<=31 or p in [100,1000,10**6,10**12]:show(p,10)
    assert found
    print("PASS two adjacent lengths, independent counts for P=9..250,1000,10^6,10^12,10^72")
if __name__=='__main__':
    import sys
    if len(sys.argv)==1:check()
    else:
        for n in map(int,sys.argv[1:]):show(n,12)
