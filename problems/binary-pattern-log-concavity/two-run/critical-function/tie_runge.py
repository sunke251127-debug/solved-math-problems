"""Column 3: exact elimination of an adjacent tie, irreducible Runge curve and height bound.
Integer interpolation only. No precomputed factorization or floating-point input.
"""
from critical100 import primary,primitive,det,trim,remove,gcdpoly,monic,rem
from math import gcd
from functools import lru_cache
BARRIER=9300000
F=primitive(primary(4))
assert max(i+2*j+k for i,j,k in F)==22
assert max(j for i,j,k in F)==6

def sample(x,y):
    # x=N-p-1, y=p. Weighted degree 22 (weight of z is 2).
    def one(N):
        out=[0]*7
        for (i,j,k),a in F.items():out[6-j]+=a*N**i*y**(22-i-2*j-k)
        return out
    a=one(x+y+1)
    b=[s-t for s,t in zip(one(x+y+2),a)]
    return det([[0]*i+v+[0]*(5-i) for v in (a,b) for i in range(6)])

@lru_cache(None)
def falling(k):
    if k==0:return [1]
    b=falling(k-1)
    return [x-(k-1)*y for x,y in zip([0]+b,b+[0])]

def interpolate(v):
    # Values at consecutive nonnegative integers. Output in monomial basis.
    a=[0]*len(v)
    d=1
    for i in range(len(v)):
        t,r=divmod(v[0],d)
        assert not r
        if t:
            for j,b in enumerate(falling(i)):a[j]+=t*b
        d*=i+1
        v=[y-x for x,y in zip(v,v[1:])]
    return a
def drop(v,z):
    v=trim(v)
    for h in z:v=remove(v,[-h,1])
    return v
def eliminant():
    # The determinant degree bound is 6*22+6*21-2*36=186.
    rows=[]
    for y in range(187):
        rows.append(interpolate([sample(x,y) for x in range(187)]))
    xx=[-1]*4+[0,0,1,2,3]
    yy=[0]*18+[-1]*14
    v=[drop(interpolate([rows[j][i] for j in range(187)]),yy) for i in range(187)]
    t={}
    for j in range(max(map(len,v))):
        a=drop([w[j] if j<len(w) else 0 for w in v],xx)
        for i,c in enumerate(a):
            if c:t[i,j]=c
    h=gcd(*t.values())
    return {b:c//h for b,c in t.items()}

def irreducible(f):
    # Rabin at degree 136=2^3*17, modulo 173.
    p=173
    assert all(p%j for j in range(2,14))
    v=[0]*137
    for (i,j),c in f.items():v[j]=(v[j]+c*pow(121,i,p))%p
    assert v[-1]
    v=monic(v,p)
    def mul(a,b):
        # 32 bit slots suffice in this ring.
        assert a and b and len(a)<=136 and len(b)<=136 and 136*(p-1)**2<2**32
        def encode(g):return int.from_bytes(b''.join(t.to_bytes(4,'little') for t in g),'little')
        w=(encode(a)*encode(b)).to_bytes(4*(len(a)+len(b)-1),'little')
        return rem([int.from_bytes(w[i:i+4],'little')%p for i in range(0,len(w),4)],v,p)
    x=[0,1]
    for i in range(1,137):
        a=x
        for b in bin(p)[3:]:
            x=mul(x,x)
            if b=='1':x=mul(x,a)
        if i in (8,68):
            t=x+[0,0]
            t[1]=(t[1]-1)%p
            assert gcdpoly(v,trim(t),p)==[1]
    assert x==[0,1]
    def piece(y):
        a=[0]*142
        for (i,j),c in f.items():a[i]=(a[i]+c*pow(y,j,p))%p
        assert a[-1]
        return a
    assert gcdpoly(piece(17),piece(19),p)==[1]
    print('PASS prime 173; content (Y=17,19), irreducible degree 136 at X=121')
def height():
    m=2174
    U=(m+1)*(2*145+m)//2
    V=(m+136)*(m+137)//2
    assert U==2679600 and V==2669205
    a=65000
    assert (a+252)*V<a*U and U<2**22
    b=a+250+22
    assert b==65272
    small=b+2*(m+136)+2
    bound=141*b+140*250+281*9
    assert max(small,bound)<BARRIER
    print('PASS Runge U,V',U,V,'small threshold in bits',small,'resultant bound',bound,'<',BARRIER)
def main():
    f=eliminant()
    d=max(i+j for i,j in f)
    u=max(i for i,j in f)
    v=max(j for i,j in f)
    h=sum(abs(c) for c in f.values()).bit_length()
    print('Runge curve terms',len(f),'total, X, Y degrees',d,u,v,'l1 bits',h,flush=True)
    assert (d,u,v,h,len(f))==(145,141,136,250,10470)
    irreducible(f)
    height()
if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main()
