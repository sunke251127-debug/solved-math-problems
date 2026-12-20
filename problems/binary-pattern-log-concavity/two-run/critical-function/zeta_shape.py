"""Fixed-point-free comparisons of root enclosures. See 03-shape.md."""
from fractions import Fraction as Q
from functools import lru_cache
from zeta_value import solve,interval,lookup
from medium_jet import J,L,P
from medium_curves import PRED,DEN

def sub(a,b):return a[0]-b[1],a[1]-b[0]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0],a[1]*b[1]
def scale(q,v):return q[0]*v,q[1]*v
def sign(a):
    if a[0]>0:return 1
    if a[1]<0:return -1
    raise AssertionError(a)
@lru_cache(None)
def value(p,m='env',force=False):
    if m=='all':
        return value(5 if p==4 else 56 if 34<=p<=55 else p,'env',force)
    if m=='env' and 35<=p<=2624 and not force:
        a=lookup()[p][-1]
        return Q(a,10**5),Q(a+1,10**5)
    q=solve(p,m,18)
    return q.lo,q.hi

def d2(p,m,force=False):
    l,c,r=[value(p+j,m,force) for j in (-1,0,1)]
    return sub(add(l,r),scale(c,2))
def check_small(m):
    counts={}
    for p in range(1,2624):
        w=value(p,m);u=value(p+1,m)
        y=sub(scale(u,p*p),scale(w,(p+1)**2))
        assert sign(y)==(-1 if (p==4 or p>=34) else 1)
        if m=='all' and (p==4 or 34<=p<56):
            assert w==u
        else:assert sign(sub(u,w))==(-1 if m=='env' and (p==4 or 35<=p<56) else 1)
    for p in range(2,2624):
        a,b,c=[value(j,m) for j in (p-1,p,p+1)]
        if m=='all' and 35<=p<=55:
            assert a==b==c
            continue
        r=d2(p,m)
        assert sign(r)==(-1 if p in (4,8) or 34<=p<=(54 if m=='env' else 34) else 1)
        delta=sub(mul(a,c),mul(b,b))
        assert sign(delta)==(1 if 5<=p<=7 or
            (55+(m=='all')<=p<=99) or p in (101,103,105) else -1)
        if p>=55+(m=='all'):counts[p]=r
    i=899;j=(56 if m=='env' else 57)
    assert counts[i][0]>114 and counts[i][1]<115
    assert counts[j][1]<1035 and counts[j][0]>952
    for p,r in counts.items():
        if p!=i:assert r[0]>counts[i][1]
        if p!=j:assert r[1]<counts[j][0]
    print(m,'normalized peak',*interval(*scale(value(34,m,True),Q(1,34**2)),15))
    for p in (i,j):
        print(m,'extreme second difference',p,*interval(*d2(p,m,True),15))
    print("PASS exact shape tests",m,'through',2623,flush=True)

def check_later():
    # Z_116(P)=sum c_i P^(2-i); p=2624,...,381288.
    a=[Q(c,DEN)*J*P**i for i,c in enumerate(PRED[116][1])]
    a[0]+=L
    assert all(x>0 for x in a)
    assert 70<a[0]<Q('70.14') and a[1]>5400
    assert sum((i-1)*(i-2)*c*Q(1,2624**i) for i,c in enumerate(a))<141
    assert sum(c*Q(1,2624**i) for i,c in enumerate(a))+Q(1,2624**2)<73
    assert 2*a[0]-sum((i-2)*a[i]*Q(1,2624**(i-1)) for i in range(3,9))/2624>140
    # Same facts for Z_114(P), with upper bounds on lambda_0,lambda_1,lambda_2.
    assert Q('70.137')+Q(5503,381289)+Q(299648,381289**2)+Q(20068000,381289**3)<73
    assert Q('140.274')+Q(40136000,381289**3)<141
    assert Q('140.272')-Q(20068000,381289**3)>140
    assert 73*143<139**2
    for p in (2624,381288,381289):
        l,c,r=[value(j,'env',True) for j in (p-1,p,p+1)]
        assert sign(sub(mul(l,r),mul(c,c)))<0
        assert l[0]*p*p>c[1]*(p-1)**2 and c[0]*(p+1)**2>r[1]*p*p
        d=d2(p,'env',True)
        assert 115<d[0]<d[1]<143
        print("transition",p,"second difference",*interval(*d,13))
    assert value(1)[1]<5<value(8)[0]/64<Q('70.136')<Q('70.137')<value(9)[0]/81
    print('PASS whole-range second difference and log-concavity bounds')
def column():
    for p in range(1,24):
        l,r=value(p,'col'),value(p+1,'col')
        assert sign(sub(scale(r,p*p),scale(l,(p+1)**2)))==(-1 if p>=3 else 1)
    assert Q('9.27')>Q('5.5')+Q(90,25)
    print("PASS normalized column, peak",*interval(*scale(value(3,'col'),Q(1,9)),15))

if __name__=='__main__':
    for m in ('env','all'):check_small(m)
    check_later()
    column()
