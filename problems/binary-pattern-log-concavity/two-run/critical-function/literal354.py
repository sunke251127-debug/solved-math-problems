"""Independent exhaustive word counts for short finite contacts. No transfer matrices."""
from math import comb
from collections import Counter
from fractions import Fraction as Q
from finite import row,horner,mass,residual
from range354 import CENTERS,SHORT5,margin

def unbordered(t):
    return all(t[:a]!=t[-a:] for a in range(1,len(t)))

def literal(p,k,n,one):
    # Type I or III, last bit 1. Each individual word-pattern is
    # unbordered, so str.count counts even when all overlaps are allowed.
    t="10" if one else "01"
    words=['0'*a+'1'*(p+2-a) for a in range(1,p+2)]
    assert unbordered(t) and all(map(unbordered,words))
    rows=[Counter() for w in words]
    for w in range(1,1<<n,2):
        s=format(w,'0%db'%n)
        b=s.count(t)
        for f,g in zip(words,rows):
            h=s.count(f)
            g[b+h,h]+=1
    assert all(r==rows[0] for r in rows)
    assert sum(rows[0].values())==1<<(n-1)
    got=rows[0]
    for j in range(n+1):
        R=row(j+one,j,n-one,p,one)
        assert all(got[j,l]==(R[l] if l<len(R) else 0) for l in range(n+1)),(p,k,n,j)
    own=[[got[q,h] for h in range(n+1) if got[q,h]] for q in (k-1,k,k+1)]
    print("p,k,n,orientation",p,k,n,("I" if one else "III"),'all splits',len(words),'positive counts by hits',own,flush=True)
    return len(words)*(1<<(n-1))

def O(p,j,z):
    return Q(j+1,j+2)*(1-Q((j+1)*z**j,horner(mass(j,p,0),z)**2))
def V(k,z):
    N=2*k+2
    return (k+1)*(1-Q(comb(N,4)+(k-2)*(2*k-3)*z,comb(N,2)**2))

def check():
    rows=[(5,4,10,0),(6,4,11,0)]
    rows.extend((p,s,N+e,e) for p,(r,s,e,N,z) in CENTERS.items())
    rows.extend((5,k,2*k+2,0) for k in SHORT5)
    count=sum(literal(*u) for u in rows)
    assert O(4,7,281)<V(6,281)==Q(-2836,1183)<O(5,7,281)<0
    assert V(6,320)<O(5,7,320)<V(7,320)<V(8,320)<O(5,9,320)<0
    for k in (6,7,8):
        z=320
        print('K',k,'V(320)',V(k,z),'O(320)',O(5,k+1-k%2,z))
    print("PASS counted",count,"word-split pairs at",len(rows),"centers")
if __name__=="__main__":
    if not __debug__:raise SystemExit('use assertions')
    check()
