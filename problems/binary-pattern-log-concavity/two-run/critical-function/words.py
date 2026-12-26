"""Independent word count. Keeps the longest suffix that is a pattern prefix.
No tiling formula is used to generate the rows. Division by Q^n gives the
actual weighted count for activity Z/Q when every transition is scaled by Q.
"""
from itertools import product
from collections import defaultdict
from fractions import Fraction as F
from finite import row, mass, CASES, horner

def patterns(p,a,case):
    b=p+2-a
    return ('10' if case in (0,3) else '01',
            '1'*a+'0'*b if case in (0,2) else '0'*a+'1'*b)

def count(base,extra,Z,Q,nmax,kmax):
    pref={a[:k] for a in (base,extra) for k in range(len(a))}
    trans={}
    for u,c in product(pref,'01'):
        s=u+c
        hit=s.endswith(extra)
        nxt=max((v for v in pref if s.endswith(v)),key=len)
        trans[u,c]=(nxt,s.endswith(base)+hit,Z if hit else Q)
    weights={('',0):1}
    for n in range(1,nmax+1):
        out=[0]*(kmax+1)
        update=defaultdict(int)
        for (u,k),w in weights.items():
            for c in '01':
                v,h,x=trans[u,c]
                if k+h>kmax:continue
                update[v,k+h]+=x*w
                if c=='1':out[k+h]+=x*w
        weights=update
        yield out

def scaled(a,Z,Q,n):
    return sum(x*Z**j*Q**(n-j) for j,x in enumerate(a) if x)

def gap(v,k,p,case,Z,Q):
    e,o,d=CASES[case]
    r=k+o
    a,b,c=[scaled(mass(i,p,e),Z,Q,i) for i in range(r-1,r+2)]
    return (k+d)*a*c*v[k]**2-(k+d+1)*b*b*v[k-1]*v[k+1]

def main():
    total=checked=tests=0
    for p in range(2,11):
        for a,case,(Z,Q) in product(range(1,p+2),range(4),[(0,1),(1,1),(34,1),(344036524885792,10**13)]):
            e,o,d=CASES[case]
            total+=1
            for n,v in enumerate(count(*patterns(p,a,case),Z,Q,45,18),1):
                for k,x in enumerate(v):
                    expected=scaled(row(k+o,k+d,n-e,p,e),Z,Q,n)
                    assert x==expected,(p,a,case,n,k,Z,x,expected)
                    checked+=1
                    if 1<=k<18 and x:
                        assert gap(v,k,p,case,Z,Q)>0,(p,a,case,n,k,Z)
                        tests+=1
    print('automata runs',total,'count comparisons',checked,'strict tests',tests)
    for a in range(1,4):
        seq=list(count(*patterns(2,a,0),35,1,500,6))
        first=next(n for n,v in enumerate(seq,1) if v[5] and gap(v,5,2,0,35,1)<0)
        assert gap(seq[-1],5,2,0,35,1)<0
        print('z=35, p=2, k=5',patterns(2,a,0),'first strict failure n=',first)
    for case,n in ((0,11),(1,10),(3,9)):
        v=list(count(*patterns(5,6,case),125,1,n,6))[-1]
        k=4-CASES[case][1]
        assert gap(v,k,5,case,125,1)<0
        print('p=5, z=125, finite failure',patterns(5,6,case),n,k,v[k-1:k+2])

if __name__=='__main__':
    if not __debug__:raise SystemExit('use assertions')
    main()
