"""Unordered pairs of three-way readings, never cell-set enumeration.

A component of the test reconstructs the excess from a flat histogram.
It does not use the partial cancellation formula. The independent counts
use coefficients of rational generating functions.
"""
from collections import Counter
from functools import cache
from math import comb
import sys


def reduced(h,F):
    M=Counter(x for group in F for x in group)
    return tuple(sorted(x for x,n in M.items() for _ in range(n-M[h-x])))


def pairs(n,q):
    h=35*n+14
    def A(a,b):
        return tuple(sorted((a+b,h-a,h-b)))
    def chunks(m):
        if q==2:
            return [A(22+35*i,35*(m-i)) for i in range(m)]
        return [A(35*i,35*(m-i)) for i in range(1,m//2+1)]
    J=n-1 if q==2 else n
    for s in range(1,J//2+1):
        L=chunks(s)
        if not L:
            continue
        for t in range(s,J-s+1):
            if q==2 and t!=J-s:
                continue
            U=chunks(t)
            for i,x in enumerate(L):
                for y in (U[i:] if s==t else U):
                    yield tuple(sorted((x,y)))


@cache
def terms(n,*weights):
    if n<0:
        return 0
    values=[1]*(n+1)
    for d in weights:
        for j in range(d,n+1):
            values[j]+=values[j-d]
    return values[-1]


def expected(n):
    A=terms(n-5,5,3,1)
    B=terms(n-7,5,3,2)+terms(n-9,5,4)
    C=terms(n-11,5,4,2)
    assert A+B+C==terms(n-5,4,2,1)
    U=(comb(n,3)+(n-1)//2*(n%2))//2
    V=(terms(n-4,1,1,2,2)+terms(n-4,2,4))//2
    a=max(0,(n-2)//2)
    T=a*(a+1)//2
    return (U,V,T,U-T,A-B,B-C,C,V-A-B-C)


def direct(n):
    h=35*n+14
    seen=set()
    def check(q):
        F=set()
        reps=Counter()
        for f in pairs(n,q):
            assert f not in F
            F.add(f)
            z=reduced(h,f)
            assert len(z) in (4,6) and (q==2)==any(i%35==22 for i in z)
            assert z not in seen
            reps[z]+=1
        seen.update(reps)
        sizes=Counter((len(z),r) for z,r in reps.items())
        assert all((i==6 and r==1) or (i==4 and 1<=r<=(3 if q==4 else 1))
                   for i,r in sizes)
        return [len(F),sizes[6,1],sizes[4,1],sizes[4,2],sizes[4,3]]
    a,b,c,_,_=check(2)
    e,f,g,i,j=check(4)
    answer=(a,e,c,b,g,i,j,f)
    assert answer==expected(n),(n,answer,expected(n))
    assert len(seen)==a+e-i-2*j
    return answer


def collision_check(n):
    # Forget the order inside the two small complementary parts.
    # The distinguished common length x is recovered from n and the sum.
    U=set()
    for x in range(1,n//3+1):
        for y in range(1,n//2+1):
            r=n-3*x-2*y
            if r%2 or r<=2*y:
                continue
            z=r//2
            p=tuple(sorted((x,y,z)))
            assert p not in U
            U.add(p)
    s=sum(len(set(p))==2 for p in U)
    b=1 if n%2 else 2
    v=n-3*b
    count=0 if v<6 else (v*v+24)//48
    assert count==len(U)
    assert s==max(0,((n-2)//5+(n%2))//2-int(n>=7 and n%7==0))
    assert (s<len(U))==(n>=13)
    return len(U),s


def main():
    if len(sys.argv)>1:
        n=int(sys.argv[1])
        assert n>=1
        print(n,expected(n),collision_check(n))
        return
    print('N two four two4 two6 four41 four42 four43 four6 full full2')
    for n in range(1,49):
        counts=direct(n)
        both=collision_check(n)
        if n<=15 or n%8==0:
            print(n,*counts,*both)
    print('Checked all orders through 194 from the parameter lists.')
    for n in range(49,251):
        expected(n)
        collision_check(n)
    print('Coefficient identities and multiplicity split through N=250.')


if __name__=='__main__':
    main()
