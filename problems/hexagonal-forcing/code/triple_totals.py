"""Three-way group and excess counts for all optimal orders k >= 3.

The O(1) formulas count invariants. Small orders are compared against
literal parameter lists, including multiple completions of one record.
Running with -O would disable the checks and is deliberately rejected.
"""
from itertools import chain
from collections import Counter
import sys

from signature_census import pairs, reduced, expected

if not __debug__:
    raise RuntimeError('Assertions must be enabled.')


def counts(k):
    if k < 3:
        raise ValueError('This enumeration starts at k=3.')
    n, r = divmod(k, 4)
    if r == 1:
        return (1+n*n//4,)*2
    if r != 2:
        return 1, 1
    s = (-1)**n
    P = (2*n**4+28*n**3+484*n*n-82*n-63+(39-30*n)*s+
         (24,24,-24,-24)[n%4])
    R = (30*n**4+364*n**3+7620*n*n-1506*n-1485+(405-270*n)*s+
         (1080,360,-1080,-360)[n%4]+(0,-640,640)[n%3]+(0,1152,0,0,-1152)[n%5])
    assert P % 384 == R % 5760 == 0
    return P//384, R//5760


def singles(k):
    n,r = divmod(k,4)
    if r not in (1,2) or n<2:
        return
    starts = [(5,35,35)] if r==1 else [(14,35,35),(27,22,35),(5,44,35),(5,22,57)]
    h = (35*k-14)//4
    for a,b,c in starts:
        for i in range(n-1):
            for j in range(n-1-i):
                x,y,z = a+35*i,b+35*j,c+35*(n-2-i-j)
                assert x+y+z == h
                if b%35 == c%35 and y>z:
                    continue
                yield (tuple(sorted((h-x,h-y,h-z))),)


def census(k):
    n,r = divmod(k,4)
    h = (35*k-14)//4
    seen = set()
    residuals = Counter()
    duo = chain(pairs(n,2),pairs(n,4)) if r==2 else ()
    for grouping in chain([()],singles(k),duo):
        assert grouping not in seen
        seen.add(grouping)
        z = reduced(h,grouping)
        if not grouping:
            assert not z
        elif len(grouping)==1:
            assert (z,)==grouping
        else:
            assert len(z) in (4,6)
        residuals[z] += 1
    assert max(residuals.values()) <= 3
    assert (len(seen),len(residuals)) == counts(k)
    return seen,residuals


def difference(k,step,which):
    row = [counts(k+step*j)[which] for j in range(6)]
    return sum(a*b for a,b in zip(row,(-1,5,-10,10,-5,1)))


def main():
    if len(sys.argv) > 1:
        k = int(sys.argv[1])
        print('k, groupings, reduced records')
        print(k,*counts(k))
        if '--list' in sys.argv:
            for g in sorted(census(k)[0]):
                print(g,'->',reduced((35*k-14)//4,g))
        return
    for k in range(3,127):
        _,z = census(k)
        if k%4==2 and (k<=50 or k%16==14):
            print(k,*counts(k),sorted(Counter(z.values()).items()))
    for n in range(1,301):
        u,v,_,_,_,b,c,_=expected(n)
        P = n*(3*n-1)//2 + u + v
        assert counts(4*n+2)==(P,P-b-2*c)
    for k in range(3,2403):
        assert difference(k,16,0)==difference(k,240,1)==0
    assert difference(6,8,0)==-2
    assert [difference(6,p,1) for p in [120,80,48]]==[-2,-2,1]
    print('Direct lists through k=126. Coefficients through N=300. Period witnesses checked.')


if __name__=='__main__':
    main()
