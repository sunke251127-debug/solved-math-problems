"""Independent tests of the detour and reachability arguments in layers.tex.

All graphs and fault patterns in each loop are generated locally. For the
small examples the asymptotic size cutoff does NOT apply. We check the
underlying inequalities, fault equivalence and extremal constructions.
"""
from itertools import combinations,permutations,product
from fractions import Fraction as Q
from collections import Counter


def choices(s,m):
    S=tuple(s)
    for k in range(m+1):yield from combinations(S,k)


def reaches(n,arcs,x,y,failed=(),erase=()):
    """Test reachability, treating parallel copies as distinguishable."""
    R={x}
    for _ in range(n):
        R|={v for i,(u,v) in enumerate(arcs) if u in R and i not in failed and v not in erase}
    return y in R


def block(n,E,x,y):
    """Compute the minimum internal blocker by enumerating vertex sets."""
    rest=[e for e in E if e!=(x,y)]
    for B in choices(set(range(n))-{x,y},n-2):
        if not reaches(n,rest,x,y,erase=B):return len(B)
    raise AssertionError('Delete every possible internal point')


def multigraphs(n,s):
    """Direct mixed vertex/arc removals versus minimum internal blockers."""
    pairs=list(permutations(range(n),2))
    counts=Counter()
    for digits in product(range(s+1),repeat=len(pairs)):
        E=[e for k,e in zip(digits,pairs) for _ in range(k)]
        F=Counter(E)
        budget=[block(n,F,x,y)+F[x,y] for x,y in F]
        criterion=all(k<=s for k in budget)
        def indispensable(i):
            x,y=E[i]
            # Failure IDs <0 are vertices, the others are individual arcs.
            pool=[k for k in range(-n,len(E)) if k not in (-1-x,-1-y,i)]
            for rm in choices(pool,s-1):
                lose={u for u in rm if u>=0}|{i}
                cut={-1-u for u in rm if u<0}
                if not reaches(n,E,x,y,lose,cut):return True
            return False
        # The parallel copies in a group are interchangeable.
        brute=all(indispensable(E.index(e)) for e in F)
        assert criterion==brute
        counts['total']+=1
        counts['minimal']+=brute
    print('Mixed faults n, s',n,s,dict(counts))


def splits(n):
    """Test weighted sampling on every directed support and every split."""
    pairs=tuple(permutations(range(n),2))
    parts=[set(I) for I in choices(range(1,n),n-1)]
    checks=0
    for bits in range(1<<len(pairs)):
        E={(x,y) for k,(x,y) in enumerate(pairs) if (bits>>k)&1}
        costs={(x,y):block(n,E,x,y) for x,y in E}
        # Cheapest integer s admitting this support, and one larger number.
        s0=max(costs.values(),default=0)+1
        for s in (s0,s0+1):
            # These maximal weights maximize each left hand side.
            W=sum(s-d for d in costs.values())
            defect=sum(costs.values())
            assert 4*W+2*defect<=s*n*n+s*(2*s-1)*n+8*s*s*n
        full={e for e,k in costs.items() if k==0}
        assert len(full)<=max(2*(n-1),n*n//4)
        for A in parts:
            cross={(i,j) for i,j in E if (i in A)!=(j in A)}
            double={(i,j) for i,j in cross if i<j and (j,i) in cross}
            endpoints={x for p in double for x in p}
            actual=len(cross)-len(double)
            sx=sum(costs[e] for e in cross)
            # Cross-weight + half deficit <= s * present + 2*s^2 * endpoints.
            for s in (s0,s0+1):
                assert 2*s*len(cross)-sx<=2*s*actual+4*s*s*len(endpoints)
            # In a given split, only charge triangles whose third vertex
            # is a singleton strongly connected component.
            charge=Counter()
            single={i for i in range(n) if all(i==j or not(reaches(n,list(E),i,j)
                    and reaches(n,list(E),j,i)) for j in range(n))}
            for u,v in E-cross:
                for w in single-{u,v}:
                    if (w in A)==(u in A):continue
                    if not all((x,w) in E or (w,x) in E for x in (u,v)):continue
                    if (w,u) in E:
                        assert (w,v) in E
                        charge[w,v]+=1
                    elif (v,w) in E:
                        assert (u,w) in E
                        charge[u,w]+=1
                    else:
                        assert (u,w) in E and (w,v) in E
                        charge[u,v]+=1
            assert all(z<=costs[e] for e,z in charge.items())
            checks+=1
    print('Directed supports and splits',checks)


def constants():
    # Use upper bounds for 1/n and s/n, keeping rounding at the two endpoints.
    for s in [2,3,4,5,7,16,100,10000]:
        for n in [10000*s*s,10000*s*s+1,10**12*s*s+97]:
            assert Q(5,2)*s*s>=Q(s*(2*s-1),4)+2*s*s
            assert (Q(n,4)-2)*41>=10*n
            h=(n+49)//50
            assert h*(7*n-25*h)>1050*s*s*n
            assert h+82*s*s<=Q(3*n,100)
            assert 43*n-8200*s*s>=42*n
            assert Q(44,100)*s*n+2*s*s<s*((97*n//100)//2+1)
            assert 34*s*100<=n
            assert 16*n//100-s>=Q(15*n,100)
            assert Q(n,40)>6*s*s and Q(3*n,80)>s
            assert Q(16*n,100)*(Q(32*n,100)-1)>n
    print('Sufficient condition constants passed')


def check_constructions():
    # Oriented balanced K_pq, including the three-level orientation.
    num=0
    for n in range(4,12):
        h=n//2
        for a in range(h+1):
            E=[(i,j) if i<a else (j,i) for i in range(h) for j in range(h,n)]
            assert len(E)==n*n//4
            assert all(block(n,E,i,j)==0 for i,j in E)
            num+=1
    print('Oriented all-full constructions',num)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    constants()
    multigraphs(3,2)
    multigraphs(3,3)
    splits(4)
    check_constructions()
    print('Reachability and mixed-fault tests passed')
