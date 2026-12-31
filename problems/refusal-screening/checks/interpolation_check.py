"""Independent coefficient-space tests, with row ranks over the field of 101 elements.
No symbolic algebra package or local cache. The degree and label bounds are
chosen so each required interpolation grid embeds in the sampled points.
"""
from itertools import combinations,product,combinations_with_replacement
from functools import lru_cache
from math import comb
from fractions import Fraction as Q
from flag_check import patterns
P=101
L=7
MAX_A=3
MAX_B=4

@lru_cache(None)
def vectors(a):
    E=[e for e in product(range(MAX_B+1),repeat=a) if sum(e)<=MAX_B]
    return sorted(E,key=lambda e:(sum(e),tuple(-x for x in reversed(e))))

def encode(roots):
    # Ascending coefficients of the product of (z - x), omitting the leading 1.
    w=[1]
    for x in roots:
        new=[0]*(len(w)+1)
        for j,r in enumerate(w):
            new[j+1]+=r;new[j]-=r*x
        w=new
    assert w[-1]==1
    return tuple(x%P for x in w[:-1])

@lru_cache(None)
def sample(a):
    # Include repeated roots. Quotas count distinct labels only.
    return [(frozenset(I),encode(I)) for I in combinations_with_replacement(range(1,L+1),a)]

def mono(point,e):
    v=1
    for x,j in zip(point,e):
        if j:v=v*pow(x,j,P)%P
    return v

@lru_cache(None)
def coords(a):
    return [[mono(point,e) for _,point in sample(a)] for e in vectors(a)]

@lru_cache(None)
def pivots(a,indices):
    basis={}
    marks=set()
    for e,col in zip(vectors(a),coords(a)):
        v=[col[j] for j in indices]
        for i in range(len(v)):
            b=v[i]
            if b==0:continue
            if i in basis:
                row=basis[i]
                for j in range(i,len(v)):
                    v[j]=(v[j]-row[j]*b)%P
            else:
                z=pow(b,-1,P)
                basis[i]=[t*z%P for t in v]
                marks.add(e)
                break
    return frozenset(marks)

def row(e):
    h=0;A=[]
    for u in e:
        h+=1+u
        A.append(h)
    return frozenset(A)

def ranks():
    Amax=MAX_A
    families=states=comparisons=0
    for n in range(1,5):
        for p,q in patterns(n):
            if max(p)>Amax:continue
            def valid(S):
                return all(sum(x<=i for x in S)>=v for i,v in enumerate(p,1))
            def bad(S):
                return any(sum(x<=i for x in S)>i-v for i,v in enumerate(q,1))
            # Pick an initial family of prescribed root sets. Its size can
            # vary across the terms and it need not exhaust the chosen layer.
            good=[frozenset(S) for k in range(max(p),Amax+1)
                  for S in combinations(range(1,n+2),k) if valid(S) and not bad(S)]
            for E in (good[:1],good[1:4],good[1::3]):
                families+=1
                A0=max([max(p)]+[len(g) for g in E])
                rho={};N={};R={}
                for a in range(A0,Amax+1):
                    V=sample(a)
                    y=tuple(i for i,(S,_) in enumerate(V) if valid(S))
                    z=tuple(i for i in y if bad(V[i][0]))
                    x=tuple(i for i in y if i in z or any(f<=V[i][0] for f in E))
                    Y,Z,X=[pivots(a,U) for U in (y,z,x)]
                    assert Z<=X<=Y
                    assert Y=={e for e in vectors(a) if valid(row(e))}
                    assert Z=={e for e in Y if bad(row(e))}
                    for b in range(MAX_B+1):
                        states+=1
                        den=sum(sum(e)<=b for e in Y-Z)
                        num=sum(sum(e)<=b for e in X-Z)
                        # Independent direct grid count, including b below max(q).
                        D=sum(valid(S) and not bad(S)
                              for S in combinations(range(1,a+b+1),a))
                        assert den==D
                        N[a,b]=den;R[a,b]=num
                        if not den:
                            assert not num
                            continue
                        rho[a,b]=Q(num,den)
                        if (a,b-1) in rho:
                            assert rho[a,b-1]>=rho[a,b];comparisons+=1
                        if a>A0:
                            assert N[a,b]==N.get((a,b-1),0)+N[a-1,b]
                            assert R[a,b]>=R.get((a,b-1),0)+R[a-1,b]
                            assert rho[a,b]>=rho[a-1,b];comparisons+=1
    print('Root grids: families, states, density comparisons',families,states,comparisons)
    print('Different evaluation matrices reduced',pivots.cache_info().currsize)

def cdf():
    tests=0
    for n in range(1,6):
        for p,q in patterns(n):
            for a in range(max(p),min(n,5)+1):
                Z=[1]+[0]*10
                for h in range(1,a+1):
                    low=max([0]+[r for i,r in enumerate(q,1) if i-r+1==h])
                    high=min([10]+[i-r for i,r in enumerate(p,1) if r==h])
                    C=[sum(Z[:j+1]) for j in range(len(Z))]
                    assert all(C[j]**2>=C[j-1]*C[j+1] for j in range(1,10))
                    for b in range(10):
                        if C[b]:
                            assert all(C[m]*C[b]<=C[m]*C[b+1]<=C[m+1]*C[b]
                                       for m in range(b+1))
                            tests+=1
                    Z=[x if low<=j<=high else 0 for j,x in enumerate(C)]
    print('Prefix-sum composition couplings',tests)

def separations():
    # Check the plane proof and all orderings of witnesses on small point sets
    # via a dynamic program on earlier points and the available degree.
    for t in range(1,5):
        U=tuple(i for i,(S,_) in enumerate(sample(2)) if any(x<=t for x in S))[:9]
        den=[comb(2+b,2)-comb(max(2+b-t,0),2) for b in range(MAX_B+1)]
        @lru_cache(None)
        def rank(I,b):return sum(sum(e)<=b for e in pivots(2,I))
        @lru_cache(None)
        def score(I,b):
            if b<0:return Q(0)
            v=score(I,b-1)
            for i in U:
                if i in I:continue
                J=tuple(sorted((*I,i)))
                if rank(J,b)>rank(I,b):
                    v=max(v,Q(1,den[b])+score(J,b))
            return v
        v=score((),MAX_B)
        assert v==1
        print('Ordered separators, t, point count, states, optimum',t,len(U),score.cache_info().currsize,v)
        score.cache_clear();rank.cache_clear()
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    ranks()
    cdf()
    separations()
    print('Polynomial interpolation checks passed')
