"""Exact finite checks for above.tex, with no external data.

For each labelled uniform family compute the cheapest maximum codegree
of a subfamily with identical support by deletion DP. Independently
compute the smallest budget at which every incident vertex occurs.
For reduced systems minimize each disjoint witness by direct enumeration.
All integer comparisons in the finite cutoff test use cross products.
"""
from itertools import combinations
from math import comb, factorial
from functools import reduce
from operator import or_


def bits(x):
    while x:
        u=x&-x
        yield u
        x^=u


def layer(v,r):
    return tuple(sum(t) for t in combinations(tuple(bits(v)),r))


def tables(n,r):
    full=(1<<n)-1
    edges=layer(full,r)
    subsets=sorted(range(full+1),key=int.bit_count)
    hits={s:sum(1<<j for j,e in enumerate(edges) if e&s) for s in subsets}
    rows={s:sum(1<<j for j,e in enumerate(edges) if e&s==s) for s in layer(full,r-1)}
    return full,edges,subsets,hits,rows


def spanning(n,r):
    V,edges,subsets,hits,rows=tables(n,r)
    size=1<<len(edges)
    opt=bytearray(size)
    support=[0]*size
    fired=tight=exchange=seen=0
    for A in range(1,size):
        u=A&-A
        U=support[A^u]|edges[u.bit_length()-1]
        support[A]=U
        cap=max((f&A).bit_count() for f in rows.values())
        # Every proper spanning subfamily first deletes a redundant edge.
        opt[A]=min([cap]+[opt[A^x] for x in bits(A) if support[A^x]==U])
        found=0
        t=K=None
        for S in subsets:
            if A&hits[S]!=A:continue
            if t is None:t=S.bit_count()
            if any(A&hits[S^x]==A for x in bits(S)):continue
            found|=S
            if found==U:
                K=S.bit_count()
                break
        assert t and K and t<=K
        c=max(2,K-t+1)
        assert opt[A]<=c,(n,r,A,t,K,opt[A])
        fired+=cap>c
        tight+=opt[A]==c
        exchange+=opt[A]<cap
        seen+=1
    if (n,r)==(5,3):
        # At zero slack the four triples on a four-set have no spanning
        # subfamily of maximum pair codegree one.
        tetra=sum(1<<j for j,e in enumerate(edges) if e&15==e)
        assert opt[tetra]==2
    print('Capped spanning',n,r,'families',seen,'cap binding',fired,
          'sharp',tight,'improved by deletion',exchange)
    return seen


def capped(n,k,limit=None):
    V,edges,subsets,hits,_=tables(n,k)
    E={1<<i:e for i,e in enumerate(edges)}
    seen=tests=near=0
    exceptions=set()
    masks=range(1,1<<len(edges)) if limit is None else (1+(i*2654435761)%((1<<len(edges))-1) for i in range(limit))
    for A in masks:
        U=reduce(or_,(E[x] for x in bits(A)))
        f={}
        for x in bits(A):
            f[E[x]]=next(s for s in subsets if hits[s]&A==A^x)
        assert all(not e&w and all(g==e or g&w for g in f) for e,w in f.items())
        seen+=1
        for t in range(k+1,n-k+2):
            H=t+k-1
            if H>U.bit_count():continue
            c=2
            if t<=k*(c-1):continue
            excess={e:max(0,w.bit_count()-(t-1)) for e,w in f.items()}
            if max(excess.values())>=c:continue
            tests+=1
            core=sum(tuple(bits(U))[:H])
            missing=set(layer(core,k))-f.keys()
            inside=[e for e in f if e&core==e]
            outside=[e for e in f if e&core!=e]
            mu=len(missing)
            beta=sum((f[e]&~core).bit_count() for e in inside)
            zeta=sum((core&~(f[e]|e)).bit_count() for e in inside)
            Q=sum(excess.values())
            assert k*zeta<=(H-k)*mu and beta<=zeta+Q
            for e in outside:
                holes=core&~f[e]
                assert all(j in missing for j in layer(holes,k))
            forced=sum(len({z for e in outside if (z:=e&~core).bit_count()==1
                         and e&core&g==e&core}) for g in inside)
            assert forced<=beta
            target=H+c*comb(H,k)
            F=U.bit_count()+c*len(f)-Q
            if F>=target:
                near+=1
                if F!=target or U.bit_count()!=H or Q or len(f)!=comb(H,k):
                    exceptions.add((k,t,c,U.bit_count(),F,target))
            # Only the displayed sufficient condition is a finite theorem.
            if cutoff(k,t,c):
                assert F<target or (F==target and U.bit_count()==H and Q==0)
    print('Capped weight',n,k,'systems',seen,'parameter checks',tests,'at least target',near,
          'exceptional scores outside certified range',sorted(exceptions))
    return seen


def cutoff(k,t,c):
    H=t+k-1
    N=H+c
    den=factorial(k+1)
    return (H+c*comb(H,k))*(den-1)*(N-k)>k*(2*k+1)*den*N*comb(N,k)


def parameters():
    checked=0
    for k in range(2,13):
        for c in range(2,92):
            for j in range(29):
                t=k*(c-1)+j
                H=t+k-1
                N=H+c
                def W(h):return h+(N-h)*comb(h,k)
                assert W(H+1)-W(H)==1+((c-1)*comb(H,k-1)-comb(H,k))
                if j==0:
                    assert (k*N+k)//(k+1)==H+1
                    assert W(H+1)==W(H)+1
                else:
                    assert W(H+1)<W(H)
                    if k==2 and c>=28:assert cutoff(k,t,c)
                checked+=1
    assert not cutoff(2,53,27)
    assert 61+29*comb(61,2)==53131 and cutoff(2,60,29)
    print('Transition and finite sufficient condition',checked)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    assert sum(spanning(n,r) for n,r in [(5,2),(5,3),(6,4)])==34813
    assert sum(capped(n,k) for n,k in [(6,2),(5,3)])==33790
    assert capped(6,3,2048)==2048
    parameters()
    print('Bounded-codegree and capped-weight checks passed')
