"""Direct tests of the threshold reduction and the finite bounds.
Integer bit masks model vertices and edges. Standard library only.
"""
from itertools import combinations,product
from collections import Counter
from math import comb
from fractions import Fraction as Q
from functools import reduce
from operator import or_

def support(F):return reduce(or_,F,0)
def bits(a):
    while a:
        z=a&-a
        yield z
        a-=z

def antichains(n):
    def visit(fam,rest):
        if fam:yield fam
        for i,a in enumerate(rest):
            yield from visit(fam+(a,),tuple(x for x in rest[i+1:] if x&a!=a))
    yield from visit((),tuple(range(1,1<<n)))

def hits(H,F):return all(e&F for e in H)
def minimal(H,F):
    return hits(H,F) and all(any(e&F==x for e in H) for x in bits(F))
def reduce_to(H,tests):
    S=list(H)
    for e in H:
        S.remove(e)
        if any(not (e&F) and hits(S,F) for F in tests):S.append(e)
    return tuple(S)
def samples(n,K):
    for j in range(K+1):
        for J in combinations(range(n),j):yield sum(1<<x for x in J)
def D(h,t,k):return comb(h,k)-comb(max(h-t,0),k)
def H3(K):
    h=(2*(K+2)+2)//3
    return h+(K+2-h)*comb(h,2)
def bounds(d,K,t):
    s=K-t;k=d-1
    L=R=U=0
    for m in range(1,s+2):
        h=K+k-m
        L=max(L,m*D(h,t,k));R=max(R,h+m*D(h,t,k))
        if m<=s:U=max(U,(m+k)*D(h,t,k))
    if d==3:
        # u/2=(2K+3-t)/4 rounded to the closest integer, ties upward.
        j=min(s+1,max(1,(2*K+5-t)//4))
        assert L*2==t*j*(2*K+3-t-2*j)
    return L,R,U
def grouped(H,critical,T,K,d,B):
    """Realize the compression, including private padding for short edges."""
    k=d-1
    X=support(critical);remaining=support(H)&~X
    assert T|X==X
    A=list(H)
    for e in H:
        A.remove(e)
        if remaining&~support(A):A.append(e)
    groups={};used=support(H)
    own={}
    for e in A:
        y=e&~X&~support(f for f in A if e!=f)
        assert y
        z=y&-y;I=e^z
        while I.bit_count()<k:
            new=1<<used.bit_length()
            used|=new;I|=new
        assert I&T and e not in critical
        groups.setdefault(I,[]).append((e,z))
        own[z]=I
    mass=0;nz=0;marks=support(own)
    t=T.bit_count();s=K-t;blocks=Counter();unmarked=0
    constrained=0
    for I,rows in groups.items():
        e,z=rows[0];m=len(rows)
        assert m<=K-T.bit_count()
        assert B[e]&I==0 and (X&B[e]).bit_count()>=T.bit_count()
        assert all(z2&B[e] for e2,z2 in rows[1:])
        C=B[e]&~marks
        for z1 in bits(B[e]&marks):
            J=own[z1]
            if J!=I:
                choices=J&~I
                C|=choices&-choices
        assert not C&I and C.bit_count()<=K-m
        assert all(J&C for J in groups if J!=I)
        mass+=Q(1,D(k+C.bit_count(),T.bit_count(),k))
        nz+=m+k
        # Check the two distinct witness budgets, including all padding.
        assert (C&~X).bit_count()<=s-m
        j=(I&~X).bit_count()
        if j:
            u=next(bits(I&T))
            blocks[u,j]+=1
            unmarked+=j
        constrained+=m
    assert all(c<=comb(K+k-j-2,k-j-1)*comb(s+j-1,j) for (u,j),c in blocks.items())
    assert unmarked<=t*s*comb(K+s+k-2,k-2)
    top=max((m*D(K+k-m,t,k) for m in range(1,s+1)),default=0)
    assert constrained<=top
    assert (remaining&~marks).bit_count()<=unmarked
    assert remaining.bit_count()<=constrained+unmarked
    assert mass<=1 and remaining.bit_count()<=nz
    return len(groups),nz

def interpolate():
    total=0
    for k in range(2,13):
        for K in range(1,65):
            for t in range(1,K+1):
                s=K-t
                terms=[m*D(K+k-m,t,k) for m in range(1,s+2)]
                core=max(x+K+k-m for m,x in enumerate(terms,1))
                baseline=t+k-1+comb(t+k-1,k)
                err=t*s*comb(K+s+k-2,k-2)
                explicit=sum(j*t*comb(K+k-j-2,k-j-1)*comb(s+j-1,j) for j in range(1,k))
                assert err==explicit
                block=baseline+max(terms[:-1],default=0)+err
                gap=s*(comb(t+k-1,k-1)-1)+err
                assert block-core<=gap
                if t>=k*s:assert terms==sorted(terms)
                if k==2:
                    assert gap==2*t*s
                    assert max(terms)*4>=t*(s+1)*(K+1)
                    assert K*gap<=8*core
                total+=1
    print('critical-error comparisons, ranks 3 to 13',total)

def brute_small():
    cases=Counter();rank_by=Counter()
    for n in range(1,6):
        allsets=tuple(samples(n,n))
        for H in antichains(n):
            cases['families']+=1
            d=max(3,max(e.bit_count() for e in H))
            rank_by[n]+=1
            trans=[F for F in allsets if minimal(H,F)]
            T=trans[0];t=T.bit_count()
            for K in range(t,n+1):
                cases['budgets']+=1
                U=[F for F in trans if F.bit_count()<=K]
                V=support(U)
                # Every relevant bit can flip the test, removal of all irrelevant bits is harmless.
                assert all(hits(H,F)==hits(H,F&V) for F in allsets if F.bit_count()<=K)
                if d==3:assert V.bit_count()<=H3(K)
                tests=[F for F in allsets if F.bit_count()<K]
                G=reduce_to(H,tests)
                assert all(hits(G,F)==hits(H,F) for F in tests)
                assert all(minimal(G,F) for F in U)
                assert not V&~support(G)
                B={}
                for e in G:
                    w=next(F for F in tests if F&e==0 and hits((f for f in G if f!=e),F))
                    B[e]=w
                    for x in bits(e):
                        S=w|x
                        for a in list(bits(S)):
                            if hits(G,S^a):S^=a
                        assert minimal(G,S) and S.bit_count()<=K and S&x
                        cases['reverse vertices']+=1
                C=reduce_to(G,[F for F in tests if F.bit_count()<t])
                X=support(C)
                Y=V&~X
                mass=0
                for y in bits(Y):
                    F=next(s for s in U if s&y)
                    e=next(f for f in G if f&F==y)
                    mass+=Q(1,comb(F.bit_count()+e.bit_count()-1,e.bit_count()-1))
                    cases['outside witnesses']+=1
                assert mass<=K-t and Y.bit_count()<=(K-t)*comb(K+d-1,d-1)
                active,total=grouped(G,C,T,K,d,B)
                cases['compressed groups']+=active
                assert total<=bounds(d,K,t)[2]
                assert V.bit_count()<=X.bit_count()+total
    assert [rank_by[n] for n in range(1,6)]==[1,4,18,166,7579]
    print('all nonempty clutters without the empty edge, by ground size',list(rank_by.values()))
    print('threshold and compression',dict(cases))

def model(h,k,t,m):
    nv=h;H=[];J=[];T=(1<<t)-1
    for f in combinations(range(h),k):
        I=sum(1<<i for i in f)
        if I&T==0:continue
        Z=((1<<m)-1)<<nv
        H.extend(I|z for z in bits(Z))
        J.append((((1<<h)-1)^I)|Z)
        nv+=m
    return tuple(H),nv,J
def verify_models():
    cnt=c2=c3=0
    for d in [3,4,5]:
        k=d-1
        for K in range(1,9 if d==3 else 6):
            for t in range(1,K+1):
                for m in range(1,K-t+2):
                    h=K+k-m
                    H,n,J=model(h,k,t,m)
                    assert n==h+m*D(h,t,k)
                    assert all(F.bit_count()==K and minimal(H,F) for F in J)
                    if h==k:J.extend(bits((1<<h)-1))
                    J.append((1<<t)-1)
                    assert minimal(H,J[-1]) and support(J)==(1<<n)-1
                    assert all(not hits(H,F) for F in samples(h,t-1))
                    if n<=16:
                        small=[F for F in samples(n,K) if minimal(H,F)]
                        assert support(small)==(1<<n)-1 and small[0].bit_count()==t
                        c2+=1
                    cnt+=1
    for K in range(4,7):
        h=(2*(K+2)+2)//3
        H,n,J=model(h,2,h-1,K+2-h)
        assert n==H3(K)
        E=set(H)|{sum(x) for x in combinations(bits((1<<h)-1),3)}
        allowed={F for F in samples(n,3) if all(F&x for x in J)}
        assert E==allowed and all(minimal(E,x) for x in J)
        c3+=sum(comb(n,i) for i in range(4))
    C=(7,25,7<<5,25<<5)
    F=[s for s in samples(10,3) if minimal(C,s)]
    assert F[0].bit_count()==2 and support(F)==1023
    assert bounds(3,3,2)[1]==9 and H3(3)==10
    assert bounds(3,120,60)[:2]==(125580,125656)
    print('split core constructions',cnt,'direct search all hits',c2,'candidate extra edges',c3)
    print('finite exception K=3 t=2 four triples',C,'union 10; single core maximum 9')
    for K in range(1,256):
        for t in range(1,K+1):
            L,R,U=bounds(3,K,t)
            assert L<=R<=H3(K)
    print('rank 3 integer objectives through K=255',255*128)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    brute_small()
    verify_models()
    interpolate()
    print('minimal-hits audit passed')
