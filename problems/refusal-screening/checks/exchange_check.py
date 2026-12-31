"""Exhaustive closing-pair transport and link check with integer masses.
An order with a prefix of size j and a fixed next point has multiplicity
j! (u-j-1)!. No floating point tests are used.
"""
from math import comb, factorial, lcm
from itertools import combinations,product
from collections import Counter, defaultdict
from fractions import Fraction as Q
import random
C=Counter()
def bits(U):
    while U:
        x=U&-U;yield x;U^=x
def subsets(U):
    Y=U
    while True:
        yield Y
        if Y==0:return
        Y=(Y-1)&U

def defect(F,k,U,B):
    D={e:sum((e^x^y) not in F for x in bits(b) for y in bits(e)) for e,b in F.items()}
    S=1-sum(Q(1,comb(k+b.bit_count(),k)) for b in F.values())
    R=sum(Q(D[e],k*b.bit_count()) for e,b in F.items() if b)
    assert 0<=S<=R
    # Full link converse, including witnesses outside the link support.
    if k>1:
        total=0
        for v in bits(U):
            G={e^v:b for e,b in F.items() if e&v}
            if not G: continue
            E={e:sum((e^x^y) not in G for y in bits(e) for x in bits(b)) for e,b in G.items()}
            H=1-sum(Q(1,comb(k-1+b.bit_count(),k-1)) for b in G.values())
            J=sum(Q(E[e],(k-1)*b.bit_count()) for e,b in G.items() if b)
            assert 0<=H<=J
            total+=J
            C['links']+=1
        assert total==k*R
    return S,D

def transport(F,k,u):
    U=(1<<u)-1
    B=max(b.bit_count() for b in F.values())
    n=k+B
    fact=factorial(u)
    S,D=defect(F,k,U,B)
    T=sum(Q(D[e],comb(k+b.bit_count(),k)) for e,b in F.items())
    den=factorial(k+1)
    assert T*(den-1)<=den*k*(2*k+1)*n*S
    def close(Y,x):
        # 0 = independent, -1 = bad, positive = unique good edge.
        H=Y|x
        edges=[e for e in F if H&e==e]
        if not edges:return 0
        G=[e for e in edges if not F[e]&H]
        assert not G or len(G)==len(edges)==1
        return G[0] if G else -1
    w=[factorial(i)*factorial(u-i-1) for i in range(u)]
    good={};bad={};ng=Counter();keep=Counter()
    for Y in range(U):
        if any(Y&e==e for e in F):continue
        L=0
        for y in bits(U^Y):
            e=close(Y,y)
            if not e:continue
            v=Y.bit_count()
            if e<0:
                bad[Y,y]=w[v]
            else:
                assert e&y
                good[Y,y]=e
                ng[e,y]+=w[v]
                keep[e,y]+=w[v]*min(u,n*(v+1))
                L+=1
        assert L<=B+1
    assert sum(bad.values())==fact*S
    assert sum(ng.values())+sum(bad.values())==fact
    for e,b in F.items():
        for y in bits(e):
            assert ng[e,y]*k*comb(k+b.bit_count(),k)==fact
            assert keep[e,y]*den>=ng[e,y]*u*(den-1)
    sparse={}
    if k>=3 and B:
        for v in bits(U):
            A=[e for e,b in F.items() if e&v and b.bit_count()*4>=3*B]
            if A and 2*sum(1 for e,b in F.items() if e&v and b.bit_count()*2>=B)<B:
                sparse[v]=min(A)
    C['sparse points']+=len(sparse)
    inp=Counter();normal=Counter();anchor=Counter();byv=Counter()
    m=lcm(*range(1,k+1))
    for (Y,y),e in good.items():
        i=Y.bit_count()
        M=w[i]*min(u,n*(i+1))
        P=w[i]*min(k*u,3*n*(i+1))*m
        fixed=[v for v in bits(e^y) if sparse.get(v)==e]
        active=Counter()
        for x in bits(F[e]):
            absent=(e^x^y) not in F
            if not absent and not fixed:continue
            g=good.get((Y,x),-1 if (Y,x) in bad else 0)
            sel=[v for v in fixed if g<=0 or not g&v]
            if not absent and not sel:continue
            if not g:
                targets=[(Y|x,y)];mode=1
            elif g<0:
                targets=[(Y,x)];mode=2
            else:
                Z=g&Y&~e
                assert Z and Z.bit_count()==(e&~y&~g).bit_count()
                targets=[(Y^x^z,y) for z in bits(Z)];mode=3
                assert all(good[W,Y^x^W]==g for W,a in targets)
            assert all(t in bad for t in targets)
            if absent:
                normal[targets[0]]+=M
                inp[mode]+=M
                C['defect route '+str(mode)]+=1
            for v in sel:
                active[v]+=1
                byv[v]+=P
                for t in targets:anchor[t]+=P//len(targets)
                C['sparse route '+str(mode)]+=1
        assert all(4*active[v]>=B for v in fixed)
    assert sum(normal.values())==sum(inp.values()) and sum(anchor.values())==sum(byv.values())
    assert sum(inp.values())*den*k>=fact*T*(den-1)*u
    assert all(a<=(2*k+1)*n*u*bad[t] for t,a in normal.items())
    assert all(a<=5*k*n*k*u*m*bad[t] for t,a in anchor.items())
    for v in sparse:
        assert byv[v]*24*4*k*comb(n,k)>=fact*(k-1)*23*B*k*u*m
    if sparse:assert len(sparse)*23*(k-1)*B<=480*k*k*n*comb(n,k)*S
    C['systems']+=1
    C['good closings']+=len(good);C['bad closings']+=len(bad)

def family(k,u):
    U=(1<<u)-1
    A=[I for I in range(U+1) if I.bit_count()==k]
    for F in range(1,1<<len(A)):
        E=tuple(A[i] for i in range(len(A)) if F>>i&1)
        Bs=[list(b for b in subsets(U^e) if all(b&g for g in E if g!=e)) for e in E]
        for Qs in product(*Bs):yield dict(zip(E,Qs))

def explicit():
    # A false shortcut: multiple inverse edges need not be one-swap neighbors.
    F={7:8,25:2} # e1={0,1,2}, e2={0,3,4} with y=0
    W=30
    assert len([e for e,b in F.items() if e&1 and (W|1)&e==e and (W&b).bit_count()==1])==2
    assert all((e^y^x) not in F for e,b in F.items() for y in bits(e) for x in bits(b))
    print('inverse-multiplicity counterexample',F,'prefix',W,'last bit 1')
    transport(F,3,5)
    # Larger witnesses are needed for sparse markers. The two cores differ
    # by one entry besides the extension, so a marked third route occurs.
    for b in (6,7,8):
        for k in (3,4):
            u=b+k+1
            e=(1<<k)-1;g=e^1^2^(1<<k)^(1<<(k+1))
            A=(1<<u)-1
            F={e:A^e^(1<<(k+1)),g:A^g^2}
            transport(F,k,u)
    transport({7:8+32+64+128+256+512,25:4+32+64+128+256+512},3,10)
    # More than one possible z, nontrivial fractional splitting.
    e=15;g=8+16+32+64
    transport({e:16+128+256+512+1024+2048,g:1+128+256+512+1024+2048},4,12)

def main():
    if not __debug__:raise RuntimeError('assertions required')
    for k,u in [(1,3),(2,3),(2,4),(3,4),(2,5),(3,5)]:
        c=0
        for F in family(k,u):
            transport(F,k,u);c+=1
        print('exhaustive k, ground size, systems',k,u,c,flush=True)
    rng=random.Random(380076)
    for k,u in [(2,7),(3,8),(4,9),(5,9)]:
        A=[x for x in range(1<<u) if x.bit_count()==k]
        for _ in range(90):
            E=rng.sample(A,rng.randint(1,min(17,len(A))))
            opts=lambda e:[z for z in subsets(((1<<u)-1)^e) if all(g&z for g in E if g!=e)]
            transport({e:rng.choice(opts(e)) for e in E},k,u)
    explicit()
    print('closing-pair totals',dict(sorted(C.items())))
    assert all(C['sparse route '+str(i)] for i in range(1,4))
    print('closing-pair transport audit passed')
if __name__=='__main__':main()
