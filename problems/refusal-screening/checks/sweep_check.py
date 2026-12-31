"""Finite exact-arithmetic audit of the varying-width sweep and the cutoffs.
The random input is fixed. For each input ALL non-stopping ordered walks
are examined. Missing draws are collected as a single weighted outcome.
"""
from fractions import Fraction as Q
from math import comb,factorial,ceil
from collections import Counter
from itertools import permutations,combinations
from random import Random

tot=Counter()
def audit(q,B,F):
    assert B>=16*q
    # F is a dictionary from edge to witness. The dummies need no truncation.
    def h(e):return q+len(F[e])
    for e,w in F.items():
        assert len(e)==q and w.isdisjoint(e) and len(w)<=B
        assert all(g==e or g&w for g in F)
    ok={e for e in F if 4*len(F[e])>=B}
    m=len(ok)
    if not m:return
    M=m*factorial(q)
    D=sum((e-{y}|{x}) not in F for e in F for x in F[e] for y in e)
    S=1-sum(Q(1,comb(h(e),q)) for e in F)
    A=[Counter() for _ in range(q)]
    fail=kill=loss=plus=minus=good=Q(0)
    # start and end are ordered tuples. The weight includes 1/M.
    def walk(t,j,p,h0,inc,dec,end):
        nonlocal fail,kill,loss,plus,minus,good
        e=frozenset(t)
        if j==q:
            assert t not in end
            end.add(t)
            good+=p;tot['ordered ends']+=1
            mass=Q(1,M*factorial(q)*comb(h(e),q))
            assert mass>=p*(1-Q(8*q*inc,B))
            loss+=max(0,p-mass)
            plus+=p*inc;minus+=p*dec
            return
        A[j][t]+=p
        choices=h(e)-j
        r=p/choices
        for i in range(j,q):
            T=list(t);T[i],T[j]=T[j],T[i]
            walk(tuple(T),j+1,r,h0,inc,dec,end)
        u=t[j];goodx=0
        for x in F[e]:
            g=e-{u}|{x}
            if g not in F:continue
            goodx+=1
            T=t[:j]+(x,)+t[j+1:]
            v=h(g)-h(e)
            assert u in F[g]
            i=inc+max(v,0);d=dec+max(0,-v)
            assert h(g)-h0==i-d
            tot['replacement moves']+=1
            if 8*len(F[g])<B:
                assert d*8>B
                kill+=r;plus+=r*i;minus+=r*d
                tot['stopped at width']+=1
            else:walk(T,j+1,r,h0,i,d,end)
        stop=r*(len(F[e])-goodx)
        plus+=stop*inc;minus+=stop*dec
        fail+=stop
    for e in ok:
        for t in permutations(sorted(e)):
            walk(t,0,Q(1,M),h(e),0,0,set())
    for j,L in enumerate(A):
        for t,p in L.items():
            a=h(frozenset(t))-j
            assert p<=Q(4*a*(B+8*q),B*M*(B+8*(q-j)))<=Q(6*a,B*M)
            tot['live states']+=1
    assert fail+kill+good==1
    assert fail<=Q(6*D,B*m) and kill<=Q(48*D,B*m)
    assert max(plus,minus)<=Q(6*D,m)
    assert S<=fail+kill+loss<=Q(75*q*D,B*m)
    tot['systems']+=1

def check_transitions():
    rng=Random(13976)
    for q,b,n,r in [(2,32,6,50),(3,48,6,20),(4,64,6,3)]:
        A=list(map(frozenset,combinations(range(n),q)))
        for _ in range(r):
            E=rng.sample(A,rng.randint(2,min(len(A),12)))
            F={}
            for i,e in enumerate(E):
                base=set(range(n))-e
                for x in sorted(base):
                    if rng.randrange(2) and all(g==e or (base-{x})&g for g in E):
                        base.remove(x)
                target=max(len(base),rng.choice([b,b//2,b//4,b//8,0]) if i else b)
                F[e]=base|set(range(n+i*b,n+i*b+target-len(base)))
            audit(q,b,F)
    assert tot['stopped at width']>0
    print('variable sweep',dict(sorted(tot.items())))

def constants():
    last=Q(1)
    for k in range(2,501):
        g=factorial(k+1);c=Q(k*(2*k+1)*g,g-1)
        p=ceil(Q(k+1,k)**k*(c+1))
        B=min((k+1)*p-1,128*k*k)
        n=B+k;N=comb(n,k);h=(k*n+k)//(k+1)
        H=h+(n-h)*comb(h,k)
        for j in (-1,1):
            assert H>h+j+(n-h-j)*comb(h+j,k)
        if B==(k+1)*p-1:
            assert B>=k*c and H>(c+1)*N
        else:
            assert k>=16 and H>35*k*N
        if k==3:assert B==219
        if k>=3:
            z=Q(k,3)**k/g
            assert z<=Q(1,24) and z<=last
            last=z
        if k>=16:
            B0=128*k*k
            R=Q(B0+k,B0)
            assert ceil(Q(4,3)*Q(4,5)**k*c*R)<=2*k
            assert 600*(k-1)*c*R/B0<=10*k
            assert Q(480,23)*Q(k*k,k-1)*R<=23*k
            assert (B0+1)//(k+1)>105*k
        if k in (2,3,4,8,16,24,32,128,500):
            print('k',k,'cubic B', (k+1)*p-1,'quadratic B',128*k*k,'used B',B)
    for k in range(2,71):
        for n in range(k+2,k+121):
            h=(k*n+k)//(k+1)
            value=lambda j:j+(n-j)*comb(j,k)
            assert all(x==h or value(x)<value(h) for x in range(k,n+1))
            for j in (k,h-1,h,n-1):
                assert k*(value(j+1)-value(j)-1)==(k*n-(k+1)*j-1)*comb(j,k-1)
    print('thresholds k=2..500, full finite objective scans',69*119)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    check_transitions();constants()
    print('sweep and thresholds audit passed')
