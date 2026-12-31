"""Exhaust small labelled families with no isolated vertex on the first side.
The checks here are tests of the structural lemmas, not part of the finite
certificate. The witnesses are chosen independently by direct minimization.
"""
from itertools import combinations,permutations
from math import comb,factorial,lcm
from pathlib import Path
from collections import Counter
from functools import cache
import csv
OUT=Path(__file__).resolve().parent/'结果'

def bits(m):
    while m:
        x=m&-m;yield x;m-=x
@cache
def masks(m,k):
    return tuple(sum(q) for q in combinations(bits(m),k))
@cache
def orders(V):
    return list(permutations(bits(V)))

def replay(F,C,k,V):
    """Check the order events without continuous random variables."""
    for order in orders(V):
        prefix=0
        for point in order:
            prefix|=point
            done=[e for e in F if e&prefix==e]
            if done:break
        ok=sum(not (prefix&C[e]) for e in done)
        assert ok<=1 and (not ok or len(done)==1)
        # e is witnessed by a defect exactly when a single C-point
        # preceded the completing point and the swapped edge was absent.
        hits=[]
        for e in done:
            x=C[e]&prefix
            if x.bit_count()==1 and (e^point^x) not in F:
                hits.append(x)
        assert len(set(hits))==len(hits)<=k and not(ok and hits)
        if k==2:
            charged=0
            for e in done:
                x=prefix&C[e]
                if x.bit_count()!=1:continue
                v=e^point
                if v|x in F:continue
                if any((x|z) in F for z in bits(prefix&~(x|e))):continue
                if point|x in F:
                    assert len(done)==2
                    charged+=1
                else:
                    assert done==[e]
                    charged+=2
            assert charged<=2 and not (ok and charged)
    return factorial(V.bit_count())

def updates(F,C,k,V):
    # Enlarge all witnesses to uniform size N-k with private points.
    N=max(k+1,max((e|C[e]).bit_count() for e in F))
    nxt=V.bit_count()
    U={}
    for e in F:
        h=k+C[e].bit_count()
        U[e]=e|C[e]|(((1<<(N-h))-1)<<nxt)
        nxt+=N-h
    D=sum(1 for e in F for y in bits(e) for x in bits(U[e]^e) if e^y^x not in F)
    miss=sum(comb(N,k)-sum((g&U[e])==g for g in F) for e in F)
    assert 2*miss*(N-k+1)<=comb(N,k)*(k+1)*D
    # The output counts from a uniform list of ordered edges must be
    # uniform, for each coordinate separately. Check inverses too.
    count=0
    for pos in range(k):
        freq=Counter()
        for e in F:
            for perm in orders(e):
                a=list(perm)
                for q in bits(U[e]&~sum(a[:pos])):
                    b=a.copy()
                    if q&e:
                        ix=b.index(q);b[pos],b[ix]=b[ix],b[pos]
                    elif (e^a[pos]^q) in F:
                        b[pos]=q
                        assert (U[sum(b)]&a[pos]) and sum(b) in F
                    freq[tuple(b)]+=1
                    count+=1
        assert len(freq)==len(F)*factorial(k)
        assert set(freq.values())=={N-pos}
    return count

def verify(k,size):
    V=(1<<size)-1
    possible=masks(V,k)
    incidence={}
    for d in range(size+1):
        for q in masks(V,d):
            incidence[q]=sum(1<<i for i,e in enumerate(possible) if e&q)
    opt={e:tuple(s for w in range(size-k+1) for s in masks(V^e,w)) for e in possible}
    unit=lcm(*(comb(n,j) for n in range(k,size+1) for j in (k,k-1)),
             *(z*(z-1)*(z-2) for z in range(3,size+1)))
    cases=permcount=upcount=defects=0
    for family in range(1,1<<len(possible)):
        if any(not (family&incidence[v]) for v in bits(V)):continue
        F={possible[q.bit_length()-1] for q in bits(family)}
        C={e:next(x for x in opt[e] if (family&~incidence[x]).bit_count()==1) for e in F}
        H={e:k+C[e].bit_count() for e in F}
        n=max(k+1,max(H.values()))
        slack=unit-sum(unit//comb(H[e],k) for e in F)
        assert slack>=0
        degrees={v:sum(bool(e&v) for e in F) for v in bits(V)}
        Dv={v:0 for v in bits(V)}
        L=0
        count=0
        for e in F:
            h=H[e]
            for y in bits(e):
                candidates=set(bits(C[e]))
                missing={x for x in candidates if (e^x^y) not in F}
                for x in candidates-missing:
                    g=e^x^y
                    assert ((e|C[e])&~(g|C[g])).bit_count()<=len(missing)
                for v in bits(e^y):Dv[v]+=len(missing)
                count+=len(missing)
            if k==2:
                for x in bits(C[e]):
                    neighbours=sum(w for w in bits(V^x) if x|w in F)
                    z=h+(neighbours&~(C[e]|e)).bit_count()
                    weight=(4,1,0)[(neighbours&e).bit_count()]
                    L+=weight*(unit//(z*(z-1)*(z-2)))
        assert unit*count<=4*k*(k+1)*(4*k)**(k+1)*n**(k+1)*slack
        if k==2:
            assert L<=slack
            maximum=max(j+(n-j)*comb(j,2) for j in range(2,n+1)) if n>=4 else 4
            assert size+sum(n-h for h in H.values())<=maximum
        assert sum(Dv.values())==(k-1)*count
        for v in bits(V):
            h=max(H[g] for g in F if v&g)
            r=unit-sum(unit//comb(H[g]-1,k-1) for g in F if v&g)
            assert 0<=r and (h-1)*r<=(k-1)*unit*Dv[v]
            if h-1-Dv[v]>=k-1:
                assert degrees[v]>=comb(h-1-Dv[v],k-1)
        if size<=5:
            permcount+=replay(F,C,k,V)
            upcount+=updates(F,C,k,V)
        cases+=1
        defects+=count
    return (k,size,cases,defects,permcount,upcount)

def run():
    OUT.mkdir(exist_ok=True)
    rows=[]
    for k,last in ((2,6),(3,5),(4,5)):
        for n in range(k,last+1):
            z=verify(k,n)
            print(z,flush=True);rows.append(z)
    print('sums',list(map(sum,zip(*rows)))[2:])
    with (OUT/'isp_examples.csv').open('w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp);w.writerow(['k','first_union','systems','defects','permutations','ordered_draws']);w.writerows(rows)
if __name__=='__main__':run()
