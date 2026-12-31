"""Successful paths and zero-credit decision trees. Python 3.10+.
Run in this directory with python -B positive.py. No third-party packages.
This program checks finite cases. Universal proofs are given in Successful-paths.pdf.
"""
from itertools import combinations
from functools import cache
from math import comb,inf
from pathlib import Path
from collections import Counter
import csv
from zero import formula as single_failure
from laminar import l2,z2cap,fixed

OUT=Path(__file__).resolve().parent/'结果'

def optimize(costs):
    # costs[v] is the number of cells or nodes with next-stage value v.
    count=sum(costs.values())
    best=(count,0)
    for q,m in sorted(costs.items()):
        count-=m
        best=min(best,(q+count,q))
    return best

@cache
def paths(h,n,p):
    if not h*n:return 0,0
    if p==0:return inf,0
    if p==1:return h*n,0
    if p>h+n-1:return paths(h,n,h+n-1)
    freq=Counter(paths(i,j,p-1)[0] for i in range(1,h+1) for j in range(1,n+1))
    return optimize(freq)

def columns(h,n,p):
    v,q=paths(h,n,p)
    paid=[sum(paths(k,s,p-1)[0]>q for s in range(1,n+1)) for k in range(h,0,-1)]
    assert v==q+sum(paid)
    return paid

def target(f,n):
    return max(m+(f+n-m)*comb(m,f) for m in range(f,f+n))

@cache
def single_cap(f,n):
    if not n:return 0
    if not f:return n
    add=max((n-1-i)*comb(f+i,f) for i in range(n))
    rec=1+single_cap(f-1,n)+add
    if f<=2 or n<=4:return target(f,n)
    return min(rec,comb(f+n+1,f+1)-1)

@cache
def upper(h,n,p):
    if not n*h:return 0
    if not p:return inf
    a=h+n-1
    if h==1 or n==1 or p>=a-1:return a
    if p==1:return single_cap(h-1,n)
    if h==2:return single_failure(a,p)
    if n==2:return h+(h+p-1)//p
    # No optimality assumption on buying only a prefix.
    costs=Counter()
    for i in range(1,h+1):
        for j in range(1,n+1):
            costs[upper(i,j,p-1)]+=comb(h+n-i-j,h-i)
    return optimize(costs)[0]

def bounds(f,a,p):
    h,n=f+1,a-f
    if f<0 or n<=0 or p<=0:raise ValueError((f,a,p))
    if f==1:return (single_failure(a,p),)*2
    low=paths(h,n,p)[0]
    if p==1:low=max(low,target(f,n))
    if f==2 and p==2:low=max(low,l2(a))
    high=upper(h,n,p)
    assert a<=low<=high
    return low,high

def value_checks():
    for h in range(1,14):
        for n in range(1,18):
            f,a=h-1,n+h-1
            assert single_cap(f,n)>=target(f,n)
            if f and n in (2,3,4) and (f,n)!=(3,4):
                e=max((n-1-i)*comb(f+i,f) for i in range(n))
                assert single_cap(f-1,n)+1+e==target(f,n)
            if n==3:assert target(f,n)==comb(f+3,2)
            if n==4 and f>=3:assert target(f,n)==f+3+comb(f+3,3)
            for p in range(1,a+1):
                v,q=paths(h,n,p)
                lo,hi=bounds(f,a,p)
                assert v==paths(n,h,p)[0]
                assert a<=v<=lo<=hi
                assert v>=min(2*a-1-p,a+min(h,n)-1)
                assert v+p>=2*(h+n)-3-max(abs(h-n)-1,0)
                assert (v==a)==(min(h,n)==1 or p>=a-1)
                assert (hi==a)==(min(h,n)==1 or p>=a-1)
                if p>=max(h,n)-1:assert v==lo==hi==a+max(0,a-1-p)
                if p>1:assert v<=paths(h,n,p-1)[0] and hi<=upper(h,n,p-1)
                if min(h,n)==2:
                    k=max(h,n)
                    assert v==k+(k+p-1)//p
                if h==3 and p==2:assert hi<=z2cap(a)
                if p==2:
                    assert (v,q)==min((x+sum(max(0,n-x//i) for i in range(1,h+1)),x)
                                      for x in range(h*n+1))
                if h<=6 and n<=9 and p<=6:
                    # Invert by direct enumeration of all integer reserves.
                    def cost(x):
                        return x+sum(min(b for b in range(n+1) if paths(i,n-b,p-1)[0]<=x)
                                     for i in range(1,h+1))
                    assert (v,q)==min((cost(x),x) for x in range(h*n+1))
                yield f,a,p,h,n,v,q,lo,hi,int(lo==hi)

def path_tree(h,n):
    """Nodes are decisions. A leaf certificate records its positive nodes."""
    anc=[]
    paths=[]
    def visit(i,j,prior,positive):
        if not j:
            paths.append(positive)
            return
        if not i:return
        z=len(anc)
        anc.append(prior)
        visit(i,j-1,prior+(z,),positive+(z,))
        visit(i-1,j,prior+(z,),positive)
    visit(h,n,(),())
    assert len(anc)==comb(h+n,h)-1
    assert len(paths)==comb(h+n-1,n)
    return tuple(anc),tuple(paths)

def quotients(anc):
    """Restricted growth strings, forbidding repeats on ancestor chains."""
    def add(t,colors):
        if len(t)==len(anc):
            yield t
            return
        ban={t[z] for z in anc[len(t)]}
        for c in range(colors+1):
            if c not in ban:yield from add(t+(c,),max(c+1,colors))
    yield from add((),0)

def matrix(terms,assignment):
    return tuple(sorted({sum(1<<assignment[z] for z in t) for t in terms}))

def bits(v):
    while v:
        yield v&-v
        v&=v-1
def choose(v,t):
    for c in combinations(bits(v),t):
        yield sum(c)

def oracle(C,f,p):
    """Independent exhaustive model on successful certificates. No optimal-
    prefix restriction. Each purchased set and its failure subsets are legal.
    A state stores exactly the family of residual paths and the failure cap."""
    @cache
    def game(sets,remaining,rounds):
        if not sets:return inf
        if not sets[0]:return 0
        if not rounds:return inf
        rank=min(c.bit_count() for c in sets)
        if not remaining:return rank
        alive=0
        for c in sets:alive|=c
        best=inf
        # At least rank successes and remaining failures can be forced.
        first_min=rank+remaining if rounds==1 else 1
        for size in range(first_min,alive.bit_count()+1):
            if size>=best:break
            for P in choose(alive,size):
                care=0
                for z in range(min(remaining,size),-1,-1):
                    for D in choose(P,z):
                        if rounds==1:
                            if not any(c&(D|~P)==0 for c in sets):care=inf
                        else:
                            S=tuple(sorted({c&~P for c in sets if not c&D}))
                            care=max(care,game(S,remaining-z,rounds-1))
                        if size+care>=best:break
                    if size+care>=best:break
                best=min(best,size+care)
                if best==rank+remaining:break
            if best==rank+remaining:break
        return best
    v=game(C,f,p)
    game.cache_clear()
    return v

def catalogue():
    for h,n in [(1,3),(3,1),(2,2),(3,2),(2,3)]:
        anc,terms=path_tree(h,n)
        cat=set()
        qcount=0
        for assignment in quotients(anc):
            qcount+=1
            cat.add(matrix(terms,assignment))
        original=matrix(terms,tuple(range(len(anc))))
        for p in range(1,h+n):
            costs=[oracle(v,h-1,p) for v in sorted(cat)]
            t=oracle(original,h-1,p)
            lo,hi=bounds(h-1,h+n-1,p)
            assert t==paths(h,n,p)[0]
            assert lo==hi==max(costs)
            print('exact search',h,n,p,qcount,len(cat),min(costs),max(costs),flush=True)
            yield h,n,p,len(anc),qcount,len(cat),t,min(costs),max(costs)

def bridge():
    # The only attempted equality in the failed first expansion at f=3,n=4.
    # Four cores. Every missed pair gets two distinct private labels.
    cores=set(range(4))
    terms=[]
    for i,pair in enumerate(combinations(cores,2)):
        terms.append((cores-set(pair))|{4+2*i,5+2*i})
    hits=[set(S) for S in combinations(range(16),3) if all(set(S)&D for D in terms)]
    assert len(hits)==16
    n=survive=0
    for W in combinations(range(16),5):
        n+=1
        if all(set(T) in hits for T in combinations(W,3)):survive+=1
    assert n==4368 and not survive
    print('Bridge at f=3,n=4: transversals',len(hits),'five-sets',n,'survivors',survive,flush=True)
    yield len(terms),len(hits),n,survive

def write(file,head,rows):
    results=list(rows)
    with (OUT/file).open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(head.split())
        w.writerows(results)
    print('Created',file,len(results),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use -O.')
    OUT.mkdir(exist_ok=True)
    write('successful_costs.csv','f a p h n tree_cost reserve lower upper exact',value_checks())
    write('successful_bridge.csv','terms transversals candidates survivors',bridge())
    write('successful_search.csv','h n p nodes partitions distinct_matrices canonical minimum maximum',catalogue())
