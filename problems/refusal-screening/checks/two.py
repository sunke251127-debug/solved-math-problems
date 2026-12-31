"""Exact solvers for two refusals via inclusion-minimal sets of known positives.
A query identifies a whole vertex. All vertices are numbered 0..n-1, source n.
No dependence on oracle.py. See the note on the derivation and pruning proofs.
"""
from functools import cache
from itertools import combinations
from math import comb

INF=10**6

def bits(word):
    while word:
        lo=word & -word
        yield lo.bit_length()-1
        word^=lo

def minimal(masks):
    raw=set(masks)
    if 0 in raw: return (0,)
    out=[]
    for a in sorted(raw,key=lambda v:(v.bit_count(),v)):
        if not any(not(b & ~a) for b in out): out.append(a)
    return tuple(out)

def exact(g,T,L=0,detail=False,profile=False,static_only=False):
    n=len(g)-1
    @cache
    def reach(v):
        m=0
        for x in g[v]: m|=(1<<x)|reach(x)
        return m
    @cache
    def best(v,F):
        return max([0]+[w+best(i,F) for i,w in g[v].items() if not F>>i&1])
    if T>best(n,0) or L>best(n,0): raise ValueError('Unattainable nominal value')
    if any(best(n,X)<T for X in [0]+[1<<i for i in range(n)]+
           [(1<<i)|(1<<j) for i,j in combinations(range(n),2)]):
        raise ValueError('Target exceeds the two-refusal optimum')

    # The family C(v,x,t) for the subproblem after the FIRST refusal x.
    @cache
    def single(v,x,t):
        if t<=0: return (0,)
        X=1<<x
        if best(v,X)<t: return ()
        opts=[]
        for y,w in g[v].items():
            if y==x: continue
            need=1<<y if best(v,X|(1<<y))<t else 0
            opts.extend(need|p for p in single(y,x,t-w))
        return minimal(opts)

    # Known positive masks that suffice if no more paid tests are allowed.
    @cache
    def double(v,t,l):
        if best(v,0)<max(t,l): return ()
        if t<=0: return (0,)
        opts=[]
        for y,w in g[v].items():
            suffix=double(y,t-w,l-w)
            if not suffix: continue
            pre=minimal((1<<y,*single(v,y,t)))
            opts.extend(a|b for a in pre for b in suffix)
        return minimal(opts)

    def works(fam,Y):return any(not(m & ~Y) for m in fam)
    def extra(fam,Y):return min(((m & ~Y).bit_count() for m in fam),default=INF)
    root=double(n,T,L)
    if not root: raise AssertionError('Full information should always suffice')
    seen=set()
    S1=S2=INF
    w1=w2=None
    def visit(U):
        nonlocal S1,S2,w1,w2
        count=U.bit_count()
        if U in seen or count>=S1: return
        seen.add(U)
        bad=[x for x in bits(U) if not works(single(n,x,T),U)]
        if not bad:
            S1=count
            w1=U
            if count<S2: S2,w2=count,(0,U)
            return
        D=sum(1<<x for x in bad)
        score=max(count,len(bad)+max(extra(single(n,x,T),D) for x in bad))
        if score<S2: S2,w2=score,(D,U & ~D)
        # Any improving strict superset must repair at least one current bad x.
        # For static minimization alone it must repair all of them.
        possible=bad if count+1<S2 else [min(bad,key=lambda x:len(single(n,x,T)))]
        for v in minimal(U|c for x in possible for c in single(n,x,T)):
            visit(v)
    for m in root: visit(m)
    assert S2<=S1

    if static_only:
        ans=dict(cost=S1,chosen=list(bits(w1)),states=len(seen),root_size=len(root))
        for f in (single,double,best,reach):f.cache_clear()
        return ans

    @cache
    def must(v,x,t):
        return sum(1<<i for i in bits(reach(v)) if i!=x and best(v,(1<<x)|(1<<i))<t)
    def after(v,x,t,Y):
        if must(v,x,t) & ~Y: return INF
        return extra(single(v,x,t),Y)
    @cache
    def unavoidable(v,t,l,Y):
        if best(v,0)<max(t,l):return INF
        if t<=0:return 0
        return min((int(not(Y>>i&1) and best(v,1<<i)<t)
                    +unavoidable(i,t-w,l-w,Y & reach(i)) for i,w in g[v].items()),default=INF)
    @cache
    def dynamic(v,t,l,Y,b):
        if b<0: return False
        fam=double(v,t,l)
        if not fam: return False
        if works(fam,Y): return True
        if not b or unavoidable(v,t,l,Y)>b: return False
        for i,w in g[v].items():
            if not (Y>>i&1) and after(v,i,t,Y)>b:continue
            if dynamic(i,t-w,l-w,Y & reach(i),b):return True
        pool=0
        for m in fam:
            if (m & ~Y).bit_count()<=b:pool|=m
        # Try promising vertices first. The second pass is needed: a query
        # that only helps a contingency may not occur in a minimal positive set.
        for cand in [pool & ~Y,reach(v) & ~Y & ~pool]:
            for x in bits(cand):
                if after(v,x,t,Y)<b and dynamic(v,t,l,Y|(1<<x),b-1): return True
        return False

    A=next((b for b in range(unavoidable(n,T,L,0),S2) if dynamic(n,T,L,0,b)),S2)
    # For every all-positive list U and budget b, pack the latest batch
    # first. The cost for a first refusal x with tested prefix S is
    # min_{C in single(n,x,T)} |S union C|, monotone in S. Hence moving
    # a feasible query later never hurts the preceding batches.
    by_round=[S2]*max(1,S2)
    by_round[0]=S1
    if profile or detail:
        for U in seen:
            count=U.bit_count()
            if count>=S2:continue
            D=sum(1<<x for x in bits(U) if not works(single(n,x,T),U))
            for budget in range(max(A,count),S2):
                active=D
                turns=1  # U minus D is reserved for the final batch
                while active:
                    later=sum(1<<x for x in bits(active)
                        if active.bit_count()+extra(single(n,x,T),active)<=budget)
                    if not later: break
                    active^=later
                    turns+=1
                if not active:
                    assert turns>=3
                    for j in range(turns-1,len(by_round)):
                        by_round[j]=min(by_round[j],budget)
        assert all(a>=b for a,b in zip(by_round,by_round[1:]))
        assert by_round[-1]>=A
    if detail:
        # Recompute the upper endpoints too, without relying on inclusions.
        assert dynamic(n,T,L,0,S2)
        return dict(A=A,B1=S1,B2=S2,B_inf=by_round[-1],by_round=by_round,first=list(bits(w2[0])),second=list(bits(w2[1])),
                    single_list=list(bits(w1)),root=[list(bits(m)) for m in root],
                    if_no={x:[list(bits(c)) for c in single(n,x,T)] for x in bits(reach(n))},
                    tested_unions=len(seen))
    for f in [dynamic,unavoidable,must,double,single,best,reach]: f.cache_clear()
    if profile:return A,S1,S2,by_round[min(2,len(by_round)-1)],by_round[-1]
    return A,S1,S2
