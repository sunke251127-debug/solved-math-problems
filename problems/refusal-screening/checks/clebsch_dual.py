"""Alternate lower proof via vertex masks and disjoint realisable successes.
Does not import the other programs, solver, instance tables or certificates.
"""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import sys

U=(1<<16)-1
pc=int.bit_count
def bits(s):
    while s:
        b=s&-s; yield b; s-=b

# Generate outgoing arcs by flipping exactly one or two positions, then orient.
out={}
for i in range(16):
    larger={i^(1<<j) for j in range(4)}
    larger.update(i^(1<<j)^(1<<k) for j,k in combinations(range(4),2))
    out[1<<i]=sum(1<<j for j in larger if j>i)
assert sum(map(pc,out.values()))==80

def moves(T,Y,f):
    for a in bits(T):
        if pc(out[a]&T)>f and pc(out[a]&T&Y)>=f:yield a

def negative(L,X):
    # In addition to the already negative probes, refuse every eligible
    # unasked start in the current superset at once. Stop whenever inconclusive.
    T=L|X;f=pc(X)-1
    while f>=0:
        active=sum(moves(T,X,f))
        if not active:return True
        if active&X:return False
        T^=active
        f-=pc(active)
    return False

# Only 4- and 5-element sets are used to eliminate small two-stage policies
# after negative replies at ALL first cores. Start from optimistic 4-sets,
# pretending that even unasked destinations in L have been confirmed.
@lru_cache(None)
def cases(T):
    return tuple(sum(c) for n in (4,5) for c in combinations(bits(T),n))

@lru_cache(None)
def need(S,A):
    return not any(moves(S,A,pc(S)-3))

def private_possible(H,A):
    # Every unmet constraint contains one common paid private edge.
    return any(out[i]&H&A for i in bits(H))

def all_no(L):
    forced=U
    for S in cases(L):
        if need(S,S):
            forced&=S
            if pc(forced)<2 or not private_possible(forced,L):return False
    # At most one private test. Ignore the smallest possible core as destination.
    R=L^(L&-L)
    for miss in combinations(bits(R),2):
        A=R^sum(miss)
        H=forced
        for S in cases(L):
            if need(S,S&A):
                H&=S
                if not private_possible(H,A):break
        else:return True
    for miss in bits(R):
        A=R^miss
        if all(not need(S,S&A) for S in cases(L)):return True
    return False

def shortlist():
    stats=Counter()
    keep=[]
    for L in range(1<<16):
        K=U^L
        if negative(L,K):stats['all other probes refuse']+=1;continue
        if not all_no(L):stats['all first cores refuse']+=1;continue
        X=(K-1)&K
        while X and not negative(L,X):
            X=(X-1)&K
        if X:stats['other positive subset']+=1;continue
        keep.append(L)
    print('Second lower audit',dict(stats),'left',keep,flush=True)
    assert keep==[sum(1<<i for i in (0,1,2,3,4,8,9,10,11))]
    return keep[0]

def reject_last(L):
    # A final branch with positive reply at core 7 only. Use the incidence
    # transpose and dynamic programming. Each private probe covers a subset
    # of scenarios. Remove dominated subsets. Form unions of at most b subsets.
    X=1<<7
    R=L^1
    subs=[sum(t)|X for n in range(3,10) for t in combinations(bits(L),n)]
    counts=Counter()
    for Y in range(1<<12):
        if Y&~R or pc(Y)>7:continue
        A=Y|X
        trials=[S for S in subs if need(S,S&A)]
        required=(1<<len(trials))-1
        assert required
        sets=set()
        for i in bits(L|X):
            for j in bits(out[i]&A):
                sets.add(sum(1<<k for k,S in enumerate(trials) if S&i and S&j))
        maximal=[u for u in sets if u and not any(u!=v and not u&~v for v in sets)]
        at_most=0
        for u in maximal:at_most|=u
        if at_most!=required:
            counts['impossible scenario']+=1;continue
        reachable={0}
        for left in range(7-pc(Y)):
            reachable={u|v for u in reachable for v in maximal}
        assert required not in reachable
        counts['union DP']+=1
    print('Last branch',dict(counts))
    assert sum(counts.values())==255

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    reject_last(shortlist())
    print('Alternate verification excludes 14.')
