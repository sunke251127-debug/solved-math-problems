"""Exhaustive lower bound for the 16-core example, even for arbitrary mixed first lists.
All operations are integer set operations, without any solver or file input.
"""
from itertools import combinations
from collections import Counter
from clebsch import E, G, R
from hamming import conflicts

ALL=frozenset(R)
N=[frozenset(j for i,j in E if i==x) for x in R]
pairs=[frozenset(E[i]+E[j]) for i,j in conflicts(E)]
assert len(pairs)==40

def stopset(L,X):
    # X are first-batch positive cores. All paid tests outside X are negative.
    # Additional unasked failures Z forbid every first accepted vertex.
    Z=set()
    while len(Z)<len(X):
        T=L.union(X)-Z
        f=len(X)-1-len(Z)
        ok=[v for v in T if len(N[v]&T)>=f+1 and len(N[v]&X)>=f]
        if not ok:
            assert Z<=L
            assert all(len(N[v]&T)<f+1 or len(N[v]&X)<f for v in T)
            return Z
        if any(i in X for i in ok):return None
        Z.add(min(ok))
    return None

def screen(L):
    K=ALL-L
    if len(K)>10:return 'degree'
    if sum(S<=L for S in pairs)>1:return 'paired'
    if stopset(L,K) is not None:return 'allK'
    for j in range(len(K)-1,1,-1):
        for X in combinations(sorted(K),j):
            if stopset(L,frozenset(X)) is not None:return 'someK'
    return 'keep'

def few_private(L):
    # First reply: all paid cores negative and all paid private vertices positive.
    # A necessary test uses only subsets of four and five core survivors.
    t=len(L)
    demand=[]
    for n in [4,5]:
        for P in combinations(sorted(L),n):
            T=frozenset(P)
            H=tuple(N[v]&T for v in P[:2] if len(N[v]&T)>=n-2)
            B=frozenset(e for e in combinations(P,2) if e in G)
            demand.append((n-3,H,B))
    demand.sort(key=lambda t:len(t[2]))
    for b in (t-3,t-2):
        for Y in combinations(sorted(L)[1:],b):
            A=set(Y);allowed=None
            for f,H,B in demand:
                if any(len(h&A)>=f for h in H):continue
                if b==t-2:break
                cur={e for e in B if e[1] in A}
                allowed=cur if allowed is None else allowed&cur
                if not allowed:break
            else:return True
    return False

def can_hit(clauses,left):
    # Search every possible way of meeting a shortest remaining constraint.
    if not clauses:return True
    if left==0:return False
    smallest=min(clauses,key=len)
    return any(can_hit([T for T in clauses if e not in T],left-1) for e in smallest)

def last(L):
    X={7};assert X<=ALL-L and min(X|L)==0 and len(L)==9
    # The first reply is positive at 7 and at all first private probes.
    # There are only 7 paid slots beyond the first core probes, including any first private probes.
    stats=Counter()
    for k in range(8):
        for Y in combinations(sorted(L)[1:],k):
            A=X.union(Y);clauses=[]
            for h in range(4,11):
                for add in combinations(sorted(L),h-1):
                    S=X.union(add)
                    if any(len(N[v]&S)>=h-2 and len(N[v]&S&A)>=h-3 for v in S):continue
                    bad={e for e in E if e[0] in S and e[1] in S and e[1] in A}
                    clauses.append(bad)
                if clauses and not min(map(len,clauses)):break
            assert not can_hit(clauses,7-k),(Y,clauses)
            stats[k]+=1
    assert sum(stats.values())==255
    print('Last first core set, only 7 accepts. All 255 choices of paid core destinations fail.')

def verify_lower():
    survivors=[]
    counts=Counter()
    for k in range(17):
        for y in combinations(R,k):
            L=frozenset(y)
            tag=screen(L);counts[tag]+=1
            if tag=='keep' and few_private(L):survivors.append(sorted(L))
    assert sum(counts.values())==65536
    print('First core sets',dict(counts),flush=True)
    print('After all first cores reject',survivors,flush=True)
    assert survivors==[[0,1,2,3,4,8,9,10,11]]
    last(frozenset(survivors[0]))
    print('Budget 14 excluded.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Disable -O')
    verify_lower()
