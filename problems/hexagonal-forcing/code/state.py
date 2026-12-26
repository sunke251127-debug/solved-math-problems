"""Enumerate local monotone assignments and their flippable coordinates.
A state is an integer bit mask; a 1 selects the black endpoint.
"""
from lattice import *

def states(P):
    up=[sum(1<<j for j in P.up[i]) for i in range(P.n)]
    down=[sum(1<<j for j in P.down[i]) for i in range(P.n)]
    full=(1<<P.n)-1
    by_size=sorted(range(P.n),key=lambda i:-(1+len(P.up[i]))*(1+len(P.down[i])))
    def rec(a,b):
        if a|b==full:
            mobile=sum(1<<i for i in range(P.n) if not (down[i]&a if a>>i&1 else up[i]&b))
            yield a,mobile
        else:
            i=next(i for i in by_size if not ((a|b)>>i&1))
            yield from rec(a|(1<<i)|up[i],b)
            yield from rec(a,b|(1<<i)|down[i])
    yield from rec(0,0)

def masks(S):
    seq=sorted(S)
    for i in range(len(seq)+1):
        yield from combinations(seq,i)

def robust(P):
    rows=list(states(P))
    src=sum(1<<i for i in P.sources)
    ans={}
    for L in masks(P.terminals):
        used=sum(1<<i for i in L)
        ans[L]=min((m & (~used | ~(src^a))).bit_count() for a,m in rows)
    return ans
