"""Test a one-batch list on an ordered subdivision with core alpha<=2 and r=m-3.
Identifiers are zero-based. The list consists of core IDs and private IDs from support().
"""
from itertools import combinations
from pathlib import Path
from hamming import support,graphcases
from oracle import build
import csv

def test(m,E,d,q,cap=None):
    """Return the first counterexample set or None."""
    ok=set(q)
    prep=set();full=set()
    for j,e in enumerate(E):
        a,b=e;z=m+j*d
        if b in ok and all(v in ok for v in range(z+1,z+d)):
            prep.add(e)
            if z in ok:full.add(e)
    return obstruction(m,E,prep,full,cap or (5 if d==1 else 7))

def obstruction(m,E,prep,full,cap):
    G=set(E)
    for h in range(4,min(m,cap)+1):
        for S in combinations(range(m),h):
            if any(e in full for e in combinations(S,2)):continue
            if any(sum((a,b) in G for b in S)>=h-2 and
                   sum((a,b) in prep for b in S)>=h-3 for a in S[:2]):continue
            return S
    return None

def exact_small():
    for m,d in ((4,1),(4,2),(5,1)):
        count=wins=graphs=0
        for j,E in enumerate(graphcases(m)):
            g,P=support(m,E,d)
            l,fixed,clear,V,n=build(g,m-3,d+2)
            graphs+=1
            for size in range(len(V)+1):
                for Q in combinations(V,size):
                    answer=test(m,E,d,Q) is None
                    assert answer==fixed(Q),(m,d,E,Q,answer)
                    count+=1
                    wins+=int(answer)
            clear()
        print('All lists',m,d,graphs,count,wins,flush=True)

def witness():
    K=lambda n:set(combinations(range(n),2))
    for m,d,G,miss in [(5,1,K(5)-{(0,2),(0,3),(1,4)},set()),
         (7,2,K(7),{(0,2),(0,3),(0,4),(1,5),(1,6)})]:
        E=sorted(G)
        g,P=support(m,E,d)
        Q=set(range(m))|{x for e,B in P.items() if e not in miss for x in B[1:]}
        assert test(m,E,d,Q,m-1) is None and test(m,E,d,Q)==tuple(range(m))
        print('Minimal obstruction',m,d,flush=True)

if __name__=='__main__':
    witness()
    exact_small()
