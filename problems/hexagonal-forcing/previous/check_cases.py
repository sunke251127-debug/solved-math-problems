"""Independent checks on the 17 cases and the 13-cell proof. Python 3.10+, networkx.
The optimum solver branches by include/exclude on the vertex set, without matching.
Run from the research directory with python supplement/check_cases.py.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import csv
import networkx as nx
from hexagons import graph, require, solve

HERE=Path(__file__).resolve().parent
EXAMPLE={(0,1),(2,1),(0,0),(1,0),(2,0),(3,0),(2,-1),
         (1,-2),(2,-2),(3,-2),(4,-2),(2,-3),(4,-3)}
OUTER={'A':{(0,0),(0,1)}, 'B':{(3,0),(2,1)},
       'G':{(1,-2),(2,-3)}, 'H':{(4,-2),(4,-3)}}
INNER={'C':{(3,1),(3,-1)},'D':{(2,-2),(2,-4)},
       'E':{(4,-2),(4,-4)},'F':{(3,-5),(3,-7)}}
# Printed Table 2 in Larson & Van Cleemput, Forcing Independence, p. 475.
TABLE2=[(0,1,0),(0,1,0),(1,2,0),(1,6,0),(7,15,0),(30,51,0),(141,190,0),
        (668,767,0),(3249,3256,0),(15666,14420,0),(75931,65298,0),
        (367664,301920,0),(1781841,1416398,17)]
def optima(g):
    vs=sorted(g)
    bits={v:1<<i for i,v in enumerate(vs)}
    nb={bits[v]:sum(bits[u] for u in g[v]) for v in vs}
    def singletons(mask):
        while mask:
            t=mask&(-mask)
            yield t
            mask^=t
    @lru_cache(None)
    def dfs(mask):
        if not mask:return (0,(0,))
        # A component split keeps both the proof of optimality and all ties.
        frontier=mask&(-mask)
        used=0
        while frontier:
            u=frontier&(-frontier)
            used|=u
            frontier=(frontier | (mask&nb[u])) & ~used
        if used!=mask:
            a,X=dfs(used)
            b,Y=dfs(mask^used)
            return (a+b,tuple(x|y for x in X for y in Y))
        v=min(singletons(mask),key=lambda v:(mask&nb[v]).bit_count())
        a,X=dfs(mask^v)
        b,Y=dfs(mask&~(nb[v]|v))
        b+=1
        return max(a,b),(X if a>=b else ()) + (tuple(y|v for y in Y) if b>=a else ())
    a,sets=dfs((1<<len(vs))-1)
    require(len(sets)==len(set(sets)) and all(m.bit_count()==a for m in sets),"DFS")
    return {frozenset(v for v,t in bits.items() if t&s) for s in sets}


def forcing_counts(fam):
    # Exact definition: count containment for every subset of size 0, 1, 2, ... .
    waiting=set(fam)
    hist=Counter()
    for k in range(len(next(iter(fam)))+1):
        if not waiting:break
        taken=set()
        for S in waiting:
            for f in combinations(S,k):
                if sum(T.issuperset(f) for T in fam)==1:
                    taken.add(S)
                    break
        hist[k]+=len(taken)
        waiting-=taken
    return +hist


def canonical(shape):
    reps=[]
    for _ in range(6):
        for T in (shape,{(r,q) for q,r in shape}):
            a,b=min(T)
            reps.append(tuple(sorted((q-a,r-b) for q,r in T)))
        shape={(-r,r+q) for q,r in shape}
    return min(reps)


def check_proof():
    g=graph(EXAMPLE)
    modules={k:set(graph(v)) for k,v in OUTER.items()} | INNER
    owner={v:k for k,T in modules.items() for v in T}
    require(sum(map(len,modules.values()))==len(g)==48 and owner.keys()==g.keys(),"partition")
    arcs={(owner[u],owner[v]) for u in g if u[1]%3==1 for v in g[u] if owner[u]!=owner[v]}
    levels=('GH','F','DE','C','AB')
    covers={p for u,v in zip(levels,levels[1:]) for p in product(u,v)}
    require(arcs==covers|{('G','D'),('H','E'),('D','A'),('E','B')},"implications")
    for block in INNER.values():
        u,v=sorted(block)
        require(v in g[u],"pair")
    fam=set()
    for s in product([0,1],repeat=8):
        x=dict(zip("ABCDEFGH",s))
        if all(x[i]<=x[j] for i,j in covers):
            fam.add(frozenset(v for v,k in owner.items() if x[k]==int(v[1]%3==1)))
    require(len(fam)==12 and fam==optima(g),"12 configurations")
    require(forcing_counts(fam)=={2:8,3:4},"13-cell spectrum")
    print("13-cell certificate PASS: 48 vertices, 8 blocks, 12 optima, f(I) = 2 x 8, 3 x 4")


def rows(name):
    with (HERE/name).open(encoding="utf-8-sig",newline='') as f:
        return list(csv.DictReader(f))


def main():
    counts=rows("summary.csv")
    require(len(counts)==13,"range")
    for i,(row,t) in enumerate(zip(counts,TABLE2),1):
        r={k:int(v) for k,v in row.items()}
        require(r["h"]==i and r["free_disks"]==sum(t) and
                (r["f0"],r["f1"],r["f2"])==t and r["perfect_f2"]==int(i==13),"Table 2")
    print("All 13 rows agree with the published f=0,1,2 counts")
    hard=rows("hard.csv")
    require(len(hard)==17,"17 cases")
    seen=[]
    profile=Counter()
    for row in hard:
        shape={tuple(map(int,c.split(':'))) for c in row['cells'].split()}
        require(len(shape)==int(row["hexagons"])==13,"h=13")
        g=graph(shape)
        H=nx.Graph(g)
        require(nx.is_biconnected(H) and nx.is_bipartite(H),"graph class")
        require(not any(nx.is_isomorphic(H,Q) for Q in seen),"isomorphic")
        seen.append(H)
        fam=optima(g)
        require(len(fam)==int(row["maximum_sets"]) and len(g)==int(row["vertices"]),"statistics")
        require(fam==set(solve(g)[1]),"two solvers agree")
        dist=forcing_counts(fam)
        require(min(dist)==2,"f=2")
        M=nx.algorithms.bipartite.maximum_matching(H)
        pm=len(M)==len(g)
        require(pm==bool(int(row["perfect"]))==(canonical(shape)==canonical(EXAMPLE)),"perfect")
        profile[(len(g),len(fam),pm)]+=1
    require(sum(n for (v,s,p),n in profile.items() if p)==1,"one matchable shape")
    print("17 non-isomorphic graphs PASS (vertices, optima, perfect):",dict(sorted(profile.items())))
    check_proof()


if __name__=='__main__':
    main()
