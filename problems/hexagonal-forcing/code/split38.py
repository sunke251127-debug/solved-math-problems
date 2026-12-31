"""A reproducible pair of order-38 witnesses.

Evaluate a second recurrence, eliminating binary variables on covers of
the order. This computation never reads the certificate pivot order or
the proposed bin counts until its final comparison. It is independent of
the Lean frontier recurrence, but shares the geometry code in lattice.py.
"""
from collections import Counter,defaultdict
import json
from pathlib import Path

from lattice import Poset, valid
from side_index import sides

ROOT=Path(__file__).resolve().parents[1]
def reduced(P):
    # Cover relation in the order of strongly connected components.
    T=range(P.n)
    return [frozenset(j for j in P.up[i] if P.up[i].isdisjoint(P.down[j])) for i in T]

def elimination(bags):
    H={}
    for B in bags:
        for i in B:
            H.setdefault(i,set()).update(B-{i})
    while H:
        def rank(i):
            L=H[i]
            return (sum(len(L-H[j]) for j in L),len(L),i)
        i=min(H,key=rank)
        N=H.pop(i)
        for j in N:
            H[j].update(N-{j})
            H[j].remove(i)
        yield i,len(N)

def factors(P):
    up=reduced(P)
    down=[{j for j in range(P.n) if i in up[j]} for i in range(P.n)]
    return [({i}|V,i,d) for i in range(P.n) for d,V in enumerate([down[i],up[i]])]


def polynomial(P):
    # Use base 2^(n+1). In a partial or final product there are at most
    # 2^n Boolean assignments contributing to any coefficient.
    step=P.n+1
    unit=1<<step
    fs=factors(P)
    initial=[b for b,_,_ in fs]
    def pack(B):
        return sum(1<<i for i in B)

    def states(B):
        bits=sorted(B)
        return [pack(i for j,i in enumerate(bits) if m>>j&1) for m in range(1<<len(bits))]

    store=[]
    for B,i,d in fs:
        anchor=1<<i
        others=pack(B-{i})
        values={}
        for x in states(B):
            lower=d==0
            inc=bool(x&anchor)
            if lower and not inc and x&others: continue
            if not lower and inc and x&others!=others: continue
            pays=(lower and inc and not (x&others)) or (not lower and not inc and x&others==others)
            values[x]=unit if pays else 1
        store.append((B,pack(B),values))
    width=0
    for i,w in elimination(initial):
        width=max(width,w)
        take=[f for f in store if i in f[0]]
        store=[f for f in store if i not in f[0]]
        B=set().union(*(b for b,_,_ in take))-{i}
        assert len(B)==w
        values={}
        for y in states(B):
            s=0
            for x in (y,y|(1<<i)):
                z=1
                for _,mask,tbl in take:
                    z*=tbl.get(x&mask,0)
                s+=z
            if s:values[y]=s
        store.append((B,pack(B),values))
    z=1
    for b,_,f in store:
        assert not b
        z*=f[0]
    data=[]
    while z:
        data.append(z&(unit-1))
        z>>=step
    return width,data


def readings(A):
    M=defaultdict(list)
    vals=Counter()
    for _,X,p,U in sides(A):
        vals[len(U)]+=1
        M[X].append(len(U)-2)
    groups=sorted(sorted(z) for z in M.values() if len(z)==3)
    h=len(A)
    remainder=sorted(m for d in range(1,h) for m in [d]*(vals[d+2]-vals[h-d+2]))
    return sorted(vals.items()),groups,remainder

# The common central patch. Two ports of the central region are used
# by the six-cell terminals, another by a four-cell terminal.
CORE=frozenset([
    (-3,3),(-2,3),(-1,1),(-1,2),(0,0),(0,1),(0,3),(0,5),
    (1,0),(1,2),(1,3),(1,4),(2,0),(2,1),(3,-1),(3,1),(3,2),
    (4,-2),(4,-1),(4,1),(5,-2),(5,-1),(6,-1),(7,-2)])
SITES=[((-3,4),4,28),((-1,0),0,20),((5,-3),1,0),((7,-1),3,0),((1,5),3,20)]
LEAF=(6,0,())
BRANCH=(0,1,((1,(LEAF,)),))


def make(lengths):
    """Only an example generator. Its placement decisions carry no proof."""
    from trees import orientations, attached, closed, transform, index, Site, O, dist
    from room_windows import windows
    assert len(lengths)==5 and min(lengths)>=1
    tips=[transform(orientations(BRANCH)[idx],O,0,p,t) for p,t,idx in SITES]
    A=CORE.union(*tips)
    assert len(A)==189
    def next_branch(A,X):
        options=[]
        for _,W,V in windows(A):
            if len(W)!=2:continue
            for p in V & X:
                d=index(p,W)
                ban=closed(A-Site(p,d).cap())
                for U in attached((BRANCH,)):
                    Y=transform(U,O,0,p,d)
                    if not Y & ban:options.append(Y)
        return max(options,key=lambda Y:(sum(dist(p) for p in Y),sorted(Y)))

    for n,X in zip(lengths,tips):
        for _ in range(n-1):
            X=next_branch(A,X)
            assert len(X)==35 and not A & X
            A=A|X
    x=min(i for i,j in A)-2
    y=min(j for i,j in A)-2
    return {(i-x,j-y) for i,j in A}


def examples(u=1,v=1,w=2):
    """Two different groupings proposed by the arm interchange."""
    assert min(u,v,w)>0 and v<w
    return [make([u,v,u+v,w,u+w]),make([u,w,u+w,v,u+v])]


def main():
    records=json.loads((ROOT/'data/split38.json').read_text(encoding='utf8'))
    assert len(records)==2 and [r['id'] for r in records]==['A','B']
    boards=examples()
    out=[]
    for r,A in zip(records,boards):
        assert sorted(A)==list(map(tuple,r['cells']))
        assert valid(A) and r['k']==38 and len(A)==(35*38-14)//4==329
        P=Poset(A)
        width,p=polynomial(P)
        assert width==3 and p==r['bins'] and next(i for i,f in enumerate(p) if f)==38
        assert len(P.sources)==len(P.sinks)==38 and P.n==217
        T,V,Z=readings(A)
        out.append((T,V,Z))
        print(r['id'],len(A),P.n,V,p[38],sum(p))
    assert out[0][0]==out[1][0]
    assert out[0][1]!=out[1][1]
    assert out[0][2]==out[1][2]==[140,259,294,294]
    print('Shared histogram:',out[0][0])


if __name__=='__main__':
    main()
