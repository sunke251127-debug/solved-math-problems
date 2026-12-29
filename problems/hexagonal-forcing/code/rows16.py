"""Rooted degree signatures for extremal systems with k=4n+4.
Enumerate abstract trees by branch size, not by growing polyhexes.
At k=16 give actual 136-cell shapes and verify each one using blocks.cpp.
"""
import argparse
from functools import cache
from pathlib import Path
import json
from trees import assignments, key, restore, layouts, O, Site, transform, closed, merge, H
from lattice import Poset
from blockcheck import solve
from lattice_types import motions, classify, linear

BASE = Path(__file__).resolve().parents[1]
OUT = BASE/'data'/'sixteen.json'


@cache
def leaves(branch):
    return sum(map(leaves,branch)) if branch else 1


@cache
def forest(b,d):
    """Unordered forest on b ordinary sinks with d rooted components."""
    if not d:
        return ((),) if not b else ()
    if b<d:
        return ()
    if d==1:
        return tuple((p,) for p in tree(b))
    return tuple((first,)+rest for size in range(1,b-d+2)
                 for first in tree(size) for rest in forest(b-size,d-1)
                 if first<=rest[0])


@cache
def tree(b):
    # At most five children in addition to the parent of the root sink.
    return tuple(p for d in range(min(6,b)) for p in forest(b-1,d))


def patterns(n):
    for q in (4,6,8):
        z = 8-q
        b = n+z//2
        a = n-z//2
        if a<0:
            continue
        for d in range(max(1,z),min(q,b,a+z)+1):
            for u in range(z,b+1):
                for red in forest(u,z):
                    for blue in forest(b-u,d-z):
                        L = sum(map(leaves,red+blue))
                        signature = (q,d,L,red.count(()))
                        yield signature,(red,blue)


def node(k, *kids):
    return k,tuple(kids)


def source(Y):
    return node(0,(1,sink(Y)))


def sink(Y):
    return node(6,*((0,source(Z)) for Z in Y))


def convert(q,red,blue):
    return node(q if q!=4 else 0,*[(1,sink(Y)) for Y in red],*[(0,source(Y)) for Y in blue])


def frames(U):
    x, kids = U
    return assignments(x, (1 if x==0 else 0,)+tuple(v for v,_ in kids))


def pose(X,u,v,flip=False):
    return transform(X,u.p,u.i,v.p,v.i,flip)


def rooms():
    return sorted(layouts(2),key=lambda pair:(sorted(pair[0]),pair[1][0].p,pair[1][0].i))


# A bounded search for witnesses. No failure of this search is an exclusion.
def realize(root,budget,kind=None):
    orig = Site(O,0)
    @cache
    def arms(U):
        known = set()
        for T, (v,) in rooms():
            for B in bodies(U):
                Y = pose(B,orig,v)
                if Y.isdisjoint(closed(T)-{v.p}) and O not in closed(Y):
                    known.add((T-orig.cap())|Y)
        return sorted(known,key=sorted)

    @cache
    def pools(S,z,U):
        ban = closed(S-z.cap())
        return [B for Y in arms(U) if (B:=pose(Y,orig,z)).isdisjoint(ban)]

    @cache
    def bodies(U):
        x,kids = U
        result = set()
        # Take a bounded number per placement before moving to the next tile.
        for X, (v,*sites) in frames(U):
            menu = [pools(X.S,z,t) for z,(_,t) in zip(sites,kids)]
            for i,Y in enumerate(merge(menu)):
                if i>=budget:
                    break
                for flip in (False,True):
                    result.add(pose((X.S-v.cap())|Y,v,orig,flip))
                if len(result)>=budget*10:
                    return sorted(result,key=sorted)
        return sorted(result,key=sorted)

    k, kids = root
    for X,sites in assignments(k,tuple(v for v,_ in kids)):
        menu = [pools(X.S,z,t) for z,(_,t) in zip(sites,kids)]
        if kind:
            sample = symmetric(X.S,sites,menu,kind)
        else:
            sample = next(merge(menu),None)
        if sample is not None:
            return X.S|sample
    return None


def symmetric(S,sites,menu,kind):
    for (i,m), (u,v) in sorted(motions(S).items()):
        if (kind=='C2-edge' and (i,m)!=(3,0)) or (kind=='Cs-exchange' and not (m and i%2)):
            continue

        def move(Y):
            return frozenset((a+u,b+v) for a,b in (linear(i,m,*p) for p in Y))

        if not all(move(sites[j].cap())==sites[j+1].cap() for j in range(0,len(sites),2)):
            continue
        paired = []
        for j in range(0,len(sites),2):
            V = []
            for Y in menu[j]:
                W = move(Y)
                # The bounded witness search need not keep the reflected
                # placement in the opposite list.
                if W.isdisjoint(closed(Y)) and W.isdisjoint(closed(S-sites[j+1].cap())):
                    V.append(W|Y)
            paired.append(V)
        result = next(merge(paired),None)
        if result is not None:
            assert S|result == move(S|result)
            return result
    return None


def recover(X):
    """Recover the rooted tree from *unmarked* cell coordinates."""
    P = Poset(X)
    assert len(P.sources) == len(P.sinks) == 16
    links = [set().union(*(P.faces[p] for p in C)) for C in P.other]
    q = list(map(len,links))
    g = [{j for j,W in enumerate(links) if i!=j and U&W} for i,U in enumerate(links)]
    assert len(g) == 7 and sum(map(len,g)) == 12
    for v in P.terminals:
        assert 1<=sum(v in L for L in links)<=2
    r, = [i for i,t in enumerate(q) if t == 8 or (t == 4 and len(g[i]) == 4)
          or (t == 6 and sum(q[j]==6 for j in g[i])>=2)]
    leaves = {i for i,L in enumerate(g) if i!=r and len(L)==1}
    assert all(q[i]==6 for i in leaves)

    def walk(i,parent):
        assert parent in g[i]
        if q[i] == 4:
            j, = g[i]-{parent}
            assert q[j]==6
            return walk(j,i)
        assert q[i]==6 and all(q[j]==4 for j in g[i]-{parent})
        return tuple(sorted(walk(j,i) for j in g[i]-{parent}))

    arms = tuple(tuple(sorted(walk(i,r) for i in g[r] if q[i]==q0)) for q0 in (6,4))
    assert len(arms[0]) == 8-q[r] and sum(map(len,arms))==len(g[r])
    coords = (q[r],len(g[r]),len(leaves),len(g[r]&leaves))
    return coords, arms, sorted(0 if k==4 else k for k in q)


def witness(exe,s,branches,X):
    assert X and len(X) == H(16) == 136
    raw = key(X)
    T = restore(raw)
    assert key(T) == raw
    u,t,profile = recover(T)
    assert s == u and branches == t, (s,branches,u,t)
    stats, = solve(exe,136,16,raw,profile)
    assert stats[3:6] == (16,16,16) and stats[-2:] == (0,0)
    return dict(signature=s, outgoing=branches[0], incoming=branches[1], profile=profile,
                symmetry=classify(motions(T)), stats=stats, cells=sorted(T))


def main(exe):
    plans = sorted(patterns(3))
    assert len(plans) == len(set(v for v,_ in plans)) == 11
    found = []
    for s,P in plans:
        X = realize(convert(s[0],*P),1)
        found.append(witness(exe,s,P,X))
        print(s,found[-1]['symmetry'],found[-1]['stats'][6])
    paired = []
    for s,P in plans:
        if s not in {(6,2,2,0),(6,4,4,2)}:
            continue
        assert all(not (G.count(c)%2) for G in P for c in G)
        for kind in ('C2-edge','Cs-exchange'):
            X = realize(convert(s[0],*P),2,kind)
            assert X is not None
            example = witness(exe,s,P,X)
            assert example['symmetry']==kind
            paired.append(example)
            print(s,kind,example['stats'][6])
    assert len(paired)==4 and all(w['symmetry']=='C1' for w in found)
    assert len({key(w['cells']) for w in paired+found})==15
    return dict(k=16, H=136,
                columns=['vertices','edges','components','sources','sinks','forcing',
                         'max_sets','minimizers','ternary','negative'],
                shapes=found, paired=paired)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--blocks',required=True,type=Path)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    assert __debug__
    data=main(args.blocks.resolve(strict=True))
    report=json.dumps(data,indent=2)+'\n'
    if args.write:
        OUT.write_text(report,encoding='utf-8',newline='\n')
    assert OUT.read_text(encoding='utf-8')==report
    print('All signatures recovered independently.')
