"""Search for geometric representatives of the small-order incidence candidates.
The cap on placements affects discovery only. Failure to find a drawing is
not a certificate of nonexistence.
"""
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import json
from estuary import ports,screens,orders
import trees
from trees import Site,O,layouts,transform,closed,near,merge,canonical,assignments
from catalogue import key,restore


def rooted(w,L):
    labels=tuple(0 if x==5 else ports[x] for x in w)
    edges=tuple(tuple(i for i,_ in s) for s in L)
    bill=[0]*len(w)
    for s in L:
        for i,d in s:
            bill[i]+=d
    return canonical(labels,edges,bill)


def look(root,limit,seed=None):
    if seed is not None:
        import random
        rng=random.Random(seed)
    def bodies(t):
        x,z,links=t
        incoming=int(z>=0)
        demand=((z,) if incoming else ())+tuple(j for j,B in links)
        for X,L in assignments(x,demand):
            W=L[incoming:]
            if any(links[i]==links[i-1] and W[i].p<W[i-1].p for i in range(1,len(W))):
                continue
            pool=[fits(X.S,p,B) for p,(_,B) in zip(W,links)]
            if not all(pool):continue
            if seed is not None:
                pool=list(map(list,pool))
                for subset in pool:rng.shuffle(subset)
            for Y in merge(pool):
                yield X.S|Y,L

    @lru_cache(None)
    def oriented(t):
        reps=set()
        for X,L in bodies(t):
            u=L[0]
            for ref in (False,True):
                reps.add(transform(X-u.cap(),u.p,u.i,O,0,ref))
            if len(reps)>=limit:break
        return tuple(sorted(reps,key=sorted))

    @lru_cache(None)
    def joined(B):
        A=Site(O,0).cap()
        reps=set()
        groups=[oriented(t) for t in B]
        if not all(groups):return ()
        for T,U in layouts(1+len(B)):
            for sites in permutations(U):
                pool=[]
                for p,L in zip(sites,groups):
                    ban=closed(T)-{p.p}
                    pool.append([S for X in L if (S:=transform(X,O,0,p.p,p.i)).isdisjoint(ban)])
                count=0
                for S in merge(pool):
                    if near(O).isdisjoint(S) and O not in S:
                        reps.add((T-A)|S)
                        count+=1
                        if count>=limit:break
        return tuple(sorted(reps,key=sorted))

    @lru_cache(12)
    def fits(X,s,B):
        ban=closed(X-s.cap())
        return tuple(S for V in joined(B) if (S:=transform(V,O,0,s.p,s.i)).isdisjoint(ban))
    try:
        return next((u for u,_ in bodies(root)),None)
    finally:
        oriented.cache_clear()
        joined.cache_clear()
        fits.cache_clear()


def live(k):
    """Residual-one triple condition, proved in EstuaryNarrow."""
    from estuary import delta
    return {i:r for i,r in enumerate(screens(k)[0])
            if all(len(s)!=3 or any(d==0 and delta(r[0][j])>0 for j,d in s)
                   for s in r[1])}


def trial(k,a,limits=(48,192)):
    for i,(w,L,_,vols) in live(k).items():
        tree=rooted(w,L)
        for n in limits:
            V=look(tree,n)
            if V:break
        if not V:raise RuntimeError((k,i,trees.display(tree)))
        a[f'{k}r{i}']=sorted(restore(key(V)))


store=Path(__file__).resolve().parents[1]/'data/estuary_examples.json'


def boards():
    return json.loads(store.read_text('utf8'))


def verify(a,exe=None):
    import subprocess
    from side_signs import sides
    seen=set()
    for k in orders:
        pairs=set()
        for i,(w,L,_,vols) in live(k).items():
            e=f'{k}r{i}'
            seen.add(e)
            A=set(map(tuple,a[e]))
            assert len(A)==len(a[e])==(35*k-14)//4
            assert sorted(len(U) for _,_,_,U in sides(A))==sorted(vols)
            if exe:
                pat=sorted(0 if u==5 else ports[u] for u in w)
                p=subprocess.run([str(Path(exe).resolve()),str(len(A)),str(k),' '.join(map(str,pat))],
                                 input=key(A),capture_output=True,check=True)
                v,b,c,s,t,j,y,z,vv,loss=map(int,p.stdout.split())
                assert v-b+len(A)==1 and (s,t,j,vv,loss)==(k,k,k,sum(len(g)==3 for g in L),0)
                pairs.add((y,z))
        print(k,len(live(k)),len(pairs) if exe else '')
    assert set(a)==seen


def main():
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--search',action='store_true',help='assemble fresh coordinate witnesses')
    p.add_argument('--write',action='store_true',help='save the newly searched witnesses')
    p.add_argument('--exe',help='optional independent blocks checker')
    args=p.parse_args()
    if args.write and not args.search:p.error('--write requires --search')
    if args.search:
        a={}
        for k in orders:trial(k,a)
    else:a=boards()
    verify(a,args.exe)
    if args.search and not args.write:
        assert json.loads(json.dumps(a))==boards()
    if args.write:
        store.write_text(json.dumps(a,sort_keys=True)+'\n',encoding='utf8',newline='\n')


if __name__=='__main__':
    main()
