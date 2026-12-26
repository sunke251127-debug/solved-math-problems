"""Enumerate individual zero-defect regions, never full large systems.
For a region with D=0 every contact has its own terminal; each terminal
can be truncated to the first two hexagons visible from that contact.
Coordinates unlabelled up to rotations, reflection and translation.
"""
from itertools import combinations
from collections import defaultdict
from lattice import *
import argparse, json
def trees(z):
    curr={((0,0),)}
    for _ in range(1,z):
        fut=set()
        for x in curr:
            S=set(x)
            candidates=set().union(*map(near,S))-S
            for v in candidates:
                if len(near(v)&S)==1:
                    fut.add(canon(S|{v}))
        curr=fut
    yield from sorted(curr)

def choices(S):
    ring=set().union(*map(near,S))-S
    for p in sorted(ring):
        back=near(p)&S
        for k in range(6):
            seats={step(p,k),step(p,k+1)}
            if not back<=seats:continue
            caps={step(p,k+3),step(p,k+4)}
            if any((near(u)|{u})&S for u in caps):continue
            yield p,seats,caps

def compatible(X,Y):
    p,F,A=X;q,G,B=Y
    if p==q:return False
    if q in near(p) and (q not in F or p not in G):return False
    return all(not (near(x)|{x})&(B|{q}) for x in A) and all(p not in near(y)|{y} for y in B)

def placement(S,q):
    opts=list(choices(S))
    can=[{j for j in range(i+1,len(opts)) if compatible(x,opts[j])} for i,x in enumerate(opts)]
    def rec(start,allowed):
        if len(start)==q:
            yield [opts[i] for i in start]
            return
        if len(start)+len({opts[i][0] for i in allowed})<q:return
        nexts=sorted(allowed)
        for i in nexts:
            yield from rec(start+[i],allowed&can[i])
    yield from rec([],set(range(len(opts))))

def classify(q):
    assert q>=4 and q%2==0
    z=(3*q-10)//2
    stats=Counter();out={}
    for shape in trees(z):
        stats['trees']+=1
        S=set(shape)
        for L in placement(S,q):
            stats['placements']+=1
            cells= S | set().union(*(a|{v} for v,b,a in L))
            assert len(cells)==z+3*q and valid(cells)
            code=canon(cells)
            if code in out:continue
            if not perfect(adjacency(cells)):continue
            P=Poset(cells)
            stats['matched_before_dedup']+=1
            if {frozenset(A) for v,b,A in L}!={frozenset(P.inter[t]) for t in P.terminals}:
                stats['unintended']+=1;continue
            dist=P.dist()
            out[code]=dict(neutral=enc(S),shape=enc(cells),q=q,s=len(P.sources),t=len(P.sinks),
                           k=min(dist),dist=dist,blocks=P.n,
                           private=sum(any(P.up[j]=={i} or P.down[j]=={i}
                                     for j in P.up[i]|P.down[i]) for i in P.terminals))
    stats['distinct']=len(out)
    print(q,dict(stats),'f distribution',dict(Counter(x['k'] for x in out.values())),flush=True)
    return dict(q=q,z=z,stats=dict(stats),list=[out[w] for w in sorted(out)])

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--q',type=int,nargs='+',default=[4,6,8])
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    for q in args.q:
        h=classify(q)
        name=ROOT/'data'/('regions'+str(q)+'.json')
        txt=json.dumps(h,ensure_ascii=False,indent=2)+'\n'
        if args.write:name.write_text(txt,encoding='utf8')
        else:assert txt==name.read_text(encoding='utf8')
