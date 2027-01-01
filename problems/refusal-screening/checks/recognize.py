"""Recognize extremal three-layer route families in the range of Theorem 7.4.

Python 3.10+, standard library. Same input format as layers.py. This tests the
conjunction "minimum cut t AND exactly F(t,K-t) pivotal vertices". For a graph
outside the specified class it does not approximate the number of pivotal
vertices. No flow or matching solver is needed for this recognition test.
"""
from collections import Counter, defaultdict
from itertools import product
import argparse
import json
from pathlib import Path
from large_excess import split, best


def _read(spec):
    if not isinstance(spec,dict):
        raise ValueError('A JSON object is required.')
    def vertex(a):
        if not isinstance(a,str) or not a.strip():
            raise ValueError('All vertices must be named with nonempty strings.')
        return a
    parts=[]
    for k in ('left','middle','right'):
        names=spec.get(k,[])
        if not isinstance(names,(tuple,list)):
            raise ValueError(k+' should be a list.')
        parts.append(set(map(vertex,names)))
    L,M,R=parts
    A,B=defaultdict(set),defaultdict(set)
    for k in ('left_middle','middle_right'):
        edges=spec.get(k)
        if not isinstance(edges,list):
            raise ValueError(k+' should be a list.')
        for e in edges:
            if not isinstance(e,(tuple,list)) or len(e)!=2:
                raise ValueError('An arc needs two names.')
            x,y=map(vertex,e)
            if k=='left_middle':
                A[y].add(x)
                L.add(x);M.add(y)
            else:
                B[x].add(y)
                M.add(x);R.add(y)
    if L&M or L&R or M&R:
        raise ValueError('The three layers must be disjoint.')
    return L,M,R,A,B


def recognize(spec,t,K):
    """Return a verdict, reason and parameters. Isolated or unused points are ignored."""
    if type(t)!=int or type(K)!=int or t<6 or 72*(K-t+3)<13*t*t+360*t:
        raise ValueError('The test requires t>=6 and K-t+3 >= 13*t*t/72 + 5*t.')
    s=K-t
    C,A=s+3,s+2
    n=split(t,s,best(t,s))
    L,M,R,P,Q=_read(spec)
    live=P.keys() & Q.keys()
    count=sum(len(P[x])*len(Q[x]) for x in live)
    info=dict(t=t,budget=K,extremal_size=n,routes=count)
    def fail(why):
        return dict(info,accepted=False,reason=why)
    if count>2*n:
        return fail('Too many routes for equality.')
    # Count incidences without expanding the product at any middle vertex.
    deg=Counter()
    for x in live:
        deg[x]=len(P[x])*len(Q[x])
        for i in P[x]:deg[i]+=len(Q[x])
        for j in Q[x]:deg[j]+=len(P[x])
    info['support']=len(deg)
    if len(deg)!=n:
        return fail('Support size differs from the extremal value.')
    T={x for x in deg if 9*deg[x]>=C*C}
    left,right=T&L,T&R
    p,q=len(left),len(right)
    if len(T)!=t or T&M:
        return fail('The vertices with high incidence cannot be the required cut.')
    if split(t,s,p)!=n:
        return fail('The two end parts do not maximize the split formula.')
    routes=[frozenset((i,x,j)) for x in live for i,j in product(P[x],Q[x])]
    # This dictionary stores at most two candidates per private neighbour.
    owner={x:None for x in deg if deg[x]>1 and x not in T}
    for e in routes:
        centers=T.intersection(e)
        if not centers:
            return fail('A route misses the proposed cut.')
        for x in e:
            if x in owner:
                old=owner[x]
                owner[x]=centers if old is None else old&centers
    lengths=Counter()
    for x,parent in owner.items():
        if parent is None or len(parent)!=1:
            return fail('There is no unique owner for a repeated exterior point.')
        i=next(iter(parent))
        owner[x]=i
        lengths[i]+=1
    for i in T:
        if abs(2*lengths[i]-(C-(q if i in left else p)))>1:
            return fail('A private set misses its nearest-integer size.')
    groups=Counter()
    optional=0
    for e in routes:
        mark=[x for x in e if deg[x]==1]
        if len(mark)>1:
            return fail('Several single-use points are on the same route.')
        if mark:
            groups[e.difference(mark)]+=1
        else:
            centers=T.intersection(e)
            if any(owner[x] not in centers for x in e if x not in centers):
                return fail('An optional route crosses ownership classes.')
            optional+=1
    for i,j in product(left,right):
        if groups.pop(frozenset((i,j)),0)!=A-lengths[i]-lengths[j]:
            return fail('An interior group has the wrong size.')
    for x,i in owner.items():
        if groups.pop(frozenset((i,x)),0)!=A-lengths[i]:
            return fail('An exterior group has the wrong size.')
    if groups:
        return fail('Unexpected compulsory groups.')
    info.update(accepted=True,split=[p,q],minimum_cut=list(T),
                private_counts=dict(lengths),optional=optional,
                compulsory=count-optional,pivotal=n)
    return info


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('network',type=Path)
    parser.add_argument('t',type=int)
    parser.add_argument('budget',type=int)
    args=parser.parse_args()
    try:
        cert=recognize(json.loads(args.network.read_text(encoding='utf-8-sig')),args.t,args.budget)
    except (ValueError,OSError) as e:
        parser.error(str(e))
    if cert['accepted']:
        cert['minimum_cut'].sort()
    print(json.dumps(cert,ensure_ascii=False,sort_keys=True,indent=2))
