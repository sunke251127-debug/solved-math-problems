"""A finite search for the first ambiguity in directed side counts.

The pruning rules use only necessity. The enumerated rows are candidates,
including some graphs that need not be geometrically realizable.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict, Counter
from pathlib import Path
import json

ports={1:2,5:4,6:4,8:5,10:6,13:7,15:8,20:10,25:12}
def delta(x):
    return 2*x+10-5*ports[x]


def due(row):
    x,f=row
    return 2*f+6-ports[x]-4*delta(x)


def rolls(k):
    n,r=divmod(k-3,4)
    labels=[(x,f) for x in ports for f in range(r+1) if due((x,f))>=0]
    for d in range(3):
        for p in combinations_with_replacement(labels,2*n+1+d):
            if (sum(f for x,f in p)==r and sum(delta(x) for x,f in p)==d
                    and sum(ports[x] for x,f in p)+1==2*k+len(p)):
                yield p


def alphabet(p,m):
    entries=[(i,j) for i,u in enumerate(p) for j in (0,1)
             if j<=due(u) and (u[0]!=5 or j>0)]
    for s in combinations(entries,m):
        if len({i for i,j in s})<m or sum(j for i,j in s)!=m-1:
            continue
        if m==3 and not any(delta(p[i][0])>0 for i,j in s):
            continue
        yield s


def candidates(p,n):
    for t in combinations(alphabet(p,3),n):
        for b in combinations(alphabet(p,2),max(0,len(p)-1-2*n)):
            yield t+b


def passed(p,L):
    deg=[0]*len(p)
    bill=[0]*len(p)
    for a in L:
        for i,y in a:
            deg[i]+=1
            bill[i]+=y
    for i,(x,_) in enumerate(p):
        if (due(p[i])!=bill[i] or deg[i]>ports[x] or
           (len(p)>1 and deg[i]==0) or (x==1 and deg[i]==2 and bill[i]<2)):
            return False
    return True


def side(n,L,i=0):
    S={i}
    for _ in range(n):
        for row in L:
            if any(u in S for u,y in row):
                S.update(u for u,y in row)
    return tuple(sorted(S))


def variants(p):
    by=defaultdict(list)
    for i,x in enumerate(p):
        by[x].append(i)
    for perm in product(*(permutations(G) for G in by.values())):
        yield tuple(i for u in perm for i in u)


def representative(p,L):
    def arrange(v):
        t=[tuple(sorted((v[i],y) for i,y in row)) for row in L]
        return tuple(sorted(t,key=lambda x:(-len(x),x)))
    return min((arrange(v),v) for v in variants(p))


def certificate(k,w,L):
    # Replace each terminal by a massless node. Put 2 per
    # incident port on each area, on top of its bare cell count.
    n=len(w)
    total=(35*k-17+3)//4
    edges=defaultdict(list)
    for j,s in enumerate(L,n):
        for i,_ in s:
            edges[i].append(j)
            edges[j].append(i)
    def mass(i,prev):
        x=w[i]+2*ports[w[i]] if i<n else 0
        return x+sum(mass(j,i) for j in edges[i] if j!=prev)
    assert mass(0,-1)==total
    rates,vols=[],[2]*(2*k-len(L))
    for j,s in enumerate(L,n):
        q=[mass(j,i) if i in edges[j] else 0 for i in range(n)]
        rates.append((sum(1<<i for i,_ in s),q))
        vols.extend(q[i]+2 for i,_ in s)
    return rates,vols


def screens(k):
    reps=set()
    logs={}
    raw=split=0
    for j,p in enumerate(rolls(k)):
        w=tuple(x for x,_ in p)
        for v in [0,1]:
            checks=[]
            for L in candidates(p,v):
                raw+=1
                if not passed(p,L):
                    continue
                part=side(len(p),L)
                if len(part)<len(p):
                    checks.append((L,None,part))
                    split+=1
                    continue
                M,u=representative(p,L)
                checks.append((L,M,u))
                reps.add((w,M))
            logs[j,v]=checks
    data=[(w,L,*certificate(k,w,L)) for w,L in sorted(reps)]
    return data,logs,raw,split


def sufficient(data):
    values=[Counter(m) for w,L,g,m in data]
    assert len(set(tuple(sorted(v.elements())) for v in values))==len(data)
    obs=sorted(set().union(*values))
    masks=sorted(set(tuple(i for i,m in enumerate(obs) if a[m]!=b[m])
                 for a,b in combinations(values,2)),key=len)
    def ok(s):
        return all(any(j in s for j in d) for d in masks)
    for r in range(len(obs)+1):
        for c in combinations(range(len(obs)),r):
            if ok(set(c)):return [obs[i] for i in c]
    raise AssertionError('no separating set')


def sweep(k):
    data,logs,raw,split=screens(k)
    return dict(order=k,rolls=len(logs)//2,selections=raw,
                locally_accepted=sum(map(len,logs.values())),disconnected=split,
                candidates=len(data),measurements=sufficient(data),
                entries=[dict(areas=w,shared=L,volumes=sorted(vols)) for w,L,rates,vols in data])


orders=(3,4,5,6,7,8,9,11,12,13)


def main():
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    data=[sweep(k) for k in orders]
    for u in data:
        print(*(x for x in list(u.values())[:-1]))
    out=Path(__file__).resolve().parents[1]/'data/estuary.json'
    text=json.dumps(data,indent=2)+'\n'
    if args.write:out.write_text(text,encoding='utf8',newline='\n')
    assert text==out.read_text('utf8')


if __name__=='__main__':
    main()
