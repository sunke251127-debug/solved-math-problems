"""Short lists for the five remaining recoverable orders, using ordinary hubs."""
from collections import defaultdict
from itertools import permutations,product
import json
from pathlib import Path
from estuary import certificate,sufficient


orders=(15,16,19,20,23)


def profiles(k):
    n,r=divmod(k-3,4)
    assert n>=1 and r<2
    return [(10,0,n)] if not r else [(5,4,max(n-2,0)),(10,2,n-1),(15,0,n)]


def variants(x,z,n):
    if not n:
        yield (x,)+(10,)*z,tuple(((0,1),(i+1,0)) for i in range(z))
        return
    for w,L in variants(x,z,n-1):
        m=len(w)
        for i,v in enumerate(w):
            if v!=5:
                yield w+(5,10),L+(((m,1),(i,0)),((m,1),(m+1,0)))


def marks(w,L,table):
    d=defaultdict(list)
    for s,(_,sizes) in zip(L,table):
        for i,x in s:
            d[i].append((x,sizes[i]))
    b=defaultdict(list)
    for i,x in enumerate(w):
        b[x,tuple(sorted(d[i]))].append(i)
    return b


def transport(src,dst):
    w,L,table,_=src
    v,M,t,_=dst
    assert w==v
    a,b=marks(w,L,table),marks(v,M,t)
    assert a.keys()==b.keys()
    for parts in product(*(permutations(b[x]) for x in a)):
        u=[0]*len(w)
        for I,J in zip(a.values(),parts):
            for i,j in zip(I,J):
                u[i]=j
        if sorted(tuple((u[i],x) for i,x in s) for s in L)==sorted(M):
            return u
    raise AssertionError('collision of different frames')


def compact(k):
    seen={}
    steps=[]
    for p in profiles(k):
        for w,L in variants(*p):
            src=w,L,*certificate(k,w,L)
            dst=seen.setdefault(tuple(sorted(src[-1])),src)
            steps.append((w,L,dst[1],transport(src,dst)))
    return list(seen.values()),steps


def table(k):
    rows,steps=compact(k)
    return dict(order=k,programs=len(steps),profiles=profiles(k),
                candidates=len(rows),measurements=sufficient(rows),
                entries=[dict(areas=w,shared=L,volumes=sorted(v)) for w,L,g,v in rows])


def main():
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    data=[table(k) for k in orders]
    for u in data:
        print(u['order'],u['programs'],u['candidates'],u['measurements'])
    f=Path(__file__).resolve().parents[1]/'data/canopy.json'
    s=json.dumps(data,indent=2)+'\n'
    if p.parse_args().write:f.write_text(s,encoding='utf8',newline='\n')
    assert f.read_text('utf8')==s


if __name__=='__main__':
    main()
