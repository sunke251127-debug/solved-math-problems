"""Reconstruct all signed incidences without a matching.

--cells accepts an axial cell list or {"cells": [...]}. The input must be
a hole-free optimum with a perfect matching and k >= 3. --score inverts the
single statistic M+5(E-G) and rejects unrealizable values. The consistency
checks below do not decide that promise. The signed audit --exe instead
compares the result against the independent SCC balance on each archive.
"""
from collections import Counter
from itertools import product
import argparse
import gzip
import json
from pathlib import Path

from catalogue import restore
from lattice import near
from room_windows import DATA, compare, sets, windows
from side_index import sides


def stamp(m):
    assert m>=2
    return 8*(m-2)%35


def decode(counts):
    n=sum(counts.values())
    e=sum(x for m,x in counts.items() if stamp(m)%2==0)
    z=e//2
    loss=int(n<2*z+2*((z-3)//4))
    k=z-loss
    d=n-2*k-2*((k-3)//4)
    private=counts.get(2,0)
    v=private+n-4*k
    binary=2*k-private-v
    assert k>=3 and e%2==0 and 0<=v<=d<=2 and private>=0 and binary>=0
    assert loss==0 or (k%4==2 and k>=10 and v==1)
    return dict(k=k,defect=d,negative=loss,private=private,binary=binary,ternary=v,
                entries=n,even=e,buckets=[private,n-e,e-private],score=n+5*(e-private))


def regions(rest):
    owner={}
    rows=[]
    while rest:
        p=min(rest)
        new={p}
        stack=[p]
        rest.remove(p)
        while stack:
            for q in near(stack.pop()) & rest:
                new.add(q)
                rest.remove(q)
                stack.append(q)
        for p in new:
            owner[p]=len(rows)
        rows.append(sorted(new))
    return rows,owner


def tree(cells):
    A=frozenset(cells)
    rooms=sorted(windows(A),key=lambda z:min(z[1]))
    core,owner=regions(set(A).difference(*(X for _,X,_ in rooms)))
    records=list(sides(A))
    table={(X,p):len(U) for _,X,p,U in records}
    hist=Counter(table.values())
    info=decode(hist)
    assert len(rooms)==2*info['k'] and len(records)+1==len(core)+len(rooms)
    edges=[]
    for j,(_,X,P) in enumerate(rooms):
        quiet=all(stamp(table[X,p])%2==0 for p in P)
        adj=[]
        for p in sorted(P):
            m=table[X,p]
            i=owner[p]
            s=stamp(m)
            w=0 if s%2 else -1 if len(X)==6 and quiet and len(core[i])==5 else 1
            assert 0<=s<=2*((info['k']-3)%4)+1 and (s+w-1)%2==0
            adj.append(dict(region=i,terminal=j,pin=p,size=m,stamp=s,weight=w,side_fee=(s+w-1)//2))
        assert sum(a['weight'] for a in adj)==1
        assert len({a['region'] for a in adj})==len(P)
        edges+=adj
    assert sum(e['weight']<0 for e in edges)==info['negative']
    return dict(parameters=info,histogram=dict(sorted(hist.items())),regions=core,
                terminals=[sorted(X) for _,X,_ in rooms],incidences=edges)


def check(k,exe):
    h=(35*k-14)//4
    first={}
    stats=Counter()
    for name,source in sets(k):
        for d,l,v,zero,*tail in compare(source,exe,k,h):
            raw=tuple(tail[:-2])
            hits,idx=tail[-2:]
            assert len(raw)==h
            hist={i:x for i,x in enumerate(raw) if x}
            t=decode(hist)
            assert (k,d,l,v,zero)==(t['k'],t['defect'],t['negative'],t['ternary'],t['buckets'][1])
            params=inverse(t['score'])
            assert params is not None and all(t[key]==v0 for key,v0 in params.items())
            stats[raw]+=hits
            if raw not in first:
                pos=(idx-1)*2*h
                if type(source)==bytes:
                    buf=source[pos:pos+2*h]
                else:
                    with gzip.open(source,'rb') as f:
                        f.seek(pos)
                        buf=f.read(2*h)
                ref=tree(restore(buf))
                assert ref['histogram']==hist and ref['parameters']==t
                first[raw]=dict(archive=name,index=idx)
    entries=[]
    for raw,n in sorted(stats.items()):
        hist={i:x for i,x in enumerate(raw) if x}
        entries.append(dict(parameters=decode(hist),histogram=hist,classes=n,first=first[raw]))
    total=sum(stats.values())
    arcs=sum(p['parameters']['entries']*p['classes'] for p in entries)
    print(k,total,arcs,len(entries),'histograms',flush=True)
    return dict(k=k,classes=total,incidences=arcs,profiles=entries)


def offsets():
    for r in range(4):
        for d,v,l in product(range(3),range(3),range(2)):
            if v>d or (d and r<=1) or (v==2 and r!=3) or (l and (v!=1 or r!=3)):
                continue
            yield (r,d,l,v),(6+2*r-d+v,d-2*l,d+2*l-v)


def first_block(mode):
    r,d,l,v=mode
    if not v:
        return 0
    return 2 if v==2 or (d==1 and (r==2 or l==1)) else 1


def inverse(score):
    possible=[]
    for mode,(x,y,z) in offsets():
        n,rem=divmod(score-(x+y+6*z),20)
        if rem or n<first_block(mode):
            continue
        r,d,l,v=mode
        k=4*n+3+r
        possible.append(dict(k=k,defect=d,negative=l,private=2*k+v-2*n-d,
                             binary=2*n+d-2*v,ternary=v))
    assert len(possible)<=1
    return possible[0] if possible else None


def test(s):
    a,b,c=s
    p=6*a+2*b+2*c
    return p!=0 and len({(a*x+b*y+c*z)%p for _,(x,y,z) in offsets()})==15


def scales():
    signed=[]
    for u in range(1,13):
        for i,j in product(range(2*u),repeat=2):
            if test((i,j,u-3*i-j)):
                signed.append((2*u,i,j,(u-3*i-j)%(2*u)))
    assert signed==[(20,i,j,(10-3*i-j)%20) for i,j in product(range(20),repeat=2)
                    if i%2 and i%5 and i%10==j%10]
    assert all(test(s) for s in [(1,6,4),(1,7,4),(1,4,8)])
    assert all(test((1,1,t-4)) for t in range(16,160))
    for n in range(5):
        for mode,(x,y,z) in offsets():
            answer=inverse(20*n+x+y+6*z)
            assert (answer is not None)==(n>=first_block(mode))
            if answer:
                assert answer['k']==4*n+3+mode[0]
    small=[s for s in product(range(5),repeat=3) if test(s)]
    tiny=[s for s in product(range(-3,4),repeat=3) if test(s)]
    cheap=[s for s in product(range(11),repeat=3) if 3*s[0]+s[1]+s[2]<=10 and test(s)]
    assert small==[(3,3,4),(4,4,1),(4,4,3)] and cheap==[(1,1,6)]
    assert tiny==[(-3,-3,2),(3,3,-2)]
    rows=[dict(mode=m,base=b,score=b[0]+b[1]+6*b[2],
               first_block=first_block(m),first_k=4*first_block(m)+3+m[0],
               first_score=20*first_block(m)+b[0]+b[1]+6*b[2]) for m,b in offsets()]
    return dict(progressions=rows,least_unsigned_peak=small,least_signed_peak=tiny,
                least_unsigned_step=cheap,least_positive_step_residues=signed)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    x=p.add_mutually_exclusive_group(required=True)
    x.add_argument('--score',type=int)
    x.add_argument('--cells',type=Path)
    x.add_argument('--exe',type=Path)
    p.add_argument('--write',action='store_true')
    opts=p.parse_args()
    if opts.score is not None:
        params=inverse(opts.score)
        print(json.dumps(dict(score=opts.score,realizable=params is not None,parameters=params)))
        return
    if opts.cells:
        f=json.loads(opts.cells.read_text('utf8'))
        print(json.dumps(tree(map(tuple,f['cells'] if isinstance(f,dict) else f)),indent=2))
        return
    assert __debug__
    rows=[check(k,opts.exe.resolve(strict=True)) for k in range(3,13)]
    total=sum(o['classes'] for o in rows)
    arcs=sum(o['incidences'] for o in rows)
    assert total==3127435
    table=dict(classes=total,incidences=arcs,scales=scales(),orders=rows)
    out=json.dumps(table,indent=2)+'\n'
    dest=DATA/'side_signs.json'
    if opts.write:
        dest.write_text(out,encoding='utf8',newline='\n')
    assert dest.read_text('utf8')==out
    print(total,'drawings',arcs,'signed incidences')


if __name__=='__main__':
    main()
