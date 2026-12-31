"""Exploration of equal directed side distributions on distinct weighted trees.
The recursive screen outputs candidates only. No inference of geometric
realizability is made until a concrete board has passed independent tests.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess
from side_signs import tree, sides
from catalogue import restore, key
from lean_junctions import from_record, match_exit, shelling, tables
from lean_wide_caps import opt_order
from room_seeds import change
import trees
import argparse
from trees import defect, q, display, canonical

labels=(0,2,4,5,6,7,8,10,12)


def area(x):
    return (5*q(x)+defect(x)-10)//2


@lru_cache(None)
def local(d,fee,incoming,bills):
    out=[]
    cost=max(0,incoming)+sum(bills)
    n=int(incoming!=-1)+len(bills)
    for x in labels:
        if defect(x)!=d or q(x)<n or 2*fee+6-q(x)-4*d!=cost:
            continue
        if x==0 and (n<2 or incoming==0 or 0 in bills):
            continue
        if x!=0 and (incoming==2 or 2 in bills):
            continue
        out.append(x)
    return tuple(out)


@lru_cache(None)
def forks(n,d,f,v):
    if n<1 or f<0 or v<0 or v>min(2,n-1):return ()
    out=[]
    for z in (0,1):
        for child in grow(n,d,f,v,1-z):
            out.append((z,(child,)))
    if v==0:return tuple(out)
    # Every ternary junction has one (and only one) positive-defect neighbour.
    for a in range(1,n//2+1):
        b=n-a
        for g,da in product(range(f+1),([0,d] if d else [0])):
            for s in range(v):
                for u,w in product(range(3),repeat=2):
                    z=2-u-w
                    if z<0:continue
                    for A in grow(a,da,g,s,u):
                        for B in grow(b,d-da,f-g,v-1-s,w):
                            if d and not (defect(A[0]) or defect(B[0])):continue
                            out.append((z,tuple(sorted([A,B]))))
    return tuple(sorted(set(out)))


@lru_cache(None)
def forest(n,d,f,v):
    if n==0:return ((),) if not d and not f and not v else ()
    out=[]
    for a in range(1,n+1):
        for da,g,s in product([0,d] if d else [0],range(f+1),range(v+1)):
            if n==a and (da,g,s)!=(d,f,v):continue
            L=forks(a,da,g,s)
            if not L:continue
            R=forest(n-a,d-da,f-g,v-s)
            for m in L:
                for tail in R:
                    if not tail or m<=tail[0]:out.append((m,*tail))
    return tuple(sorted(set(out)))


@lru_cache(None)
def grow(n,d,f,v,incoming):
    if f<0 or v<0 or n<1 or v>(n-1)//2:return ()
    out=[]
    for w in ([0,d] if d else [0]):
        for u in range(f+1):
            if w and u<2:continue
            for row in forest(n-1,d-w,f-u,v):
                if any((bool(w)+sum(bool(defect(m[0])) for m in ch))!=1 for _,ch in row if len(ch)==2):
                    continue
                for x in local(w,u,incoming,tuple(z for z,_ in row)):
                    out.append((x,incoming,row))
    return tuple(out)


def ledger(root):
    tags=[]
    edges=[]
    claims=[]
    def rec(T):
        x,z,A=T
        i=len(tags)
        tags.append(x)
        claims.append(max(z,0)+sum(d for d,_ in A))
        for d,ch in A:
            edges.append((i,*(rec(Z) for Z in ch)))
        return i
    rec(root)
    return tags,edges,claims


def all_trees(k):
    n,f=divmod(k-3,4)
    out=set()
    for d in [0,1,2]:
        for v in range(min(d,2)+1):
            if d and f<2:continue
            if v==2 and (f!=3 or k<14):continue
            for T in grow(2*n+1+d,d,f,v,-1):
                Q=canonical(*ledger(T))
                assert Q
                out.add(Q)
    return sorted(out)


def measures(root):
    tags,edges,_=ledger(root)
    deg=[0]*len(tags)
    for e in edges:
        for i in e:deg[i]+=1
    mass=[area(x)+2*q(x) for x in tags]
    ans=[2]*sum(q(x)-d for x,d in zip(tags,deg))
    def child(i,p):
        return mass[i]+sum(child(k,m) for m in edges if i in m and m!=p for k in m if k!=i)
    for e in edges:
        for i in e:
            ans.append(2+sum(child(j,e) for j in e if i!=j))
    return tuple(sorted(ans))


DATA=Path(__file__).resolve().parents[1]/'data'


def screen(k):
    by=defaultdict(list)
    for T in all_trees(k):
        by[measures(T)].append(T)
    hit=[(r,L) for r,L in by.items() if len(L)>1]
    return dict(k=k,candidates=sum(map(len,by.values())),distinct=len(by),
                collisions=len(hit)),hit


def make_board(T,i):
    # The search order selects representatives. The proof uses explicit cells.
    try:
        A=change(restore(key(next(trees.raw(T)))),3,0)
    finally:
        trees.reset()
    pm,_=match_exit(A)
    _,_,view=tables(shelling(set(A)),matching=pm)
    return dict(id=i,k=14,cells=A,sequence=opt_order(*view))


def audit(rec,T,exe=None):
    k,_,A,sizes,_,bins,dag,_,core,_,_,j,mask=from_record(rec)
    assert k==14 and len(A)==119
    info=tree(A)
    tags=sorted((len(U),max(A) in U) for _,X,p,U in sides(A) if max(A) not in X)
    cap=[(sorted(X),p,len(U)) for _,X,p,U in sides(A) if max(A) in X]
    assert len(cap)==1 and cap[0][2]==2
    assert tags.count((2,False))==23
    assert sorted([2]+[n for n,_ in tags])==list(measures(T))
    region_sizes=sorted(map(len,info['regions']))
    assert region_sizes==sorted(len(c) for c,_ in core)==sorted(area(x) for x in ledger(T)[0])
    assert [e['weight'] for e in info['incidences']].count(-1)==0
    if exe:
        pattern=sorted(0 if len(a)==5 else len(v) for a,v in core)
        p=subprocess.run([str(Path(exe).resolve()),'119','14',' '.join(map(str,pattern))],
                         input=key(set(A)),capture_output=True,check=True)
        v,e,m,s,t,minimum,total,at,triple,negative=map(int,p.stdout.split())
        assert v==2*sizes[1] and v-e+119==1 and m==sizes[2]
        assert (s,t,minimum,triple,negative)==(14,14,14,0,0)
        assert (total,at)==(sum(bins),bins[14])
    return dict(id=rec['id'],skeleton=display(T),regions=region_sizes,exit=max(A),
                cap=cap[0],tags=tags,spectrum=bins,maxima=sum(bins),atMinimum=bins[14],
                rows=len(dag),maskedRows=len(mask),output=j)


def report(exe,search=False):
    counts=[]
    for k in range(3,15):
        result,hit=screen(k)
        counts.append(result)
    seeds=json.loads((DATA/'twins14.json').read_text('utf8'))
    assert len(hit)==2 and all(len(L)==2 for r,L in hit)
    checks=[]
    for rec,T in zip(seeds,[T for _,L in hit for T in L],strict=True):
        if search:
            found=make_board(T,rec['id'])
            assert json.loads(json.dumps(found))==rec
        checks.append(audit(rec,T,exe))
    for x,y in (checks[:2],checks[2:]):
        assert x['tags']==y['tags'] and x['regions']!=y['regions']
        assert x['maxima']!=y['maxima']
    assert checks[0]['tags']!=checks[2]['tags']
    return dict(screen=counts,witnesses=checks)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exe',type=Path,help='independent blocks.cpp program')
    p.add_argument('--find',action='store_true',help='regenerate the four starting drawings and pivots')
    p.add_argument('--screen',type=int,nargs='+',help='only run the tree screen')
    p.add_argument('--show',type=int,default=3)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    if args.screen:
        for k in args.screen:
            assert k>=3
            result,hits=screen(k)
            print(result)
            for r,L in hits[:args.show]:
                print(tuple(x for x in r if x!=2),*(display(T) for T in L[:3]))
        return
    result=report(args.exe,args.find)
    f=DATA/'side_twins.json'
    s=json.dumps(result,sort_keys=True,separators=(',',':'))+'\n'
    if args.write:
        f.write_text(s,encoding='utf8',newline='\n')
    assert f.read_text('utf8')==s
    print('PASS',f.name,'search',args.find,'SCC',bool(args.exe))
    for a in result['witnesses']:
        print(a['id'],a['regions'],a['maxima'],a['atMinimum'])


if __name__=='__main__':
    main()
