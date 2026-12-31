"""Independent positive lengths on the three sides of one trivalent gate.

Search only the output sites of the small starting boards. The proof
certificate is a starting board with a set of rays. A finite min-sum
elimination at the patch and at each attachment proves the local bound.
"""
from itertools import product, combinations
from pathlib import Path
import json
import sys

from lattice import Poset, components, adjacency, valid
from split38 import elimination, factors, readings, polynomial
from five_arms import (S, O, closed, block, common, action, phi, stepgap, plus,
                       finite, CORE, C, T, G)
from two_hub import direct, ray, clear

ROOT=Path(__file__).resolve().parents[1]
TASKS={
    'a0':(9,(5,35,35),(0,),['k9q2']),
    'a1':(13,(40,35,35),(),['k13q5']),
    'b0':(10,(5,35,44),(0,),['k10q2b']),
    'b1':(14,(40,35,44),(),['k14q5b']),
    'c0':(10,(5,22,57),(0,),['k10q2']),
    'c1':(14,(40,22,57),(),['k14q5']),
    'd0':(10,(14,35,35),(0,),['k10q4']),
    'd1':(14,(49,35,35),(),[]),
    'e':(10,(27,22,35),(),['k10q7','k10q2b']),
}


def paid(P,Q):
    """Minimum number of guaranteed changes, excluding the wrong direction at Q."""
    assert set(Q)<=P.terminals
    def mask(B):
        return sum(1<<i for i in B)
    def assignments(B):
        L=[0]
        for i in sorted(B):
            L+=[x|(1<<i) for x in L]
        return L
    fs=factors(P)
    store=[]
    for B,i,d in fs:
        anchor=1<<i
        peers=mask(B-{i})
        table={}
        for x in assignments(B):
            inc=bool(x&anchor)
            if d==0:
                if not inc and x&peers:
                    continue
                change=inc and not x&peers
            else:
                if inc and x&peers!=peers:
                    continue
                change=not inc and x&peers==peers
            table[x]=int(change and (i not in Q or inc==(i in P.sources)))
        store.append((B,mask(B),table))
    width=0
    infinity=P.n+1
    for i,w in elimination([B for B,_,_ in fs]):
        width=max(width,w)
        take=[f for f in store if i in f[0]]
        store=[f for f in store if i not in f[0]]
        B=set().union(*(b for b,_,_ in take))-{i}
        assert len(B)==w
        vals={}
        for y in assignments(B):
            c=min(sum(T.get(x&M,infinity) for _,M,T in take) for x in (y,y|(1<<i)))
            if c<infinity:
                vals[y]=c
        store.append((B,mask(B),vals))
    assert all(not b for b,_,_ in store)
    return width,sum(t[0] for _,_,t in store)


def groups(P):
    H,=[M for M in P.inter.values() if len(M)==6]
    L=components(set(P.S)-H)
    assert len(L)==3
    return {X:len(X)+2 for X in L}


def local_ray(P,g):
    A=frozenset(P.S)
    assert direct(g,A)
    B=ray(g)[0][0]
    assert valid(A|B)
    F=Poset(B)
    I=set(P.g)&set(F.g)
    assert len(I)==2
    w,o=common(P,F,I)
    assert w==block(P,g[0]) and P.inter[w]==action({O,(0,-1)},g)
    assert o==block(F,phi((1,0),g))
    return w


def rays(P,X):
    for t,U in sorted(P.inter.items(),key=lambda r:sorted(r[1])):
        if len(U)!=2 or not U<=X:
            continue
        for p,d,b in product(sorted(U),range(6),[False,True]):
            g=p,d,b
            if phi((0,-1),g) not in U or not direct(g,P.S):
                continue
            try:
                assert local_ray(P,g)==t
            except (AssertionError,ValueError):
                continue
            yield g


def order(P,sizes):
    X=groups(P)
    blocks=[]
    for m in sizes:
        Q=min((B for B in X if X[B]==m),key=sorted)
        blocks.append(Q)
        X.pop(Q)
    assert not X
    return blocks


def find(A,t):
    k,L,off,_=TASKS[t]
    P=Poset(A)
    U=groups(P)
    if sorted(U.values())!=sorted(L):
        return [],False
    rays_at=[[None] if i in off else list(rays(P,X)) for i,X in enumerate(order(P,L))]
    tested=set()
    for R in product(*rays_at):
        B=[r for r in R if r]
        if not all(clear(ray(g)[0],ray(h)[0]) for g,h in combinations(B,2)):
            continue
        Q=frozenset(block(P,r[0]) for r in B)
        if Q in tested:
            continue
        tested.add(Q)
        w,c=paid(P,Q)
        if c==k:
            return [len(x) for x in rays_at],dict(cells=sorted(A),rays=R)
    return [len(x) for x in rays_at]+[len(tested)],False


def joined(data,I):
    A=set(map(tuple,data['cells']))
    for i,g in zip(I,data['rays']):
        if not g:
            assert not i
            continue
        B,v=ray((tuple(g[0]),g[1],g[2]))[0]
        for j in range(i):
            assert len(closed(A)&B)==len(A&closed(B))==1 and not A&B
            A.update(B)
            B={plus(p,v) for p in B}
    return frozenset(A)


def check(t,data):
    k,L,off,_=TASKS[t]
    A=frozenset(map(tuple,data['cells']))
    assert valid(A) and len(A)==sum(L)==(35*k-14)//4
    P=Poset(A)
    assert len(P.sources)==len(P.sinks)==k
    Q=set()
    J=[]
    assert len(data['rays'])==3
    sep=[]
    for i,(X,r) in enumerate(zip(order(P,L),data['rays'])):
        if i in off:
            assert r is None
            continue
        p,d,b=r
        g=tuple(p),d,b
        w=local_ray(P,g)
        assert P.inter[w]<=X
        Q.add(w)
        sep.append([0,i+1,*stepgap((A,O),ray(g)[1])])
        for j,o in J:
            sep.append([j+1,i+1,*stepgap(ray(o)[0],ray(g)[0])])
        J.append((i,g))
    assert len(Q)==len(J)
    w,c=paid(P,Q)
    assert c==k
    _,a=polynomial(P)
    assert next(i for i,v in enumerate(a) if v)==k
    _,F,Z=readings(A)
    assert F==[sorted(len(A)-x for x in L)]==[Z]
    return dict(separation=sep,local=[k,len(A),len(P.g),P.n,w,sum(a),c])


def bases(t):
    k,L,off,names=TASKS[t]
    if t in ('d0','d1'):
        P=Poset(CORE)
        for i in (0,2):
            a=block(P,next(iter(C[2-i])))
            B=CORE-(P.inter[a]-closed(P.other[0]))
            if t=='d0':
                B-=C[-1]
            else:
                B|=T[-1]
            B=B|T[i]|T[i+1]
            if valid(B) and len(B)==sum(L):
                yield 'trimmed'+str(i),B
    for name in names:
        data=json.loads((ROOT/f'data/junctions/{name}.json').read_text(encoding='utf8'))
        yield name,frozenset(map(tuple,data['cells']))


# Menus are used to find a first small witness only. Membership of a
# particular board in a precomputed catalogue is never used by check().
from functools import cache
from trees import orientations, layouts, Site, transform
from split38 import LEAF, BRANCH

SMALL=(2,0,())
EXTENDED=(5,0,((1,(LEAF,)),))
SIDES44=((6,1,((1,(LEAF,)),)),(0,1,((1,((8,0,()),)),)))
SIDES57=(0,2,((1,(LEAF,)),(1,(LEAF,))))


def joints(t):
    a=EXTENDED if t.endswith('1') else SMALL
    if t[0]=='a':
        yield a,BRANCH,BRANCH
    if t[0]=='b':
        for v in SIDES44:
            yield a,BRANCH,v
    if t[0]=='c':
        yield a,LEAF,SIDES57
    if t=='d0':
        yield (4,0,()),BRANCH,BRANCH
    if t=='d1':
        yield (4,0,((0,(BRANCH,)),)),BRANCH,BRANCH
    if t=='e':
        yield (2,1,((1,(LEAF,)),)),LEAF,BRANCH


@cache
def extensions(Y):
    P=Poset(Y|Site(O,0).cap())
    return tuple(rays(P,Y))


def shift(g,s):
    if g is None:
        return
    p,d,b=g
    return min(transform([p],O,0,s.p,s.i)),(s.i+d)%6,b


def places(T,s,R,extend):
    forbidden=closed(T)-{s.p}
    U=sorted(orientations(R),key=lambda b:(max(abs(x)+abs(y) for x,y in b),sorted(b)))
    for Y in U:
        S=transform(Y,O,0,s.p,s.i)
        if forbidden&S:
            continue
        for q in extensions(Y) if extend else (None,):
            g=shift(q,s)
            if g is None or direct(g,T|S):
                yield S,g


def selections(T,sites,arms,off,A=frozenset(),J=()):
    i=len(J)
    if i==3:
        yield T|A,J
        return
    for X,g in places(T,sites[i],arms[i],i not in off):
        if closed(X)&A:
            continue
        B=T|X|A
        if any(h and not direct(h,B) for h in (*J,g)):
            continue
        if g and any(h and not clear(ray(g)[0],ray(h)[0]) for h in J):
            continue
        yield from selections(T,sites,arms,off,A|X,J+(g,))


def assemble(t):
    k,L,off,_=TASKS[t]
    shapes=sorted(layouts(3),key=lambda x:(sorted(x[0]),sorted((s.p,s.i) for s in x[1])))
    checked=0
    for arms in joints(t):
        print('Menus',t,[len(orientations(i)) for i in arms],flush=True)
        for T,F in shapes:
            r,s=sorted(F,key=lambda j:(j.p,j.i))
            for sites in ((Site(O,0),r,s),(Site(O,0),s,r)):
                for A,R in selections(T,sites,arms,off):
                    P=Poset(A)
                    Q={block(P,g[0]) for g in R if g}
                    if paid(P,Q)[1]!=k:
                        checked+=1
                        if checked>1000:
                            raise ValueError(('too many false placements',t))
                        continue
                    directions=[next((g for g in R if g and g[0] in X),None)
                                for X in order(P,L)]
                    w=dict(cells=sorted(A),rays=directions)
                    w.update(check(t,w))
                    return w
    return None


def search():
    found={}
    for t in TASKS:
        for name,A in bases(t):
            stats,result=find(A,t)
            print('Test',t,name,sorted(groups(Poset(A)).values()),stats,bool(result),flush=True)
            if result:
                result.update(check(t,result))
                found[t]=result
                print('Witness',t,json.dumps(result,separators=(',',':')),flush=True)
                break
        if t not in found:
            w=assemble(t)
            if w:
                found[t]=w
                print('Witness',t,json.dumps(w,separators=(',',':')),flush=True)
    return found


def examine(t,data,I,show=False):
    k,L,off,_=TASKS[t]
    assert len(I)==3 and min(I)>=0
    B=joined(data,I)
    m=k+4*sum(I)
    h=sum(L)+35*sum(I)
    assert len(B)==h and valid(B)
    P=Poset(B)
    assert len(P.sources)==len(P.sinks)==m
    _,a=polynomial(P)
    assert next(i for i,v in enumerate(a) if v)==m
    S,F,Z=readings(B)
    assert F==[sorted(h-L[i]-35*I[i] for i in range(3))]==[Z]
    if show:
        print(json.dumps(dict(k=m,h=h,cells=sorted(B),triple=Z,counts=S)))


def main():
    path=ROOT/'data/single_hub.json'
    if len(sys.argv)>1 and sys.argv[1] in ('--search','--write'):
        data=search()
        print('Missing cases',sorted(set(TASKS)-set(data)))
        if sys.argv[1]=='--write':
            assert data.keys()==TASKS.keys()
            path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
        return
    data=json.loads(path.read_text(encoding='utf8'))
    if len(sys.argv)>1:
        t=sys.argv[1]
        examine(t,data[t],list(map(int,sys.argv[2:])),True)
        return
    finite()
    assert data.keys()==TASKS.keys()
    for t,c in data.items():
        record=check(t,c)
        assert all(c[k]==v for k,v in record.items())
        for I in ((1,2,3),(2,1,0)):
            examine(t,c,[0 if i in TASKS[t][2] else a for i,a in enumerate(I)])
        print('One triple',t,record['local'])


if __name__=='__main__':
    main()
