"""Find and verify a four-ray layout around a two-port centre.

Only the witness search uses the region and terminal catalogues. The
small pieces, their directions, the inequalities and the direct graph
checks can be verified separately from a coordinate witness.
"""
from itertools import combinations, permutations, product
from functools import cache
from pathlib import Path
import json
import sys

from lattice import Poset, valid, adjacency, step
from terminal import O, Site, layouts, transform, closed
from trees import orientations
from split38 import BRANCH, LEAF, polynomial, readings
from five_arms import S, V, action, vec, phi, plus, stepgap, block, states, count, common, local, finite

ROOT=Path(__file__).resolve().parents[1]


def neg(p):
    return (-p[0],-p[1])


def opposite(X):
    return frozenset(map(neg,X))


def flip(g):
    p,d,b=g
    return neg(p),(d+3)%6,b


def move(s,X):
    return transform(X,O,0,s.p,s.i)


@cache
def ray(g):
    X=action(S,g)
    v=vec(g)
    return (X,v),(frozenset(plus(p,v) for p in X),v),closed(X)


def clear(P,Q):
    try:
        stepgap(P,Q)
        return True
    except AssertionError:
        return False


@cache
def options(Y):
    # The contact at the far end is an outer two-cell terminal.
    I=Site(O,0).cap()
    H=Y|I
    P=Poset(H)
    ans=[]
    for p in sorted(Y):
        for d,b in product(range(6),[False,True]):
            g=(p,d,b)
            arc=action([O,(0,-1)],g)
            if not arc<=Y or arc not in P.inter.values():
                continue
            if len(Y)==33 and not any(p in closed(A) and len(A)==10 for A in P.other):
                continue
            (B,v),C,Halo=ray(g)
            if not B.isdisjoint(H) or Halo&H!={p} or closed(H)&B!={phi((1,0),g)}:
                continue
            if not clear((H,O),C):
                continue
            try:
                R=Poset(B)
                q,u=common(P,R,set(P.g)&set(R.g))
                if len(set(P.g)&set(R.g))!=2:
                    continue
                if len(Y)==33:
                    local('start',P,{block(P,min(I))},{q},4)
            except AssertionError:
                continue
            ans.append(g)
    return ans


def place(T,s,Y):
    W=move(s,Y)
    if not W.isdisjoint(closed(T)-{s.p}):
        return
    X=W|opposite(W)
    if len(X)!=2*len(W) or not W.isdisjoint(closed(opposite(W))):
        return
    R=T|X
    for p,d,b in options(Y):
        g=(min(move(s,[p])),(s.i+d)%6,b)
        if direct(g,R) and clear(ray(g)[0],ray(flip(g))[0]):
            yield W,g


def direct(g,R):
    (B,v),C,Halo=ray(g)
    return not B&R and Halo&R=={g[0]} and closed(R)&B=={phi((1,0),g)} and clear((R,O),C)


def search():
    light=orientations(LEAF)
    heavy=orientations(BRANCH)
    print('Rooted menus',len(light),len(heavy),flush=True)
    for T,L in sorted(layouts(3),key=lambda x:(sorted(x[0]),sorted((s.p,s.i) for s in x[1]))):
        if closed(T)&opposite(T):
            continue
        R=T|opposite(T)|{O}
        if not valid(R):
            continue
        for s,t in permutations(sorted(L,key=lambda x:(x.p,x.i))):
            U=[k for Y in light for k in place(R,s,Y)]
            if not U:
                continue
            Q=[k for Y in heavy for k in place(R,t,Y)]
            for (C,g),(W,h) in product(U,Q):
                if closed(C)&(W|opposite(W)):
                    continue
                A=R|C|opposite(C)|W|opposite(W)
                if not direct(g,A) or not direct(h,A):
                    continue
                if not (clear(ray(g)[0],ray(h)[0]) and clear(ray(g)[0],ray(flip(h))[0])):
                    continue
                data=dict(centre=sorted(R|C|opposite(C)),head=sorted(W|t.cap()),light=g,heavy=h)
                try:
                    test(data)
                except (AssertionError,ValueError):
                    continue
                return data
    raise RuntimeError('No half-turn layout')


def parse(data):
    g,h=[(tuple(p),d,b) for p,d,b in (data['light'],data['heavy'])]
    U=frozenset(map(tuple,data['centre']))
    H=frozenset(map(tuple,data['head']))
    return U,[H,opposite(H)],[g,h,flip(g),flip(h)]


def test(data):
    U,heads,G=parse(data)
    H,J=heads
    A=U|H|J
    assert (len(U),len(H),len(A))==(53,35,119)
    assert valid(A) and valid(U) and U==opposite(U) and not closed(H)&J
    P=Poset(U)
    assert sorted(map(len,P.other))==[1,10,10]
    assert sorted(map(len,P.inter.values()))==[2]*10+[6]*2
    assert sorted((len(r),sum(bool(P.touch[t]&r) for t in P.terminals)) for r in P.other)==[(1,2),(10,6),(10,6)]
    core,=filter(lambda b:len(b)==1,P.other)
    assert core=={O}
    # A six-cell trivalent terminal in U has one unused two-cell contact.
    # It touches the central singleton and exactly one 10-cell region here.
    def contacts(t):
        return {frozenset(B) for B in P.other if P.touch[t]&B}
    for t,M in P.inter.items():
        assert contacts(t)=={frozenset(B) for B in P.other if closed(B)&M}
        if len(M)==6:
            assert frozenset(core) in contacts(t) and len(contacts(t))==2
        else:
            assert len(contacts(t))==1 and frozenset(core) not in contacts(t)
    Q=set()
    branches=[]
    checks=[]
    for j,L in enumerate(heads):
        I=U&L
        assert len(I)==2 and not closed(L-I)&(U-I)
        R=Poset(L)
        t,v=common(P,R,set(adjacency(I)))
        assert I==R.inter[v] and I<=P.inter[t] and len(P.inter[t])==6
        Q.add(t)
        branches.append(contacts(t)-{frozenset(core)})
        g=G[2*j+1]
        B=action(S,g)
        F=Poset(B)
        w,o=common(R,F,set(R.g)&set(F.g))
        assert w==block(R,g[0]) and R.inter[w]==action({O,(0,-1)},g)
        checks.append(local('head',R,{v},{w},4))
    assert len(Q)==2
    assert branches[0]!=branches[1]
    for j,g in enumerate(G[::2]):
        F=Poset(action(S,g))
        w,o=common(P,F,set(P.g)&set(F.g))
        assert w==block(P,g[0]) and P.inter[w]==action({O,(0,-1)},g)
        assert contacts(w)==branches[j]
        Q.add(w)
    assert len(Q)==4 and len(P.sources)==len(P.sinks)==6
    assert count(P,set(),Q)==6
    checks.insert(0,['centre',len(U),len(P.g),P.n,sum(1 for _ in states(P)),6])
    c=[]
    for j,g in enumerate(G,1):
        M,Y,_=ray(g)
        assert direct(g,A) and len(set(adjacency(M[0]))&set(adjacency(A)))==2
        assert valid(A|M[0])
        c.append([0,j,*stepgap((A,O),Y)])
    for (i,g),(j,h) in combinations(enumerate(G,1),2):
        c.append([i,j,*stepgap(ray(g)[0],ray(h)[0])])
    return dict(local=checks,separation=c)


def draw(data,I):
    U,heads,G=parse(data)
    A=set(U.union(*heads))
    for i,g in zip(I,G):
        B,v=ray(g)[0]
        for _ in range(i):
            assert len(closed(A)&B)==len(A&closed(B))==1 and not A&B
            A.update(B)
            B={plus(p,v) for p in B}
    return frozenset(A)


def examine(data,I,show=False):
    assert len(I)==4 and min(I)>=0
    X=draw(data,I)
    k=14+4*sum(I)
    h=119+35*sum(I)
    assert len(X)==h and valid(X)
    P=Poset(X)
    assert len(P.sources)==len(P.sinks)==k
    width,pol=polynomial(P)
    assert next(i for i,c in enumerate(pol) if c)==k
    pairs,F,Z=readings(X)
    def group(i,j):
        a=22+35*i
        b=35+35*j
        return sorted([a+b,h-a,h-b])
    assert F==sorted([group(*I[:2]),group(*I[2:])])
    if show:
        print(json.dumps(dict(k=k,h=h,extensions=I,cells=sorted(X),counts=pairs,groups=F,excess=Z)))
    return k,len(Z)


def main():
    path=ROOT/'data/two_hub.json'
    if len(sys.argv)>1 and sys.argv[1] in ('--search','--write'):
        data=search()
        data.update(test(data))
        print('Layout',json.dumps(data,separators=(',',':')))
        if sys.argv[1]=='--write':
            path.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    else:
        data=json.loads(path.read_text(encoding='utf8'))
        if len(sys.argv)>1:
            examine(data,list(map(int,sys.argv[1:])),True)
            return
    assert all(data[k]==v for k,v in test(data).items())
    if len(sys.argv)==1:
        # The explicit maps in the proof, including the reflected ray.
        g,h=parse(data)[2][:2]
        for a,b in set(S)|{O,V,(1,0),(0,1)}:
            assert phi((a,b),g)==(b-4,a+9)
            assert phi((a,b),h)==(12+a+b,-9-a)
    finite()
    print('Four-way extensions',[(i,examine(data,i)) for i in [
        (0,0,0,0),(1,0,0,0),(0,1,0,0),(1,1,1,1),(1,1,3,1),(3,0,2,3)]])


if __name__=='__main__':
    main()
