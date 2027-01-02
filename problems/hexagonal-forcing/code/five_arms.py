"""A geometric five-arm construction for the trivalent reconstruction problem.

Run without arguments for the finite tests used in the proof. The optional
arguments x y z print a pair of realized boards. Their lengths are
(x,y,x+y,z,x+z) and (x,z,x+z,y,x+y), with x,y,z positive and y < z.
The seven local tests and the separating linear forms apply to arbitrary
positive lengths. They do not enumerate the final graphs.
"""
from collections import Counter
from itertools import product, combinations
import json
from pathlib import Path
import sys

from lattice import Poset, walk, perfect, valid, adjacency
from split38 import CORE, SITES, BRANCH, polynomial, readings
from trees import Site, orientations, O, transform, closed


ROOT = Path(__file__).resolve().parents[1]
# The 35-cell piece in formal/StringB00.lean.
S=frozenset([(1,0),(2,-1),(2,0),(2,1),(1,2),(2,2),(3,0),(4,-1),(4,-2),(4,-3),(4,0),(4,1),(5,-3),(5,-2),(5,0),(6,-3),(7,-4),(7,-5),(6,-5),(7,-6),(8,-4),(8,-3),(7,-2),(8,-2),(9,-5),(9,-6),(9,-7),(10,-7),(10,-5),(10,-4),(10,-3),(11,-6),(11,-4),(12,-7),(12,-6)])
V=(12,-6)
T=[transform(orientations(BRANCH)[idx],O,0,p,t) for p,t,idx in SITES]
C=[Site(p,t).cap() for p,t,i in SITES]
A=CORE.union(*T)
def states(P):
    limit=(1<<P.n)-1
    up=[sum(1<<x for x in s)+(1<<i) for i,s in enumerate(P.up)]
    down=[sum(1<<x for x in s)+(1<<i) for i,s in enumerate(P.down)]
    order=sorted(range(P.n),key=lambda x:-up[x].bit_count()*down[x].bit_count())
    def rec(a,b):
        if a|b==limit:
            yield a,sum(1<<j for j in range(P.n) if ((down[j]&a) if (1<<j)&a else (up[j]&b))==1<<j)
            return
        j=next(x for x in order if not (1<<x)&(a|b))
        yield from rec(a|up[j],b)
        yield from rec(a,b|down[j])
    yield from rec(0,0)
def block(P,p):
    x={P.block[v] for v in walk(p)}
    assert len(x)==1,x
    return next(iter(x))
def count(P,I,H):
    assert (I|H)<=P.terminals
    init=sum(1<<i for i in I)
    outs=sum(1<<i for i in H)
    src=sum(1<<i for i in P.sources)
    return min((b&~init&~(outs&(v^src))).bit_count() for v,b in states(P))

def phi(x,g):return next(iter(action([x],g)))
def action(X,g):
    p,t,b=g
    return transform(X,O,0,p,t,b)
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def vec(g):return sub(phi(V,g),g[0])
def form(p,u):return p[0]*u[0]+p[1]*u[1]
def stepgap(X,Y):
    # Separated after translating X and Y along their respective vectors.
    M,v=X;N,w=Y
    for t in sorted(product(range(-3,4),repeat=2),key=lambda v:sum(map(abs,v))):
        if not form(v,t)<=0<=form(w,t):continue
        margin=max(abs(t[0]),abs(t[1]),abs(t[0]-t[1]))
        lo=max(form(p,t) for p in M)
        hi=min(form(p,t) for p in N)
        if lo+margin<hi:return [list(t),lo,hi,margin]
    raise AssertionError('no separation')

G=[((-11,13),2,False),((-10,0),3,False),((3,-12),4,False),((18,-3),0,False),((7,8),1,False)]
def drawn(length):
    assert len(length)==5 and min(length)>=1
    Q=set(A)
    for g,n in zip(G,length):
        B=action(S,g); v=vec(g)
        for r in range(n-1):
            assert len(Q&closed(B))==1 and len(B&closed(Q))==1 and not Q&B
            Q.update(B)
            B={plus(x,v) for x in B}
    return frozenset(Q)

def inherit(g,I):
    """The fresh vertices alone have a perfect matching."""
    assert I<=set(g)
    assert perfect({v:g[v]-I for v in g if v not in I}) is not None


def common(p,q,I):
    """The intersection is one monochromatic choice in each diagram."""
    assert I==set(p.g)&set(q.g)
    x,={p.block[v] for v in I}
    y,={q.block[v] for v in I}
    assert x in p.terminals and y in q.terminals
    assert (x in p.sources)==(y in q.sources)
    inherit(q.g,I)
    return x,y


def local(label,p,inlet,outlets,k):
    assert not inlet&outlets
    assert p.sources.isdisjoint(p.sinks)
    assert len(p.sources-inlet)==len(p.sinks-inlet)==k
    # Non-input changes at free coordinates always survive. At the outputs,
    # only the source-1 and sink-0 changes survive unconditionally.
    floor=count(p,inlet,outlets)
    assert floor==k
    sizes=sorted((len(b),sum(not b.isdisjoint(p.touch[u]) for u in p.terminals))
                 for b in p.other)
    assert sizes==([(6,4)] if not inlet else [(5,4),(10,6)])
    for a in p.other:
        for u in p.terminals:
            assert bool(a&p.touch[u])==bool(closed(a)&p.inter[u])
    if inlet:
        i,=inlet
        o,=outlets
        assert p.touch[i] and p.touch[i]<=p.other[0]
        assert p.touch[o] and p.touch[o]<=p.other[1]
        for u in p.terminals:
            sides=sum(not a.isdisjoint(p.touch[u]) for a in p.other)
            assert len(p.inter[u])==2*sides and sides in (1,2)
        assert sorted(map(len,p.inter.values()))==[2]*8+[4]
    return [label,len(p.S),len(p.g),p.n,sum(1 for _ in states(p)),floor]


def finite():
    """Every inequality in this routine has bounded input size."""
    assert len(CORE)==24 and len(A)==189 and valid(A)
    assert all(len(x)==33 and len(c)==2 and c<=CORE for x,c in zip(T,C))
    assert all(not (closed(x)&y) for x,y in combinations(T,2))
    p=Poset(CORE)
    gates=[block(p,min(c)) for c in C]
    a,b,d,e,f=gates
    assert a==b and d==e and len(set(gates))==3
    assert [len(p.inter[t]) for t in gates]==[6,6,6,6,4]
    assert all(c<=p.inter[u] for c,u in zip(C,gates))
    assert sorted(map(len,p.inter.values()))==[2,4,6,6]
    data=[local('center',p,set(),set(gates),2)]
    rays=[]
    separation=[]
    for j,(x,c,g) in enumerate(zip(T,C,G),1):
        assert closed(x)&CORE==c
        h=Poset(x|c)
        w,i=common(p,h,set(adjacency(c)))
        assert w==gates[j-1] and h.inter[i]==c
        B=action(S,g)
        r=Poset(B)
        o,u=common(h,r,set(adjacency(A))&set(r.g))
        assert o==block(h,g[0]) and u==block(r,phi((1,0),g))
        assert len(set(h.g)&set(r.g))==2
        assert closed(B)&A=={g[0]} and closed(A)&B=={phi((1,0),g)} and not A&B
        assert h.inter[o]==action({O,(0,-1)},g)
        assert valid(A|B)
        data.append(local('head'+str(j),h,{i},{o},4))
        v=vec(g)
        separation.append([0,j,*stepgap((A,O),({plus(p,v) for p in B},v))])
        rays.append((B,v))
    for (i,X),(j,Y) in combinations(enumerate(rays,1),2):
        separation.append([i,j,*stepgap(X,Y)])
    # Any two consecutive repeated pieces share exactly one graph edge.
    assert len(S)==35
    D={plus(x,V) for x in S}
    assert valid(S|D) and not D&S
    assert closed(D)&S=={V} and closed(S)&D=={plus((1,0),V)}
    p=Poset(S)
    q=Poset(D)
    v,u=common(p,q,set(p.g)&set(q.g))
    assert len(set(p.g)&set(q.g))==2
    assert v==block(p,V) and u==block(q,plus((1,0),V))
    i=block(p,(1,0))
    assert p.inter[i]=={(1,0),(2,-1)}
    assert p.inter[v]=={V,(12,-7)}
    data.append(local('repeat',p,{i},{v},4))
    separation.append([6,6,*stepgap((S,O),({plus(p,V) for p in D},V))])
    return dict(core=sorted(CORE),heads=[sorted(c|x) for c,x in zip(C,T)],caps=[sorted(c) for c in C],
                repeat=sorted(S),frames=G,offsets=[vec(g) for g in G],
                separation=separation,local=data)


def shapes(x,y,z):
    assert min(x,y,z)>0 and y<z
    return [(x,a,x+a,b,x+b) for a,b in [(y,z),(z,y)]]


def prediction(L):
    k=2+4*sum(L)
    h=14+35*sum(L)
    T=Counter({2:6+6*sum(L)})
    def put(w):
        T[w+2]+=1
        T[h-w+2]+=1
    put(35*L[4])
    for n in L:
        for j in range(n):
            put(22+35*j)
            if j:put(35*j)
    F=[]
    for i in (0,2):
        a,b=35*L[i],35*L[i+1]
        group=sorted([a+b,h-a,h-b])
        F.append(group)
        T.update(x+2 for x in group)
    return k,h,sorted(T.items()),sorted(F)


def sample(x,y,z,full=True):
    profiles=[]
    for L in shapes(x,y,z):
        k,h,T,F=prediction(L)
        A=drawn(L)
        assert len(A)==h and valid(A)
        assert 4*h==35*k-14
        if full:
            Q=Poset(A)
            width,P=polynomial(Q)
            assert next(i for i,c in enumerate(P) if c)==k
            assert len(Q.sources)==len(Q.sinks)==k
        X,U,Z=readings(A)
        assert (X,U)==(T,F)
        profiles.append((T,F,Z))
    a,b=profiles
    assert a[0]==b[0] and a[1]!=b[1] and a[2]==b[2]
    assert sorted(a[2])==sorted([35*(x+y+z),h-35*x,h-35*y,h-35*z])
    return k


def main():
    cert=finite()
    if len(sys.argv)>1:
        x,y,z=map(int,sys.argv[1:])
        for L in shapes(x,y,z):
            k,h,T,F=prediction(L)
            print(json.dumps(dict(k=k,h=h,lengths=L,counts=T,groups=F,cells=sorted(drawn(L)))))
        return
    path=ROOT/'data/five_arms.json'
    assert json.loads(path.read_text(encoding='utf8'))==json.loads(json.dumps(cert))
    print('Local certificates',cert['local'])
    print('Separating forms',len(cert['separation']))
    print('Examples', [sample(*t) for t in ((1,1,2),(1,1,3),(2,1,2),(2,2,3),(3,2,3))])


if __name__=='__main__':
    main()
