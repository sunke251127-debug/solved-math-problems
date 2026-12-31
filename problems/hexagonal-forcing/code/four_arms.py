"""Drop the last interface of the five-arm construction.

The extra finite tests establish the zero-length fifth arm, which is
needed when asking what one can recover from the excess alone.
"""
from collections import Counter
import json
from pathlib import Path
import sys

from audit_arms import Block, pts, graph, link, touching
from five_arms import finite, drawn, prediction, CORE, A, S, G, T, C
from five_arms import Poset, action, valid, polynomial, readings

ROOT = Path(__file__).resolve().parents[1]


def trimmed(data):
    # All separating inequalities involving the central patch are inherited
    # by passage to a subset. The other inequalities are unchanged.
    core=pts(data['core'])-pts(data['caps'][-1])
    assert len(core)==22 and core==CORE-C[-1]
    base=Block(core)
    heads=list(map(pts,data['heads'][:4]))
    caps=list(map(pts,data['caps'][:4]))
    B=core.union(*heads)
    assert B<=A and len(B)==154
    verts=set(graph(B)[2])
    assert sorted(map(len,base.room.values()))==[2,2,6,6]
    gates=[]
    for j,(H,U,g) in enumerate(zip(heads,caps,G)):
        assert core&H==U and len(U)==2
        assert all(y in U for x,y in touching(H-core,core))
        first=Block(H)
        port,i=link(base,first,set(graph(U)[2]))
        assert U==first.room[i] and U<=base.room[port]
        gates.append(port)
        W=action(S,g)
        assert len(touching(B,W))==1 and touching(B,W)==touching(A,W)
        assert verts&set(graph(W)[2])==set(graph(A)[2])&set(graph(W)[2])
        assert len(base.room[port])==6
    assert gates[0]==gates[1] and gates[2]==gates[3] and len(set(gates))==2
    row=base.measure('trimmed',set(),set(gates),2)
    print('Trimmed centre',row)
    return row


def board(L):
    if L[-1]:
        return drawn(L)
    return drawn((*L[:4],1))-(T[-1]|C[-1])


def theory(L):
    k,h,pairs,F=prediction(L)
    if L[-1]:
        return k,h,pairs,F
    # The fifth binary port has become private. The formula for the
    # private count (per unit + arm ends + private central ports) is
    # unchanged: four arm ends and two private ports.
    hist=Counter(dict(pairs))
    hist.subtract([2,h+2])
    return k,h,sorted((+hist).items()),F


def lengths(N,U):
    B=sum(U)
    for i,d in enumerate(U):
        if d in U[:i] or N<2*B-d:
            continue
        a,b=U[:i]+U[i+1:]
        yield d,(a,b,a+b,d,N-2*B+d)


def survey(N,U,show=False):
    assert len(U)==3 and min(U)>0
    B=sum(U)
    h=35*N+14
    Z=sorted([35*B]+[h-35*d for d in U])
    cases={}
    for d,L in lengths(N,U):
        X=board(L)
        k,h0,pairs,F=theory(L)
        assert k==4*N+2 and h==h0==len(X) and valid(X)
        P=Poset(X)
        assert len(P.sources)==len(P.sinks)==k
        width,pol=polynomial(P)
        assert next(i for i,c in enumerate(pol) if c)==k
        Q,V,W=readings(X)
        assert (Q,V,sorted(W))==(pairs,F,Z)
        if show:
            print(json.dumps(dict(k=k,h=h,excess=Z,selected=d,arms=L,
                                  groups=F,counts=pairs,cells=sorted(X))))
        cases[d]=(tuple(pairs),tuple(map(tuple,F)))
    assert len(set(v for _,v in cases.values()))==len(cases)
    for d,(p,_) in cases.items():
        for e,(q,_) in cases.items():
            if d!=e:
                assert (p==q)==(sum(U)-d+sum(U)-e+sum(U)==N)
    return len(cases),len(set(p for p,_ in cases.values()))


def main():
    data=json.loads((ROOT/'data/five_arms.json').read_text(encoding='utf8'))
    if len(sys.argv)>1:
        n,a,b,c=map(int,sys.argv[1:])
        survey(n,(a,b,c),True)
        return
    assert data==json.loads(json.dumps(finite()))
    trimmed(data)
    for n,U,result in [(7,(1,1,2),(2,2)),(8,(1,1,2),(2,2)),
                       (9,(1,1,2),(2,1)),(10,(1,1,2),(2,2)),
                       (11,(1,2,3),(3,3)),(12,(1,2,3),(3,3)),
                       (13,(1,2,3),(3,2)),(14,(1,2,3),(3,2)),
                       (15,(1,2,3),(3,2))]:
        a=survey(n,U)
        print(4*n+2,U,a)
        assert a==result


if __name__=='__main__':
    main()
