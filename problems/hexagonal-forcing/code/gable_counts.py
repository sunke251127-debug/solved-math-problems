"""The five remaining trivalent trees of order ten.

Mark the unique incident edge of weight one, attach its central patch
to the six-cell terminal, and normalize this patch together with both
other sites. The two arms of weight zero may then be tested separately.
"""
from functools import cache
from collections import Counter
from itertools import combinations, product
from trees import orientations, Site, O, closed
from split38 import LEAF,BRANCH
from lean_trines import prows, transform
from lean_pivots import arms
from lean_catalogue8 import match, map_S
from nine_frames import turn, port, usable_ids, transforms
from lattice import valid

TYPES=(13,20,27,29,32)
COUNTS={13:2038,20:42090,27:75310,29:25371,32:12370}
COMMON={20:5,27:5,13:22,29:22,32:14}
SOURCES={
    13:(7,1,()),
    20:(0,1,((1,((8,0,()),)),)),
    27:(6,1,((1,(LEAF,)),)),
    29:(2,1,((1,(LEAF,)),)),
    32:BRANCH
}


@cache
def rhs(t):
    if t==32:
        return arms()
    return [sorted(X) for X in orientations(SOURCES[t])]


@cache
def core_list(m):
    if m==5:
        return [[(-1,0),(0,-1),(0,0)]]
    if m==22:
        return [sorted(U) for U in orientations(LEAF)]
    assert m==14
    return [sorted(U) for U in orientations((4,0,()))]


@cache
def frames(t):
    # Orient each tripod with its positive-defect branch at the origin.
    # For the 22-mass cases the reference branch is a leaf of defect 0.
    # Move its site to the origin before using the common menus.
    out=[]
    for R,F in prows():
        for s,u in (F,F[::-1]):
            if COMMON[t]==22:
                def relative(v):
                    p,=transform([v.p],u.p,u.i,O,0)
                    return Site(p,(v.i-u.i)%6)
                out.append((transform(R,u.p,u.i,O,0),(relative(s),relative(Site(O,0)))))
            else:
                out.append((R,(s,u)))
    assert len(out)==22
    return out


@cache
def shell(t,j,z):
    U,S=frames(t)[j]
    C=core_list(COMMON[t])[z]
    D=C+sorted(U)
    K=[(s.p,s.i) for s in S]
    return D,K,sorted(U)


@cache
def usable(t,j,z,p,l):
    D,K,U=shell(t,j,z)
    X=rhs(t) if l else arms()
    I=list(usable_ids(D,K[p],X))
    return I,[turn(X[i],K[p]) for i in I]


def raw(t):
    n=len(core_list(COMMON[t]))
    for j,(U,S) in enumerate(frames(t)):
        for z in range(n):
            D,K,_=shell(t,j,z)
            A=frozenset(core_list(COMMON[t])[z])
            if (closed(U)&A)!={O} or closed(A)&U!=Site(O,0).cap():
                continue
            assert valid(D)
            for p in (0,):
                a,L=usable(t,j,z,p,0)
                b,R=usable(t,j,z,1-p,1)
                if not a or not b:
                    continue
                H=[closed(Y) for Y in R]
                ok=sum(X.isdisjoint(Y) for X in map(set,L) for Y in H)
                if ok:
                    yield (j,z,p),D,K,ok,len(a),len(b)


def posed(D,K,p,E,S,q,t):
    for g in transforms(D,set(E)):
        direct=match(K[p],S[q],g) and match(K[1-p],S[1-q],g)
        other=t==32 and match(K[p],S[1-q],g) and match(K[1-p],S[q],g)
        if direct or other:
            yield g,other


@cache
def classify(t):
    reps=[]
    used={}
    left=set()
    right=set()
    for r,D,K,n,a,b in raw(t):
        p=r[-1]
        for idx,(k,E,S,m,_,_) in enumerate(reps):
            found=list(posed(D,K,p,E,S,k[-1],t))
            if found:
                assert n==m,(r,k,n,m)
                used[r]=idx,found[0]
                break
        else:
            G=list(posed(D,K,p,D,K,p,t))
            if len(G)!=1:
                print('Potential symmetry',t,r,G,n)
            left.update(usable(t,*r,0)[0])
            right.update(usable(t,*r[:2],1-p,1)[0])
            used[r]=len(reps),G[0]
            reps.append((r,D,K,n,a,b))
    return reps,used,left,right


def report(t):
    B=rhs(t)
    M,U,L,R=classify(t)
    n=sum(r[3] for r in M)
    print('Trivalent',t,'menu',len(core_list(COMMON[t])),len(arms()),len(B),
          'raw',len(U),'centres',len(M),'used',len(L),len(R),'class count',n,
          'expected',COUNTS[t],flush=True)
    print('Cases',[(k,s,l,r) for k,_,_,s,l,r in M][:9],flush=True)
    return n


def main():
    print('Common branch',len(arms()),len(orientations(BRANCH)))
    assert set(map(frozenset,arms()))==set(orientations(BRANCH))
    counts=[report(t) for t in TYPES]
    assert counts==list(COUNTS.values()),counts


if __name__=='__main__':
    main()
