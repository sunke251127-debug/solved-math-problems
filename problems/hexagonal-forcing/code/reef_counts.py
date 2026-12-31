"""Which 27-cell centres admit a 24- and a 37-cell side together?

Use the given centre tests on individual states. In row 24 the five-cell
tip is included in the central patch before the two large sides are
attached. The final comparison tests all pairs of placements.
"""
from functools import cache
from collections import Counter
from nine_frames import (stock, seats, centres, transforms, tables, spec, FORMS,
                         match, usable_ids, turn, bump, port)
from lean_six_tips import all_tails
from lean_capes import closed
from lean_wing_caps import shelling
from lean_trio import triples
from lean_long_frames import mask
from lean_cliff_panels import w_ids, left_mask, right_mask

FORMS['Reef']=(7,'6','W',3,1)


@cache
def ordered(j):
    C,L,G,rs,_,acts=triples(17,j)
    S=[s for s,_,_ in L]
    # First W, then the 22- and 5-cell additions.
    ids={(i,u,v) for i,t,z in rs for u,v in ((t,z),(z,t))}
    P=sorted({min((g[v],g[i],g[u]) for g in acts) for i,u,v in ids})
    return C,S,G,[(i,u,v) for v,i,u in P]


@cache
def suffix(j,v):
    C,S=ordered(j)[:2]
    return list(usable_ids(C,S[v],all_tails(2)))


@cache
def entries(t):
    if t==12:
        return [(j,None,None) for j in range(len(centres(7)))]
    return [(j,v,i) for j in range(5) for v in sorted({z for _,_,z in ordered(j)[3]})
            for i in suffix(j,v)]


@cache
def diagram(t,z):
    j,a,i=entries(t)[z]
    if t==12:
        C,S,P=spec('Reef',j)
        return list(C),S,P
    C,S,G,R=ordered(j)
    T=turn(all_tails(2)[i],S[a])
    D=list(C)+list(T)
    assert len(D)==len(set(D))==27
    return D,S,[(u,v) for v,u,q in R if a==q]


def placements(C,s,l):
    X=stock(l)
    A=[p for p in C if p not in port(*s)]
    K=list(usable_ids(C,s,X))
    Y=[turn(X[i],s) for i in K]
    return K,Y


@cache
def at(t,z,p,l):
    C,S,_=diagram(t,z)
    return placements(C,S[p],l)


@cache
def board(t,z):
    C,S,P=diagram(t,z)
    off=(0,0) if t==12 else (max(0,2-min(p for p,q in C)),max(0,2-min(q for p,q in C)))
    X=C if t==12 else shelling({(p+off[0],q+off[1]) for p,q in C})
    return X,off,tables(X)


def socket(t,z,u):
    C,S,_=diagram(t,z)
    _,(a,b),(_,_,(P,ids,_,_))=board(t,z)
    i,=[j for j,x in enumerate(ids) if x in P.terminals and
        {(p+a,q+b) for p,q in port(*S[u])}==P.inter[x]]
    return i


def limits(t,z,u,v):
    C,S,_=diagram(t,z)
    P,ids,_,_=board(t,z)[2][2]
    i,r=ids[socket(t,z,u)],ids[socket(t,z,v)]
    assert S[u][1]%2==(i in P.sources) and S[v][1]%2==(r in P.sources)
    M=(1<<i)|(1<<r)
    from lean_wing_caps import states
    bad=next(((a,h) for a,h in states(P) if
              (h&~M).bit_count()+(((a>>r&1)==(r in P.sources)))<3),None)
    assert not bad,(t,z,u,v,bad)


def report(t):
    A=[]
    groups=[]
    L=set()
    R=set()
    sizes=Counter()
    for z,(j,a,d) in enumerate(entries(t)):
        C,S,P=diagram(t,z)
        G=list(transforms(C,set(C)))
        matches=[(r,g) for r in range(z) for g in transforms(C,set(diagram(t,r)[0]))]
        if matches:
            print('Repeated centre',t,z,matches[:2])
        # The two active sockets must not be exchangeable.
        for i,(u,v) in enumerate(P):
            assert len([g for g in G if match(S[u],S[u],g) and match(S[v],S[v],g)])==1
            assert all(not any(match(S[u],S[x],g) and match(S[v],S[y],g) for g in G)
                       for x,y in P[:i])
        n=0
        if P:
            sizes[len(P)]+=1
        for u,v in P:
            limits(t,z,u,v)
            I,X=at(t,z,u,'6')
            J,Y=at(t,z,v,'W')
            L.update(I); R.update(J)
            B=[int(mask(closed(r)),16) for r in Y]
            p=sum(not (a&b) for a in [int(mask(x),16) for x in X] for b in B)
            n+=p
            A.append((z,u,v,len(I),len(J),p,left_mask(X) and right_mask(Y)))
        groups.append(n)
    print('Row',t,'centres',len(groups),'distribution',sizes,'pairs',len(A),'sum',sum(groups))
    print('Groups',groups)
    print('6/W',len(L),len(R),'new W',sorted(R-set(w_ids())))
    print('No left',sum(not p[3] for p in A),'no right',sum(not p[4] for p in A),
          'no simple mask',sum(not p[-1] for p in A))
    print('Largest',max(A,key=lambda p:p[3]*p[4]))
    assert sum(groups)=={12:141698,24:55493}[t]
    return groups


if __name__=='__main__':
    report(12)
    report(24)
