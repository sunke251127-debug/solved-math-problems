"""Independent checks on every labelled 4 by 4 support and on constructions.

Only Python's standard library and the adjacent public application scripts
are needed. The cover sizes here are obtained by literal subset tests.
"""
from itertools import combinations,product
from contacts import audit
from contacts_check import sample
from layers import Layers
from staircase import staircase,check


def transpose(G,n):
    return tuple(sum((row>>j&1)<<i for i,row in enumerate(G)) for j in range(n))


def direct(G,n):
    """Cover every contact except the selected one, avoiding its ends."""
    total=0
    for i,u in enumerate(G):
        for j in range(n):
            if not u>>j&1:
                continue
            c=len(G)+n
            for X in range(1<<len(G)):
                if X>>i&1:
                    continue
                Y=u^(1<<j)
                for x,v in enumerate(G):
                    if i!=x and not X>>x&1:
                        Y|=v
                if not Y>>j&1:
                    c=min(c,X.bit_count()+Y.bit_count())
            total+=c+2
    return total


def ferrers(d):
    return sum(v*(v+2*i+1) for i,v in enumerate(sorted(d,reverse=True)))


def exhaustive():
    n=4
    D=range(n)
    universe=(1<<n)-1
    cost={G:direct(G,n) for G in product(range(1<<n),repeat=n)}
    floors=[sum(sorted(2*(x+y+1) for x in D for y in D)[:s]) for s in range(n*n+1)]
    def value(G):
        size=sum(x.bit_count() for x in G)
        return cost[G],cost[tuple(u^universe for u in G)]-2*n**3+4*n*size
    count=shift=interval=0
    for G in cost:
        C=transpose(G,n)
        q,m=value(G)
        assert (q,m)==value(C)
        deg=tuple(v.bit_count() for v in G)
        size=sum(deg)
        assert min(q,m)>=floors[size]
        okay=True
        error=0
        for i,x in enumerate(G):
            neigh=[y.bit_count() for y in G if x&~y and y&~x]
            slack=0
            for s in range(deg[i]+1):
                for t in range(deg[i],n+1):
                    slack=max(slack,sum(s<=d<=t for d in neigh)-(t-s+1))
            error+=slack*min(deg[i],n-deg[i])
            if slack:
                okay=False
        assert q>=ferrers(deg)-error
        if okay:
            interval+=1
            assert q>=ferrers(deg)
        for i,j in combinations(D,2):
            if (G[i]&~G[j]).bit_count()!=(G[j]&~G[i]).bit_count():
                continue
            if (G[i]&~G[j]).bit_count()==1:
                H=list(G)
                H[i],H[j]=G[i]|G[j],G[i]&G[j]
                a,b=value(tuple(H))
                assert a<=q and b<=m
                shift+=1
        r=max(u.bit_count() for u in G+C)
        if r==0:
            continue
        for i,row in enumerate(G):
            if row.bit_count()!=r:
                continue
            cols=[c.bit_count() for j,c in enumerate(C) if row>>j&1]
            H=list(G)
            H[i]=0
            a,b=value(tuple(H))
            marginal=r*(r*r+size)
            plus=minus=0
            for x,v in enumerate(G):
                if x!=i:
                    l=(row&v).bit_count()
                    w=(v&~row).bit_count()
                    marginal+=l*(r-w)
                    plus+=w if 1 in cols else 0
                    minus+=max(0,sum(c<=w for c in cols)-l)
            assert r*(q-a)>=marginal+r*plus
            assert r*(m-b)>=marginal+r*minus
            count+=1
    print('Labelled supports, row deletions, shifts, local interval condition',
          len(cost),count,shift,interval)
    G=(31,28,7,7,3)
    F=direct(G,5)
    assert F==123 and ferrers([x.bit_count() for x in G])==124
    assert ferrers([x.bit_count() for x in transpose(G,5)])==124
    assert sum(sorted(2*(x+y+1) for x in range(5) for y in range(5))[:16])==122
    print('Two sorting bounds fail',F,124,'valid target',122)


def build(a,b,k,square):
    S=[(i,j) for i in range(a) for j in range(b)
       if 2*(i+j)<k or (square and 2*(i+j)==k)]
    left=[sum(x==i for x,y in S) for i in range(a)]
    right=[sum(y==j for x,y in S) for j in range(b)]
    mult={(i,j):max(1,k+2-left[i]-right[j]) for i,j in S}
    net=Layers(sample(a,b,mult))
    t,_,first,*_=audit(net)
    if net.n<=70:
        assert (t,first)==net.audit()[0:3:2]
    nr=sum(first[i]<=k for i in range(a,net.n-b))
    val=sum(max(0,k-2*(i+j)) for i in range(a) for j in range(b))
    assert nr==val
    if square:
        assert a==b==t and sum(z<=k for z in first)==2*t+val
    return nr


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Disable -O')
    exhaustive()
    for a,b,k in product(range(1,7),range(1,7),range(15)):
        build(a,b,k,False)
    for t in range(1,9):
        for k in range(max(t,2*t-2),4*t+3):
            build(t,t,k,True)
    assert build(5,5,8,True)==40
    assert build(12,12,36,True)==2056
    data,ranked=staircase(5,5,8)
    g=Layers(data)
    assert (g.n,len(ranked['project_owner']),len(ranked['supervisor_limits']))==(51,57,16)
    assert check(g,ranked)=={(0,3):5,(1,3):4,(2,3):42}
    assert sorted(audit(g)[2])==10*[5]+40*[8]+[9]
    print('Staircase constructions and 51 ranked witnesses passed.')
