"""Reduced neighbourhoods of contacts in the equality cases."""
from terminal import *
from splice import pieces
from regenerate import catalog,mounts
from itertools import combinations
REG=(0,6,8,10,12)
SMALL=(2,4,5,7)
def antichain(A):
    opts=[]
    for S in sorted(A,key=lambda s:(len(s),sorted(s))):
        if not any(x<=S for x in opts):opts.append(S)
    return tuple(opts)

@lru_cache(None)
def view(labels,r):
    A=set()
    for label in labels:
        for S in catalog(label):
            mates={x:S&near(x) for x in S}
            arms={}
            for x,N in mates.items():
                if len(N)!=2:continue
                u,v=N
                if u not in mates[v]:continue
                if len(mates[u])==2 and len(mates[v])>2:arms[v]={u,x}
                if len(mates[v])==2 and len(mates[u])>2:arms[u]={v,x}
            # q=2 has a unique contact with two marked pairs
            ports=list(mounts(S)) if label==2 else list(arms.items())
            assert len(ports)==(label or 4)
            for p,M in ports:
                i=index(p,M)
                Q={z for z in S-M if dist(sub(z,p))<=r}
                A.add(transform(Q,p,i,O,0))
                A.add(transform(Q,p,i,O,0,True))
    return antichain(A)

@lru_cache(None)
def at(labels,r,u):
    return tuple(transform(A,O,0,u.p,u.i) for A in view(labels,r))

def options(labels,r,T,L):
    S={u.p for u in L}
    X=closed(S)
    out=[]
    for u,g in zip(L,labels):
        if g is None:out.append([{u.p}]);continue
        ban=(closed(T)|closed(S-{u.p}))-{u.p}
        out.append([A for A in at(g,r,u) if A.isdisjoint(ban)])
    return out

def compatible(sets):
    if not all(sets):return False
    if len(sets)<2:return True
    # Discard every cell too far from every remaining region to affect compatibility.
    unions=[frozenset().union(*x) for x in sets]
    boxes=[closed(frozenset().union(*[T for j,T in enumerate(unions) if i!=j])) for i in range(len(sets))]
    reduced=[antichain({frozenset(x & box) for x in xs}) for xs,box in zip(sets,boxes)]
    reduced=sorted((L for L in reduced if L and L[0]),key=len)
    def rec(i,ban):
        if i==len(reduced):return True
        for Q in reduced[i]:
            if Q.isdisjoint(ban) and (i+1==len(reduced) or rec(i+1,ban|closed(Q))):return True
        return False
    return rec(0,frozenset())

def test(d,first,last,r,reg=REG):
    A=set()
    for X,L in build(d,first,last):
        T=transform(X,L[0].p,L[0].i,O,0)
        J=tuple(Site(x,index(x,T&near(x))) for u in L for x in transform({u.p},L[0].p,L[0].i,O,0))
        A.add((T,J))
    if not A:return
    stats=Counter()
    for T,L in A:
        reps=options([reg]*d,r,T,L)
        if compatible(reps):stats['regular']+=1
        for i in range(d):
            if compatible(reps[:i]+reps[i+1:]):stats['omit#'+str(i+1)]+=1
    print(d,first,last,len(A),dict(sorted(stats.items())),flush=True)

if __name__=='__main__':
    for r in [2,3]:
        print('views',r,len(view(REG,r)),flush=True)
        for d in range(2,5):
            for a,b in [(0,0),(1,0),(1,1)]: test(d,a,b,r)
