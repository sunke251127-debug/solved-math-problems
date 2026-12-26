"""All equality terminal layouts, built from ordinary pairs and rhombus ends.
The target terminal is a sink. The source case is its colour reverse.
Each site records a contact cell and the two directions into the terminal.
"""
from splice import O,Site,bridges,transform,index
from lattice import *
from functools import lru_cache
from itertools import product

def closed(S):
    return frozenset(S).union(*(near(p) for p in S))

def vector(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def dist(x):return max(abs(x[0]),abs(x[1]),abs(sum(x)))

def complement(a,b):
    """Contact of the required colour for one marked pair."""
    return next(Site(p,i) for p in sorted(near(a)&near(b))
        if (i:=index(p,{a,b}))%2==0)

def joined(cells,sites,B,J):
    if B&cells or len(B&closed(cells))!=1:return False
    if sum(len(near(x)&B) for x in cells)!=1:return False
    if any(p.p in closed(B) for p in sites) or any(p.p in closed(cells) for p in J):return False
    return not (closed({p.p for p in sites})&{p.p for p in J})

def block(a,isRhombus):
    """The entering tip is a. A rhombus can only be an end."""
    if isRhombus:
        for i in range(6):
            b,c=step(a,i),step(a,i+1)
            d=next(iter((near(b)&near(c))-{a}))
            J=(complement(d,b),complement(d,c))
            B=frozenset((a,b,c,d))
            if all(closed({u.p})&B==u.cap() for u in J):
                assert J[1].p not in closed({J[0].p})
                yield B,J,a
    else:
        for b in sorted(near(a)):
            yield frozenset((a,b)),(complement(a,b),),b

def build(d,first,last):
    n=d-int(first)-int(last)
    if n<=0 or (n==1 and first and last):return
    def rec(r,A,I,z):
        if not r:
            yield A,I
            return
        for a in sorted(near(z)-A):
            if near(a)&A!={z}:continue
            for B,J,u in block(a,r==1 and last):
                if joined(A,I,B,J):yield from rec(r-1,A|B,I+J,u)
    for B,J,u in block(O,first or (n==1 and last)):
        yield from rec(n-1,B,J,u)

def standardized(T,sites):
    for u in sites:
        R=transform(T,u.p,u.i,O,0)
        V=transform({w.p for w in sites},u.p,u.i,O,0)
        yield R, tuple(Site(p,index(p,near(p)&R)) for p in sorted(V-{O}))

@lru_cache(None)
def layouts(d):
    return frozenset(Y for first,last in ((0,0),(1,0),(1,1)) for T,J in build(d,first,last)
            for Y in standardized(T,J))

def check(dmax=5):
    for d in range(1,dmax+1):
        X=layouts(d)
        if d<=3:assert X==set(bridges(d))
        singleR=doubleR=0
        for T,L in X:
            assert len(T)==2*d and len(L)==d-1
            assert valid(T) and perfect(adjacency(T)) and Poset(T).n==1
            M=sum(len(near(x)&T) for x in T)//2-(len(T)-1)
            assert M in (0,2,4)
            singleR+=M==2; doubleR+=M==4
        print(d,len(X),len(X)-singleR-doubleR,singleR,doubleR,flush=True)
if __name__=='__main__':check()
