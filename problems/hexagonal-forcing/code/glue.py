"""Explore edge-connected terminal identifications between small systems."""
import sys
from lattice import *
sys.path.insert(0,str(ROOT/'previous'))
from family import construction

def orient(P,a=0,b=0):
    if b:P={(y,x) for x,y in P}
    for _ in range(a):P={(-y,x+y) for x,y in P}
    return frozenset(P)
def shift(P,t):return frozenset((p+t[0],q+t[1]) for p,q in P)
def copies(A,B):
    fringe=set().union(*map(near,A))-A
    seen=set()
    for a in range(6):
        for b in (0,1):
            S=orient(B,a,b)
            # all shifts with some adjacent but not overlapping cells
            for t in {(u-x,v-y) for u,v in fringe for x,y in S}:
                Q=shift(S,t)
                if Q&A or Q in seen:continue
                seen.add(Q)
                if valid(Q|A):yield Q
def join(A,B,inspect=False):
    m=Poset(A).profile()['m']+Poset(B).profile()['m']
    out={}
    for Q in copies(A,B):
        S=A|Q
        c=canon(S)
        if c in out:continue
        if not perfect(adjacency(S)):continue
        P=Poset(S)
        if len(P.terminals)>=m-1:
            hist=P.dist()
            out[c]=(A,Q,hist,P.profile())
            if inspect:print('ok',enc(Q),hist,P.profile())
    return out
if __name__=='__main__':
    A=construction(2)[0]
    f=join(A,A,True)
    print(len(f))
    for item in f.values():
        h=join(item[0]|item[1],A,False)
        print(len(h),Counter(min(s[2]) for s in h.values()))
        for c,s in h.items():
            if min(s[2])==5:print('found!',enc(c),s[2])
