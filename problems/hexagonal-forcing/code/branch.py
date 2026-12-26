"""Build the smallest examples where three regions meet a terminal.
The two missing end pieces are added only along valid exposed two-cell caps.
"""
from junction import *
from cuts import certificate,sharp_data
from chain import H
from catalogue import key, restore
import json

@lru_cache(None)
def endcap():
    A=Site(O,0).cap()
    good=set()
    for T,(p,) in layouts(2):
        for X,_ in slot(p,(6,0,1),T):
            S=(T-A)|X
            assert len(S)==22
            if O not in closed(S):
                good.add(S)
    return sorted(good,key=sorted)

def roots(k):
    # A double contact (2) shares a terminal with F and F or with F and a 6.
    a=(2,2,1)
    if k==9:b,c=(0,0,0),(0,0,0)
    elif k==10:b,c=(0,1,-1),(6,0,1)
    else:raise ValueError
    hist={}
    for T,L in layouts(3):
        for u,v in permutations(L):
            for A,G in slot(Site(O,0),a,T):
                for B,J in slot(u,b,T):
                    if B&G:continue
                    for C,_ in slot(v,c,T):
                        if C&(G|J):continue
                        P=T|A|B|C
                        hist[key(P)]=P
    return [restore(x) for x in sorted(hist)]

def pairings(S,k):
    P=Poset(S)
    central,=[v for v in P.terminals if len(P.touch[v])==3]
    assert len(P.inter[central])==6
    arms=[]
    for Y in P.other:
        if len(Y)!=5:continue
        B=[p for p in P.terminals if bool(P.touch[p]&Y) and (p in P.sources)!=(central in P.sources)]
        assert len(B)==2
        arms.append(B)
    patterns=product(*arms) if k==9 else [arms[0]]
    for pair in patterns:
        assert len(pair)==2
        L=[]
        for t in pair:
            p,=P.touch[t]
            M=P.inter[t]
            ban=closed(S-M)
            L.append([R for X in endcap() if (R:=transform(X,O,0,p,index(p,M))).isdisjoint(ban)])
        for R in L[0]:
            ban=closed(R)
            for U in L[1]:
                if U.isdisjoint(ban):yield S|U|R

def run(k):
    from collections import Counter
    A=roots(k)
    print('k',k,'roots',len(A),'endcap',len(endcap()),flush=True)
    D=set()
    for S in A:
        D.update(key(U) for U in pairings(S,k))
    print(k,'final',len(D),flush=True)
    if not D:return
    S=restore(min(D))
    P=Poset(S)
    a=certificate(P,check=True)
    prof=sharp_data(P,k,a)
    print('profile',prof,flush=True)
    print('w',[sorted(r['incidence'].values()) for r in a['regions']])
    print('example',enc(S),flush=True)
    return D

if __name__=='__main__':
    for k in [9,10]:run(k)
