"""Refine the possible three-way junctions by the single-area test."""
from footprint import *
from collections import defaultdict
from itertools import combinations_with_replacement
from functools import lru_cache
from splice import pieces
from itertools import product,permutations

positive=(2,4,5,7)
regular=(0,6,8)
def weights(ports,target):
    if target>len(ports) or target< -len(ports):return
    if not ports:
        yield {}
        return
    t,*rest=ports
    for v in range(1,-2,-1):
        for other in weights(rest,target-v):yield {t:v,**other}

def scored(X,D,d):
    left=[t for t in X.ends if X.sign[t].i%2]
    right=[t for t in X.ends if t not in left]
    lam=len(X.ends)-3+2*D-d
    for src in weights(left,lam):
        for snk in weights(right,lam):
            w={**src,**snk}
            for j in X.ends:
                # All non-selected sites of weight 1 may as well remain private.
                J=[t for t in X.ends if w[t]!=1 or j==t]
                if X.label==0 and any(w[t]>0 for t in J):continue
                mask=sum(1<<t for t in J)
                bits=sum(1<<t for t in left)
                if all((m&~mask).bit_count()+sum(w[t] for t in J if (a^bits)&(1<<t)==0)>=lam
                       for a,m in X.rows):
                    p=X.sign[j]
                    for ref in (False,True):
                        yield (X.label,d,w[j]),transform(X.S-p.cap(),p.p,p.i,O,0,ref)

@lru_cache(None)
def bags():
    bag=defaultdict(set)
    for x in positive+regular:
        D=2 if x in (2,4) else 1 if x in (5,7) else 0
        for P in pieces(x):
            for d in range(2,4) if D else range(2):
                for key,T in scored(P,D,d):bag[key].add(T)
    return bag

@lru_cache(None)
def slot(u,key,T):
    ban=closed(T)-{u.p}
    opts=[transform(Y,O,0,u.p,u.i) for Y in bags()[key]]
    return tuple((S,closed(S)) for S in opts if not S&ban)

def fitting(T,L,k0,k1,k2):
    A,B,C=sorted((slot(u,k,T) for u,k in zip((Site(O,0),*L),(k0,k1,k2))),key=len)
    if not A:return
    for S,X in A:
        for V,Y in B:
            if X&V:continue
            for W,_ in C:
                if not W&X and not W&Y:
                    return S|V|W|T

def investigate():
    B=bags()
    print('Anchored arms:',{k:len(B[k]) for k in sorted(B)},flush=True)
    cnt=0;passed=Counter()
    for a in sorted(k for k in B if k[0] in positive):
        for b,c in combinations_with_replacement(sorted(k for k in B if k[0] in regular),2):
            if a[2]+b[2]+c[2]!=1 or a[1]+b[1]+c[1]>3:continue
            cnt+=1
            for T,L in sorted(layouts(3),key=lambda x:(sorted(x[0]),[z.p for z in x[1]])):
                if S:=fitting(T,L,a,b,c) or fitting(T,L,a,c,b):
                    passed[a,b,c]+=1
                    if passed[a,b,c]==1:
                        print('first',a,b,c,'T',sorted(T),'roots',[z.p for z in L],'shape',enc(S),flush=True)
    print(cnt,'combinations;',len(passed),'remain:',flush=True)
    for k,n in passed.items():print(k,n,flush=True)
    return passed

if __name__=='__main__':investigate()
