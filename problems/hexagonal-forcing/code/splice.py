"""Complete small-size shape classification using the equality budget.
Each large graph is assembled from at most three local pieces for k <= 8.
Port states and local flip costs are minimized before geometry is enumerated.
"""
from state import *
from chain import H,chain
from itertools import product,permutations,combinations_with_replacement
from functools import lru_cache
from collections import namedtuple
import argparse,gzip,json
from dataclasses import dataclass

def adjacent(S):
    return set().union(*(near(p) for p in S))-S

def patterns(k):
    n,r=divmod(k-3,4)
    budget=2*r
    types=[(2,2),(4,2),(5,1),(6,0),(7,1),(8,0),(10,0),(12,0)]
    for R in range(1,2*k):
        if 5*R>2*k-1+budget:break   # q-1 >= 5 - (q-6+4D) for allowed types
        for L in combinations_with_replacement(types,R):
            F=1+2*n+sum(D for q,D in L)-R
            if not 0<=F<R:continue
            if sum(q-1 for q,D in L)+3*F!=2*k-1:continue
            if R-F-1+sum(q-6+4*D for q,D in L)!=budget:continue
            yield (0,)*F+tuple(q for q,D in L)

def index(p,A):
    assert len(A)==2 and A<=near(p)
    return next(i for i in range(6) if {step(p,i),step(p,i+1)}==A)

def port(p,index):
    return {step(p,index),step(p,index+1)}

def transform(S,p,i,q,j,mirror=False):
    # Map the two rays i,i+1 at p onto j,j+1 at q. Both possible isometries.
    d=(j+i if mirror else j-i)%6
    a,b=D[d]; c,e=D[(d+1)%6]
    if mirror:a,b,c,e=c,e,a,b
    u=q[0]-a*p[0]-c*p[1];v=q[1]-b*p[0]-e*p[1]
    return frozenset((a*x+c*y+u,b*x+e*y+v) for x,y in S)

@dataclass(frozen=True)
class Site:
    p:tuple
    i:int
    def cap(self):
        return frozenset(port(self.p,self.i))

def sink(U,p,g):
    if p in U or len(U&near(p))!=2:return False
    a,b=U&near(p)
    if a not in near(b):return False
    A=set(walk(a));B=set(walk(b));X=set(walk(p))
    exits=(X&(A|B))-(A&B)
    return len(exits)==2 and all(not black(v) and len(g[v])==2 for v in exits)

O=(0,0)
@lru_cache(None)
def bridges(t):
    # T has 2*t cells. Fix one marked contact and grow all supersets of its
    # visible pair. Additional contact cells are non-neighbours of that mark.
    A=frozenset(port(O,0))
    blocks={A}
    for _ in range(2*t-2):
        blocks={B|{u} for B in blocks for u in adjacent(B)-near(O)-{O}}
    out=[]
    for T in sorted(blocks,key=sorted):
        g=adjacency(T)
        if not sink(T,O,g) or not valid(T) or not perfect(g):continue
        if Poset(T).n!=1:continue
        P=sorted(x for x in adjacent(T)-near(O)-{O} if sink(T,x,g))
        for J in combinations(P,t-1):
            if any(a in near(b) for a,b in combinations(J,2)):continue
            out.append((T,tuple(Site(p,index(p,near(p)&T)) for p in J)))
    return out

def sig(states_list,L,reverse=False):
    # Local minima indexed by the values and mobility of the marked terminals.
    B=sum(1<<i for i in L)
    d={}
    for x,m in states_list:
        a=sum((((~x if reverse else x)>>i)&1)<<j for j,i in enumerate(L))
        b=sum(((m>>i)&1)<<j for j,i in enumerate(L))
        cost=(m&~B).bit_count()
        d[a,b]=min(d.get((a,b),999),cost)
    return tuple((a,b,c) for (a,b),c in sorted(d.items()))

class Piece:
    def __init__(self,label,S,number):
        self.S=S
        self.label=label
        self.number=number
        P=Poset(S)
        self.ends=sorted(P.terminals)
        self.sign={}
        for i in self.ends:
            p,=P.touch[i]
            a=index(p,P.inter[i])
            assert bool(a%2)==(i in P.sources)
            self.sign[i]=Site(p,a)
        self.rows=list(states(P))
        self.mini=min(m.bit_count() for x,m in self.rows)
    @lru_cache(None)
    def value(self,*L):
        return sig(self.rows,L)
    @lru_cache(None)
    def oriented(self,i,odd):
        return sig(self.rows,[i],reverse=bool((self.sign[i].i-odd)%2))

@lru_cache(None)
def pieces(q):
    if q in (2,4,5,7):
        data=json.loads((ROOT/'data'/'short.json').read_text(encoding='utf8'))[str(q)]['list']
    else:
        data=json.loads((ROOT/'data'/f'regions{q or 4}.json').read_text(encoding='utf8'))['list']
    return [Piece(q,dec(v['shape']),i+1) for i,v in enumerate(data)]

@lru_cache(None)
def total(a,b,c=(),common=False):
    # b is incident to the first marked terminal of a. If there is a c, it
    # is incident to either the same terminal (a star), or to the second.
    ans=999
    for x,m,z in a:
        for y,n,u in b:
            if x&1!=y:continue
            if not c:
                ans=min(ans,z+u+(m&n))
                continue
            for v,h,w in c:
                if common:
                    if v==y:ans=min(ans,z+u+w+(m&n&h))
                elif v==x>>1:
                    ans=min(ans,z+u+w+(m&n)+((m>>1)&h))
    return ans

@lru_cache(None)
def keys(label,odd):
    by=defaultdict(list)
    for X in pieces(label):
        for j in X.ends:
            by[X.oriented(j,odd)].append((X,j))
    return by

def arrangements(pattern):
    if len(pattern)==1:return
    if len(pattern)==2:
        yield pattern,False
    elif pattern[0]==0:
        yield pattern,False
    else:
        for a in sorted(set(pattern)):
            L=list(pattern)
            L.remove(a)
            yield (a,*L),False
        yield pattern,True

def feasible(k,pattern,common=False):
    for X in pieces(pattern[0]):
        count=1 if len(pattern)==2 or common else 2
        for L in permutations(X.ends,count):
            if X.label==0 and X.sign[L[0]].i%2==X.sign[L[1]].i%2:continue
            sites=tuple(X.sign[i] for i in L)
            A=X.value(*L)
            for B in keys(pattern[1],sites[0].i%2):
                for C in (keys(pattern[2],sites[-1].i%2) if len(pattern)>2 else [()]):
                    v=total(A,B,C,common)
                    assert v<=k
                    if v==k:yield X,sites,B,C

if __name__=='__main__':
    print('bridge counts',len(bridges(2)),len(bridges(3)))
    for k in range(3,9):
        print('k',k,list(patterns(k)))
        for pat in patterns(k):
            for p,common in arrangements(pat):
                r=count=0
                for X,L,B,C in feasible(k,p,common):
                    r+=1
                    count+=len(keys(p[1],L[0].i%2)[B])*(len(keys(p[2],L[-1].i%2)[C]) if C else 1)
                print(p,common,r,count,flush=True)
