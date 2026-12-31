"""Independent path hitting, no selector cost formula used by the minimization."""
from functools import lru_cache
from collections import Counter
from itertools import combinations,product
from ports import component,modular,check_witnesses

def hitting(sets):
    labels={v:j for j,v in enumerate(sorted(set.union(set(),*map(set,sets)),key=repr))}
    def items(bits):
        while bits:b=bits&-bits;bits^=b;yield b
    rows=tuple(sorted({sum(1<<labels[v] for v in s) for s in sets}))
    # A vertex whose incidence is contained in another one's may be
    # discarded as a possible deletion. For ties keep just one copy.
    # Use this directly on the full path sets, regardless of how they arose.
    occ={u:0 for u in (1<<i for i in range(len(labels)))}
    for j,y in enumerate(rows):
        for u in items(y):occ[u]|=1<<j
    keep=0
    front=[]
    for u,V in sorted(occ.items(),key=lambda x:(-x[1].bit_count(),x[0])):
        if not any(not (V&~d) for d in front):
            keep|=u
            front.append(V)
    rows=tuple(sorted({y&keep for y in rows}))
    assert all(rows)
    inf=len(labels)+1
    calls=[0]
    @lru_cache(None)
    def solve(rows):
        calls[0]+=1
        if not rows:return 0
        if not rows[0]:return inf
        forced=0
        for y in rows:
            if y&(y-1)==0:forced|=y
        if forced:return forced.bit_count()+solve(tuple(y for y in rows if not y&forced))
        # Split into connected components of the incidence graph whenever possible.
        A=rows[0]
        while True:
            old=A
            for y in rows:
                if y&A:A|=y
            if old==A:break
        if any(not y&A for y in rows):
            return solve(tuple(y for y in rows if y&A))+solve(tuple(y for y in rows if not y&A))
        c=Counter(v for y in rows for v in items(y))
        v=c.most_common(1)[0][0]
        return min(1+solve(tuple(y for y in rows if not y&v)),
                   solve(tuple(sorted({y&~v for y in rows}))))
    ans=solve(rows)
    solve.cache_clear()
    return ans,calls[0]

def test(base,h,two,T=None,exact=False,skip=1):
    G=component(base,h,two,T)
    n=len(G.g)-1
    C=G.certificates()
    if exact:
        k,states=hitting(C)
        assert k==G.cost+1,(n,G.T,k,G.cost)
    else:k=states='-'
    checked=check_witnesses(G,skip)
    if len(C)*checked<4000000:
        for ix,((e,f),b) in enumerate(G.blocks.items()):
            if ix%skip:continue
            W=G.isolate(e,f)
            avail=[s for s in C if W.isdisjoint(s)]
            assert len(avail)==1 and b in avail[0]
    print('n, h, T, double, nodes, certificates, blocker, exact-blocker, dp-states, labels, checked:',G.rt.n,h,G.T,int(two),n,len(C),G.cost+1,k,states,len(G.blocks),checked,flush=True)
    return len(G.blocks),checked

def main():
    m3=modular(3,[0,1])
    m5=modular(5,[0,1])
    m2=[[(0,0)],[(1,1)]]
    total=seen=0
    for two in (False,True):
        for M,h,T,exact,step in [(modular(1,[0]),1,None,True,1),(m2,1,None,True,1),(m3,1,None,True,1),
                        (m2,2,None,True,1),(m3,1,10,True,1),(m5,1,None,False,1),
                        (m3,2,None,False,1),(modular(9,[0,1,3,4]),1,9,False,1)]:
            n,k=test(M,h,two,T,exact,step)
            total+=n;seen+=k
    print('Marked labels',total,'counterfactuals verified',seen)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use -O')
    main()
