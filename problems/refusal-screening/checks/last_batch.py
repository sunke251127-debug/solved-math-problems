"""The last batch after an arbitrary consistent history on ordered bridges.
The comparison game recurses on actual offers, without bridge reductions.
"""
from itertools import combinations
from functools import lru_cache
from hamming import support,graphcases

def subsets(A):
    A=tuple(sorted(A))
    for n in range(len(A)+1):
        for s in combinations(A,n):yield frozenset(s)

def criterion(m,P,yes,no,Q):
    """Return a witnessing core set, or None when Q guarantees success."""
    C=frozenset(range(m))
    assert len(no)<=m-3 and not (no&yes or Q&(yes|no))
    X=C&yes
    z=len(no-C)
    tested=yes|Q
    eligible=[]
    for (a,b),path in P.items():
        if not no.isdisjoint(path):continue
        pre=b in tested and tested.issuperset(path[1:])
        full=pre and path[0] in tested
        ready=full and yes.issuperset(path)
        eligible.append((a,b,pre,full,ready))
    for D in subsets(C-yes-no):
        S=X|D
        f=len(S)-3-z
        if f<0:continue
        live=[e for e in eligible if e[0] in S and e[1] in S]
        if any(ready for a,b,p,u,ready in live):continue
        for v in S:
            extra=sum(u for i,j,p,u,s in live if i!=v)
            if extra+sum(i==v for i,j,p,u,s in live)>f and extra+sum(
                    p for i,j,p,u,s in live if i==v)>=f:break
        else:return S
    return None

def game(g,r,T):
    V=frozenset(range(len(g)-1))
    @lru_cache(None)
    def free(a,remaining,yes,no):
        if remaining<=0:return True
        for b,w in g[a].items():
            if b in no:continue
            if b not in yes and len(no)<r and not free(a,remaining,yes,no|{b}):continue
            if free(b,remaining-w,yes|{b},no):return True
        return False
    @lru_cache(None)
    def last(yes,no,Q):
        if not Q:return free(len(V),T,yes,no)
        b=min(Q)
        return last(yes|{b},no,Q-{b}) and (len(no)==r or last(yes,no|{b},Q-{b}))
    def reset():
        free.cache_clear();last.cache_clear()
    return last,reset

def check(m,d,E):
    g,P=support(m,E,d)
    r=m-3
    V=frozenset(range(len(g)-1))
    last,reset=game(g,r,d+2)
    stats=[0,0]
    for b in range(r+1):
        for failed in combinations(V,b):
            no=frozenset(failed)
            for yes in subsets(V-no):
                for Q in subsets(V-no-yes):
                    verdict=criterion(m,P,yes,no,Q) is None
                    assert verdict==last(yes,no,Q),(m,d,E,yes,no,Q)
                    stats[int(verdict)]+=1
            reset()
    return stats

def main():
    for m,d,e in ((4,1,None),(4,2,2),(5,1,4)):
        c=u=v=0
        for E in graphcases(m):
            if e is not None and len(E)!=e:continue
            a,b=check(m,d,E)
            c+=1;u+=a;v+=b
        print('Histories and last lists. m, d, edges, graphs, total, wins:',m,d,e,c,u+v,v,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    main()
