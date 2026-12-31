"""Independent game tree with explicit fixed worlds. Input is a weighted adjacency list.
No structural theorem or analytical budget is used in this solver.
"""
from itertools import combinations
from functools import lru_cache

def build(g,r,T,nominal=0):
    n=len(g)-1
    # Extra unreachable vertices can be ignored since the subgame in which they
    # all consent still has the entire fault budget. World 0 is all yes.
    nodes=tuple(sorted({j for row in g for j in row}))
    worlds=[f for z in range(r+1) for f in combinations(nodes,z)]
    ALL=(1<<len(worlds))-1
    no={i:sum(1<<h for h,F in enumerate(worlds) if i in F) for i in nodes}
    @lru_cache(None)
    def possible(v,need):
        if need<=0: return ALL
        ans=0
        for x,w in g[v].items():
            ans|=possible(x,need-w)&~no[x]
        return ans

    @lru_cache(200000)
    def win(v,W,t,b):
        # W: bitset of possible worlds. t: T minus gain. b: remaining paid probes.
        if t<=0 and (not W&1 or t+nominal<=T): return True
        if W & ~possible(v,t): return False
        if W&1 and not possible(v,t+nominal-T)&1: return False
        for i,weight in g[v].items():
            R=W&no[i]
            Y=W^R
            if Y and win(i,Y,t-weight,b) and (not R or win(v,R,t,b)):
                return True
        if b:
            for i in nodes:
                R=W&no[i]
                Y=W^R
                if R and Y and win(v,R,t,b-1) and win(v,Y,t,b-1):
                    return True
        return False

    def cells(W,query):
        seq=[W]
        for i in query:
            nxt=[]
            for p in seq:
                if p&no[i]: nxt.append(p&no[i])
                if p&~no[i]: nxt.append(p&~no[i])
            seq=nxt
        return seq

    @lru_cache(90000)
    def front(W,b,steps):
        if win(n,W,T,0): return True
        if not b or not steps: return False
        available=[i for i in nodes if W&no[i] and W&~no[i]]
        k=min(b,len(available))
        # In the last batch one may always pad an adequate list to length b.
        for z in ([k] if steps==1 else range(1,k+1)):
            for q in combinations(available,z):
                if all(front(p,b-z,steps-1) for p in cells(W,q)):
                    return True
        return False

    def fixed(q):
        return all(win(n,W,T,0) for W in cells(ALL,q))

    def least(mode,upper=None):
        if ALL&~possible(n,T): return None
        for b in range(1+(len(nodes) if upper is None else upper)):
            if (win(n,ALL,T,b) if mode==0 else front(ALL,b,mode)):
                return b
        raise ValueError('No winning budget under the cap')
    def clear():
        win.cache_clear()
        front.cache_clear()
        possible.cache_clear()
    return least,fixed,clear,nodes,len(worlds)

def small():
    from instances import subdivision,branches
    for r,d in [(1,2),(1,3),(2,2),(2,3)]:
        mod=subdivision(r,d)
        for nominal in [0,1+(r+1)*(d+2)]:
            least,fixed,clear,nodes,N=build(mod.graph,r,d+2,nominal)
            print('family',r,d,'L?',bool(nominal),N,flush=True)
            for mode in [0,1,2]:
                print('mode',mode,least(mode),flush=True)
            clear()
    for r,T in [(1,3),(2,3),(2,4),(3,2),(3,3)]:
        mod=branches(r,T)
        least,_,clear,nodes,N=build(mod.graph,r,T)
        print('disjoint',r,T,N,least(0),least(1),flush=True)
        clear()

if __name__=='__main__': small()
